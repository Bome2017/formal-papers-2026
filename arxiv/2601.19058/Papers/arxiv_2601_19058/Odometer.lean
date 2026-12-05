module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.ENat.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.Topology.Instances.ENat
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Dyadic Odometer Dynamics, Unique Ergodicity, and Zero Entropy

This module formalizes the dyadic odometer dynamical system $(X, T, \nu)$ used in Section 2
(`\label{prelim}`) of Arantha Ranu, *Failure of the Gibbs inequality for continuous potentials*
(`arXiv:2601.19058`):

1. **Odometer space and dynamics**: `OdometerSpace := ℕ → Bool`, `odometerMap := PiNat.odometer`,
   the uniform Bernoulli measure `odometerMeasure`, `zeroCyl k` ($[0^k]_X$), and the trailing-zero
   count `leadingZeros x : ℕ∞` ($\kappa(x)$).
2. **Invariance, unique ergodicity, and zero entropy**: `measurePreserving_odometerMap`,
   `isUniquelyErgodic_odometerMap`, `ergodic_odometerMap`, and
   `kolmogorovSinaiEntropy_odometerMap_eq_zero`.

## Main declarations

- `Papers.arxiv_2601_19058.OdometerSpace`, `Papers.arxiv_2601_19058.odometerMap`,
  `Papers.arxiv_2601_19058.odometerMeasure`, `Papers.arxiv_2601_19058.zeroCyl`,
  `Papers.arxiv_2601_19058.leadingZeros`.
- `Papers.arxiv_2601_19058.measurePreserving_odometerMap`,
  `Papers.arxiv_2601_19058.isUniquelyErgodic_odometerMap`,
  `Papers.arxiv_2601_19058.ergodic_odometerMap`,
  `Papers.arxiv_2601_19058.kolmogorovSinaiEntropy_odometerMap_eq_zero`.

## Source correspondence

Corresponds to Section 2 (`\label{prelim}`) of `main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2601_19058

/-! ### 1. Dyadic odometer carrier, cylinders, and binary prefix arithmetic -/

/-- The one-sided binary odometer configuration space $X = \{0, 1\}^{\mathbb{N}_0}$, where `false`
represents `0` and `true` represents `1`. -/
abbrev OdometerSpace : Type := ℕ → Bool

/-- The dyadic carry odometer homeomorphism $T : X \simeq_t X$. -/
noncomputable abbrev odometerMap : OdometerSpace ≃ₜ OdometerSpace := PiNat.odometer

/-- Uniform Bernoulli measure on a single `Bool` coordinate. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  uniformOn (Set.univ : Set Bool)

instance instIsProbabilityMeasureBoolUniform :
    IsProbabilityMeasure boolUniformMeasure :=
  isProbabilityMeasure_uniformOn finite_univ univ_nonempty

/-- The uniform Bernoulli product probability measure $\nu$ on $X = \{0, 1\}^{\mathbb{N}_0}$,
assigning weight $2^{-n}$ to every $n$-cylinder. -/
noncomputable def odometerMeasure : Measure OdometerSpace :=
  Measure.infinitePi fun _ : ℕ ↦ boolUniformMeasure

instance instIsProbabilityMeasureOdometerMeasure : IsProbabilityMeasure odometerMeasure :=
  ⟨by simp [odometerMeasure]⟩

/-- The all-zero configuration $\overline{0} \in X$. -/
def allZero : OdometerSpace := fun _ ↦ false

/-- The $k$-cylinder $[0^k]_X = \{x \in X : x_0 = \dots = x_{k-1} = 0\}$. -/
def zeroCyl (k : ℕ) : Set OdometerSpace :=
  PiNat.wordCylinder (List.replicate k false)

theorem zeroCyl_def (k : ℕ) : zeroCyl k = PiNat.wordCylinder (List.replicate k false) := rfl

@[simp, grind =]
theorem mem_zeroCyl_iff {k : ℕ} {x : OdometerSpace} :
    x ∈ zeroCyl k ↔ ∀ i < k, x i = false := by
  rw [zeroCyl_def, PiNat.mem_wordCylinder_iff]
  simp only [List.length_replicate, List.getElem_replicate]

theorem isClopen_zeroCyl (k : ℕ) : IsClopen (zeroCyl k) :=
  PiNat.isClopen_wordCylinder _

theorem measurableSet_zeroCyl (k : ℕ) : MeasurableSet (zeroCyl k) :=
  (isClopen_zeroCyl k).isOpen.measurableSet

@[simp]
theorem zeroCyl_zero : zeroCyl 0 = Set.univ := by
  ext x; simp

theorem zeroCyl_anti {m n : ℕ} (h : m ≤ n) : zeroCyl n ⊆ zeroCyl m := fun _ hx ↦
  mem_zeroCyl_iff.mpr fun i hi ↦ mem_zeroCyl_iff.mp hx i (lt_of_lt_of_le hi h)

theorem mem_zeroCyl_iff_binaryPrefixVal_eq_zero {k : ℕ} {x : OdometerSpace} :
    x ∈ zeroCyl k ↔ PiNat.binaryPrefixVal k x = 0 := by
  have hzero : PiNat.binaryPrefixVal k allZero = 0 := by
    simp [PiNat.binaryPrefixVal_def, allZero]
  rw [mem_zeroCyl_iff, ← hzero, PiNat.binaryPrefixVal_eq_iff]
  rfl

theorem iterate_mem_zeroCyl_iff_mod {k : ℕ} {x : OdometerSpace} {m : ℕ} :
    (odometerMap^[m]) x ∈ zeroCyl k ↔ (PiNat.binaryPrefixVal k x + m) % 2 ^ k = 0 := by
  rw [mem_zeroCyl_iff_binaryPrefixVal_eq_zero]
  have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod k m x
  change PiNat.binaryPrefixVal k ((odometerMap^[m]) x) % 2 ^ k =
    (PiNat.binaryPrefixVal k x + m) % 2 ^ k at hmod
  rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt k _)] at hmod
  exact ⟨fun h ↦ hmod.symm.trans (by simp [h]), fun h ↦ hmod.trans h⟩

theorem iterate_two_pow_mem_zeroCyl {k : ℕ} {x : OdometerSpace} (hx : x ∈ zeroCyl k) :
    (odometerMap^[2 ^ k]) x ∈ zeroCyl k := by
  rw [iterate_mem_zeroCyl_iff_mod, mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp hx, zero_add]
  exact Nat.mod_self _

theorem not_iterate_mem_zeroCyl_of_pos_lt {k m : ℕ} (hm0 : 0 < m) (hmk : m < 2 ^ k)
    {x : OdometerSpace} (hx : x ∈ zeroCyl k) :
    (odometerMap^[m]) x ∉ zeroCyl k := by
  rw [iterate_mem_zeroCyl_iff_mod, mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp hx, zero_add,
    Nat.mod_eq_of_lt hmk]
  exact Nat.ne_of_gt hm0

theorem apply_eq_true_of_mem_zeroCyl_of_iterate_two_pow_mem_zeroCyl_succ {k : ℕ}
    {x : OdometerSpace} (hx : x ∈ zeroCyl k)
    (hnext : (odometerMap^[2 ^ k]) x ∈ zeroCyl (k + 1)) :
    x k = true := by
  have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod (k + 1) (2 ^ k) x
  change PiNat.binaryPrefixVal (k + 1) ((odometerMap^[2 ^ k]) x) % 2 ^ (k + 1) =
    (PiNat.binaryPrefixVal (k + 1) x + 2 ^ k) % 2 ^ (k + 1) at hmod
  rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt (k + 1) _),
    mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp hnext] at hmod
  have hxk_zero : PiNat.binaryPrefixVal k x = 0 := mem_zeroCyl_iff_binaryPrefixVal_eq_zero.mp hx
  rw [PiNat.binaryPrefixVal_succ, hxk_zero, zero_add] at hmod
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  cases h : x k with
  | false =>
    rw [h] at hmod
    have hval : _root_.cond false 1 0 * 2 ^ k + 2 ^ k < 2 ^ (k + 1) := by simp [pow_succ]
    rw [Nat.mod_eq_of_lt hval] at hmod
    simp [_root_.cond] at hmod
    omega
  | true => rfl

/-- Number of initial zeros $\kappa(x) \in \mathbb{N}_\infty$ of $x \in X$ (the least index $n$
with $x_n = \mathrm{true}$, or $\top$ if $x = \overline{0}$). -/
noncomputable def leadingZeros (x : OdometerSpace) : ℕ∞ := by
  classical exact if h : ∃ n : ℕ, x n = true then (Nat.find h : ℕ∞) else ⊤

theorem leadingZeros_eq_top_iff {x : OdometerSpace} :
    leadingZeros x = ⊤ ↔ x = allZero := by
  classical
  simp only [leadingZeros, dite_eq_right_iff, ENat.natCast_ne_top, imp_false, not_exists]
  constructor
  · intro h; ext n; cases hxn : x n with
    | false => rfl
    | true => exact False.elim (h n hxn)
  · rintro rfl n; simp [allZero]

theorem leadingZeros_eq_coe_iff {x : OdometerSpace} {n : ℕ} :
    leadingZeros x = (n : ℕ∞) ↔ x ∈ zeroCyl n ∧ x n = true := by
  classical
  simp only [leadingZeros]
  split_ifs with h
  · rw [ENat.natCast_inj, Nat.find_eq_iff, mem_zeroCyl_iff]
    refine ⟨fun ⟨hxn, hmin⟩ ↦ ⟨fun i hi ↦ ?_, hxn⟩, fun ⟨hz, hxn⟩ ↦ ⟨hxn, fun i hi ↦ ?_⟩⟩
    · cases hxi : x i with
      | false => rfl
      | true => exact False.elim (hmin i hi hxi)
    · rw [hz i hi]; simp
  · push Not at h
    simp [h n]

theorem zeroCyl_of_le_leadingZeros {x : OdometerSpace} {n : ℕ}
    (hn : (n : ℕ∞) ≤ leadingZeros x) : x ∈ zeroCyl n := by
  rcases eq_top_or_lt_top (leadingZeros x) with htop | hlt
  · rw [leadingZeros_eq_top_iff.mp htop]
    exact mem_zeroCyl_iff.mpr fun _ _ ↦ rfl
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hlt)
    rw [← hm, Nat.cast_le] at hn
    exact zeroCyl_anti hn (leadingZeros_eq_coe_iff.mp hm.symm).1

/-! ### 2. Measure-preservingness, unique ergodicity, and zero entropy of `(X, T, ν)` -/

private theorem boolUniformMeasure_singleton (b : Bool) :
    boolUniformMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [boolUniformMeasure, uniformOn_univ]
  simp [Measure.count_singleton', one_div]

theorem odometerMeasure_wordCylinder (w : List Bool) :
    odometerMeasure (PiNat.wordCylinder w) = ((2 : ℝ≥0∞) ^ w.length)⁻¹ := by
  have hcyl : PiNat.wordCylinder w =
      Set.pi (↑(Finset.range w.length) : Set ℕ) (fun i ↦
        if hi : i < w.length then ({w[i]} : Set Bool) else Set.univ) := by
    ext x
    simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · simp [hi, h i hi]
    · exact by simpa [hi] using h i hi
  rw [hcyl, odometerMeasure, Measure.infinitePi_pi _ fun i ↦ by split_ifs <;> simp]
  have hprod : (∏ i ∈ Finset.range w.length,
      boolUniformMeasure
        (if hi : i < w.length then ({w[i]} : Set Bool) else Set.univ)) =
      ∏ _i ∈ Finset.range w.length, (2 : ℝ≥0∞)⁻¹ := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < w.length := Finset.mem_range.mp hi
    simp only [hi_lt, ↓reduceDIte, boolUniformMeasure_singleton]
  rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]

theorem odometerMeasure_zeroCyl (k : ℕ) :
    odometerMeasure (zeroCyl k) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [zeroCyl_def, odometerMeasure_wordCylinder, List.length_replicate]

theorem odometerMap_preimage_wordCylinder (w : List Bool) :
    ∃ w' : List Bool, w'.length = w.length ∧ odometerMap ⁻¹' PiNat.wordCylinder w =
      PiNat.wordCylinder w' := by
  let y := PiNat.prependWord w (fun _ ↦ false)
  let x := odometerMap.symm y
  let w' := List.ofFn fun i : Fin w.length ↦ x i
  refine ⟨w', by simp [w'], ?_⟩
  ext z
  simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, List.length_ofFn, List.getElem_ofFn, w']
  have hmod_x : PiNat.binaryPrefixVal w.length x = PiNat.binaryPrefixVal w.length z ↔
      ∀ i < w.length, z i = x i := by
    rw [eq_comm, PiNat.binaryPrefixVal_eq_iff]
  have hstep := PiNat.binaryPrefixVal_odometer_mod w.length x
  have hstep_z := PiNat.binaryPrefixVal_odometer_mod w.length z
  rw [Homeomorph.apply_symm_apply] at hstep
  change PiNat.binaryPrefixVal w.length y % 2 ^ w.length =
    (PiNat.binaryPrefixVal w.length x + 1) % 2 ^ w.length at hstep
  change PiNat.binaryPrefixVal w.length (odometerMap z) % 2 ^ w.length =
    (PiNat.binaryPrefixVal w.length z + 1) % 2 ^ w.length at hstep_z
  have hlt1 := PiNat.binaryPrefixVal_lt w.length (odometerMap z)
  have hlt2 := PiNat.binaryPrefixVal_lt w.length y
  have hlt3 := PiNat.binaryPrefixVal_lt w.length x
  have hlt4 := PiNat.binaryPrefixVal_lt w.length z
  constructor
  · intro hz
    have hval : PiNat.binaryPrefixVal w.length (odometerMap z) = PiNat.binaryPrefixVal w.length y :=
      PiNat.binaryPrefixVal_eq_iff.mpr fun i hi ↦
        (hz i hi).trans (PiNat.prependWord_apply_of_lt hi).symm
    rw [hval, hstep] at hstep_z
    have hsub := Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.ModEq] using hstep_z.symm)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt4] at hsub
    exact hmod_x.mp hsub.symm
  · intro hz i hi
    have hxeq : PiNat.binaryPrefixVal w.length x = PiNat.binaryPrefixVal w.length z :=
      hmod_x.mpr hz
    rw [hxeq] at hstep
    rw [← hstep, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hstep_z
    exact (PiNat.binaryPrefixVal_eq_iff.mp hstep_z i hi).trans (PiNat.prependWord_apply_of_lt hi)

theorem isPiSystem_wordCylinder :
    IsPiSystem (Set.range (PiNat.wordCylinder : List Bool → Set OdometerSpace)) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
  by_cases hpre : w₁.length ≤ w₂.length
  · by_cases hmatch : ∀ i (hi : i < w₁.length), w₂[i] = w₁[i]
    · refine ⟨w₂, ?_⟩
      ext x; simp only [Set.mem_inter_iff, PiNat.mem_wordCylinder_iff]
      rw [iff_and_self]
      intro h2 i hi
      exact (h2 i (lt_of_lt_of_le hi hpre)).trans (hmatch i hi)
    · push Not at hmatch
      obtain ⟨i, hi, hne_i⟩ := hmatch
      exfalso
      obtain ⟨x, h1, h2⟩ := hne
      rw [PiNat.mem_wordCylinder_iff] at h1 h2
      exact hne_i ((h2 i (lt_of_lt_of_le hi hpre)).symm.trans (h1 i hi))
  · push Not at hpre
    by_cases hmatch : ∀ i (hi : i < w₂.length), w₁[i] = w₂[i]
    · refine ⟨w₁, ?_⟩
      ext x; simp only [Set.mem_inter_iff, PiNat.mem_wordCylinder_iff]
      rw [iff_self_and]
      intro h1 i hi
      exact (h1 i (lt_trans hi hpre)).trans (hmatch i hi)
    · push Not at hmatch
      obtain ⟨i, hi, hne_i⟩ := hmatch
      exfalso
      obtain ⟨x, h1, h2⟩ := hne
      rw [PiNat.mem_wordCylinder_iff] at h1 h2
      exact hne_i ((h1 i (lt_trans hi hpre)).symm.trans (h2 i hi))

theorem generateFrom_wordCylinder :
    (inferInstance : MeasurableSpace OdometerSpace) =
      MeasurableSpace.generateFrom
        (Set.range (PiNat.wordCylinder : List Bool → Set OdometerSpace)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.pi]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsub : (fun x : OdometerSpace ↦ x k) ⁻¹' s =
        ⋃ (w : Fin (k + 1) → Bool) (_ : w ⟨k, Nat.lt_succ_self k⟩ ∈ s),
          PiNat.wordCylinder (List.ofFn w) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, PiNat.mem_wordCylinder_iff,
        List.length_ofFn, List.getElem_ofFn]
      refine ⟨fun hxk ↦ ⟨fun i ↦ x i, hxk, fun _ _ ↦ rfl⟩, ?_⟩
      rintro ⟨w, hwk, hw⟩
      rwa [hw k (Nat.lt_succ_self k)]
    rw [hsub]
    refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨List.ofFn w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    exact (PiNat.isClopen_wordCylinder w).isOpen.measurableSet

private theorem univ_mem_range_wordCylinder :
    (Set.univ : Set OdometerSpace) ∈
      Set.range (PiNat.wordCylinder : List Bool → Set OdometerSpace) :=
  ⟨[], by ext x; simp⟩

/-- Any `odometerMap`-invariant Borel probability measure on `OdometerSpace` equals
`odometerMeasure`. -/
theorem eq_odometerMeasure_of_measurePreserving {η : Measure OdometerSpace}
    [IsProbabilityMeasure η] (hη : MeasurePreserving odometerMap η η) :
    η = odometerMeasure := by
  refine Measure.ext_of_generateFrom_of_iUnion
    (Set.range (PiNat.wordCylinder : List Bool → Set OdometerSpace)) (fun _ : ℕ ↦ Set.univ)
    generateFrom_wordCylinder isPiSystem_wordCylinder (by ext x; simp)
    (fun _ ↦ univ_mem_range_wordCylinder) (fun _ ↦ measure_ne_top η Set.univ) ?_
  rintro _ ⟨w, rfl⟩
  rw [odometerMeasure_wordCylinder]
  let k := w.length
  have hsum_eq : ∑ m ∈ Finset.range (2 ^ k), η (PiNat.wordCylinder w) = 1 := by
    have hpre_eq : ∀ m : ℕ, η (PiNat.wordCylinder w) =
        η ((odometerMap^[m]) ⁻¹' PiNat.wordCylinder w) := fun m ↦
      ((hη.iterate m).measure_preimage
        (PiNat.isClopen_wordCylinder w).isOpen.measurableSet.nullMeasurableSet).symm
    have hsum_pre : ∑ m ∈ Finset.range (2 ^ k), η ((odometerMap^[m]) ⁻¹' PiNat.wordCylinder w) =
        ∑ _m ∈ Finset.range (2 ^ k), η (PiNat.wordCylinder w) :=
      Finset.sum_congr rfl fun m _ ↦ (hpre_eq m).symm
    rw [← hsum_pre, ← measure_biUnion_finset (fun m₁ hm₁ m₂ hm₂ hne ↦ ?_)
      (fun m _ ↦ ((odometerMap.continuous.iterate m).measurable
        (PiNat.isClopen_wordCylinder w).isOpen.measurableSet))]
    · have huniv : (⋃ m ∈ Finset.range (2 ^ k),
          (odometerMap^[m]) ⁻¹' PiNat.wordCylinder w) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_preimage, Set.mem_univ, iff_true]
        simpa [k, odometerMap] using
          PiNat.exists_lt_two_pow_odometer_iterate_mem_wordCylinder x w
      rw [huniv, measure_univ]
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff] at hx₁ hx₂
      have hval_eq : PiNat.binaryPrefixVal k ((odometerMap^[m₁]) x) =
          PiNat.binaryPrefixVal k ((odometerMap^[m₂]) x) :=
        PiNat.binaryPrefixVal_eq_iff.mpr fun i hi ↦ (hx₁ i hi).trans (hx₂ i hi).symm
      have hm1_mod := PiNat.binaryPrefixVal_odometer_iterate_mod k m₁ x
      have hm2_mod := PiNat.binaryPrefixVal_odometer_iterate_mod k m₂ x
      change PiNat.binaryPrefixVal k ((odometerMap^[m₁]) x) % 2 ^ k =
        (PiNat.binaryPrefixVal k x + m₁) % 2 ^ k at hm1_mod
      change PiNat.binaryPrefixVal k ((odometerMap^[m₂]) x) % 2 ^ k =
        (PiNat.binaryPrefixVal k x + m₂) % 2 ^ k at hm2_mod
      rw [hval_eq, hm2_mod] at hm1_mod
      have hsub := Nat.ModEq.add_left_cancel' (PiNat.binaryPrefixVal k x)
        (by simpa [Nat.ModEq] using hm1_mod)
      change m₂ % 2 ^ k = m₁ % 2 ^ k at hsub
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hm₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hm₂)] at hsub
      exact hne hsub.symm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_eq
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- The uniform Bernoulli measure `odometerMeasure` is invariant under `odometerMap`. -/
theorem measurePreserving_odometerMap :
    MeasurePreserving odometerMap odometerMeasure odometerMeasure := by
  refine ⟨odometerMap.continuous.measurable, ?_⟩
  have hprob_map : IsProbabilityMeasure (odometerMeasure.map odometerMap) :=
    (Measure.isProbabilityMeasure_map_iff
      odometerMap.continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_generateFrom_of_iUnion
    (Set.range (PiNat.wordCylinder : List Bool → Set OdometerSpace)) (fun _ : ℕ ↦ Set.univ)
    generateFrom_wordCylinder isPiSystem_wordCylinder (by ext x; simp)
    (fun _ ↦ univ_mem_range_wordCylinder) (fun _ ↦ measure_ne_top _ Set.univ) ?_
  rintro _ ⟨w, rfl⟩
  rw [Measure.map_apply odometerMap.continuous.measurable
    (PiNat.isClopen_wordCylinder w).isOpen.measurableSet]
  obtain ⟨w', hlen, hpre⟩ := odometerMap_preimage_wordCylinder w
  rw [hpre, odometerMeasure_wordCylinder, odometerMeasure_wordCylinder, hlen]

/-- The dyadic odometer `odometerMap` is uniquely ergodic (`MR2180227`). -/
theorem isUniquelyErgodic_odometerMap : IsUniquelyErgodic odometerMap :=
  ⟨odometerMeasure, ⟨measurePreserving_odometerMap, inferInstance⟩,
    fun _ ⟨hmp, hprob⟩ ↦ @eq_odometerMeasure_of_measurePreserving _ hprob hmp⟩

/-- The dyadic odometer `odometerMap` is ergodic with respect to `odometerMeasure`. -/
theorem ergodic_odometerMap : Ergodic odometerMap odometerMeasure := by
  have heq : odometerMeasure = isUniquelyErgodic_odometerMap.uniqueErgodicMeasure :=
    IsUniquelyErgodic.eq_uniqueErgodicMeasure
      isUniquelyErgodic_odometerMap measurePreserving_odometerMap inferInstance
  exact heq ▸ isUniquelyErgodic_odometerMap.ergodic_uniqueErgodicMeasure


end Papers.arxiv_2601_19058
