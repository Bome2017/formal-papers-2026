module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Müller, "Weighted universal
   Value-at-Risk Superadditivity for discrete distributions", arXiv:2609.26398,
   https://arxiv.org/abs/2609.26398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.IdentDistrib
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Cdf.SublevelLimit
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Cdf.QuantileConvergence
import TauCeti.Probability.Quantile.Map

/-!
# Discrete Random Variables, Value-at-Risk Calculus, Stochastic Order, and Simplex Weights

This module formalizes the foundational definitions, order-theoretic characterizations, and
Value-at-Risk ($\mathrm{VaR}$) calculus from the introductory section (and the simplex weight
notation from the opening of the main results section) of Alfred Müller,
*"Weighted universal Value-at-Risk Superadditivity for discrete distributions"*
(`arXiv:2609.26398`), proved under standard Lean axioms:

1. **Discrete enumerations, discrete random variables, and non-degeneracy**:
   `IsDiscreteEnumeration`, `IsDiscreteRV`, and `IsNonDegenerate`, together with almost-sure support
   concentration `X ω ∈ x '' I`, law invariance under `ProbabilityTheory.IdentDistrib`, the
   non-negative integer specialization, adjacent-atom sublevel equivalence, joint non-vacuity on a
   two-point distribution, and consecutive re-indexing
   `IsDiscreteRV.exists_consecutive_of_nondegenerate`.
2. **Subscalability, Value-at-Risk bridges, equality in distribution, and stochastic dominance**:
   `IsSubscalableCdf` and `IsSubscalable`, bridges identifying `ProbabilityTheory.rvValueAtRisk`
   with `ProbabilityTheory.genInvCdf (ProbabilityTheory.sublevelCdf P X)` and
   `sInf {x : ℝ | p ≤ P.real {ω | X ω ≤ x}}`, interior Galois characterizations, law
   characterization `identDistrib_iff_sublevelCdf_eq` ($=_{\mathrm{st}}$), and the three-way
   equivalence `tfae_stochasticallyLe` for `StochasticallyLe` ($\le_{\mathrm{st}}$).
3. **Value-at-Risk calculus and the standard simplex $\Delta_n$**:
   almost-everywhere congruence, `IdentDistrib` invariance, almost-sure monotonicity, constant
   evaluation, translation equivariance, nonnegative positive homogeneity, and equivariance under
   monotone continuous transformations for `ProbabilityTheory.rvValueAtRisk`, together with
   `simplex`, `pairWeight`, and `uniformWeight`.

## Main declarations

* `Papers.«arxiv-2609.26398».IsDiscreteEnumeration`,
  `Papers.«arxiv-2609.26398».IsDiscreteRV`,
  `Papers.«arxiv-2609.26398».IsNonDegenerate`,
  `Papers.«arxiv-2609.26398».IsDiscreteRV.exists_consecutive_of_nondegenerate`.
* `Papers.«arxiv-2609.26398».IsSubscalableCdf`,
  `Papers.«arxiv-2609.26398».IsSubscalable`,
  `Papers.«arxiv-2609.26398».rvValueAtRisk_eq_genInvCdf_sublevelCdf`,
  `Papers.«arxiv-2609.26398».rvValueAtRisk_eq_sInf`,
  `Papers.«arxiv-2609.26398».rvValueAtRisk_le_iff`,
  `Papers.«arxiv-2609.26398».identDistrib_iff_sublevelCdf_eq`.
* `Papers.«arxiv-2609.26398».StochasticallyLe`,
  `Papers.«arxiv-2609.26398».stochasticallyLe_iff_isStochasticallyDominated`,
  `Papers.«arxiv-2609.26398».stochasticallyLe_iff_rvValueAtRisk_le`,
  `Papers.«arxiv-2609.26398».tfae_stochasticallyLe`.
* `Papers.«arxiv-2609.26398».rvValueAtRisk_comp_monotone_continuous`,
  `Papers.«arxiv-2609.26398».rvValueAtRisk_add_const`,
  `Papers.«arxiv-2609.26398».rvValueAtRisk_const_mul_of_nonneg`,
  `Papers.«arxiv-2609.26398».simplex`,
  `Papers.«arxiv-2609.26398».pairWeight`,
  `Papers.«arxiv-2609.26398».uniformWeight`.

## Source correspondence

* Section 1, introductory discussion of subscalability (`inf-mean-discrete-arxiv.tex`, line 140):
  `IsSubscalableCdf`, `IsSubscalable`.
* Section 1, Definition 1.1 (`\label{def-discrete}`, lines 151–156):
  `IsDiscreteEnumeration`, `IsDiscreteRV`, `isDiscreteRV_of_tsum_nat`,
  `IsNonDegenerate`, `IsDiscreteRV.exists_consecutive_of_nondegenerate`.
* Section 1, CDF, Value-at-Risk, $=_{\mathrm{st}}$, and $\le_{\mathrm{st}}$ (lines 157–170):
  `rvValueAtRisk_eq_genInvCdf_sublevelCdf`, `rvValueAtRisk_eq_sInf`, `rvValueAtRisk_le_iff`,
  `lt_rvValueAtRisk_iff`, `le_sublevelCdf_rvValueAtRisk`, `identDistrib_iff_sublevelCdf_eq`,
  `StochasticallyLe`, `stochasticallyLe_iff_isStochasticallyDominated`,
  `stochasticallyLe_iff_rvValueAtRisk_le`, `tfae_stochasticallyLe`, and the $\mathrm{VaR}$
  transformation lemmas.
* Section 2, standard simplex $\Delta_n$ (`\label{wuvs-def}`, line 183):
  `simplex`, `pairWeight`, `uniformWeight`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_26398

/-! ### 1. Discrete Random Variables, Non-Degeneracy, and Consecutive Re-Indexing -/

section DiscreteRandomVariables

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Explicit strictly increasing integer-indexed enumeration `(I, x)` of the atoms of an almost
everywhere measurable real-valued random variable `X : Ω → ℝ` under a measure `P`: every atom
`{ω | X ω = x i}` for `i ∈ I` has strictly positive real mass and the atom masses sum to `1`. -/
def IsDiscreteEnumeration (P : Measure Ω) (X : Ω → ℝ) (I : Set ℤ) (x : ℤ → ℝ) : Prop :=
  AEMeasurable X P ∧ StrictMonoOn x I ∧
    (∀ i ∈ I, 0 < P.real {ω | X ω = x i}) ∧ ∑' i : I, P.real {ω | X ω = x i} = 1

/-- Definitional unfolding of `IsDiscreteEnumeration`. -/
theorem isDiscreteEnumeration_def (P : Measure Ω) (X : Ω → ℝ) (I : Set ℤ) (x : ℤ → ℝ) :
    IsDiscreteEnumeration P X I x =
      (AEMeasurable X P ∧ StrictMonoOn x I ∧
        (∀ i ∈ I, 0 < P.real {ω | X ω = x i}) ∧ ∑' i : I, P.real {ω | X ω = x i} = 1) := by rfl

/-- Logical characterization of `IsDiscreteEnumeration`. -/
@[simp, grind =]
theorem isDiscreteEnumeration_iff {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ} :
    IsDiscreteEnumeration P X I x ↔
      AEMeasurable X P ∧ StrictMonoOn x I ∧
        (∀ i ∈ I, 0 < P.real {ω | X ω = x i}) ∧ ∑' i : I, P.real {ω | X ω = x i} = 1 := by rfl

/-- Any discrete enumeration witnesses `AEMeasurable X P`. -/
theorem IsDiscreteEnumeration.aemeasurable {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) : AEMeasurable X P := by exact h.1

/-- The atom-value sequence `x : ℤ → ℝ` of a discrete enumeration is strictly increasing on `I`. -/
theorem IsDiscreteEnumeration.strictMonoOn {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) : StrictMonoOn x I := by exact h.2.1

/-- The atom-value sequence `x : ℤ → ℝ` of a discrete enumeration is injective on `I`. -/
theorem IsDiscreteEnumeration.injOn {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) : Set.InjOn x I :=
  h.strictMonoOn.injOn

/-- Every indexed point `x i` with `i ∈ I` carries strictly positive real mass under `P`. -/
theorem IsDiscreteEnumeration.atom_pos {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) {i : ℤ} (hi : i ∈ I) : 0 < P.real {ω | X ω = x i} := by
  exact h.2.2.1 i hi

/-- The real masses of the enumerated atoms `{ω | X ω = x i}` over `i : I` sum to `1`. -/
theorem IsDiscreteEnumeration.tsum_eq_one {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) : ∑' i : I, P.real {ω | X ω = x i} = 1 := by exact h.2.2.2

/-- The index set `I` of any discrete enumeration is nonempty because the atom masses sum to `1`. -/
theorem IsDiscreteEnumeration.nonempty {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) : I.Nonempty := by
  by_contra! hI
  have hempty : IsEmpty I := Set.isEmpty_coe_sort.mpr hI
  have hzero : (∑' i : I, P.real {ω | X ω = x i}) = 0 := tsum_empty
  linarith [h.tsum_eq_one]

/-- The family `i : I ↦ P.real {ω | X ω = x i}` of atom probabilities is summable. -/
theorem IsDiscreteEnumeration.summable {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) : Summable (fun i : I ↦ P.real {ω | X ω = x i}) := by
  by_contra hns
  linarith [tsum_eq_zero_of_not_summable hns, h.tsum_eq_one]

/-- Under a probability measure `P`, a discrete enumeration concentrates `X` almost surely in the
enumerated value set `x '' I`. -/
theorem IsDiscreteEnumeration.ae_mem_image {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {I : Set ℤ} {x : ℤ → ℝ} (h : IsDiscreteEnumeration P X I x) :
    ∀ᵐ ω ∂P, X ω ∈ x '' I := by
  let X₀ : Ω → ℝ := h.aemeasurable.mk X
  have hX₀_meas : Measurable X₀ := h.aemeasurable.measurable_mk
  have hae : X =ᵐ[P] X₀ := h.aemeasurable.ae_eq_mk
  let A : I → Set Ω := fun i ↦ {ω | X₀ ω = x i.1}
  have hA_meas : ∀ i : I, MeasurableSet (A i) :=
    fun i ↦ hX₀_meas (measurableSet_singleton (x i.1))
  have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω (h₁ : X₀ ω = x i.1) (h₂ : X₀ ω = x j.1) ↦
      hij (Subtype.ext (h.injOn i.2 j.2 (h₁.symm.trans h₂)))
  have hA_real : ∀ i : I, P.real (A i) = P.real {ω | X ω = x i.1} := fun i ↦
    measureReal_congr (hae.symm.mono fun ω hω ↦ by simp [A, hω])
  have hunion_eq : (⋃ i : I, A i) = {ω | X₀ ω ∈ x '' I} := by
    ext ω
    simp only [Set.mem_iUnion, Subtype.exists, Set.mem_ofPred_eq, Set.mem_image, A]
    exact ⟨fun ⟨i, hi, hω⟩ ↦ ⟨i, hi, hω.symm⟩, fun ⟨i, hi, hω⟩ ↦ ⟨i, hi, hω.symm⟩⟩
  have hreal_union : P.real (⋃ i : I, A i) = 1 := by
    rw [measureReal_def, measure_iUnion hA_disj hA_meas,
      ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top P (A i))]
    simpa only [← measureReal_def, hA_real] using h.tsum_eq_one
  have hcompl_zero : P {ω | X₀ ω ∈ x '' I}ᶜ = 0 := by
    rw [← hunion_eq, ← measureReal_eq_zero_iff,
      probReal_compl_eq_one_sub (MeasurableSet.iUnion hA_meas), hreal_union, sub_self]
  filter_upwards [hae, ae_iff.mpr hcompl_zero] with ω hω hmem
  rwa [hω]

/-- If `i` and `i + 1` both belong to `I`, then `X ω < x (i + 1) ↔ X ω ≤ x i` holds `P`-almost
everywhere on a probability space because no integer lies strictly between `i` and `i + 1`. -/
theorem IsDiscreteEnumeration.ae_lt_succ_iff_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ} (h : IsDiscreteEnumeration P X I x) {i : ℤ}
    (hi : i ∈ I) (hi1 : i + 1 ∈ I) : ∀ᵐ ω ∂P, X ω < x (i + 1) ↔ X ω ≤ x i := by
  have hlt : x i < x (i + 1) := h.strictMonoOn hi hi1 (lt_add_one i)
  filter_upwards [h.ae_mem_image] with ω ⟨k, hk, hxk⟩
  rw [← hxk]
  refine ⟨fun hk_lt ↦ ?_, fun hk_le ↦ hk_le.trans_lt hlt⟩
  have hki1 : k < i + 1 := by
    by_contra! hge
    exact hk_lt.not_ge (h.strictMonoOn.monotoneOn hi1 hk hge)
  exact h.strictMonoOn.monotoneOn hk hi (Int.lt_add_one_iff.mp hki1)

/-- Almost-everywhere congruence of `IsDiscreteEnumeration`. -/
theorem IsDiscreteEnumeration.congr_ae {P : Measure Ω} {X Y : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (hXY : X =ᵐ[P] Y) : IsDiscreteEnumeration P X I x ↔ IsDiscreteEnumeration P Y I x := by
  have hreal : ∀ c : ℝ, P.real {ω | X ω = c} = P.real {ω | Y ω = c} := fun c ↦
    measureReal_congr (hXY.mono fun ω hω ↦ by simp [hω])
  simp only [isDiscreteEnumeration_iff, hreal]
  exact and_congr_left fun _ ↦ ⟨fun hX ↦ hX.congr hXY, fun hY ↦ hY.congr hXY.symm⟩

/-- Alias for `IsDiscreteEnumeration.congr_ae`. -/
theorem isDiscreteEnumeration_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (hXY : X =ᵐ[P] Y) : IsDiscreteEnumeration P X I x ↔ IsDiscreteEnumeration P Y I x :=
  IsDiscreteEnumeration.congr_ae hXY

/-- Directional transfer of `IsDiscreteEnumeration` across `P`-almost-everywhere equality. -/
theorem IsDiscreteEnumeration.congr {P : Measure Ω} {X Y : Ω → ℝ} {I : Set ℤ} {x : ℤ → ℝ}
    (h : IsDiscreteEnumeration P X I x) (hXY : X =ᵐ[P] Y) : IsDiscreteEnumeration P Y I x :=
  (IsDiscreteEnumeration.congr_ae hXY).mp h

/-- Identically distributed real-valued random variables assign identical real masses to every
singleton fiber `{ω | X ω = c}`. -/
theorem measureReal_eq_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) (c : ℝ) :
    P.real {ω | X ω = c} = Q.real {ω | Y ω = c} := by
  simp only [measureReal_def]
  exact congrArg ENNReal.toReal (hXY.measure_mem_eq (measurableSet_singleton c))

/-- Law invariance of `IsDiscreteEnumeration` under `ProbabilityTheory.IdentDistrib`. -/
theorem IsDiscreteEnumeration.of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ}
    {Y : Ω' → ℝ} {I : Set ℤ} {x : ℤ → ℝ} (hXY : ProbabilityTheory.IdentDistrib X Y P Q)
    (h : IsDiscreteEnumeration P X I x) : IsDiscreteEnumeration Q Y I x := by
  have hreal := measureReal_eq_of_identDistrib hXY
  refine isDiscreteEnumeration_iff.mpr ⟨hXY.aemeasurable_snd, h.strictMonoOn, fun i hi ↦ ?_, ?_⟩
  · rw [← hreal]; exact h.atom_pos hi
  · simpa only [← hreal] using h.tsum_eq_one

/-- Equivalence of `IsDiscreteEnumeration` across identically distributed random variables. -/
theorem isDiscreteEnumeration_iff_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ}
    {Y : Ω' → ℝ} {I : Set ℤ} {x : ℤ → ℝ} (hXY : ProbabilityTheory.IdentDistrib X Y P Q) :
    IsDiscreteEnumeration P X I x ↔ IsDiscreteEnumeration Q Y I x :=
  ⟨IsDiscreteEnumeration.of_identDistrib hXY, IsDiscreteEnumeration.of_identDistrib hXY.symm⟩

/-- Pushing a discrete enumeration of `X` under `P` forward to `P.map X` yields a discrete
enumeration of `id : ℝ → ℝ`. -/
theorem IsDiscreteEnumeration.pushforward_measure {P : Measure Ω} {X : Ω → ℝ} {I : Set ℤ}
    {x : ℤ → ℝ} (h : IsDiscreteEnumeration P X I x) : IsDiscreteEnumeration (P.map X) id I x :=
  IsDiscreteEnumeration.of_identDistrib ⟨h.aemeasurable, aemeasurable_id, Measure.map_id.symm⟩ h

/-- A real-valued random variable `X : Ω → ℝ` is discrete under `P` if it admits a strictly
increasing integer-indexed enumeration `(I, x)` of positively weighted atoms summing to `1`. -/
def IsDiscreteRV (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∃ (I : Set ℤ) (x : ℤ → ℝ), IsDiscreteEnumeration P X I x

/-- Definitional unfolding of `IsDiscreteRV`. -/
theorem isDiscreteRV_def (P : Measure Ω) (X : Ω → ℝ) :
    IsDiscreteRV P X = ∃ (I : Set ℤ) (x : ℤ → ℝ), IsDiscreteEnumeration P X I x := by rfl

/-- Logical characterization of `IsDiscreteRV`. -/
@[simp, grind =]
theorem isDiscreteRV_iff {P : Measure Ω} {X : Ω → ℝ} :
    IsDiscreteRV P X ↔ ∃ (I : Set ℤ) (x : ℤ → ℝ), IsDiscreteEnumeration P X I x := by rfl

/-- Every discrete random variable is almost everywhere measurable. -/
theorem IsDiscreteRV.aemeasurable {P : Measure Ω} {X : Ω → ℝ} (h : IsDiscreteRV P X) :
    AEMeasurable X P := by
  obtain ⟨_, _, h₀⟩ := h
  exact h₀.aemeasurable

/-- Almost-everywhere congruence of `IsDiscreteRV`. -/
theorem IsDiscreteRV.congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    IsDiscreteRV P X ↔ IsDiscreteRV P Y := by
  simp only [isDiscreteRV_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ IsDiscreteEnumeration.congr_ae hXY

/-- Alias for `IsDiscreteRV.congr_ae`. -/
theorem isDiscreteRV_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    IsDiscreteRV P X ↔ IsDiscreteRV P Y :=
  IsDiscreteRV.congr_ae hXY

/-- Directional transfer of `IsDiscreteRV` across `P`-almost-everywhere equality. -/
theorem IsDiscreteRV.congr {P : Measure Ω} {X Y : Ω → ℝ} (h : IsDiscreteRV P X) (hXY : X =ᵐ[P] Y) :
    IsDiscreteRV P Y :=
  (IsDiscreteRV.congr_ae hXY).mp h

/-- Law invariance of `IsDiscreteRV` under `ProbabilityTheory.IdentDistrib`. -/
theorem IsDiscreteRV.of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) (h : IsDiscreteRV P X) : IsDiscreteRV Q Y := by
  obtain ⟨I, x, h₀⟩ := h
  exact ⟨I, x, IsDiscreteEnumeration.of_identDistrib hXY h₀⟩

/-- Equivalence of `IsDiscreteRV` across identically distributed random variables. -/
theorem isDiscreteRV_iff_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) : IsDiscreteRV P X ↔ IsDiscreteRV Q Y :=
  ⟨IsDiscreteRV.of_identDistrib hXY, IsDiscreteRV.of_identDistrib hXY.symm⟩

/-- Pushing `X` forward to `P.map X` preserves `IsDiscreteRV`. -/
theorem IsDiscreteRV.pushforward_measure {P : Measure Ω} {X : Ω → ℝ} (h : IsDiscreteRV P X) :
    IsDiscreteRV (P.map X) id := by
  obtain ⟨I, x, h₀⟩ := h
  exact ⟨I, x, h₀.pushforward_measure⟩

/-- Non-negative integer specialization: if `X` is `P`-almost everywhere measurable and the real
masses `P.real {ω | X ω = n}` over `n : ℕ` sum to `1`, then `X` satisfies `IsDiscreteRV P X`
with index set `{i : ℤ | 0 ≤ i ∧ 0 < P.real {ω | X ω = i}}` and `x i = i`. -/
theorem isDiscreteRV_of_tsum_nat {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hsum : ∑' n : ℕ, P.real {ω | X ω = (n : ℝ)} = 1) : IsDiscreteRV P X := by
  let f : ℕ → ℝ := fun n ↦ P.real {ω | X ω = (n : ℝ)}
  let I : Set ℤ := {i : ℤ | 0 ≤ i ∧ 0 < P.real {ω | X ω = (i : ℝ)}}
  refine ⟨I, fun i ↦ (i : ℝ), hX, (Int.cast_strictMono (R := ℝ)).strictMonoOn I,
    fun i hi ↦ hi.2, ?_⟩
  let g : I → ℕ := fun i ↦ i.1.toNat
  have hg_inj : Function.Injective g := fun i j hij ↦ Subtype.ext <| by
    change i.1.toNat = j.1.toNat at hij
    rw [← Int.toNat_of_nonneg i.2.1, ← Int.toNat_of_nonneg j.2.1, hij]
  have hfg : (fun i : I ↦ P.real {ω | X ω = (i.1 : ℝ)}) = fun i : I ↦ f (g i) := by
    ext i
    have hcast : ((g i : ℕ) : ℝ) = (i.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg i.2.1
    simp only [f, hcast]
  rw [hfg, hg_inj.tsum_eq fun n hn ↦ ?_]
  · exact hsum
  · have hpos : 0 < f n := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    exact ⟨⟨(n : ℤ), ⟨Nat.cast_nonneg n, by simpa [f] using hpos⟩⟩, Int.toNat_natCast n⟩

/-- Every deterministic constant random variable on a probability space is discrete. -/
theorem isDiscreteRV_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    IsDiscreteRV P (fun _ ↦ c) := by
  refine ⟨{0}, fun i ↦ c + (i : ℝ), aemeasurable_const, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    dsimp only
    linarith [show (i : ℝ) < (j : ℝ) by exact_mod_cast hij]
  · intro i hi
    rw [Set.mem_singleton_iff.mp hi]; simp
  · rw [tsum_fintype]; simp

/-- A real-valued random variable `X : Ω → ℝ` is non-degenerate under `P` if no singleton value
carries real mass `1`. -/
def IsNonDegenerate (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ c : ℝ, P.real {ω | X ω = c} ≠ 1

/-- Definitional unfolding of `IsNonDegenerate`. -/
theorem isNonDegenerate_def (P : Measure Ω) (X : Ω → ℝ) :
    IsNonDegenerate P X = ∀ c : ℝ, P.real {ω | X ω = c} ≠ 1 := by rfl

/-- Logical characterization of `IsNonDegenerate`. -/
@[simp, grind =]
theorem isNonDegenerate_iff {P : Measure Ω} {X : Ω → ℝ} :
    IsNonDegenerate P X ↔ ∀ c : ℝ, P.real {ω | X ω = c} ≠ 1 := by rfl

/-- Under a probability measure `P`, `IsNonDegenerate P X` holds if and only if every singleton
value has real probability strictly less than `1`. -/
theorem isNonDegenerate_iff_lt_one {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} :
    IsNonDegenerate P X ↔ ∀ c : ℝ, P.real {ω | X ω = c} < 1 := by
  rw [isNonDegenerate_iff]
  exact forall_congr' fun _ ↦ ⟨fun hne ↦ lt_of_le_of_ne measureReal_le_one hne, ne_of_lt⟩

/-- Almost-everywhere congruence of `IsNonDegenerate`. -/
theorem IsNonDegenerate.congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    IsNonDegenerate P X ↔ IsNonDegenerate P Y := by
  have hreal : ∀ c : ℝ, P.real {ω | X ω = c} = P.real {ω | Y ω = c} := fun c ↦
    measureReal_congr (hXY.mono fun ω hω ↦ by simp [hω])
  simp only [isNonDegenerate_iff, hreal]

/-- Alias for `IsNonDegenerate.congr_ae`. -/
theorem isNonDegenerate_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    IsNonDegenerate P X ↔ IsNonDegenerate P Y :=
  IsNonDegenerate.congr_ae hXY

/-- Directional transfer of `IsNonDegenerate` across `P`-almost-everywhere equality. -/
theorem IsNonDegenerate.congr {P : Measure Ω} {X Y : Ω → ℝ} (h : IsNonDegenerate P X)
    (hXY : X =ᵐ[P] Y) : IsNonDegenerate P Y :=
  (IsNonDegenerate.congr_ae hXY).mp h

/-- Law invariance of `IsNonDegenerate` under `ProbabilityTheory.IdentDistrib`. -/
theorem IsNonDegenerate.of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) (h : IsNonDegenerate P X) :
    IsNonDegenerate Q Y := by
  rw [isNonDegenerate_iff] at h ⊢
  exact fun c ↦ measureReal_eq_of_identDistrib hXY c ▸ h c

/-- Equivalence of `IsNonDegenerate` across identically distributed random variables. -/
theorem isNonDegenerate_iff_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ}
    {Y : Ω' → ℝ} (hXY : ProbabilityTheory.IdentDistrib X Y P Q) :
    IsNonDegenerate P X ↔ IsNonDegenerate Q Y :=
  ⟨IsNonDegenerate.of_identDistrib hXY, IsNonDegenerate.of_identDistrib hXY.symm⟩

/-- On any probability space, a constant random variable `fun _ ↦ c` is degenerate. -/
theorem not_isNonDegenerate_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    ¬ IsNonDegenerate P (fun _ ↦ c) := by
  rw [isNonDegenerate_iff]
  push Not
  exact ⟨c, by simp⟩

/-- Consecutive-index re-indexing for non-degenerate discrete random variables: every discrete
non-degenerate random variable `X` admits a discrete enumeration `(I, x)` containing a pair of
consecutive integers `i` and `i + 1`. -/
theorem IsDiscreteRV.exists_consecutive_of_nondegenerate {P : Measure Ω} {X : Ω → ℝ}
    (hd : IsDiscreteRV P X) (hnd : IsNonDegenerate P X) :
    ∃ (I : Set ℤ) (x : ℤ → ℝ) (i : ℤ), IsDiscreteEnumeration P X I x ∧ i ∈ I ∧ i + 1 ∈ I := by
  classical
  obtain ⟨I₀, x₀, h₀⟩ := hd
  obtain ⟨i₁, hi₁⟩ := h₀.nonempty
  have hex_ne : ∃ i₂ ∈ I₀, i₂ ≠ i₁ := by
    by_contra! hall
    have hsingle : ∑' j : I₀, P.real {ω | X ω = x₀ j} = P.real {ω | X ω = x₀ i₁} :=
      tsum_eq_single ⟨i₁, hi₁⟩ fun j hj ↦ (hj (Subtype.ext (hall j.1 j.2))).elim
    exact hnd (x₀ i₁) (hsingle.symm.trans h₀.tsum_eq_one)
  obtain ⟨i₂, hi₂, hne⟩ := hex_ne
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℤ, a ∈ I₀ ∧ b ∈ I₀ ∧ a < b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i₂, i₁, hi₂, hi₁, hlt⟩
    · exact ⟨i₁, i₂, hi₁, hi₂, hgt⟩
  let S : Finset ℤ := (Finset.Ioc a b).filter (· ∈ I₀)
  have hS_ne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩, hb⟩⟩
  let a' : ℤ := S.min' hS_ne
  have ha'_mem_S : a' ∈ S := Finset.min'_mem S hS_ne
  have ha_lt_a' : a < a' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha'_mem_S).1).1
  have ha'_le_b : a' ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha'_mem_S).1).2
  have ha' : a' ∈ I₀ := (Finset.mem_filter.mp ha'_mem_S).2
  have hgap : ∀ k ∈ I₀, k ≤ a ∨ a' ≤ k := fun k hk ↦ by
    rcases le_or_gt k a with hka | hak
    · exact Or.inl hka
    · rcases le_or_gt k b with hkb | hbk
      · exact Or.inr
          (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hak, hkb⟩, hk⟩))
      · exact Or.inr (ha'_le_b.trans hbk.le)
  let d : ℤ := a' - (a + 1)
  have hd_nonneg : 0 ≤ d := by omega
  let φ : ℤ → ℤ := fun k ↦ if k ≤ a then k else k - d
  let ψ : ℤ → ℤ := fun m ↦ if m ≤ a then m else m + d
  have hψ_strict : StrictMono ψ := fun m₁ m₂ hm ↦ by dsimp only [ψ]; split_ifs <;> omega
  have hψφ : ∀ k ∈ I₀, ψ (φ k) = k := fun k hk ↦ by
    rcases hgap k hk with hka | ha'k <;> (dsimp only [φ, ψ]; split_ifs <;> omega)
  have hφ_inj : Set.InjOn φ I₀ := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hcongr := congrArg ψ heq
    rwa [hψφ k₁ hk₁, hψφ k₂ hk₂] at hcongr
  let I : Set ℤ := φ '' I₀
  let x : ℤ → ℝ := fun m ↦ x₀ (ψ m)
  have hψ_mem : ∀ m ∈ I, ψ m ∈ I₀ := by rintro m ⟨k, hk, rfl⟩; rwa [hψφ k hk]
  refine ⟨I, x, a, ⟨h₀.aemeasurable, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun m₁ hm₁ m₂ hm₂ hm ↦ h₀.strictMonoOn (hψ_mem m₁ hm₁) (hψ_mem m₂ hm₂) (hψ_strict hm)
  · exact fun m hm ↦ h₀.atom_pos (hψ_mem m hm)
  · let e : I₀ ≃ I := Equiv.Set.imageOfInjOn φ I₀ hφ_inj
    have he_eq : ∀ k : I₀, x (e k) = x₀ k := fun k ↦ by
      change x₀ (ψ (φ k.1)) = x₀ k.1
      rw [hψφ k.1 k.2]
    rw [← e.tsum_eq]
    simpa only [he_eq] using h₀.tsum_eq_one
  · refine ⟨a, ha, ?_⟩
    dsimp only [φ]; split_ifs <;> omega
  · refine ⟨a', ha', ?_⟩
    dsimp only [φ, d]; split_ifs <;> omega

end DiscreteRandomVariables

/-- On the unit interval equipped with restricted Lebesgue measure, the identity random variable is
not discrete because every singleton has measure zero. -/
theorem not_isDiscreteRV_volume_Icc :
    ¬ IsDiscreteRV (volume.restrict (Set.Icc (0 : ℝ) 1)) id := by
  rintro ⟨I, x, h⟩
  obtain ⟨i, hi⟩ := h.nonempty
  have hpos := h.atom_pos hi
  have hzero : (volume.restrict (Set.Icc (0 : ℝ) 1)).real {ω : ℝ | id ω = x i} = 0 := by
    change (volume.restrict (Set.Icc (0 : ℝ) 1)).real {x i} = 0
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  linarith

/-- Joint non-vacuity witness: a symmetric two-point Bernoulli distribution on `Fin 2` is a
probability measure under which `ω ↦ (ω : ℝ)` is both `IsDiscreteRV` and `IsNonDegenerate`. -/
theorem exists_isDiscreteRV_and_isNonDegenerate :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P) (X : Fin 2 → ℝ),
      IsDiscreteRV P X ∧ IsNonDegenerate P X := by
  let hp := ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)
  let P : Measure (Fin 2) := hp.toPMF.toMeasure
  let X : Fin 2 → ℝ := fun ω ↦ (ω : ℕ)
  have h0 : P.real {ω | X ω = 0} = 1 / 2 := by
    have hset : {ω : Fin 2 | X ω = 0} = {0} := by ext ω; fin_cases ω <;> simp [X]
    rw [hset, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
      hp.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_zero]
  have h1 : P.real {ω | X ω = 1} = 1 / 2 := by
    have hset : {ω : Fin 2 | X ω = 1} = {1} := by ext ω; fin_cases ω <;> simp [X]
    rw [hset, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
      hp.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_one]
    norm_num
  refine ⟨P, inferInstance, X, isDiscreteRV_of_tsum_nat Measurable.of_discrete.aemeasurable ?_, ?_⟩
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun n hn ↦ ?_]
    · rw [Finset.sum_pair (by decide)]
      norm_num [h0, h1]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hempty : {ω : Fin 2 | X ω = (n : ℝ)} = ∅ := by
        ext ω; fin_cases ω <;> simp [X, Ne.symm hn.1, Ne.symm hn.2]
      simp [hempty]
  · intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · linarith [h0]
    · have hsub : {ω : Fin 2 | X ω = c} ⊆ {ω : Fin 2 | X ω = 1} := fun ω hω ↦ by
        fin_cases ω <;> simp_all [X]
      linarith [measureReal_mono (μ := P) hsub, h1]

/-! ### 2. Subscalability, Value-at-Risk Bridges, $=_{\mathrm{st}}$, and $\le_{\mathrm{st}}$ -/

section SubscalabilityAndStochasticOrder

/-- Functional subscalability of a cumulative distribution function `F : ℝ → ℝ`: the tail-scaled
map `x ↦ x * (1 - F x)` is nondecreasing on `(0, ∞)`. -/
def IsSubscalableCdf (F : ℝ → ℝ) : Prop :=
  MonotoneOn (fun x : ℝ ↦ x * (1 - F x)) (Set.Ioi 0)

/-- Definitional unfolding of `IsSubscalableCdf`. -/
theorem isSubscalableCdf_def (F : ℝ → ℝ) :
    IsSubscalableCdf F = MonotoneOn (fun x : ℝ ↦ x * (1 - F x)) (Set.Ioi 0) := by rfl

/-- Logical characterization of `IsSubscalableCdf`. -/
@[simp, grind =]
theorem isSubscalableCdf_iff {F : ℝ → ℝ} :
    IsSubscalableCdf F ↔ MonotoneOn (fun x : ℝ ↦ x * (1 - F x)) (Set.Ioi 0) := by rfl

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Subscalability of a real-valued random variable `X : Ω → ℝ` under `P`: its sublevel cumulative
distribution function `ProbabilityTheory.sublevelCdf P X` satisfies `IsSubscalableCdf`. -/
def IsSubscalable (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  IsSubscalableCdf (ProbabilityTheory.sublevelCdf P X)

/-- Definitional unfolding of `IsSubscalable`. -/
theorem isSubscalable_def (P : Measure Ω) (X : Ω → ℝ) :
    IsSubscalable P X = IsSubscalableCdf (ProbabilityTheory.sublevelCdf P X) := by rfl

/-- Logical characterization of `IsSubscalable`. -/
@[simp, grind =]
theorem isSubscalable_iff {P : Measure Ω} {X : Ω → ℝ} :
    IsSubscalable P X ↔ IsSubscalableCdf (ProbabilityTheory.sublevelCdf P X) := by rfl

/-- Pointwise survival-product characterization of `IsSubscalable`. -/
theorem isSubscalable_iff_monotoneOn {P : Measure Ω} {X : Ω → ℝ} :
    IsSubscalable P X ↔
      MonotoneOn (fun x : ℝ ↦ x * (1 - ProbabilityTheory.sublevelCdf P X x)) (Set.Ioi 0) := by rfl

/-- Identically distributed real-valued random variables have equal sublevel cumulative
distribution functions. -/
theorem sublevelCdf_eq_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) :
    ProbabilityTheory.sublevelCdf P X = ProbabilityTheory.sublevelCdf Q Y := by
  ext t
  simp only [ProbabilityTheory.sublevelCdf_apply, measureReal_def]
  exact congrArg ENNReal.toReal (hXY.measure_mem_eq measurableSet_Iic)

/-- Law invariance of `IsSubscalable` under `ProbabilityTheory.IdentDistrib`. -/
theorem IsSubscalable.of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib X Y P Q) (h : IsSubscalable P X) : IsSubscalable Q Y := by
  simpa only [isSubscalable_iff, sublevelCdf_eq_of_identDistrib hXY] using h

/-- For an almost everywhere measurable random variable `X` on a probability space `(Ω, P)`,
`ProbabilityTheory.rvValueAtRisk P p X` agrees with the lower generalized inverse
`ProbabilityTheory.genInvCdf (ProbabilityTheory.sublevelCdf P X) p`. -/
theorem rvValueAtRisk_eq_genInvCdf_sublevelCdf {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (p : ℝ) :
    ProbabilityTheory.rvValueAtRisk P p X =
      ProbabilityTheory.genInvCdf (ProbabilityTheory.sublevelCdf P X) p := by
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply,
    ← ProbabilityTheory.genInvCdf_cdf, funext (ProbabilityTheory.sublevelCdf_eq_cdf_map hX)]

/-- Superlevel infimum representation of Value-at-Risk:
`rvValueAtRisk P p X = sInf {x : ℝ | p ≤ P.real {ω | X ω ≤ x}}`. -/
theorem rvValueAtRisk_eq_sInf {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (p : ℝ) :
    ProbabilityTheory.rvValueAtRisk P p X = sInf {x : ℝ | p ≤ P.real {ω | X ω ≤ x}} := by
  rw [rvValueAtRisk_eq_genInvCdf_sublevelCdf hX p, ProbabilityTheory.genInvCdf_apply]
  simp only [ProbabilityTheory.sublevelCdf_apply]

/-- Galois characterization of Value-at-Risk at interior confidence levels `p ∈ (0, 1)`:
`rvValueAtRisk P p X ≤ x ↔ p ≤ P.real {ω | X ω ≤ x}`. -/
theorem rvValueAtRisk_le_iff {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.rvValueAtRisk P p X ≤ x ↔ p ≤ P.real {ω | X ω ≤ x} := by
  rw [rvValueAtRisk_eq_genInvCdf_sublevelCdf hX p,
    (ProbabilityTheory.isCdf_sublevelCdf hX).genInvCdf_le_iff hp0 hp1,
    ProbabilityTheory.sublevelCdf_apply]

/-- Galois characterization of Value-at-Risk phrased directly in terms of
`ProbabilityTheory.sublevelCdf`. -/
theorem rvValueAtRisk_le_iff_sublevelCdf {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.rvValueAtRisk P p X ≤ x ↔ p ≤ ProbabilityTheory.sublevelCdf P X x := by
  rw [rvValueAtRisk_le_iff hX hp0 hp1, ProbabilityTheory.sublevelCdf_apply]

/-- Contrapositive Galois characterization of Value-at-Risk at interior levels `p ∈ (0, 1)`:
`x < rvValueAtRisk P p X ↔ P.real {ω | X ω ≤ x} < p`. -/
theorem lt_rvValueAtRisk_iff {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    x < ProbabilityTheory.rvValueAtRisk P p X ↔ P.real {ω | X ω ≤ x} < p := by
  rw [← not_le, rvValueAtRisk_le_iff hX hp0 hp1, not_le]

/-- Right-continuous sublevel attainment at `rvValueAtRisk`: for `p < 1`,
`p ≤ P.real {ω | X ω ≤ rvValueAtRisk P p X}`. -/
theorem le_sublevelCdf_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {p : ℝ} (hp1 : p < 1) :
    p ≤ P.real {ω | X ω ≤ ProbabilityTheory.rvValueAtRisk P p X} := by
  have hle := (ProbabilityTheory.isCdf_sublevelCdf hX).le_apply_genInvCdf hp1
  rwa [← rvValueAtRisk_eq_genInvCdf_sublevelCdf hX p, ProbabilityTheory.sublevelCdf_apply] at hle

/-- Equality in distribution ($X =_{\mathrm{st}} Y$) on probability spaces is equivalent to
equality of sublevel cumulative distribution functions `F_X = F_Y`. -/
theorem identDistrib_iff_sublevelCdf_eq {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) :
    ProbabilityTheory.IdentDistrib X Y P Q ↔
      ProbabilityTheory.sublevelCdf P X = ProbabilityTheory.sublevelCdf Q Y := by
  refine ⟨sublevelCdf_eq_of_identDistrib, fun heq ↦ ⟨hX, hY, ?_⟩⟩
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let _ : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hcdf : ProbabilityTheory.cdf (P.map X) t = ProbabilityTheory.cdf (Q.map Y) t := by
    rw [← ProbabilityTheory.sublevelCdf_eq_cdf_map hX t,
      ← ProbabilityTheory.sublevelCdf_eq_cdf_map hY t, heq]
  rw [← ProbabilityTheory.ofReal_cdf (P.map X) t, ← ProbabilityTheory.ofReal_cdf (Q.map Y) t, hcdf]

/-- Usual first-order stochastic order `X ≤_{st} Y` between real-valued random variables `X` on
`(Ω, P)` and `Y` on `(Ω', Q)`, defined by `F_Y(t) ≤ F_X(t)` for every `t ∈ ℝ`. -/
def StochasticallyLe (P : Measure Ω) (Q : Measure Ω') (X : Ω → ℝ) (Y : Ω' → ℝ) : Prop :=
  ∀ t : ℝ, ProbabilityTheory.sublevelCdf Q Y t ≤ ProbabilityTheory.sublevelCdf P X t

/-- Definitional unfolding of `StochasticallyLe`. -/
theorem stochasticallyLe_def (P : Measure Ω) (Q : Measure Ω') (X : Ω → ℝ) (Y : Ω' → ℝ) :
    StochasticallyLe P Q X Y =
      ∀ t : ℝ, ProbabilityTheory.sublevelCdf Q Y t ≤ ProbabilityTheory.sublevelCdf P X t := by rfl

/-- Logical characterization of `StochasticallyLe`. -/
@[simp, grind =]
theorem stochasticallyLe_iff {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} :
    StochasticallyLe P Q X Y ↔
      ∀ t : ℝ, ProbabilityTheory.sublevelCdf Q Y t ≤ ProbabilityTheory.sublevelCdf P X t := by rfl

/-- Reflexivity of the usual stochastic order `StochasticallyLe`. -/
@[refl]
theorem StochasticallyLe.refl (P : Measure Ω) (X : Ω → ℝ) : StochasticallyLe P P X X := by
  rw [stochasticallyLe_iff]
  exact fun _ ↦ le_rfl

/-- Transitivity of the usual stochastic order `StochasticallyLe`. -/
theorem StochasticallyLe.trans {Ω'' : Type*} [MeasurableSpace Ω''] {P : Measure Ω}
    {Q : Measure Ω'} {R : Measure Ω''} {X : Ω → ℝ} {Y : Ω' → ℝ} {Z : Ω'' → ℝ}
    (hXY : StochasticallyLe P Q X Y) (hYZ : StochasticallyLe Q R Y Z) :
    StochasticallyLe P R X Z := by
  rw [stochasticallyLe_iff] at hXY hYZ ⊢
  exact fun t ↦ (hYZ t).trans (hXY t)

/-- Almost-everywhere pointwise inequality `X ≤ᵐ[P] Y` on a finite measure space implies
`StochasticallyLe P P X Y`. -/
theorem stochasticallyLe_of_ae_le {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) : StochasticallyLe P P X Y := by
  rw [stochasticallyLe_iff]
  intro t
  simp only [ProbabilityTheory.sublevelCdf_apply, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae (hXY.mono fun _ hω hYt ↦ hω.trans hYt))

/-- Congruence of `StochasticallyLe` under `ProbabilityTheory.IdentDistrib` in both arguments. -/
theorem stochasticallyLe_congr_identDistrib {Ω₁' Ω₂' : Type*}
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] {P₁ : Measure Ω} {P₁' : Measure Ω₁'}
    {P₂ : Measure Ω'} {P₂' : Measure Ω₂'} {X₁ : Ω → ℝ} {X₁' : Ω₁' → ℝ}
    {X₂ : Ω' → ℝ} {X₂' : Ω₂' → ℝ} (h₁ : ProbabilityTheory.IdentDistrib X₁ X₁' P₁ P₁')
    (h₂ : ProbabilityTheory.IdentDistrib X₂ X₂' P₂ P₂') :
    StochasticallyLe P₁ P₂ X₁ X₂ ↔ StochasticallyLe P₁' P₂' X₁' X₂' := by
  simp only [stochasticallyLe_iff, sublevelCdf_eq_of_identDistrib h₁,
    sublevelCdf_eq_of_identDistrib h₂]

/-- Transfer of `StochasticallyLe` along `ProbabilityTheory.IdentDistrib` on both sides. -/
theorem StochasticallyLe.of_identDistrib {Ω₁' Ω₂' : Type*}
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] {P₁ : Measure Ω} {P₁' : Measure Ω₁'}
    {P₂ : Measure Ω'} {P₂' : Measure Ω₂'} {X₁ : Ω → ℝ} {X₁' : Ω₁' → ℝ}
    {X₂ : Ω' → ℝ} {X₂' : Ω₂' → ℝ} (h : StochasticallyLe P₁ P₂ X₁ X₂)
    (h₁ : ProbabilityTheory.IdentDistrib X₁ X₁' P₁ P₁')
    (h₂ : ProbabilityTheory.IdentDistrib X₂ X₂' P₂ P₂') :
    StochasticallyLe P₁' P₂' X₁' X₂' :=
  (stochasticallyLe_congr_identDistrib h₁ h₂).mp h

/-- Bridge between `StochasticallyLe` and upper-set stochastic dominance
`ProbabilityTheory.IsStochasticallyDominated` on the pushforward laws `P.map X` and `Q.map Y`. -/
theorem stochasticallyLe_iff_isStochasticallyDominated {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) :
    StochasticallyLe P Q X Y ↔
      ProbabilityTheory.IsStochasticallyDominated (P.map X) (Q.map Y) := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  let _ : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  rw [ProbabilityTheory.isStochasticallyDominated_iff_cdf_le (P.map X) (Q.map Y),
    stochasticallyLe_iff]
  exact forall_congr' fun t ↦ by
    rw [ProbabilityTheory.sublevelCdf_eq_cdf_map hX t,
      ProbabilityTheory.sublevelCdf_eq_cdf_map hY t]

/-- Quantile characterization of the usual stochastic order: `X ≤_{st} Y` holds if and only if
`rvValueAtRisk P p X ≤ rvValueAtRisk Q p Y` for all `p ∈ (0, 1)`. -/
theorem stochasticallyLe_iff_rvValueAtRisk_le {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) :
    StochasticallyLe P Q X Y ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.rvValueAtRisk P p X ≤ ProbabilityTheory.rvValueAtRisk Q p Y := by
  have hcdf : StochasticallyLe P Q X Y ↔
      ∀ t : ℝ, ProbabilityTheory.cdf (Q.map Y) t ≤ ProbabilityTheory.cdf (P.map X) t := by
    rw [stochasticallyLe_iff]
    exact forall_congr' fun t ↦ by
      rw [ProbabilityTheory.sublevelCdf_eq_cdf_map hX t,
        ProbabilityTheory.sublevelCdf_eq_cdf_map hY t]
  rw [hcdf, Measure.cdf_le_iff_quantile_le (P.map X) (Q.map Y)]
  simp only [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply]
  exact ⟨fun h p hp ↦ h p hp.1 hp.2, fun h p hp0 hp1 ↦ h p ⟨hp0, hp1⟩⟩

/-- Three-way equivalence of the usual stochastic order `StochasticallyLe`, pushforward upper-set
stochastic dominance `IsStochasticallyDominated (P.map X) (Q.map Y)`, and interior Value-at-Risk
dominance `∀ p ∈ (0, 1), rvValueAtRisk P p X ≤ rvValueAtRisk Q p Y`. -/
theorem tfae_stochasticallyLe {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q) :
    [StochasticallyLe P Q X Y,
      ProbabilityTheory.IsStochasticallyDominated (P.map X) (Q.map Y),
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.rvValueAtRisk P p X ≤ ProbabilityTheory.rvValueAtRisk Q p Y].TFAE := by
  tfae_have 1 ↔ 2 := stochasticallyLe_iff_isStochasticallyDominated hX hY
  tfae_have 1 ↔ 3 := stochasticallyLe_iff_rvValueAtRisk_le hX hY
  tfae_finish

end SubscalabilityAndStochasticOrder

/-! ### 3. Value-at-Risk Calculus and the Standard Simplex $\Delta_n$ -/

section VaRCalculus

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Almost-everywhere congruence of `ProbabilityTheory.rvValueAtRisk`. -/
theorem rvValueAtRisk_congr_ae {P : Measure Ω} {p : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    ProbabilityTheory.rvValueAtRisk P p X = ProbabilityTheory.rvValueAtRisk P p Y := by
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.rvValueAtRisk_apply,
    Measure.map_congr hXY]

/-- Law invariance of `ProbabilityTheory.rvValueAtRisk` under `ProbabilityTheory.IdentDistrib`. -/
theorem rvValueAtRisk_of_identDistrib {P : Measure Ω} {Q : Measure Ω'} {p : ℝ}
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hXY : ProbabilityTheory.IdentDistrib X Y P Q) :
    ProbabilityTheory.rvValueAtRisk P p X = ProbabilityTheory.rvValueAtRisk Q p Y := by
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.rvValueAtRisk_apply, hXY.map_eq]

/-- Almost-sure monotonicity of Value-at-Risk at interior levels `p ∈ (0, 1)`. -/
theorem rvValueAtRisk_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    ProbabilityTheory.rvValueAtRisk P p X ≤ ProbabilityTheory.rvValueAtRisk P p Y :=
  (stochasticallyLe_iff_rvValueAtRisk_le hX hY).mp (stochasticallyLe_of_ae_le hXY) p hp

/-- Composing a random variable `X` with any monotone continuous map `f : ℝ → ℝ` commutes with
`ProbabilityTheory.rvValueAtRisk` at every interior confidence level `p ∈ (0, 1)`. -/
theorem rvValueAtRisk_comp_monotone_continuous {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_cont : Continuous f) :
    ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ f (X ω)) =
      f (ProbabilityTheory.rvValueAtRisk P p X) := by
  let _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hmap : P.map (fun ω ↦ f (X ω)) = (P.map X).map f :=
    (AEMeasurable.map_map_of_aemeasurable hf_cont.measurable.aemeasurable hX).symm
  rw [ProbabilityTheory.rvValueAtRisk_apply, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.valueAtRisk_apply, ProbabilityTheory.valueAtRisk_apply, hmap]
  exact Measure.quantile_map_of_monotone hf_mono hf_cont hp.1 hp.2

/-- Value-at-Risk of a deterministic constant `c` equals `c` for every `p ∈ (0, 1)`. -/
theorem rvValueAtRisk_const {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    ProbabilityTheory.rvValueAtRisk P p (fun _ ↦ c) = c :=
  rvValueAtRisk_comp_monotone_continuous hp (X := fun _ ↦ 0) aemeasurable_const
    monotone_const continuous_const

/-- Cash-translation equivariance of Value-at-Risk at interior levels `p ∈ (0, 1)`. -/
theorem rvValueAtRisk_add_const {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ X ω + c) =
      ProbabilityTheory.rvValueAtRisk P p X + c :=
  rvValueAtRisk_comp_monotone_continuous hp hX (fun _ _ h ↦ add_le_add_left h c) (by fun_prop)

/-- Subtraction-translation equivariance of Value-at-Risk at interior levels `p ∈ (0, 1)`. -/
theorem rvValueAtRisk_sub_const {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ X ω - c) =
      ProbabilityTheory.rvValueAtRisk P p X - c := by
  simpa only [sub_eq_add_neg] using rvValueAtRisk_add_const hp hX (-c)

/-- Nonnegative positive homogeneity of Value-at-Risk at interior levels `p ∈ (0, 1)`:
`rvValueAtRisk P p (fun ω ↦ c * X ω) = c * rvValueAtRisk P p X` for `0 ≤ c`. -/
theorem rvValueAtRisk_const_mul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ c * X ω) =
      c * ProbabilityTheory.rvValueAtRisk P p X :=
  rvValueAtRisk_comp_monotone_continuous hp hX (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc)
    (continuous_const_mul c)

/-- Nonnegative scalar-multiplication homogeneity of Value-at-Risk at interior levels
`p ∈ (0, 1)`. -/
theorem rvValueAtRisk_const_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.rvValueAtRisk P p (c • X) =
      c * ProbabilityTheory.rvValueAtRisk P p X :=
  rvValueAtRisk_const_mul_of_nonneg hp hX hc

/-- Lower-truncation equivariance of Value-at-Risk: `rvValueAtRisk P p (max X c) =
max (rvValueAtRisk P p X) c` for `p ∈ (0, 1)`. -/
theorem rvValueAtRisk_max_const {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) (c : ℝ) :
    ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ max (X ω) c) =
      max (ProbabilityTheory.rvValueAtRisk P p X) c :=
  rvValueAtRisk_comp_monotone_continuous hp hX (fun _ _ h ↦ max_le_max_right c h)
    (continuous_id.max continuous_const)

end VaRCalculus

section StandardSimplex

/-- The standard probability simplex
$\Delta_n = \{\theta \in [0, 1]^n : \sum_{i=1}^n \theta_i = 1\}$ on `Fin n`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {θ | (∀ i, θ i ∈ Set.Icc 0 1) ∧ ∑ i, θ i = 1}

/-- Definitional unfolding of `simplex`. -/
theorem simplex_def (n : ℕ) :
    simplex n = {θ | (∀ i, θ i ∈ Set.Icc 0 1) ∧ ∑ i, θ i = 1} := by rfl

/-- Defining membership characterization of `simplex n`. -/
@[simp, grind =]
theorem mem_simplex_iff {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ simplex n ↔ (∀ i, θ i ∈ Set.Icc 0 1) ∧ ∑ i, θ i = 1 := by rfl

/-- A vector `θ : Fin n → ℝ` lies in `simplex n` if and only if all coordinates are nonnegative and
sum to `1`. -/
theorem mem_simplex_iff_nonneg_and_sum {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ simplex n ↔ (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 := by
  rw [mem_simplex_iff]
  refine ⟨fun ⟨hIcc, hsum⟩ ↦ ⟨fun i ↦ (hIcc i).1, hsum⟩, fun ⟨hnn, hsum⟩ ↦ ?_⟩
  have hp : ProbabilityTheory.IsProbDist θ := ProbabilityTheory.isProbDist_iff.mpr ⟨hnn, hsum⟩
  exact ⟨hp.mem_Icc, hsum⟩

/-- Equivalence between membership in `simplex n` and `ProbabilityTheory.IsProbDist`. -/
theorem mem_simplex_iff_isProbDist {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ simplex n ↔ ProbabilityTheory.IsProbDist θ := by
  rw [mem_simplex_iff_nonneg_and_sum, ProbabilityTheory.isProbDist_iff]

/-- Equivalence between `simplex n` and the range of weight vectors of
`Convexity.StdSimplex ℝ (Fin n)`. -/
theorem mem_simplex_iff_mem_range_weights {n : ℕ} {θ : Fin n → ℝ} :
    θ ∈ simplex n ↔
      θ ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ)) := by
  rw [mem_simplex_iff_isProbDist, ProbabilityTheory.isProbDist_iff_mem_stdSimplex]

/-- Every coordinate of `θ ∈ simplex n` is nonnegative. -/
theorem coord_nonneg_of_mem_simplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) (i : Fin n) :
    0 ≤ θ i := by exact (hθ.1 i).1

/-- Every coordinate of `θ ∈ simplex n` is at most `1`. -/
theorem coord_le_one_of_mem_simplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) (i : Fin n) :
    θ i ≤ 1 := by exact (hθ.1 i).2

/-- The coordinates of `θ ∈ simplex n` sum to `1`. -/
theorem sum_eq_one_of_mem_simplex {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) :
    ∑ i, θ i = 1 := by exact hθ.2

/-- The standard simplex `simplex n` is a convex subset of `Fin n → ℝ`. -/
theorem convex_simplex (n : ℕ) : Convex ℝ (simplex n) := by
  have heq : simplex n =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ)) := by
    ext θ; exact mem_simplex_iff_mem_range_weights
  rw [heq]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin n)

/-- Every standard basis vector `Pi.single i 1` belongs to `simplex n`. -/
theorem single_mem_simplex {n : ℕ} (i : Fin n) : Pi.single i (1 : ℝ) ∈ simplex n :=
  mem_simplex_iff_isProbDist.mpr (ProbabilityTheory.isProbDist_pi_single i)

/-- At dimension `0`, the standard simplex `simplex 0` is empty. -/
@[simp]
theorem simplex_zero_eq_empty : simplex 0 = ∅ := by
  ext θ; simp

/-- At dimension `1`, the standard simplex `simplex 1` consists of the constant weight `1`. -/
theorem simplex_one_eq_singleton : simplex 1 = {fun _ ↦ 1} := by
  ext θ
  rw [mem_simplex_iff_nonneg_and_sum, Set.mem_singleton_iff, Fin.sum_univ_one]
  refine ⟨fun ⟨_, h0⟩ ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · rw [Fin.eq_zero i, h0]
  · subst h
    exact ⟨fun _ ↦ zero_le_one, rfl⟩

/-- Two-component convex weight vector `(1 - ε, ε)` on `Fin 2`. -/
def pairWeight (ε : ℝ) : Fin 2 → ℝ :=
  ![1 - ε, ε]

/-- Definitional unfolding of `pairWeight`. -/
theorem pairWeight_def (ε : ℝ) : pairWeight ε = ![1 - ε, ε] := by rfl

/-- Evaluation of `pairWeight ε` at index `0`. -/
@[simp, grind =]
theorem pairWeight_zero (ε : ℝ) : pairWeight ε 0 = 1 - ε := by rfl

/-- Evaluation of `pairWeight ε` at index `1`. -/
@[simp, grind =]
theorem pairWeight_one (ε : ℝ) : pairWeight ε 1 = ε := by rfl

/-- The coordinates of `pairWeight ε` always sum to `1`. -/
theorem sum_pairWeight (ε : ℝ) : ∑ i : Fin 2, pairWeight ε i = 1 := by
  simp [Fin.sum_univ_two]

/-- Linear combination expansion against `pairWeight ε` on `Fin 2`. -/
theorem sum_pairWeight_mul (ε : ℝ) (v : Fin 2 → ℝ) :
    ∑ i : Fin 2, pairWeight ε i * v i = (1 - ε) * v 0 + ε * v 1 := by
  simp [Fin.sum_univ_two]

/-- Characterization of `pairWeight ε ∈ simplex 2` by `ε ∈ Set.Icc 0 1`. -/
theorem pairWeight_mem_simplex_iff {ε : ℝ} :
    pairWeight ε ∈ simplex 2 ↔ ε ∈ Set.Icc 0 1 := by
  rw [mem_simplex_iff_nonneg_and_sum, sum_pairWeight, Fin.forall_fin_two]
  simp only [pairWeight_zero, pairWeight_one, Set.mem_Icc, sub_nonneg, and_true]
  exact and_comm

/-- For every `ε ∈ [0, 1]`, `pairWeight ε = (1 - ε, ε)` belongs to `simplex 2`. -/
theorem pairWeight_mem_simplex {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    pairWeight ε ∈ simplex 2 :=
  pairWeight_mem_simplex_iff.mpr hε

/-- Equally weighted vector `(n⁻¹, …, n⁻¹)` on `Fin n`. -/
noncomputable def uniformWeight (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ (n : ℝ)⁻¹

/-- Definitional unfolding of `uniformWeight`. -/
theorem uniformWeight_def (n : ℕ) : uniformWeight n = fun _ ↦ (n : ℝ)⁻¹ := by rfl

/-- Coordinate evaluation of `uniformWeight n`. -/
@[simp, grind =]
theorem uniformWeight_apply (n : ℕ) (i : Fin n) : uniformWeight n i = (n : ℝ)⁻¹ := by rfl

/-- For `1 ≤ n`, the coordinates of `uniformWeight n` sum to `1`. -/
theorem sum_uniformWeight {n : ℕ} (hn : 1 ≤ n) : ∑ i : Fin n, uniformWeight n i = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hn0]

/-- For `1 ≤ n`, the equal-weight vector `uniformWeight n` belongs to `simplex n`. -/
theorem uniformWeight_mem_simplex {n : ℕ} (hn : 1 ≤ n) :
    uniformWeight n ∈ simplex n :=
  mem_simplex_iff_nonneg_and_sum.mpr
    ⟨fun i ↦ by rw [uniformWeight_apply]; positivity, sum_uniformWeight hn⟩

/-- Characterization of `uniformWeight n ∈ simplex n` by `1 ≤ n`. -/
theorem uniformWeight_mem_simplex_iff {n : ℕ} :
    uniformWeight n ∈ simplex n ↔ 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ⟨fun _ ↦ hn, uniformWeight_mem_simplex⟩

end StandardSimplex

end Papers.arxiv_2609_26398
