/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Vidya Muthukumar, Ashwin
   Pananjady, "Next-token functional estimation", arXiv:2609.19529 (v1),
   https://arxiv.org/abs/2609.19529v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MartonCoupling
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Core Definitions for Next-Token Functional Estimation

This module formalizes the foundational objects from Nakul, Muthukumar, and Pananjady,
*Next-token functional estimation* (`arXiv:2609.19529v1`, Sections 1–4):

- Empirical counting measures (`empiricalCountingMeasure`) and probability-measure functional lifts,
  preserving both sample size and normalized empirical frequencies.
- Future-window deletion and retained index sets (`deletedWindow`, `retainedSet`).
- Next-token functional estimands (`nextTokenEstimand`), leave-a-window-out local and global
  estimators (`lwoLocalEstimator`, `lwoEstimator`), and mean squared error (`estimatorMSE`).
- Process assumptions (`betaMixingCoeff`, `IsMartonizableProcess`) reusing
  `ProbabilityTheory.IsUniformBlockMartonizable` and `ProbabilityTheory.probTvDist`.
- Functional assumptions: out-of-sample deletion stability (`HasDeletionStabilityAt`,
  `HasDeletionStability`) and bounded differences (`HasEstimatorBoundedDiff`).
- Concrete functionals and estimators for surprise probability, count surprise probability,
  nearest-neighbor tail probability, and symmetric classification test error
  (`IsUniformlyStableAlg`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace Papers.arxiv_2609_19529

/-! ### 1. Empirical Counting Measures and Probability Lifts -/

section EmpiricalCounting

variable {κ κ' α : Type*} [Fintype κ] [Fintype κ'] [MeasurableSpace α]

/-- Unnormalized empirical counting measure `∑ i, Measure.dirac (x i)` on `FiniteMeasure α`,
recording both the sample size (total mass `Fintype.card κ`) and the multiset of observations. -/
def empiricalCountingMeasure (x : κ → α) : FiniteMeasure α :=
  ⟨∑ i : κ, Measure.dirac (x i), by refine ⟨?_⟩; simp⟩

lemma empiricalCountingMeasure_def (x : κ → α) :
    empiricalCountingMeasure x = ⟨∑ i : κ, Measure.dirac (x i), by refine ⟨?_⟩; simp⟩ := by
  rfl

@[simp]
lemma empiricalCountingMeasure_toMeasure (x : κ → α) :
    (empiricalCountingMeasure x : Measure α) = ∑ i : κ, Measure.dirac (x i) := by rfl

lemma empiricalCountingMeasure_apply (x : κ → α) {s : Set α} (hs : MeasurableSet s) :
    (empiricalCountingMeasure x : Measure α) s =
      ∑ i : κ, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [empiricalCountingMeasure_toMeasure, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Measure.dirac_apply' (x i) hs

@[simp]
lemma empiricalCountingMeasure_mass (x : κ → α) :
    (empiricalCountingMeasure x).mass = (Fintype.card κ : ℝ≥0) := by
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, empiricalCountingMeasure_toMeasure]
  simp

lemma empiricalCountingMeasure_toMeasure_eq_card_smul (x : κ → α) :
    (empiricalCountingMeasure x : Measure α) =
      (Fintype.card κ : ℝ≥0∞) • (TauCeti.Probability.empiricalFiniteMeasure x : Measure α) := by
  rw [empiricalCountingMeasure_toMeasure, ← TauCeti.Probability.card_smul_empiricalFiniteMeasure]

lemma empiricalCountingMeasure_singleton [MeasurableSingletonClass α] (x : κ → α) (a : α) :
    (empiricalCountingMeasure x : Measure α) {a} =
      ((Set.ncard {i : κ | x i = a} : ℕ) : ℝ≥0∞) := by
  classical
  rw [empiricalCountingMeasure_apply x (measurableSet_singleton a)]
  have hsum : ∑ i : κ, ({a} : Set α).indicator (1 : α → ℝ≥0∞) (x i) =
      ∑ i : κ, if x i = a then (1 : ℝ≥0∞) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hxi : x i = a <;> simp [Set.indicator, hxi]
  rw [hsum, Finset.sum_boole, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 2
  ext i
  simp [eq_comm]

lemma empiricalCountingMeasure_singleton_eq_zero_iff [MeasurableSingletonClass α]
    (x : κ → α) (a : α) :
    (empiricalCountingMeasure x : Measure α) {a} = 0 ↔ ∀ i : κ, x i ≠ a := by
  rw [empiricalCountingMeasure_singleton, Nat.cast_eq_zero,
    Set.ncard_eq_zero (Set.toFinite _)]
  simp [Set.eq_empty_iff_forall_notMem]

lemma empiricalCountingMeasure_singleton_le_iff [MeasurableSingletonClass α]
    (x : κ → α) (a : α) (ζ : ℕ) :
    (empiricalCountingMeasure x : Measure α) {a} ≤ (ζ : ℝ≥0∞) ↔
      Set.ncard {i : κ | x i = a} ≤ ζ := by
  rw [empiricalCountingMeasure_singleton, Nat.cast_le]

lemma empiricalCountingMeasure_eq_of_map_univ_val_eq {x : κ → α} {y : κ' → α}
    (h : (Finset.univ : Finset κ).val.map x = (Finset.univ : Finset κ').val.map y) :
    empiricalCountingMeasure x = empiricalCountingMeasure y := by
  apply FiniteMeasure.toMeasure_injective
  have := congrArg (fun s : Multiset α ↦ (s.map Measure.dirac).sum) h
  simp only [Multiset.map_map, Function.comp_def] at this
  rwa [empiricalCountingMeasure_toMeasure, empiricalCountingMeasure_toMeasure,
    Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]

@[simp]
lemma empiricalCountingMeasure_comp_equiv (e : κ' ≃ κ) (x : κ → α) :
    empiricalCountingMeasure (x ∘ e) = empiricalCountingMeasure x := by
  apply FiniteMeasure.toMeasure_injective
  simp only [empiricalCountingMeasure_toMeasure, Function.comp_apply]
  exact e.sum_comp fun i ↦ Measure.dirac (x i)

lemma measurable_empiricalCountingMeasure :
    Measurable (empiricalCountingMeasure : (κ → α) → FiniteMeasure α) := by
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [sum_apply, Measure.dirac_apply' _ hs]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_const.indicator hs).comp (measurable_pi_apply i)

/-- Lift a functional defined on probability measures `ProbabilityMeasure α` to `FiniteMeasure α`
by normalizing nonzero finite measures (`0` on the zero measure). -/
def liftProbFunctional (f₀ : α → ProbabilityMeasure α → ℝ) (x : α) (ν : FiniteMeasure α) : ℝ :=
  if h : ν.mass = 0 then 0
  else f₀ x ⟨(ν.mass⁻¹ : ℝ≥0) • ν, by
    refine ⟨?_⟩
    rw [smul_apply, Measure.nnreal_smul_coe_apply, ← FiniteMeasure.ennreal_mass,
      ← ENNReal.coe_mul, inv_mul_cancel₀ h, ENNReal.coe_one]⟩

lemma liftProbFunctional_empiricalCountingMeasure [Nonempty κ]
    (f₀ : α → ProbabilityMeasure α → ℝ) (x : α) (y : κ → α) :
    liftProbFunctional f₀ x (empiricalCountingMeasure y) =
      f₀ x (TauCeti.Probability.empiricalMeasureOfFintype y) := by
  have hm : (empiricalCountingMeasure y).mass ≠ 0 := by
    rw [empiricalCountingMeasure_mass]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [liftProbFunctional, dite_eq_right hm]
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  change (((empiricalCountingMeasure y).mass⁻¹ : ℝ≥0) •
      (empiricalCountingMeasure y : Measure α)) s =
    (TauCeti.Probability.empiricalMeasureOfFintype y : Measure α) s
  rw [smul_apply, Measure.nnreal_smul_coe_apply, empiricalCountingMeasure_mass,
    empiricalCountingMeasure_toMeasure, ENNReal.coe_inv (Nat.cast_ne_zero.mpr
      Fintype.card_ne_zero), ENNReal.coe_natCast,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end EmpiricalCounting

/-! ### 2. Leave-a-Window-Out Index Sets and Estimators -/

section IndexSets

/-- Future deletion window `𝒟_i = {k ∈ Fin n | i ≤ k < i + τ}` of length at most `τ`. -/
def deletedWindow (n τ : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ i.1 ≤ k.1 ∧ k.1 < i.1 + τ

/-- Retained index set `ℐ_i = Fin n \ 𝒟_i` used by the `i`-th local estimator. -/
def retainedSet (n τ : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ \ deletedWindow n τ i

@[simp]
lemma mem_deletedWindow {n τ : ℕ} {i k : Fin n} :
    k ∈ deletedWindow n τ i ↔ i.1 ≤ k.1 ∧ k.1 < i.1 + τ := by
  simp [deletedWindow]

@[simp]
lemma mem_retainedSet {n τ : ℕ} {i k : Fin n} :
    k ∈ retainedSet n τ i ↔ k.1 < i.1 ∨ i.1 + τ ≤ k.1 := by
  simp only [retainedSet, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_deletedWindow]
  omega

lemma self_mem_deletedWindow {n τ : ℕ} (hτ : 0 < τ) (i : Fin n) :
    i ∈ deletedWindow n τ i :=
  mem_deletedWindow.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hτ⟩

lemma self_notMem_retainedSet {n τ : ℕ} (hτ : 0 < τ) (i : Fin n) :
    i ∉ retainedSet n τ i := by
  rw [mem_retainedSet]; omega

lemma card_deletedWindow_le (n τ : ℕ) (i : Fin n) :
    (deletedWindow n τ i).card ≤ τ := by
  let f : Fin n → ℕ := fun k ↦ k.1 - i.1
  have hinj : ∀ x ∈ deletedWindow n τ i, ∀ y ∈ deletedWindow n τ i, f x = f y → x = y := by
    intro x hx y hy hxy
    rw [mem_deletedWindow] at hx hy
    exact Fin.ext (by dsimp [f] at hxy; omega)
  have himg : (deletedWindow n τ i).image f ⊆ Finset.range τ := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    rw [mem_deletedWindow] at hk
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  calc (deletedWindow n τ i).card
      = ((deletedWindow n τ i).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range τ).card := Finset.card_le_card himg
    _ = τ := Finset.card_range τ

lemma card_retainedSet_ge {n τ : ℕ} (i : Fin n) :
    n - τ ≤ (retainedSet n τ i).card := by
  have hdisj : Disjoint (retainedSet n τ i) (deletedWindow n τ i) := Finset.sdiff_disjoint
  have hunion : retainedSet n τ i ∪ deletedWindow n τ i = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hsum : (retainedSet n τ i).card + (deletedWindow n τ i).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle := card_deletedWindow_le n τ i
  omega

lemma nonempty_retainedSet {n τ : ℕ} (hτn : τ < n) (i : Fin n) :
    (retainedSet n τ i).Nonempty := by
  rw [← Finset.card_pos]
  have := card_retainedSet_ge (n := n) (τ := τ) i
  omega

@[simp]
lemma retainedSet_one_eq_erase {n : ℕ} (i : Fin n) :
    retainedSet n 1 i = Finset.univ.erase i := by
  ext k
  simp only [mem_retainedSet, Finset.mem_erase, Finset.mem_univ, and_true]
  omega

end IndexSets

section EstimandAndEstimator

variable {Ω α : Type*}

/-- Finite prefix `(X 0 ω, ..., X (n - 1) ω)` of length `n` of a discrete-time process `X`. -/
def trajPrefix (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin n → α :=
  fun i ↦ X i.1 ω

@[simp]
lemma trajPrefix_apply (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) (i : Fin n) :
    trajPrefix X n ω i = X i.1 ω := by rfl

lemma measurable_trajPrefix [MeasurableSpace Ω] [MeasurableSpace α] {X : ℕ → Ω → α} {n : ℕ}
    (hX : ∀ k ≤ n, Measurable (X k)) : Measurable (trajPrefix X n) :=
  measurable_pi_iff.mpr fun i ↦ hX i.1 i.isLt.le

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- Target next-token functional `θ_f = E[f(X_{n+1}; dP_n)]` (1-indexed), where `X n` is the
unobserved `(n + 1)`-th token and `dP_n` is the empirical counting measure of
`X 0, ..., X (n - 1)`. -/
def nextTokenEstimand (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ)
    (f : α → FiniteMeasure α → ℝ) : ℝ :=
  ∫ ω, f (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ

lemma nextTokenEstimand_def (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ)
    (f : α → FiniteMeasure α → ℝ) :
    nextTokenEstimand μ X n f =
      ∫ ω, f (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ := by rfl

/-- The `i`-th leave-a-window-out proxy `θ̂_i(X^n, τ) = f(X_i; dP_{ℐ_i})`. -/
def lwoLocalEstimator (n τ : ℕ) (f : α → FiniteMeasure α → ℝ) (i : Fin n)
    (x : Fin n → α) : ℝ :=
  f (x i) (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ x k.1))

lemma lwoLocalEstimator_def (n τ : ℕ) (f : α → FiniteMeasure α → ℝ) (i : Fin n)
    (x : Fin n → α) :
    lwoLocalEstimator n τ f i x =
      f (x i) (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ x k.1)) := by rfl

/-- The leave-a-window-out estimator `θ̂(X^n, τ) = n⁻¹ ∑_{i ∈ Fin n} θ̂_i(X^n, τ)`. -/
def lwoEstimator (n τ : ℕ) (f : α → FiniteMeasure α → ℝ) (x : Fin n → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, lwoLocalEstimator n τ f i x

lemma lwoEstimator_def (n τ : ℕ) (f : α → FiniteMeasure α → ℝ) (x : Fin n → α) :
    lwoEstimator n τ f x = (n : ℝ)⁻¹ * ∑ i : Fin n, lwoLocalEstimator n τ f i x := by rfl

/-- Mean squared error `MSE(θ̂, θ) = E[(θ̂ - θ)^2]` under `μ`. -/
def estimatorMSE (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, (est ω - θ) ^ 2 ∂μ

lemma estimatorMSE_def (μ : Measure Ω) (est : Ω → ℝ) (θ : ℝ) :
    estimatorMSE μ est θ = ∫ ω, (est ω - θ) ^ 2 ∂μ := by rfl

/-- Uniform sup-norm `‖f‖_∞ = ⨆ (x, ν), |f x ν|` over `(α × FiniteMeasure α)`. -/
def functionalSupNorm (f : α → FiniteMeasure α → ℝ) : ℝ :=
  ⨆ p : α × FiniteMeasure α, |f p.1 p.2|

lemma functionalSupNorm_nonneg (f : α → FiniteMeasure α → ℝ) : 0 ≤ functionalSupNorm f := by
  by_cases hne : Nonempty α
  · have : Nonempty (α × FiniteMeasure α) := ⟨(hne.some, 0)⟩
    exact Real.iSup_nonneg fun p ↦ abs_nonneg _
  · have hE : IsEmpty (α × FiniteMeasure α) := ⟨fun p ↦ hne ⟨p.1⟩⟩
    simp [functionalSupNorm]

lemma abs_le_functionalSupNorm {f : α → FiniteMeasure α → ℝ}
    (hbdd : BddAbove (Set.range fun p : α × FiniteMeasure α ↦ |f p.1 p.2|))
    (x : α) (ν : FiniteMeasure α) : |f x ν| ≤ functionalSupNorm f :=
  le_ciSup hbdd (x, ν)

lemma functionalSupNorm_le_of_forall {f : α → FiniteMeasure α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ν, |f x ν| ≤ M) : functionalSupNorm f ≤ M := by
  by_cases hne : Nonempty α
  · have : Nonempty (α × FiniteMeasure α) := ⟨(hne.some, 0)⟩
    exact ciSup_le fun p ↦ h p.1 p.2
  · have hE : IsEmpty (α × FiniteMeasure α) := ⟨fun p ↦ hne ⟨p.1⟩⟩
    simp [functionalSupNorm, hM]

end EstimandAndEstimator

/-! ### 3. Process and Functional Assumptions -/

section Assumptions

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Total-variation distance between the true joint law of `(X_0..X_{m-1}, X_{m+τ-1}..X_n)` and
the independent product of the prefix and shifted-suffix marginals, at 1-indexed split `m`. -/
def betaMixingAt (μ : Measure Ω) (X : ℕ → Ω → α) (n τ m : ℕ) : ℝ :=
  let b := n + 2 - m - τ
  let joint := μ.map fun ω : Ω ↦
    ((fun u : Fin m ↦ X u.1 ω), (fun v : Fin b ↦ X (m + τ - 1 + v.1) ω))
  let indep := (TauCeti.Probability.prefixLaw μ X m).prod
    (TauCeti.Probability.blockLaw μ X (fun v : Fin b ↦ m + τ - 1 + v.1))
  probTvDist joint indep

lemma betaMixingAt_def (μ : Measure Ω) (X : ℕ → Ω → α) (n τ m : ℕ) :
    betaMixingAt μ X n τ m =
      let b := n + 2 - m - τ
      let joint := μ.map fun ω : Ω ↦
        ((fun u : Fin m ↦ X u.1 ω), (fun v : Fin b ↦ X (m + τ - 1 + v.1) ω))
      let indep := (TauCeti.Probability.prefixLaw μ X m).prod
        (TauCeti.Probability.blockLaw μ X (fun v : Fin b ↦ m + τ - 1 + v.1))
      probTvDist joint indep := by rfl

/-- Definition 1 (`defn:beta_mixing`): the `β`-mixing coefficient `β(τ)` of `X^{n+1}` at lag `τ`,
defined as the maximum of `betaMixingAt μ X n τ m` over `1 ≤ m ≤ n + 1 - τ` (`0` if `τ > n`). -/
def betaMixingCoeff (μ : Measure Ω) (X : ℕ → Ω → α) (n τ : ℕ) : ℝ :=
  if h : 1 ≤ n + 1 - τ then
    (Finset.Icc 1 (n + 1 - τ)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
      (fun m ↦ betaMixingAt μ X n τ m)
  else 0

lemma betaMixingCoeff_def (μ : Measure Ω) (X : ℕ → Ω → α) (n τ : ℕ) :
    betaMixingCoeff μ X n τ =
      if h : 1 ≤ n + 1 - τ then
        (Finset.Icc 1 (n + 1 - τ)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
          (fun m ↦ betaMixingAt μ X n τ m)
      else 0 := by rfl

lemma betaMixingCoeff_nonneg (μ : Measure Ω) (X : ℕ → Ω → α) (n τ : ℕ) :
    0 ≤ betaMixingCoeff μ X n τ := by
  rw [betaMixingCoeff]
  split_ifs with h
  · exact le_trans (probTvDist_nonneg _ _)
      (Finset.le_sup' (fun m ↦ betaMixingAt μ X n τ m) (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))
  · exact le_rfl

lemma betaMixingAt_le_betaMixingCoeff (μ : Measure Ω) (X : ℕ → Ω → α) {n τ m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n + 1 - τ) :
    betaMixingAt μ X n τ m ≤ betaMixingCoeff μ X n τ := by
  have h1 : 1 ≤ n + 1 - τ := le_trans hm1 hmn
  rw [betaMixingCoeff, dite_eq_left h1]
  exact Finset.le_sup' (fun k ↦ betaMixingAt μ X n τ k) (Finset.mem_Icc.mpr ⟨hm1, hmn⟩)

/-- Definition 2 (`defn:martonizable`): `X^n` is `(γ, s)`-Martonizable if its law
`TauCeti.Probability.prefixLaw μ X n` is `(γ, s)`-uniform-block Martonizable in the sense of
Paulin (2015, Definition 2.3). -/
def IsMartonizableProcess (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) (γ : ℝ) (s : ℕ) : Prop :=
  IsUniformBlockMartonizable (TauCeti.Probability.prefixLaw μ X n) γ s

lemma isMartonizableProcess_def (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) (γ : ℝ) (s : ℕ) :
    IsMartonizableProcess μ X n γ s =
      IsUniformBlockMartonizable (TauCeti.Probability.prefixLaw μ X n) γ s := by rfl

@[simp]
lemma isMartonizableProcess_iff {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ} {γ : ℝ} {s : ℕ} :
    IsMartonizableProcess μ X n γ s ↔
      IsUniformBlockMartonizable (TauCeti.Probability.prefixLaw μ X n) γ s := Iff.rfl

/-- Fixed-`(n, τ)` out-of-sample deletion stability for `f` with bound `r ≥ 0`. -/
def HasDeletionStabilityAt (μ : Measure Ω) (X : ℕ → Ω → α) (f : α → FiniteMeasure α → ℝ)
    (n τ : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      |∫ ω, f (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
        ∫ ω, f (X n ω) (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ| ≤ r

lemma hasDeletionStabilityAt_iff {μ : Measure Ω} {X : ℕ → Ω → α} {f : α → FiniteMeasure α → ℝ}
    {n τ : ℕ} {r : ℝ} :
    HasDeletionStabilityAt μ X f n τ r ↔
      0 ≤ r ∧ (n : ℝ)⁻¹ * ∑ i : Fin n,
        |∫ ω, f (X n ω) (empiricalCountingMeasure (trajPrefix X n ω)) ∂μ -
          ∫ ω, f (X n ω)
            (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ X k.1 ω)) ∂μ| ≤ r := Iff.rfl

/-- Assumption 1 (`assmp:stability`): out-of-sample deletion stability with rate `r_f τ n`. -/
def HasDeletionStability (μ : Measure Ω) (X : ℕ → Ω → α) (f : α → FiniteMeasure α → ℝ)
    (r_f : ℕ → ℕ → ℝ) : Prop :=
  ∀ n τ : ℕ, 1 ≤ τ → τ ≤ n - 1 → HasDeletionStabilityAt μ X f n τ (r_f τ n)

lemma hasDeletionStability_iff {μ : Measure Ω} {X : ℕ → Ω → α} {f : α → FiniteMeasure α → ℝ}
    {r_f : ℕ → ℕ → ℝ} :
    HasDeletionStability μ X f r_f ↔
      ∀ n τ : ℕ, 1 ≤ τ → τ ≤ n - 1 → HasDeletionStabilityAt μ X f n τ (r_f τ n) := Iff.rfl

/-- Assumption 2 (`assmp:bd`): uniform bounded differences `B_f / n` on the estimator
`lwoEstimator n τ f` for every `n` and `1 ≤ τ ≤ n - 1`, using canonical `HasBoundedDifferences`. -/
def HasEstimatorBoundedDiff (f : α → FiniteMeasure α → ℝ) (B_f : ℝ) : Prop :=
  0 < B_f ∧ ∀ n τ : ℕ, 1 ≤ τ → τ ≤ n - 1 →
    HasBoundedDifferences (lwoEstimator n τ f) (fun _ ↦ B_f / n)

lemma hasEstimatorBoundedDiff_iff {f : α → FiniteMeasure α → ℝ} {B_f : ℝ} :
    HasEstimatorBoundedDiff f B_f ↔
      0 < B_f ∧ ∀ n τ : ℕ, 1 ≤ τ → τ ≤ n - 1 →
        HasBoundedDifferences (lwoEstimator n τ f) (fun _ ↦ B_f / n) := Iff.rfl

lemma HasDeletionStability.at {μ : Measure Ω} {X : ℕ → Ω → α} {f : α → FiniteMeasure α → ℝ}
    {r_f : ℕ → ℕ → ℝ} (h : HasDeletionStability μ X f r_f) {n τ : ℕ}
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1) :
    HasDeletionStabilityAt μ X f n τ (r_f τ n) := h n τ hτ1 hτn

lemma HasEstimatorBoundedDiff.at {f : α → FiniteMeasure α → ℝ} {B_f : ℝ}
    (h : HasEstimatorBoundedDiff f B_f) {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n - 1) :
    HasBoundedDifferences (lwoEstimator n τ f) (fun _ ↦ B_f / n) := h.2 n τ hτ1 hτn

end Assumptions

/-! ### 4. Concrete Functionals and Estimators (Section 4) -/

section ConcreteFunctionals

section Surprise

variable {Ω α : Type*}

/-- Surprise-probability next-token functional `f(x; ν) = 𝟙{ν {x} = 0}`. -/
def surpriseFunctional [MeasurableSpace α] (x : α) (ν : FiniteMeasure α) : ℝ :=
  if (ν : Measure α) {x} = 0 then 1 else 0

/-- Target surprise probability `𝒮 = P(X_{n+1} ∉ {X_1, ..., X_n})`. -/
def surpriseProb [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) : ℝ :=
  μ.real {ω | ∀ i : Fin n, X i.1 ω ≠ X n ω}

/-- Local surprise indicator `𝒮̂_{(i)}(τ) = 𝟙{X_i ∉ X_{ℐ_i}}`. -/
def surpriseLocalEstimator (n τ : ℕ) (i : Fin n) (x : Fin n → α) : ℝ := by
  classical exact if ∀ k ∈ retainedSet n τ i, x k ≠ x i then 1 else 0

/-- Leave-a-window-out surprise probability estimator `𝒮̂(τ) = n⁻¹ ∑_i 𝒮̂_{(i)}(τ)`. -/
def surpriseEstimator (n τ : ℕ) (x : Fin n → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, surpriseLocalEstimator n τ i x

lemma abs_surpriseFunctional_le_one [MeasurableSpace α] (x : α) (ν : FiniteMeasure α) :
    |surpriseFunctional x ν| ≤ 1 := by
  dsimp [surpriseFunctional]; split_ifs <;> norm_num

lemma lwoLocalEstimator_surpriseFunctional_eq [MeasurableSpace α] [MeasurableSingletonClass α]
    (n τ : ℕ) (i : Fin n) (x : Fin n → α) :
    lwoLocalEstimator n τ surpriseFunctional i x = surpriseLocalEstimator n τ i x := by
  dsimp only [lwoLocalEstimator, surpriseFunctional, surpriseLocalEstimator]
  have hiff : (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ x k.1) : Measure α)
      {x i} = 0 ↔ ∀ k ∈ retainedSet n τ i, x k ≠ x i := by
    rw [empiricalCountingMeasure_singleton_eq_zero_iff]; exact Subtype.forall
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

lemma lwoEstimator_surpriseFunctional_eq [MeasurableSpace α] [MeasurableSingletonClass α]
    (n τ : ℕ) (x : Fin n → α) :
    lwoEstimator n τ surpriseFunctional x = surpriseEstimator n τ x := by
  simp only [lwoEstimator, surpriseEstimator, lwoLocalEstimator_surpriseFunctional_eq]

lemma nextTokenEstimand_surpriseFunctional_eq [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableEq α]
    {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : ∀ k ≤ n, Measurable (X k)) :
    nextTokenEstimand μ X n surpriseFunctional = surpriseProb μ X n := by
  let S : Set Ω := {ω | ∀ i : Fin n, X i.1 ω ≠ X n ω}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin n, {ω | X i.1 ω = X n ω}ᶜ by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ (measurableSet_eq_fun (hX i.1 i.isLt.le) (hX n le_rfl)).compl
  have hfn : (fun ω ↦ surpriseFunctional (X n ω)
      (empiricalCountingMeasure (trajPrefix X n ω))) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ S
    · have h0 : (empiricalCountingMeasure (trajPrefix X n ω) : Measure α) {X n ω} = 0 :=
        (empiricalCountingMeasure_singleton_eq_zero_iff _ _).mpr hω
      dsimp only [surpriseFunctional]
      rw [ite_eq_left h0, Set.indicator_of_mem hω]
    · have hne : (empiricalCountingMeasure (trajPrefix X n ω) : Measure α) {X n ω} ≠ 0 := by
        rwa [ne_eq, empiricalCountingMeasure_singleton_eq_zero_iff]
      dsimp only [surpriseFunctional]
      rw [ite_eq_right hne, Set.indicator_of_notMem hω]
  rw [nextTokenEstimand, hfn, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    surpriseProb]

lemma surpriseFunctional_def [MeasurableSpace α] (x : α) (ν : FiniteMeasure α) :
    surpriseFunctional x ν = if (ν : Measure α) {x} = 0 then 1 else 0 := by rfl

lemma surpriseProb_def [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) :
    surpriseProb μ X n = μ.real {ω | ∀ i : Fin n, X i.1 ω ≠ X n ω} := by rfl

lemma surpriseLocalEstimator_def (n τ : ℕ) (i : Fin n) (x : Fin n → α) :
    surpriseLocalEstimator n τ i x = by
      classical exact if ∀ k ∈ retainedSet n τ i, x k ≠ x i then 1 else 0 := by rfl

lemma surpriseEstimator_def (n τ : ℕ) (x : Fin n → α) :
    surpriseEstimator n τ x = (n : ℝ)⁻¹ * ∑ i : Fin n, surpriseLocalEstimator n τ i x := by rfl

end Surprise

section CountSurprise

variable {Ω α : Type*}

/-- Count-surprise next-token functional `f(x; ν) = 𝟙{ν {x} ≤ ζ}`. -/
def countSurpriseFunctional [MeasurableSpace α] (ζ : ℕ) (x : α) (ν : FiniteMeasure α) : ℝ :=
  if (ν : Measure α) {x} ≤ (ζ : ℝ≥0∞) then 1 else 0

/-- Target count-surprise probability `𝒮_{≤ ζ} = P(N_{X_{n+1}}(X^n) ≤ ζ)`. -/
def countSurpriseProb [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → α) (n ζ : ℕ) : ℝ :=
  μ.real {ω | Set.ncard {i : Fin n | X i.1 ω = X n ω} ≤ ζ}

/-- Local count-surprise indicator `𝒮̂_{≤ ζ, (i)}(τ) = 𝟙{N_{X_i}(X_{ℐ_i}) ≤ ζ}`. -/
def countSurpriseLocalEstimator (n τ ζ : ℕ) (i : Fin n) (x : Fin n → α) : ℝ :=
  if Set.ncard {k : Fin n | k ∈ retainedSet n τ i ∧ x k = x i} ≤ ζ then 1 else 0

/-- Leave-a-window-out count-surprise probability estimator `𝒮̂_{≤ ζ}(τ)`. -/
def countSurpriseEstimator (n τ ζ : ℕ) (x : Fin n → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, countSurpriseLocalEstimator n τ ζ i x

lemma abs_countSurpriseFunctional_le_one [MeasurableSpace α]
    (ζ : ℕ) (x : α) (ν : FiniteMeasure α) :
    |countSurpriseFunctional ζ x ν| ≤ 1 := by
  dsimp [countSurpriseFunctional]; split_ifs <;> norm_num

lemma lwoLocalEstimator_countSurpriseFunctional_eq [MeasurableSpace α]
    [MeasurableSingletonClass α] (n τ ζ : ℕ) (i : Fin n) (x : Fin n → α) :
    lwoLocalEstimator n τ (countSurpriseFunctional ζ) i x =
      countSurpriseLocalEstimator n τ ζ i x := by
  dsimp only [lwoLocalEstimator, countSurpriseFunctional, countSurpriseLocalEstimator]
  have hiff : (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ x k.1) : Measure α)
      {x i} ≤ (ζ : ℝ≥0∞) ↔
        Set.ncard {k : Fin n | k ∈ retainedSet n τ i ∧ x k = x i} ≤ ζ := by
    rw [empiricalCountingMeasure_singleton_le_iff]
    have hcard : Set.ncard {k : retainedSet n τ i | x k.1 = x i} =
        Set.ncard {k : Fin n | k ∈ retainedSet n τ i ∧ x k = x i} :=
      Set.ncard_congr (fun k _ ↦ k.1) (fun k hk ↦ ⟨k.2, hk⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, hk.1⟩, hk.2, rfl⟩)
    rw [hcard]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

lemma lwoEstimator_countSurpriseFunctional_eq [MeasurableSpace α] [MeasurableSingletonClass α]
    (n τ ζ : ℕ) (x : Fin n → α) :
    lwoEstimator n τ (countSurpriseFunctional ζ) x = countSurpriseEstimator n τ ζ x := by
  simp only [lwoEstimator, countSurpriseEstimator, lwoLocalEstimator_countSurpriseFunctional_eq]

lemma nextTokenEstimand_countSurpriseFunctional_eq [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableEq α]
    {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : ∀ k ≤ n, Measurable (X k)) (ζ : ℕ) :
    nextTokenEstimand μ X n (countSurpriseFunctional ζ) = countSurpriseProb μ X n ζ := by
  classical
  let N (ω : Ω) : ℕ := Set.ncard {i : Fin n | X i.1 ω = X n ω}
  let S : Set Ω := {ω | N ω ≤ ζ}
  have hmN (m : ℕ) : MeasurableSet {ω | N ω = m} := by
    have heq : {ω | N ω = m} =
        ⋃ (A : Finset (Fin n)) (_ : A.card = m),
          (⋂ i ∈ A, {ω | X i.1 ω = X n ω}) ∩ (⋂ i ∈ Aᶜ, {ω | X i.1 ω ≠ X n ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_compl, exists_prop]
      constructor
      · intro hm
        let T := Finset.univ.filter fun i : Fin n ↦ X i.1 ω = X n ω
        have hcard : T.card = m := by
          rw [← hm]; dsimp only [N]
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext i; simp [T]
        refine ⟨T, hcard, ?_, ?_⟩
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i hi; simpa [T, Finset.mem_filter] using hi
      · rintro ⟨A, rfl, hmem, hnmem⟩
        dsimp only [N]; rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by by_contra hi; exact hnmem i hi h, fun h ↦ hmem i h⟩
    rw [heq]
    refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
      (MeasurableSet.biInter A.countable_toSet fun i _ ↦
        measurableSet_eq_fun (hX i.1 i.isLt.le) (hX n le_rfl)).inter
      (MeasurableSet.biInter Aᶜ.countable_toSet fun i _ ↦
        (measurableSet_eq_fun (hX i.1 i.isLt.le) (hX n le_rfl)).compl)
  have hS : MeasurableSet S := by
    rw [show S = ⋃ m ∈ Finset.range (ζ + 1), {ω | N ω = m} by
      ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop,
        exists_eq_right']; exact Nat.lt_succ_iff.symm]
    exact MeasurableSet.biUnion (Finset.range (ζ + 1)).countable_toSet fun m _ ↦ hmN m
  have hfn : (fun ω ↦ countSurpriseFunctional ζ (X n ω)
      (empiricalCountingMeasure (trajPrefix X n ω))) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ S
    · have hle : (empiricalCountingMeasure (trajPrefix X n ω) : Measure α) {X n ω} ≤
          (ζ : ℝ≥0∞) := (empiricalCountingMeasure_singleton_le_iff _ _ _).mpr hω
      dsimp only [countSurpriseFunctional]
      rw [ite_eq_left hle, Set.indicator_of_mem hω]
    · have hgt : ¬ ((empiricalCountingMeasure (trajPrefix X n ω) : Measure α) {X n ω} ≤
          (ζ : ℝ≥0∞)) := by
        rwa [empiricalCountingMeasure_singleton_le_iff]
      dsimp only [countSurpriseFunctional]
      rw [ite_eq_right hgt, Set.indicator_of_notMem hω]
  rw [nextTokenEstimand, hfn, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    countSurpriseProb]

lemma countSurpriseFunctional_def [MeasurableSpace α] (ζ : ℕ) (x : α) (ν : FiniteMeasure α) :
    countSurpriseFunctional ζ x ν = if (ν : Measure α) {x} ≤ (ζ : ℝ≥0∞) then 1 else 0 := by rfl

lemma countSurpriseLocalEstimator_def (n τ ζ : ℕ) (i : Fin n) (x : Fin n → α) :
    countSurpriseLocalEstimator n τ ζ i x =
      if Set.ncard {k : Fin n | k ∈ retainedSet n τ i ∧ x k = x i} ≤ ζ then 1 else 0 := by
  rfl

lemma countSurpriseEstimator_def (n τ ζ : ℕ) (x : Fin n → α) :
    countSurpriseEstimator n τ ζ x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, countSurpriseLocalEstimator n τ ζ i x := by rfl

end CountSurprise

section NearestSurprise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nearest-neighbor tail next-token functional `f(x; ν) = 𝟙{ν (closedBall x δ) = 0}` on `ℝ`. -/
def nearestSurpriseFunctional (δ : ℝ) (x : ℝ) (ν : FiniteMeasure ℝ) : ℝ :=
  if (ν : Measure ℝ) (Metric.closedBall x δ) = 0 then 1 else 0

/-- Target nearest-neighbor tail probability `NS(δ) = P(∀ i ∈ Fin n, δ < |X_{n+1} - X_i|)`. -/
def nearestSurpriseProb (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  μ.real {ω | ∀ i : Fin n, δ < |X n ω - X i.1 ω|}

/-- Local nearest-neighbor indicator `NŜ_{(i)}(τ) = 𝟙{∀ j ∈ ℐ_i, δ < |X_i - X_j|}`. -/
def nearestSurpriseLocalEstimator (n τ : ℕ) (δ : ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  if ∀ k ∈ retainedSet n τ i, δ < |x i - x k| then 1 else 0

/-- Leave-a-window-out nearest-neighbor tail probability estimator `NŜ(τ)`. -/
def nearestSurpriseEstimator (n τ : ℕ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, nearestSurpriseLocalEstimator n τ δ i x

lemma abs_nearestSurpriseFunctional_le_one (δ x : ℝ) (ν : FiniteMeasure ℝ) :
    |nearestSurpriseFunctional δ x ν| ≤ 1 := by
  dsimp [nearestSurpriseFunctional]; split_ifs <;> norm_num

private lemma empiricalCountingMeasure_closedBall_eq_zero_iff {κ : Type*} [Fintype κ]
    (y : κ → ℝ) (x δ : ℝ) :
    (empiricalCountingMeasure y : Measure ℝ) (Metric.closedBall x δ) = 0 ↔
      ∀ i : κ, δ < |x - y i| := by
  rw [empiricalCountingMeasure_apply y measurableSet_closedBall, Finset.sum_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · by_contra hle
    have hmem : y i ∈ Metric.closedBall x δ := by
      simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using not_lt.mp hle
    simpa [Set.indicator_of_mem hmem] using h i (Finset.mem_univ i)
  · have hnot : y i ∉ Metric.closedBall x δ := by
      simpa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] using h i
    simp [Set.indicator_of_notMem hnot]

lemma lwoLocalEstimator_nearestSurpriseFunctional_eq (n τ : ℕ) (δ : ℝ) (i : Fin n)
    (x : Fin n → ℝ) :
    lwoLocalEstimator n τ (nearestSurpriseFunctional δ) i x =
      nearestSurpriseLocalEstimator n τ δ i x := by
  dsimp only [lwoLocalEstimator, nearestSurpriseFunctional, nearestSurpriseLocalEstimator]
  have hiff : (empiricalCountingMeasure (fun k : retainedSet n τ i ↦ x k.1) : Measure ℝ)
      (Metric.closedBall (x i) δ) = 0 ↔ ∀ k ∈ retainedSet n τ i, δ < |x i - x k| := by
    rw [empiricalCountingMeasure_closedBall_eq_zero_iff]; exact Subtype.forall
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

lemma lwoEstimator_nearestSurpriseFunctional_eq (n τ : ℕ) (δ : ℝ) (x : Fin n → ℝ) :
    lwoEstimator n τ (nearestSurpriseFunctional δ) x = nearestSurpriseEstimator n τ δ x := by
  simp only [lwoEstimator, nearestSurpriseEstimator, lwoLocalEstimator_nearestSurpriseFunctional_eq]

lemma nextTokenEstimand_nearestSurpriseFunctional_eq {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ k ≤ n, Measurable (X k)) (δ : ℝ) :
    nextTokenEstimand μ X n (nearestSurpriseFunctional δ) = nearestSurpriseProb μ X n δ := by
  let S : Set Ω := {ω | ∀ i : Fin n, δ < |X n ω - X i.1 ω|}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin n, {ω | δ < |X n ω - X i.1 ω|} by ext; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hX n le_rfl).sub (hX i.1 i.isLt.le)))
  have hfn : (fun ω ↦ nearestSurpriseFunctional δ (X n ω)
      (empiricalCountingMeasure (trajPrefix X n ω))) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ S
    · have h0 : (empiricalCountingMeasure (trajPrefix X n ω) : Measure ℝ)
          (Metric.closedBall (X n ω) δ) = 0 :=
        (empiricalCountingMeasure_closedBall_eq_zero_iff _ _ _).mpr hω
      dsimp only [nearestSurpriseFunctional]
      rw [ite_eq_left h0, Set.indicator_of_mem hω]
    · have hne : (empiricalCountingMeasure (trajPrefix X n ω) : Measure ℝ)
          (Metric.closedBall (X n ω) δ) ≠ 0 := by
        rwa [ne_eq, empiricalCountingMeasure_closedBall_eq_zero_iff]
      dsimp only [nearestSurpriseFunctional]
      rw [ite_eq_right hne, Set.indicator_of_notMem hω]
  rw [nextTokenEstimand, hfn, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    nearestSurpriseProb]

lemma nearestSurpriseFunctional_def (δ x : ℝ) (ν : FiniteMeasure ℝ) :
    nearestSurpriseFunctional δ x ν =
      if (ν : Measure ℝ) (Metric.closedBall x δ) = 0 then 1 else 0 := by rfl

lemma nearestSurpriseLocalEstimator_def (n τ : ℕ) (δ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    nearestSurpriseLocalEstimator n τ δ i x =
      if ∀ k ∈ retainedSet n τ i, δ < |x i - x k| then 1 else 0 := by rfl

lemma nearestSurpriseEstimator_def (n τ : ℕ) (δ : ℝ) (x : Fin n → ℝ) :
    nearestSurpriseEstimator n τ δ x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, nearestSurpriseLocalEstimator n τ δ i x := by rfl

end NearestSurprise

section ClassificationTestError

variable {Ω X : Type*}

/-- Binary class label space `{-1, 1} ⊂ ℤ` matching `Z = X × {-1, 1}` in Section 4.4. -/
abbrev BinaryLabel : Type := ({(-1 : ℤ), 1} : Set ℤ)

/-- Next-token test-error functional `f(z; ν) = ℓ (alg ν) z` for a symmetric learning algorithm
`alg : FiniteMeasure (X × BinaryLabel) → X → ℝ` and loss `ℓ : (X → ℝ) → X × BinaryLabel → ℝ`. -/
def testErrorFunctional [MeasurableSpace X] (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ)
    (z : X × BinaryLabel) (ν : FiniteMeasure (X × BinaryLabel)) : ℝ :=
  ℓ (alg ν) z

lemma testErrorFunctional_def [MeasurableSpace X] (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ)
    (z : X × BinaryLabel) (ν : FiniteMeasure (X × BinaryLabel)) :
    testErrorFunctional ℓ alg z ν = ℓ (alg ν) z := by rfl

/-- Target population test error `TE = E[ℓ(ĝ_{Z^n}, Z_{n+1})]`. -/
def testErrorProb [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (Z : ℕ → Ω → X × BinaryLabel) (n : ℕ)
    (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ) : ℝ :=
  nextTokenEstimand μ Z n (testErrorFunctional ℓ alg)

lemma testErrorProb_def [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    (Z : ℕ → Ω → X × BinaryLabel) (n : ℕ)
    (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ) :
    testErrorProb μ Z n ℓ alg = nextTokenEstimand μ Z n (testErrorFunctional ℓ alg) := by rfl

/-- Leave-a-window-out test error estimator `TÊ(τ) = n⁻¹ ∑_i ℓ(ĝ_{Z_{ℐ_i}}, Z_i)`. -/
def testErrorEstimator [MeasurableSpace X] (n τ : ℕ) (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ) (z : Fin n → X × BinaryLabel) : ℝ :=
  lwoEstimator n τ (testErrorFunctional ℓ alg) z

lemma testErrorEstimator_def [MeasurableSpace X] (n τ : ℕ) (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ) (z : Fin n → X × BinaryLabel) :
    testErrorEstimator n τ ℓ alg z = lwoEstimator n τ (testErrorFunctional ℓ alg) z := by rfl

/-- Assumption 3 (`assmp:uniform_stability`): uniform `C / m` deletion stability of `(ℓ, alg)`
over all finite datasets of size `m ≥ 2`, with `C ≥ 0`. Symmetry of `alg` holds canonically
because `alg` acts on `FiniteMeasure (X × BinaryLabel)`. -/
def IsUniformlyStableAlg [MeasurableSpace X] (ℓ : (X → ℝ) → X × BinaryLabel → ℝ)
    (alg : FiniteMeasure (X × BinaryLabel) → X → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (z : Fin m → X × BinaryLabel) (w : X × BinaryLabel) (i : Fin m),
    |ℓ (alg (empiricalCountingMeasure z)) w -
      ℓ (alg (empiricalCountingMeasure (fun j : {j : Fin m // j ≠ i} ↦ z j.1))) w| ≤ C / m

lemma isUniformlyStableAlg_iff [MeasurableSpace X] {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ} {C : ℝ} :
    IsUniformlyStableAlg ℓ alg C ↔
      0 ≤ C ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (z : Fin m → X × BinaryLabel) (w : X × BinaryLabel) (i : Fin m),
        |ℓ (alg (empiricalCountingMeasure z)) w -
          ℓ (alg (empiricalCountingMeasure (fun j : {j : Fin m // j ≠ i} ↦ z j.1))) w| ≤
            C / m := Iff.rfl

lemma IsUniformlyStableAlg.nonneg [MeasurableSpace X] {ℓ : (X → ℝ) → X × BinaryLabel → ℝ}
    {alg : FiniteMeasure (X × BinaryLabel) → X → ℝ} {C : ℝ}
    (h : IsUniformlyStableAlg ℓ alg C) : 0 ≤ C := h.1

end ClassificationTestError

end ConcreteFunctionals

end Papers.arxiv_2609_19529
