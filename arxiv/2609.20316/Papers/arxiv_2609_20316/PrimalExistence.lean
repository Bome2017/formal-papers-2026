module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamila Malagoda Gamage, "Continuous Dual
   Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters",
   arXiv:2609.20316, https://arxiv.org/abs/2609.20316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20316.Defs
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Primal Existence and Uniqueness for Entropy-Regularized Wasserstein Barycenters

Proofs of feasibility, weak compactness of the feasible plan set, lower semicontinuity and strict
midpoint convexity of the primal objective `ℱ_ε`, and existence and uniqueness of the optimal plan
tuple `(γ_{1,ε}, …, γ_{p,ε})` and barycenter `ν_ε`.

## Main declarations

- `primalObj_refProd_lt_top`, `ebcValue_lt_top`, `ebcValue_ne_bot`
- `isCompact_isFeasiblePlan`
- `lowerSemicontinuous_primalObj`
- `midpointPlan`, `midpointPlan_isFeasiblePlan`, `primalObj_midpoint_lt`
- `existsUnique_optimalPlan`, `existsUnique_barycenter`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 3 (`thm:primal-existence`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section Finiteness

private theorem coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- The product plan tuple `(νᵢ ⊗ η)ᵢ` has finite primal objective. -/
theorem primalObj_refProd_lt_top {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    primalObj c lam ε ν η (fun i ↦ refProd (ν i) η) < ⊤ := by
  have hterm : ∀ i,
      (lam i : EReal) * primalTerm (c i) ε (refProd (ν i) η) (refProd (ν i) η) =
        ((lam i * ∫ z, c i z ∂(refProd (ν i) η : Measure (X i × Y)) : ℝ) : EReal) := by
    intro i
    rw [primalTerm_def, InformationTheory.klDiv_self]
    simp [EReal.coe_mul]
  rw [primalObj_def]
  simp_rw [hterm, ← coe_finset_sum_ereal]
  exact EReal.coe_lt_top _

/-- The primal barycenter infimum `EBC_{ε,η}` is strictly less than `⊤`. -/
theorem ebcValue_lt_top {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    ebcValue c lam ε ν η < ⊤ :=
  (ebcValue_le_primalObj c lam ε ν η (refProd_isFeasiblePlan ν η)).trans_lt
    (primalObj_refProd_lt_top c lam ε ν η)

private theorem primalTerm_ne_bot {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) (ξ γ : ProbabilityMeasure (A × B)) :
    primalTerm c ε ξ γ ≠ ⊥ := by
  rw [primalTerm_def]
  have hkl : (0 : EReal) ≤
      (ε : EReal) * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
    mul_nonneg (EReal.coe_nonneg.mpr hε) (EReal.coe_ennreal_nonneg _)
  have hle : ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) ≤
      ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
        (ε : EReal) *
          (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) := by
    simpa using add_le_add_right hkl ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal)
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hle)

private theorem primalTerm_ge_neg_norm {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace (A × B)]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 ≤ ε) (ξ γ : ProbabilityMeasure (A × B)) :
    ((-‖ContinuousMap.equivBoundedOfCompact (A × B) ℝ c‖ : ℝ) : EReal) ≤
      primalTerm c ε ξ γ := by
  have hprob : IsProbabilityMeasure (γ : Measure (A × B)) := γ.2
  let g : (A × B) →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact (A × B) ℝ c
  have habs : |∫ z, c z ∂(γ : Measure (A × B))| ≤ ‖g‖ := by
    calc
      |∫ z, c z ∂(γ : Measure (A × B))|
        = ‖∫ z, g z ∂(γ : Measure (A × B))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g‖ := g.norm_integral_le_norm (μ := (γ : Measure (A × B)))
  have hcost : ((-‖g‖ : ℝ) : EReal) ≤ ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le habs)
  have hkl : (0 : EReal) ≤
      (ε : EReal) * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
    mul_nonneg (EReal.coe_nonneg.mpr hε) (EReal.coe_ennreal_nonneg _)
  rw [primalTerm_def]
  calc
    ((-‖g‖ : ℝ) : EReal)
      = ((-‖g‖ : ℝ) : EReal) + 0 := (add_zero _).symm
    _ ≤ ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
          (ε : EReal) *
            (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
        add_le_add hcost hkl

private theorem exists_real_le_primalObj {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    (c : ∀ i, C(X i × Y, ℝ)) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    ∃ B : ℝ, ∀ γ : ∀ i, ProbabilityMeasure (X i × Y), (B : EReal) ≤ primalObj c lam ε ν η γ := by
  let M : Fin p → ℝ := fun i ↦ ‖ContinuousMap.equivBoundedOfCompact (X i × Y) ℝ (c i)‖
  refine ⟨∑ i, lam i * (-M i), fun γ ↦ ?_⟩
  rw [primalObj_def, coe_finset_sum_ereal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left
    (primalTerm_ge_neg_norm (c i) hε (refProd (ν i) η) (γ i))
    (EReal.coe_nonneg.mpr (hlam i))

/-- The primal barycenter infimum `EBC_{ε,η}` is not `⊥` when `0 ≤ ε` and `∀ i, 0 ≤ lam i`. -/
theorem ebcValue_ne_bot {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    (c : ∀ i, C(X i × Y, ℝ)) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    ebcValue c lam ε ν η ≠ ⊥ := by
  obtain ⟨B, hB⟩ := exists_real_le_primalObj c hlam hε ν η
  rw [ebcValue_def]
  have hle : (B : EReal) ≤ sInf (primalObj c lam ε ν η '' {γ | IsFeasiblePlan ν γ}) := by
    refine le_sInf ?_
    rintro _ ⟨γ, _, rfl⟩
    exact hB γ
  exact ne_of_gt ((EReal.bot_lt_coe B).trans_le hle)

end Finiteness

section CompactnessAndLSC

/-- The set of primal-feasible plan tuples is weakly compact on compact metric spaces. -/
theorem isCompact_isFeasiblePlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) :
    IsCompact {γ : ∀ i, ProbabilityMeasure (X i × Y) | IsFeasiblePlan ν γ} := by
  rcases isEmpty_or_nonempty (Fin p) with hEmpty | hNonempty
  · exact Set.Subsingleton.isCompact fun _ _ _ _ ↦ funext fun i ↦ hEmpty.elim i
  · obtain ⟨i₀⟩ := hNonempty
    have hEq : {γ : ∀ i, ProbabilityMeasure (X i × Y) | IsFeasiblePlan ν γ} =
        (⋂ i, {γ : ∀ k, ProbabilityMeasure (X k × Y) | (γ i).map Prod.fst = ν i}) ∩
          (⋂ i, ⋂ j, {γ : ∀ k, ProbabilityMeasure (X k × Y) |
            (γ i).map Prod.snd = (γ j).map Prod.snd}) := by
      ext γ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [isFeasiblePlan_def]
      constructor
      · rintro ⟨μ, hμ⟩
        refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
        · exact (TauCeti.isCoupling_toMeasure_iff.mp (hμ i)).1
        · rw [(TauCeti.isCoupling_toMeasure_iff.mp (hμ i)).2,
            (TauCeti.isCoupling_toMeasure_iff.mp (hμ j)).2]
      · rintro ⟨hfst, hsnd⟩
        refine ⟨(γ i₀).map Prod.snd, fun i ↦ ?_⟩
        rw [mem_couplingSet_iff, TauCeti.isCoupling_toMeasure_iff]
        exact ⟨hfst i, hsnd i i₀⟩
    rw [hEq]
    refine IsClosed.isCompact (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
      exact (ProbabilityMeasure.continuous_map_of_measurable continuous_fst measurable_fst).comp
        (continuous_apply i)
    · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
      · exact (ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd).comp
          (continuous_apply i)
      · exact (ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd).comp
          (continuous_apply j)

private theorem exists_real_lt_add_ereal {y u v : EReal}
    (hu : u ≠ ⊥) (hv : v ≠ ⊥) (hy : y < u + v) :
    ∃ a b : ℝ, (a : EReal) < u ∧ (b : EReal) < v ∧ y < ((a + b : ℝ) : EReal) := by
  induction u using EReal.rec with
  | bot => exact absurd rfl hu
  | coe a₀ =>
    induction v using EReal.rec with
    | bot => exact absurd rfl hv
    | coe b₀ =>
      rw [← EReal.coe_add] at hy
      obtain ⟨r, hyr, hrab⟩ := EReal.exists_between_coe_real hy
      rw [EReal.coe_lt_coe_iff] at hrab
      have hring : a₀ - (a₀ + b₀ - r) / 4 + (b₀ - (a₀ + b₀ - r) / 4) = (a₀ + b₀ + r) / 2 := by ring
      exact ⟨a₀ - (a₀ + b₀ - r) / 4, b₀ - (a₀ + b₀ - r) / 4,
        EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith),
        lt_of_lt_of_le hyr (le_of_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))⟩
    | top =>
      rw [EReal.coe_add_top] at hy
      obtain ⟨r, hyr, _⟩ := EReal.exists_between_coe_real hy
      exact ⟨a₀ - 1, r - a₀ + 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_top _,
        lt_of_lt_of_le hyr (le_of_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))⟩
  | top =>
    induction v using EReal.rec with
    | bot => exact absurd rfl hv
    | coe b₀ =>
      rw [EReal.top_add_coe] at hy
      obtain ⟨r, hyr, _⟩ := EReal.exists_between_coe_real hy
      exact ⟨r - b₀ + 2, b₀ - 1, EReal.coe_lt_top _,
        EReal.coe_lt_coe_iff.mpr (by linarith),
        lt_of_lt_of_le hyr (le_of_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))⟩
    | top =>
      rw [EReal.top_add_top] at hy
      obtain ⟨r, hyr, _⟩ := EReal.exists_between_coe_real hy
      exact ⟨r, 1, EReal.coe_lt_top _, EReal.coe_lt_top _,
        lt_of_lt_of_le hyr (le_of_lt (EReal.coe_lt_coe_iff.mpr (by linarith)))⟩

private theorem lowerSemicontinuous_ereal_add_of_ne_bot {α : Type*} [TopologicalSpace α]
    {f g : α → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous fun x ↦ f x + g x := by
  intro x₀ y hy
  obtain ⟨a, b, ha, hb, hab⟩ := exists_real_lt_add_ereal (hf_bot x₀) (hg_bot x₀) hy
  filter_upwards [hf x₀ (a : EReal) ha, hg x₀ (b : EReal) hb] with x hfx hgx
  rw [EReal.coe_add] at hab
  exact lt_of_lt_of_le hab (le_of_lt (EReal.add_lt_add hfx hgx))

private theorem lowerSemicontinuous_ereal_const_mul {α : Type*} [TopologicalSpace α]
    {r : ℝ} (hr : 0 < r) {f : α → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous fun x ↦ (r : EReal) * f x := by
  intro x₀ y hy
  have hr_pos : (0 : EReal) < (r : EReal) := EReal.coe_pos.mpr hr
  have hr_top : (r : EReal) ≠ ⊤ := EReal.coe_ne_top r
  have hy' : y < f x₀ * (r : EReal) := by
    dsimp only at hy
    rwa [mul_comm] at hy
  have hdiv : y / (r : EReal) < f x₀ := (EReal.div_lt_iff hr_pos hr_top).mpr hy'
  filter_upwards [hf x₀ (y / (r : EReal)) hdiv] with x hx
  rw [mul_comm]
  exact (EReal.div_lt_iff hr_pos hr_top).mp hx

private theorem lowerSemicontinuous_primalTerm {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 < ε) (ξ : ProbabilityMeasure (A × B)) :
    LowerSemicontinuous (primalTerm c ε ξ) := by
  have hcost_cont : Continuous fun γ : ProbabilityMeasure (A × B) ↦
      ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) := by
    let g : (A × B) →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact (A × B) ℝ c
    exact continuous_coe_real_ereal.comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g)
  have hkl_lsc : LowerSemicontinuous fun γ : ProbabilityMeasure (A × B) ↦
      (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous
      (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (continuous_id.prodMk continuous_const))
      (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h)
  have hsum : LowerSemicontinuous fun γ : ProbabilityMeasure (A × B) ↦
      ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
        (ε : EReal) *
          (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) := by
    refine lowerSemicontinuous_ereal_add_of_ne_bot hcost_cont.lowerSemicontinuous
      (lowerSemicontinuous_ereal_const_mul hε hkl_lsc) (fun _ ↦ EReal.coe_ne_bot _) fun γ ↦ ?_
    exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le
      (mul_nonneg (EReal.coe_nonneg.mpr hε.le) (EReal.coe_ennreal_nonneg _)))
  have hfun : primalTerm c ε ξ = fun γ : ProbabilityMeasure (A × B) ↦
      ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
        (ε : EReal) *
          (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
    funext fun γ ↦ primalTerm_def c ε ξ γ
  rw [hfun]
  exact hsum

private theorem finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (∑ i ∈ s, f i) ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_cons_self a s),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)⟩

/-- The primal barycenter objective `ℱ_ε` is weakly lower semicontinuous. -/
theorem lowerSemicontinuous_primalObj {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hlam : ∀ i, 0 < lam i) (hε : 0 < ε) :
    LowerSemicontinuous (primalObj c lam ε ν η) := by
  let term : Fin p → (∀ k, ProbabilityMeasure (X k × Y)) → EReal := fun i γ ↦
    (lam i : EReal) * primalTerm (c i) ε (refProd (ν i) η) (γ i)
  have hterm : ∀ i, LowerSemicontinuous (term i) := fun i ↦
    lowerSemicontinuous_ereal_const_mul (hlam i)
      ((lowerSemicontinuous_primalTerm (c i) hε (refProd (ν i) η)).comp (continuous_apply i))
  have hne_bot : ∀ i γ, term i γ ≠ ⊥ := fun i γ ↦ by
    have hge := mul_le_mul_of_nonneg_left
      (primalTerm_ge_neg_norm (c i) hε.le (refProd (ν i) η) (γ i))
      (EReal.coe_nonneg.mpr (hlam i).le)
    rw [← EReal.coe_mul] at hge
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hge)
  have hfun : primalObj c lam ε ν η = fun γ ↦ ∑ i : Fin p, term i γ :=
    funext fun γ ↦ primalObj_def c lam ε ν η γ
  rw [hfun]
  induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const.lowerSemicontinuous
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact lowerSemicontinuous_ereal_add_of_ne_bot (hterm a) ih (hne_bot a)
      fun γ ↦ finset_sum_ereal_ne_bot s (fun i ↦ term i γ) (fun i _ ↦ hne_bot i γ)

end CompactnessAndLSC

section StrictConvexity

/-- Coordinatewise equal-weight mixture `(1/2) γᵢ + (1/2) γ'ᵢ` of two plan tuples. -/
@[expose] noncomputable def midpointPlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (γ γ' : ∀ i, ProbabilityMeasure (X i × Y)) (i : Fin p) :
    ProbabilityMeasure (X i × Y) :=
  ⟨(2⁻¹ : ℝ≥0) • (γ i : Measure (X i × Y)) + (2⁻¹ : ℝ≥0) • (γ' i : Measure (X i × Y)), by
    constructor
    simp [ENNReal.inv_two_add_inv_two]⟩

@[simp]
theorem coe_midpointPlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (γ γ' : ∀ i, ProbabilityMeasure (X i × Y)) (i : Fin p) :
    ((midpointPlan γ γ' i : ProbabilityMeasure (X i × Y)) : Measure (X i × Y)) =
      (2⁻¹ : ℝ≥0) • (γ i : Measure (X i × Y)) + (2⁻¹ : ℝ≥0) • (γ' i : Measure (X i × Y)) :=
  rfl

/-- The feasible plan set is convex under equal-weight mixtures. -/
theorem midpointPlan_isFeasiblePlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {ν : ∀ i, ProbabilityMeasure (X i)} {γ γ' : ∀ i, ProbabilityMeasure (X i × Y)}
    (hγ : IsFeasiblePlan ν γ) (hγ' : IsFeasiblePlan ν γ') :
    IsFeasiblePlan ν (midpointPlan γ γ') := by
  obtain ⟨μ, hμ⟩ := hγ
  obtain ⟨μ', hμ'⟩ := hγ'
  let μ_mid : ProbabilityMeasure Y :=
    ⟨(2⁻¹ : ℝ≥0) • (μ : Measure Y) + (2⁻¹ : ℝ≥0) • (μ' : Measure Y), by
      constructor
      simp [ENNReal.inv_two_add_inv_two]⟩
  have hμ_mid : (μ_mid : Measure Y) =
      (2⁻¹ : ℝ≥0) • (μ : Measure Y) + (2⁻¹ : ℝ≥0) • (μ' : Measure Y) := rfl
  refine ⟨μ_mid, fun i ↦ ?_⟩
  rw [mem_couplingSet_iff, coe_midpointPlan, hμ_mid]
  have hcoe : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  have hcoup := ((hμ i).smul ((2⁻¹ : ℝ≥0) : ℝ≥0∞)).add ((hμ' i).smul ((2⁻¹ : ℝ≥0) : ℝ≥0∞))
  have hfst : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • (ν i : Measure (X i)) +
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • (ν i : Measure (X i)) = (ν i : Measure (X i)) := by
    rw [hcoe, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  rw [hfst] at hcoup
  exact hcoup

private theorem finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    (∑ i ∈ s, f i) = ⊤ := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hi₀ (Finset.notMem_empty _)
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    rcases Finset.mem_cons.mp hi₀ with rfl | hmem
    · rw [htop]
      exact EReal.top_add_of_ne_bot
        (finset_sum_ereal_ne_bot s f fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · have hs_top := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) hmem
      rw [hs_top]
      exact EReal.add_top_of_ne_bot (hf a (Finset.mem_cons_self a s))

private theorem klDiv_ne_top_of_primalObj_lt_top {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam : ∀ i, 0 < lam i) (hfin : primalObj c lam ε ν η γ < ⊤) (i : Fin p) :
    InformationTheory.klDiv (γ i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ := by
  intro hkl
  have hterm_top : primalTerm (c i) ε (refProd (ν i) η) (γ i) = ⊤ := by
    rw [primalTerm_def, hkl, EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hε),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hmul_top : (lam i : EReal) * primalTerm (c i) ε (refProd (ν i) η) (γ i) = ⊤ := by
    rw [hterm_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr (hlam i))]
  have hsum_top : primalObj c lam ε ν η γ = ⊤ := by
    rw [primalObj_def]
    refine finset_sum_ereal_eq_top_of_mem Finset.univ _ (fun j _ ↦ ?_) (Finset.mem_univ i) hmul_top
    have hne := primalTerm_ne_bot (c j) hε.le (refProd (ν j) η) (γ j)
    exact (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hne,
      Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (hlam j).le)⟩
  exact hfin.ne hsum_top

private theorem primalTerm_eq_coe_of_klDiv_ne_top {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) (ε : ℝ) (ξ γ : ProbabilityMeasure (A × B))
    (hkl : InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞) :
    primalTerm c ε ξ γ =
      ((∫ z, c z ∂(γ : Measure (A × B)) +
        ε * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B))).toReal : ℝ) :
        EReal) := by
  rw [primalTerm_def, ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_mul, ← EReal.coe_add]

private theorem integral_midpoint_eq {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace (A × B)]
    (c : C(A × B, ℝ)) (γ γ' : ProbabilityMeasure (A × B)) :
    ∫ z, c z ∂((2⁻¹ : ℝ≥0) • (γ : Measure (A × B)) + (2⁻¹ : ℝ≥0) • (γ' : Measure (A × B))) =
      2⁻¹ * (∫ z, c z ∂(γ : Measure (A × B))) + 2⁻¹ * (∫ z, c z ∂(γ' : Measure (A × B))) := by
  have hprob1 : IsProbabilityMeasure (γ : Measure (A × B)) := γ.2
  have hprob2 : IsProbabilityMeasure (γ' : Measure (A × B)) := γ'.2
  let g : (A × B) →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact (A × B) ℝ c
  have hint1 : Integrable (fun z ↦ c z) ((2⁻¹ : ℝ≥0) • (γ : Measure (A × B))) :=
    (g.integrable (μ := (γ : Measure (A × B)))).smul_measure ENNReal.coe_ne_top
  have hint2 : Integrable (fun z ↦ c z) ((2⁻¹ : ℝ≥0) • (γ' : Measure (A × B))) :=
    (g.integrable (μ := (γ' : Measure (A × B)))).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hint1 hint2, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat]

private theorem primalTerm_midpoint_le {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace (A × B)]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 < ε) (ξ γ γ' γ_mid : ProbabilityMeasure (A × B))
    (hmid : (γ_mid : Measure (A × B)) =
      (2⁻¹ : ℝ≥0) • (γ : Measure (A × B)) + (2⁻¹ : ℝ≥0) • (γ' : Measure (A × B)))
    (hkl : InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞)
    (hkl' : InformationTheory.klDiv (γ' : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞) :
    primalTerm c ε ξ γ_mid ≤
      ((2⁻¹ : ℝ) : EReal) * primalTerm c ε ξ γ + ((2⁻¹ : ℝ) : EReal) * primalTerm c ε ξ γ' := by
  have hconv := TauCeti.klDiv_smul_add_smul_le
    (μ := (γ : Measure (A × B))) (ν := (γ' : Measure (A × B))) (ρ := (ξ : Measure (A × B)))
    (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)
  rw [← hmid] at hconv
  have hkl_mid : InformationTheory.klDiv (γ_mid : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hconv
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hkl'⟩
  have htoReal :
      (InformationTheory.klDiv (γ_mid : Measure (A × B)) (ξ : Measure (A × B))).toReal ≤
        2⁻¹ * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B))).toReal +
          2⁻¹ * (InformationTheory.klDiv (γ' : Measure (A × B)) (ξ : Measure (A × B))).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hkl'⟩) hconv
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl'), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat] at h1
    exact h1
  have hint : ∫ z, c z ∂(γ_mid : Measure (A × B)) =
      2⁻¹ * (∫ z, c z ∂(γ : Measure (A × B))) + 2⁻¹ * (∫ z, c z ∂(γ' : Measure (A × B))) := by
    rw [hmid, integral_midpoint_eq]
  rw [primalTerm_eq_coe_of_klDiv_ne_top c ε ξ γ_mid hkl_mid,
    primalTerm_eq_coe_of_klDiv_ne_top c ε ξ γ hkl,
    primalTerm_eq_coe_of_klDiv_ne_top c ε ξ γ' hkl',
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, hint]
  nlinarith

private theorem primalTerm_midpoint_lt {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [TopologicalSpace B] [CompactSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace (A × B)]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 < ε) (ξ γ γ' γ_mid : ProbabilityMeasure (A × B))
    (hmid : (γ_mid : Measure (A × B)) =
      (2⁻¹ : ℝ≥0) • (γ : Measure (A × B)) + (2⁻¹ : ℝ≥0) • (γ' : Measure (A × B)))
    (hkl : InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞)
    (hkl' : InformationTheory.klDiv (γ' : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞)
    (hne : γ ≠ γ') :
    primalTerm c ε ξ γ_mid <
      ((2⁻¹ : ℝ) : EReal) * primalTerm c ε ξ γ + ((2⁻¹ : ℝ) : EReal) * primalTerm c ε ξ γ' := by
  have hne_meas : (γ : Measure (A × B)) ≠ (γ' : Measure (A × B)) := fun h ↦ hne (Subtype.ext h)
  have hstrict := TauCeti.klDiv_smul_add_smul_lt
    (μ := (γ : Measure (A × B))) (ν := (γ' : Measure (A × B))) (ρ := (ξ : Measure (A × B)))
    (by norm_num : (0 : ℝ≥0) < 2⁻¹) (by norm_num : (0 : ℝ≥0) < 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) hkl hkl' hne_meas
  rw [← hmid] at hstrict
  have hkl_mid : InformationTheory.klDiv (γ_mid : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞ :=
    ne_of_lt (hstrict.trans_le le_top)
  have htoReal :
      (InformationTheory.klDiv (γ_mid : Measure (A × B)) (ξ : Measure (A × B))).toReal <
        2⁻¹ * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B))).toReal +
          2⁻¹ * (InformationTheory.klDiv (γ' : Measure (A × B)) (ξ : Measure (A × B))).toReal := by
    have h1 := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hkl'⟩) hstrict
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl'), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat] at h1
    exact h1
  have hint : ∫ z, c z ∂(γ_mid : Measure (A × B)) =
      2⁻¹ * (∫ z, c z ∂(γ : Measure (A × B))) + 2⁻¹ * (∫ z, c z ∂(γ' : Measure (A × B))) := by
    rw [hmid, integral_midpoint_eq]
  rw [primalTerm_eq_coe_of_klDiv_ne_top c ε ξ γ_mid hkl_mid,
    primalTerm_eq_coe_of_klDiv_ne_top c ε ξ γ hkl,
    primalTerm_eq_coe_of_klDiv_ne_top c ε ξ γ' hkl',
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff, hint]
  nlinarith

/-- Strict midpoint convexity of `ℱ_ε` on its finite-value domain: two distinct plans with equal
finite objective have strictly smaller objective at their midpoint `midpointPlan γ γ'`. -/
theorem primalObj_midpoint_lt {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    {γ γ' : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam : ∀ i, 0 < lam i) (hne : γ ≠ γ')
    (hfin : primalObj c lam ε ν η γ < ⊤) (hfin' : primalObj c lam ε ν η γ' < ⊤)
    (heq : primalObj c lam ε ν η γ = primalObj c lam ε ν η γ') :
    primalObj c lam ε ν η (midpointPlan γ γ') < primalObj c lam ε ν η γ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hkl : ∀ i, InformationTheory.klDiv (γ i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ :=
    klDiv_ne_top_of_primalObj_lt_top hε hlam hfin
  have hkl' : ∀ i, InformationTheory.klDiv (γ' i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ :=
    klDiv_ne_top_of_primalObj_lt_top hε hlam hfin'
  let v : Fin p → ℝ := fun i ↦
    ∫ z, c i z ∂(γ i : Measure (X i × Y)) +
      ε * (InformationTheory.klDiv (γ i : Measure (X i × Y))
        (refProd (ν i) η : Measure (X i × Y))).toReal
  let v' : Fin p → ℝ := fun i ↦
    ∫ z, c i z ∂(γ' i : Measure (X i × Y)) +
      ε * (InformationTheory.klDiv (γ' i : Measure (X i × Y))
        (refProd (ν i) η : Measure (X i × Y))).toReal
  let vm : Fin p → ℝ := fun i ↦
    ∫ z, c i z ∂(midpointPlan γ γ' i : Measure (X i × Y)) +
      ε * (InformationTheory.klDiv (midpointPlan γ γ' i : Measure (X i × Y))
        (refProd (ν i) η : Measure (X i × Y))).toReal
  have hkl_mid : ∀ i, InformationTheory.klDiv (midpointPlan γ γ' i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ := by
    intro i
    have hconv := TauCeti.klDiv_smul_add_smul_le
      (μ := (γ i : Measure (X i × Y))) (ν := (γ' i : Measure (X i × Y)))
      (ρ := (refProd (ν i) η : Measure (X i × Y))) (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (hkl i),
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hkl' i)⟩) hconv
  have hle_i : ∀ i, vm i ≤ 2⁻¹ * v i + 2⁻¹ * v' i := by
    intro i
    have h := primalTerm_midpoint_le (c i) hε (refProd (ν i) η) (γ i) (γ' i)
      (midpointPlan γ γ' i) rfl (hkl i) (hkl' i)
    rw [primalTerm_eq_coe_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (midpointPlan γ γ' i)
        (hkl_mid i),
      primalTerm_eq_coe_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (γ i) (hkl i),
      primalTerm_eq_coe_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (γ' i) (hkl' i),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hlt_i₀ : vm i₀ < 2⁻¹ * v i₀ + 2⁻¹ * v' i₀ := by
    have h := primalTerm_midpoint_lt (c i₀) hε (refProd (ν i₀) η) (γ i₀) (γ' i₀)
      (midpointPlan γ γ' i₀) rfl (hkl i₀) (hkl' i₀) hi₀
    rw [primalTerm_eq_coe_of_klDiv_ne_top (c i₀) ε (refProd (ν i₀) η) (midpointPlan γ γ' i₀)
        (hkl_mid i₀),
      primalTerm_eq_coe_of_klDiv_ne_top (c i₀) ε (refProd (ν i₀) η) (γ i₀) (hkl i₀),
      primalTerm_eq_coe_of_klDiv_ne_top (c i₀) ε (refProd (ν i₀) η) (γ' i₀) (hkl' i₀),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h
    exact h
  have hobj_m : primalObj c lam ε ν η (midpointPlan γ γ') = ((∑ i, lam i * vm i : ℝ) : EReal) := by
    rw [primalObj_def, coe_finset_sum_ereal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [primalTerm_eq_coe_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (midpointPlan γ γ' i)
      (hkl_mid i), ← EReal.coe_mul]
  have hobj : primalObj c lam ε ν η γ = ((∑ i, lam i * v i : ℝ) : EReal) := by
    rw [primalObj_def, coe_finset_sum_ereal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [primalTerm_eq_coe_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (γ i) (hkl i), ← EReal.coe_mul]
  have hobj' : primalObj c lam ε ν η γ' = ((∑ i, lam i * v' i : ℝ) : EReal) := by
    rw [primalObj_def, coe_finset_sum_ereal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [primalTerm_eq_coe_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (γ' i) (hkl' i),
      ← EReal.coe_mul]
  have hsum_eq : ∑ i, lam i * v i = ∑ i, lam i * v' i := by
    rw [hobj, hobj', EReal.coe_eq_coe_iff] at heq
    exact heq
  have hsum_lt : ∑ i, lam i * vm i < ∑ i, lam i * v i := by
    have h1 : ∑ i, lam i * vm i < ∑ i, lam i * (2⁻¹ * v i + 2⁻¹ * v' i) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left (hle_i i) (hlam i).le
      · exact mul_lt_mul_of_pos_left hlt_i₀ (hlam i₀)
    have h2 : ∑ i, lam i * (2⁻¹ * v i + 2⁻¹ * v' i) = ∑ i, lam i * v i := by
      have hdistrib : ∀ i, lam i * (2⁻¹ * v i + 2⁻¹ * v' i) =
          2⁻¹ * (lam i * v i) + 2⁻¹ * (lam i * v' i) := fun i ↦ by ring
      simp_rw [hdistrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eq]
      ring
    linarith
  rw [hobj_m, hobj, EReal.coe_lt_coe_iff]
  exact hsum_lt

end StrictConvexity

section ExistenceAndUniqueness

/-- **Theorem (`thm:primal-existence`, optimal plan tuple)**: For `ε > 0` and positive weights
`λᵢ > 0` (including the standing setting `p ≥ 2` and `∑ᵢ λᵢ = 1`), the fixed-reference
entropy-regularized barycenter problem has a unique optimal plan tuple `(γ_{1,ε}, …, γ_{p,ε})`. -/
theorem existsUnique_optimalPlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hε : 0 < ε) (hlam : ∀ i, 0 < lam i) :
    ∃! γ, IsOptimalPlan c lam ε ν η γ := by
  let S : Set (∀ i, ProbabilityMeasure (X i × Y)) := {γ | IsFeasiblePlan ν γ}
  have hS_comp : IsCompact S := isCompact_isFeasiblePlan ν
  have hS_ne : S.Nonempty := ⟨fun i ↦ refProd (ν i) η, refProd_isFeasiblePlan ν η⟩
  have h_lsc : LowerSemicontinuousOn (primalObj c lam ε ν η) S :=
    (lowerSemicontinuous_primalObj c lam ε ν η hlam hε).lowerSemicontinuousOn S
  obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ := h_lsc.exists_isMinOn hS_ne hS_comp
  have hγ₀_opt : IsOptimalPlan c lam ε ν η γ₀ := by
    rw [isOptimalPlan_def]
    refine ⟨hγ₀_mem, le_antisymm ?_ (ebcValue_le_primalObj c lam ε ν η hγ₀_mem)⟩
    rw [ebcValue_def]
    refine le_sInf ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact hγ₀_min hγ
  refine ⟨γ₀, hγ₀_opt, fun γ hγ ↦ ?_⟩
  dsimp only at hγ
  by_contra hne
  rw [isOptimalPlan_def] at hγ hγ₀_opt
  have hfin : primalObj c lam ε ν η γ < ⊤ := hγ.2 ▸ ebcValue_lt_top c lam ε ν η
  have hfin₀ : primalObj c lam ε ν η γ₀ < ⊤ := hγ₀_opt.2 ▸ ebcValue_lt_top c lam ε ν η
  have heq : primalObj c lam ε ν η γ = primalObj c lam ε ν η γ₀ := hγ.2.trans hγ₀_opt.2.symm
  have hmid_feas : IsFeasiblePlan ν (midpointPlan γ γ₀) :=
    midpointPlan_isFeasiblePlan hγ.1 hγ₀_opt.1
  have hmid_lt : primalObj c lam ε ν η (midpointPlan γ γ₀) < ebcValue c lam ε ν η :=
    hγ.2 ▸ primalObj_midpoint_lt c lam ε ν η hε hlam hne hfin hfin₀ heq
  exact not_le_of_gt hmid_lt (ebcValue_le_primalObj c lam ε ν η hmid_feas)

/-- **Theorem (`thm:primal-existence`, unique barycenter)**: For `p ≥ 2`, `ε > 0`, and positive
weights `λᵢ > 0`, the common second marginal of the unique optimal plan tuple is the unique
fixed-reference entropy-regularized barycenter `ν_ε`. -/
theorem existsUnique_barycenter {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (hp : 2 ≤ p) (hε : 0 < ε) (hlam : ∀ i, 0 < lam i) :
    ∃! μ, IsBarycenter c lam ε ν η μ := by
  obtain ⟨γ₀, hγ₀_opt, hγ₀_uniq⟩ := existsUnique_optimalPlan c lam ε ν η hε hlam
  obtain ⟨μ₀, hμ₀⟩ := hγ₀_opt.1
  refine ⟨μ₀, ?_, fun μ hμ ↦ ?_⟩
  · dsimp only
    rw [isBarycenter_def]
    exact ⟨γ₀, hγ₀_opt, hμ₀⟩
  · dsimp only at hμ
    rw [isBarycenter_def] at hμ
    obtain ⟨γ, hγ_opt, hγ_coup⟩ := hμ
    have hγγ₀ : γ = γ₀ := hγ₀_uniq γ hγ_opt
    let i₀ : Fin p := ⟨0, by omega⟩
    have h1 : (γ₀ i₀).map Prod.snd = μ := by
      have hc := hγ_coup i₀
      rw [hγγ₀, mem_couplingSet_iff, TauCeti.isCoupling_toMeasure_iff] at hc
      exact hc.2
    have h2 : (γ₀ i₀).map Prod.snd = μ₀ := by
      have hc := hμ₀ i₀
      rw [mem_couplingSet_iff, TauCeti.isCoupling_toMeasure_iff] at hc
      exact hc.2
    exact h1.symm.trans h2

end ExistenceAndUniqueness

end Papers.arxiv_2609_20316
