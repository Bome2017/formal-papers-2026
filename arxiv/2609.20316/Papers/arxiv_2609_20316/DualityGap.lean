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
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Primal--Dual Gap Identity and Weak Duality

Formalization of the Fenchel--Bregman primal--dual gap identity (`lem:duality-gap`,
`eq:duality-gap`), weak duality (`ε + J_ε(φ, ψ) ≤ ℱ_ε(γ)` and `ε + J_ε(φ, ψ) ≤ EBC_{ε, η}`),
and the exponential characterization of zero duality gap (`qᵢ = exp(sᵢ)` `(νᵢ ⊗ η)`-a.e.).

## Main declarations

- `fenchel_klFun_nonneg`, `fenchel_klFun_eq_zero_iff`: pointwise Fenchel--Young nonnegativity
  and equality characterization for `q log q - q + exp s - q s`.
- `primalObj_lt_top_iff`, `primalObj_eq_of_klDiv_ne_top`, `primalObj_eq_of_lt_top`: finiteness
  characterization and real-valued representation of the primal objective `ℱ_ε(γ)`.
- `primalObj_sub_dualFunctional_eq`: exact gap identity `lem:duality-gap` (`eq:duality-gap`).
- `dualFunctional_add_eps_le_primalObj`, `dualFunctional_add_eps_le_ebcValue`: weak duality at
  the plan level and for the optimal barycenter value.
- `duality_gap_eq_zero_iff`: equality `ℱ_ε(γ) = ε + J_ε(φ, ψ)` if and only if each
  Radon--Nikodym derivative `dγᵢ / d(νᵢ ⊗ η)` equals `gibbsDensity` `(νᵢ ⊗ η)`-a.e.

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Section 4 (`lem:duality-gap`, `eq:duality-gap`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

section Fenchel

/-- Pointwise Fenchel--Young nonnegativity `q log q - q + exp s - q s ≥ 0` for `q ≥ 0` and
`s ∈ ℝ`. -/
theorem fenchel_klFun_nonneg {q : ℝ} (hq : 0 ≤ q) (s : ℝ) :
    0 ≤ q * Real.log q - q + Real.exp s - q * s := by
  have h := TauCeti.mul_sub_exp_sub_one_le_klFun hq s
  rw [InformationTheory.klFun] at h
  linarith

/-- Pointwise Fenchel--Young equality `q log q - q + exp s - q s = 0` holds if and only if
`q = exp s`. -/
theorem fenchel_klFun_eq_zero_iff {q : ℝ} (hq : 0 ≤ q) (s : ℝ) :
    q * Real.log q - q + Real.exp s - q * s = 0 ↔ q = Real.exp s := by
  have h : q * Real.log q - q + Real.exp s - q * s = 0 ↔
      q * s - (Real.exp s - 1) = InformationTheory.klFun q := by
    rw [InformationTheory.klFun]
    constructor <;> intro <;> linarith
  exact h.trans (TauCeti.mul_sub_exp_sub_one_eq_klFun_iff hq s)

end Fenchel

section PrimalFiniteness

private theorem ereal_add_ne_bot {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x + y ≠ ⊥ := by
  cases x using EReal.rec <;> cases y using EReal.rec <;> simp_all

private theorem ereal_add_ne_top_iff {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    x + y ≠ ⊤ ↔ x ≠ ⊤ ∧ y ≠ ⊤ := by
  cases x using EReal.rec <;> cases y using EReal.rec <;> simp_all

private theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ((f i : ℝ) : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private theorem primalTerm_ne_bot {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 < ε) (ξ γ : ProbabilityMeasure (A × B)) :
    primalTerm c ε ξ γ ≠ ⊥ := by
  rw [primalTerm_def]
  have h1 : ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have h2 : (0 : EReal) ≤
      (ε : EReal) * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
    mul_nonneg (EReal.coe_nonneg.mpr hε.le) (EReal.coe_ennreal_nonneg _)
  have h3 : (ε : EReal) *
      (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) ≠ ⊥ := by
    intro hbot
    rw [hbot] at h2
    exact not_le_of_gt EReal.bot_lt_zero h2
  exact ereal_add_ne_bot h1 h3

private theorem primalTerm_eq_of_klDiv_ne_top {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) (ε : ℝ) (ξ γ : ProbabilityMeasure (A × B))
    (hk : InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) ≠ ∞) :
    primalTerm c ε ξ γ =
      (((∫ z, c z ∂(γ : Measure (A × B))) +
        ε * (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B))).toReal : ℝ) :
        EReal) := by
  rw [primalTerm_def]
  have hk_eq : (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) =
      ((InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B))).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hk]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hk_eq, ← EReal.coe_mul, ← EReal.coe_add]

private theorem primalTerm_eq_top_of_klDiv_eq_top {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) {ε : ℝ} (hε : 0 < ε) (ξ γ : ProbabilityMeasure (A × B))
    (hk : InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) = ∞) :
    primalTerm c ε ξ γ = ⊤ := by
  rw [primalTerm_def, hk, EReal.coe_ennreal_top,
    EReal.mul_top_of_pos (EReal.coe_pos.mpr hε), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private theorem ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem ereal_finset_sum_lt_top_iff {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i < ⊤ ↔ ∀ i ∈ s, f i < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.forall_mem_insert]
    have hfa : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ ⊥ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [lt_top_iff_ne_top, ereal_add_ne_top_iff hfa (ereal_finset_sum_ne_bot s f hfs),
      ← lt_top_iff_ne_top, ← lt_top_iff_ne_top, ih hfs]

/-- When `ε > 0` and `λᵢ > 0` for all `i`, the primal objective `ℱ_ε(γ)` is finite if and only
if every relative entropy `KL(γᵢ | νᵢ ⊗ η)` is finite. -/
theorem primalObj_lt_top_iff {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) :
    primalObj c lam ε ν η γ < ⊤ ↔
      ∀ i, InformationTheory.klDiv (γ i : Measure (X i × Y))
        (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ := by
  rw [primalObj_def]
  have hne_bot : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      (lam i : EReal) * primalTerm (c i) ε (refProd (ν i) η) (γ i) ≠ ⊥ := by
    intro i _
    have hterm := primalTerm_ne_bot (c i) hε (refProd (ν i) η) (γ i)
    intro hbot
    rcases (EReal.mul_eq_bot _ _).mp hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact EReal.coe_ne_bot _ h1
    · exact hterm h2
    · exact EReal.coe_ne_top _ h1
    · exact not_lt_of_gt (EReal.coe_pos.mpr (hlam_pos i)) h1
  rw [ereal_finset_sum_lt_top_iff Finset.univ _ hne_bot]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro hlt hkl
    rw [primalTerm_eq_top_of_klDiv_eq_top (c i) hε (refProd (ν i) η) (γ i) hkl,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (hlam_pos i))] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hkl
    rw [primalTerm_eq_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (γ i) hkl, ← EReal.coe_mul]
    exact EReal.coe_lt_top _

/-- Real-valued formula for `ℱ_ε(γ)` when every `KL(γᵢ | νᵢ ⊗ η)` is finite. -/
theorem primalObj_eq_of_klDiv_ne_top {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hkl : ∀ i, InformationTheory.klDiv (γ i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞) :
    primalObj c lam ε ν η γ =
      ((∑ i, lam i * ((∫ z, c i z ∂(γ i : Measure (X i × Y))) +
        ε * (InformationTheory.klDiv (γ i : Measure (X i × Y))
          (refProd (ν i) η : Measure (X i × Y))).toReal) : ℝ) : EReal) := by
  rw [primalObj_def]
  have hterm : ∀ i,
      (lam i : EReal) * primalTerm (c i) ε (refProd (ν i) η) (γ i) =
        ((lam i * ((∫ z, c i z ∂(γ i : Measure (X i × Y))) +
          ε * (InformationTheory.klDiv (γ i : Measure (X i × Y))
            (refProd (ν i) η : Measure (X i × Y))).toReal) : ℝ) : EReal) := by
    intro i
    rw [primalTerm_eq_of_klDiv_ne_top (c i) ε (refProd (ν i) η) (γ i) (hkl i), ← EReal.coe_mul]
  simp_rw [hterm]
  rw [ereal_coe_finset_sum]

/-- Real-valued formula for `ℱ_ε(γ)` under `ℱ_ε(γ) < ⊤`. -/
theorem primalObj_eq_of_lt_top {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hfin : primalObj c lam ε ν η γ < ⊤) :
    primalObj c lam ε ν η γ =
      ((∑ i, lam i * ((∫ z, c i z ∂(γ i : Measure (X i × Y))) +
        ε * (InformationTheory.klDiv (γ i : Measure (X i × Y))
          (refProd (ν i) η : Measure (X i × Y))).toReal) : ℝ) : EReal) :=
  primalObj_eq_of_klDiv_ne_top ((primalObj_lt_top_iff hε hlam_pos).mp hfin)

end PrimalFiniteness

section DualityGap

private theorem integrable_of_continuous_of_compact {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  (ContinuousMap.equivBoundedOfCompact Z ℝ ⟨f, hf⟩).integrable (μ := μ)

private theorem finset_sum_integral {ι Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (s : Finset ι) (f : ι → Z → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ z, f i z ∂μ) = ∫ z, (∑ i ∈ s, f i z) ∂μ := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun z ↦ ∑ i ∈ t, f i z) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a t ha iht =>
      intro ht
      have h_eq : (fun z ↦ ∑ i ∈ insert a t, f i z) =
          fun z ↦ f a z + ∑ i ∈ t, f i z := by
        ext z
        rw [Finset.sum_insert ha]
      rw [h_eq]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, ih hfs,
      ← integral_add (hf a (Finset.mem_insert_self a s)) (hint_sum s hfs)]
    congr 1
    ext z
    rw [Finset.sum_insert ha]

private theorem sum_weighted_integral_psi_eq_zero {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {lam : Fin p → ℝ} {ν : ∀ i, ProbabilityMeasure (X i)}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hγ : IsFeasiblePlan ν γ) (pot : AdmissiblePotentials X Y lam) :
    ∑ i, lam i * ∫ z, pot.psi i z.2 ∂(γ i : Measure (X i × Y)) = 0 := by
  obtain ⟨μ, hμ⟩ := hγ
  have h_eq : ∀ i,
      ∫ z, pot.psi i z.2 ∂(γ i : Measure (X i × Y)) = ∫ y, pot.psi i y ∂(μ : Measure Y) :=
    fun i ↦ (hμ i).integral_comp_snd (pot.psi i).continuous.aestronglyMeasurable
  simp_rw [h_eq, ← integral_const_mul]
  rw [finset_sum_integral]
  · simp [pot.sum_mul_psi]
  · intro i _
    exact (integrable_of_continuous_of_compact (μ : Measure Y) (pot.psi i).continuous).const_mul _

private theorem term_gap_identity {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace (A × Y)]
    (c : C(A × Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ν : ProbabilityMeasure A) (η : ProbabilityMeasure Y)
    (γ : ProbabilityMeasure (A × Y)) (φ : C(A, ℝ)) (ψ : C(Y, ℝ))
    (hkl : InformationTheory.klDiv (γ : Measure (A × Y)) (refProd ν η : Measure (A × Y)) ≠ ∞) :
    let γm : Measure (A × Y) := (γ : Measure (A × Y))
    let ξm : Measure (A × Y) := (refProd ν η : Measure (A × Y))
    let q : A × Y → ℝ := fun z ↦ (γm.rnDeriv ξm z).toReal
    let s : A × Y → ℝ := fun z ↦ gibbsExponent c ε φ ψ z
    (∫ z, c z ∂γm) +
        ε * (InformationTheory.klDiv γm ξm).toReal - ε -
        (∫ z, φ z.1 ∂γm) - (∫ z, ψ z.2 ∂γm) +
        ε * ∫ z, Real.exp (s z) ∂ξm =
      ε * ∫ z, (q z * Real.log (q z) - q z + Real.exp (s z) - q z * s z) ∂ξm := by
  intro γm ξm q s
  obtain ⟨hac, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  have h1 : ∫ z, c z ∂γm = ∫ z, q z * c z ∂ξm :=
    (integral_toReal_rnDeriv_mul hac).symm
  have h2 : ∫ z, φ z.1 ∂γm = ∫ z, q z * φ z.1 ∂ξm :=
    (integral_toReal_rnDeriv_mul hac).symm
  have h3 : ∫ z, ψ z.2 ∂γm = ∫ z, q z * ψ z.2 ∂ξm :=
    (integral_toReal_rnDeriv_mul hac).symm
  have h4 : (InformationTheory.klDiv γm ξm).toReal = ∫ z, InformationTheory.klFun (q z) ∂ξm :=
    InformationTheory.toReal_klDiv_eq_integral_klFun hac
  have h5 : (1 : ℝ) = ∫ _ : A × Y, (1 : ℝ) ∂ξm := by
    simp [measureReal_def]
  have hint1 : Integrable (fun z ↦ q z * c z) ξm :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr
      (integrable_of_continuous_of_compact γm c.continuous)
  have hint2 : Integrable (fun z ↦ InformationTheory.klFun (q z)) ξm :=
    (InformationTheory.integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hint3 : Integrable (fun _ : A × Y ↦ (1 : ℝ)) ξm :=
    integrable_const (1 : ℝ)
  have hint4 : Integrable (fun z ↦ q z * φ z.1) ξm :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr
      (integrable_of_continuous_of_compact γm (φ.continuous.comp continuous_fst))
  have hint5 : Integrable (fun z ↦ q z * ψ z.2) ξm :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr
      (integrable_of_continuous_of_compact γm (ψ.continuous.comp continuous_snd))
  have hs_cont : Continuous s :=
    (((φ.continuous.comp continuous_fst).add (ψ.continuous.comp continuous_snd)).sub
      c.continuous).div_const ε
  have hint6 : Integrable (fun z ↦ Real.exp (s z)) ξm :=
    integrable_of_continuous_of_compact ξm hs_cont.rexp
  have h2_mul : ε * ∫ z, InformationTheory.klFun (q z) ∂ξm =
      ∫ z, ε * InformationTheory.klFun (q z) ∂ξm :=
    (integral_const_mul ε _).symm
  have h5_mul : ε = ∫ _ : A × Y, ε * (1 : ℝ) ∂ξm := by
    rw [integral_const_mul, ← h5, mul_one]
  have h6_mul : ε * ∫ z, Real.exp (s z) ∂ξm =
      ∫ z, ε * Real.exp (s z) ∂ξm :=
    (integral_const_mul ε _).symm
  have h_sub_eps : ∀ x : ℝ, x - ε = x - ∫ _ : A × Y, ε * (1 : ℝ) ∂ξm :=
    fun x ↦ by rw [← h5_mul]
  have hint12 : Integrable (fun z ↦ q z * c z + ε * InformationTheory.klFun (q z)) ξm :=
    hint1.add (hint2.const_mul ε)
  have hint123 : Integrable (fun z ↦ q z * c z + ε * InformationTheory.klFun (q z) - ε * 1) ξm :=
    hint12.sub (hint3.const_mul ε)
  have hint1234 : Integrable
      (fun z ↦ q z * c z + ε * InformationTheory.klFun (q z) - ε * 1 - q z * φ z.1) ξm :=
    hint123.sub hint4
  have hint12345 : Integrable
      (fun z ↦ q z * c z + ε * InformationTheory.klFun (q z) - ε * 1 - q z * φ z.1 - q z * ψ z.2)
      ξm :=
    hint1234.sub hint5
  rw [h1, h2, h3, h4, h2_mul, h6_mul, h_sub_eps]
  rw [← integral_add hint1 (hint2.const_mul ε)]
  rw [← integral_sub hint12 (hint3.const_mul ε)]
  rw [← integral_sub hint123 hint4]
  rw [← integral_sub hint1234 hint5]
  rw [← integral_add hint12345 (hint6.const_mul ε)]
  rw [← integral_const_mul]
  congr 1
  ext z
  simp only [s, InformationTheory.klFun, gibbsExponent_apply]
  field_simp [hε.ne']
  ring

/-- Primal--dual gap identity (`lem:duality-gap`, `eq:duality-gap`): for any primal feasible
plan tuple `γ` with finite primal objective and any admissible potentials `(φ, ψ)`,
`ℱ_ε(γ) - (ε + J_ε(φ, ψ))` equals the `ε`-weighted Fenchel--Bregman divergence between
`qᵢ = dγᵢ / d(νᵢ ⊗ η)` and `exp(sᵢ)`. -/
theorem primalObj_sub_dualFunctional_eq {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hγ : IsFeasiblePlan ν γ) (hfin : primalObj c lam ε ν η γ < ⊤)
    (pot : AdmissiblePotentials X Y lam) :
    let q : ∀ i, X i × Y → ℝ := fun i z ↦
      ((γ i : Measure (X i × Y)).rnDeriv (refProd (ν i) η : Measure (X i × Y)) z).toReal
    let s : ∀ i, X i × Y → ℝ := fun i z ↦
      gibbsExponent (c i) ε (pot.phi i) (pot.psi i) z
    primalObj c lam ε ν η γ - ((ε + dualFunctional c lam ε ν η pot : ℝ) : EReal) =
      ((ε * ∑ i, lam i * ∫ z,
        (q i z * Real.log (q i z) - q i z + Real.exp (s i z) - q i z * s i z)
        ∂(refProd (ν i) η : Measure (X i × Y)) : ℝ) : EReal) := by
  intro q s
  have hkl : ∀ i, InformationTheory.klDiv (γ i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ :=
    (primalObj_lt_top_iff hε hlam_pos).mp hfin
  obtain ⟨μ, hμ⟩ := hγ
  rw [primalObj_eq_of_klDiv_ne_top hkl, dualFunctional_def, ← EReal.coe_sub]
  congr 1
  have hphi : ∀ i,
      ∫ x, pot.phi i x ∂(ν i : Measure (X i)) =
        ∫ z, pot.phi i z.1 ∂(γ i : Measure (X i × Y)) :=
    fun i ↦ ((hμ i).integral_comp_fst (pot.phi i).continuous.aestronglyMeasurable).symm
  have hpsi_sum : ∑ i, lam i * ∫ z, pot.psi i z.2 ∂(γ i : Measure (X i × Y)) = 0 :=
    sum_weighted_integral_psi_eq_zero ⟨μ, hμ⟩ pot
  have heps : ε = ∑ i, lam i * ε := by
    rw [← Finset.sum_mul, hlam_sum, one_mul]
  have h_sub_eps : ∀ A B : ℝ, A - (ε + B) = A - ((∑ i, lam i * ε) + B) :=
    fun A B ↦ by rw [← heps]
  have hcomb :
      (∑ i, lam i * ((∫ z, c i z ∂(γ i : Measure (X i × Y))) +
        ε * (InformationTheory.klDiv (γ i : Measure (X i × Y))
          (refProd (ν i) η : Measure (X i × Y))).toReal)) -
      (ε + ∑ i, lam i * ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
        ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
          ∂(refProd (ν i) η : Measure (X i × Y)))) =
      ∑ i, lam i *
        ((∫ z, c i z ∂(γ i : Measure (X i × Y))) +
          ε * (InformationTheory.klDiv (γ i : Measure (X i × Y))
            (refProd (ν i) η : Measure (X i × Y))).toReal - ε -
          (∫ z, pot.phi i z.1 ∂(γ i : Measure (X i × Y))) -
          (∫ z, pot.psi i z.2 ∂(γ i : Measure (X i × Y))) +
          ε * ∫ z, Real.exp (s i z) ∂(refProd (ν i) η : Measure (X i × Y))) := by
    simp_rw [hphi]
    rw [h_sub_eps, ← sub_zero (∑ i, lam i * _ - _), ← hpsi_sum]
    simp only [s, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, gibbsExponent_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcomb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm := term_gap_identity (c i) hε (ν i) η (γ i) (pot.phi i) (pot.psi i) (hkl i)
  rw [hterm]
  ring

/-- Weak duality at the plan level: for every primal feasible plan tuple `γ` (including when
`ℱ_ε(γ) = ⊤`) and every admissible potential pair `(φ, ψ)`, `ε + J_ε(φ, ψ) ≤ ℱ_ε(γ)`. -/
theorem dualFunctional_add_eps_le_primalObj {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hγ : IsFeasiblePlan ν γ) (pot : AdmissiblePotentials X Y lam) :
    ((ε + dualFunctional c lam ε ν η pot : ℝ) : EReal) ≤ primalObj c lam ε ν η γ := by
  by_cases hfin : primalObj c lam ε ν η γ < ⊤
  · have hgap := primalObj_sub_dualFunctional_eq hε hlam_pos hlam_sum hγ hfin pot
    rw [primalObj_eq_of_lt_top hε hlam_pos hfin] at hgap ⊢
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at hgap
    rw [EReal.coe_le_coe_iff, ← sub_nonneg, hgap]
    refine mul_nonneg hε.le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam_pos i).le ?_)
    exact integral_nonneg fun z ↦ fenchel_klFun_nonneg ENNReal.toReal_nonneg _
  · have htop : primalObj c lam ε ν η γ = ⊤ := eq_top_iff.mpr (not_lt.mp hfin)
    rw [htop]
    exact le_top

/-- Weak duality for the optimal barycenter value: for every admissible potential pair
`(φ, ψ)`, `ε + J_ε(φ, ψ) ≤ EBC_{ε, η}(ν₁, …, νₚ)`. -/
theorem dualFunctional_add_eps_le_ebcValue {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (pot : AdmissiblePotentials X Y lam) :
    ((ε + dualFunctional c lam ε ν η pot : ℝ) : EReal) ≤ ebcValue c lam ε ν η := by
  rw [ebcValue_def]
  refine le_sInf ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact dualFunctional_add_eps_le_primalObj hε hlam_pos hlam_sum hγ pot

/-- Zero-duality-gap characterization (`lem:duality-gap`): under the hypotheses of
`primalObj_sub_dualFunctional_eq`, `ℱ_ε(γ) = ε + J_ε(φ, ψ)` holds if and only if each
Radon--Nikodym derivative `dγᵢ / d(νᵢ ⊗ η)` agrees `(νᵢ ⊗ η)`-a.e. with the Gibbs density
`exp((φᵢ(x) + ψᵢ(y) - cᵢ(x, y)) / ε)`. -/
theorem duality_gap_eq_zero_iff {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [∀ i, OpensMeasurableSpace (X i × Y)]
    {c : ∀ i, C(X i × Y, ℝ)} {lam : Fin p → ℝ} {ε : ℝ}
    {ν : ∀ i, ProbabilityMeasure (X i)} {η : ProbabilityMeasure Y}
    {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hε : 0 < ε) (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hγ : IsFeasiblePlan ν γ) (hfin : primalObj c lam ε ν η γ < ⊤)
    (pot : AdmissiblePotentials X Y lam) :
    primalObj c lam ε ν η γ = ((ε + dualFunctional c lam ε ν η pot : ℝ) : EReal) ↔
      ∀ i, (γ i : Measure (X i × Y)).rnDeriv (refProd (ν i) η : Measure (X i × Y)) =ᵐ[
        (refProd (ν i) η : Measure (X i × Y))]
        fun z ↦ ENNReal.ofReal (gibbsDensity (c i) ε (pot.phi i) (pot.psi i) z) := by
  have hkl : ∀ i, InformationTheory.klDiv (γ i : Measure (X i × Y))
      (refProd (ν i) η : Measure (X i × Y)) ≠ ∞ :=
    (primalObj_lt_top_iff hε hlam_pos).mp hfin
  have hgap := primalObj_sub_dualFunctional_eq hε hlam_pos hlam_sum hγ hfin pot
  rw [primalObj_eq_of_klDiv_ne_top hkl] at hgap ⊢
  rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at hgap
  rw [EReal.coe_eq_coe_iff, ← sub_eq_zero, hgap, mul_eq_zero, or_iff_right hε.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    rw [mul_eq_zero, or_iff_right (hlam_pos i).ne']
    obtain ⟨hac, hllr⟩ := InformationTheory.klDiv_ne_top_iff.mp (hkl i)
    let γm : Measure (X i × Y) := (γ i : Measure (X i × Y))
    let ξm : Measure (X i × Y) := (refProd (ν i) η : Measure (X i × Y))
    let q : X i × Y → ℝ := fun z ↦ (γm.rnDeriv ξm z).toReal
    let s : X i × Y → ℝ := fun z ↦ gibbsExponent (c i) ε (pot.phi i) (pot.psi i) z
    have hs_cont : Continuous s :=
      ((((pot.phi i).continuous.comp continuous_fst).add
        ((pot.psi i).continuous.comp continuous_snd)).sub (c i).continuous).div_const ε
    have hint_kl : Integrable (fun z ↦ InformationTheory.klFun (q z)) ξm :=
      (InformationTheory.integrable_klFun_rnDeriv_iff hac).mpr hllr
    have hint_qs : Integrable (fun z ↦ q z * s z) ξm :=
      (integrable_toReal_rnDeriv_mul_iff hac).mpr
        (integrable_of_continuous_of_compact γm hs_cont)
    have hint_exp : Integrable (fun z ↦ Real.exp (s z) - 1) ξm :=
      (integrable_of_continuous_of_compact ξm hs_cont.rexp).sub (integrable_const (1 : ℝ))
    have hint_f : Integrable
        (fun z ↦ q z * Real.log (q z) - q z + Real.exp (s z) - q z * s z) ξm := by
      have heq : (fun z ↦ q z * Real.log (q z) - q z + Real.exp (s z) - q z * s z) =
          fun z ↦ InformationTheory.klFun (q z) - q z * s z + (Real.exp (s z) - 1) := by
        ext z
        simp only [InformationTheory.klFun]
        ring
      rw [heq]
      exact (hint_kl.sub hint_qs).add hint_exp
    rw [integral_eq_zero_iff_of_nonneg
      (fun z ↦ fenchel_klFun_nonneg ENNReal.toReal_nonneg _) hint_f]
    have hlt_top : ∀ᵐ z ∂ξm, γm.rnDeriv ξm z < ⊤ := Measure.rnDeriv_lt_top γm ξm
    constructor
    · intro hae
      filter_upwards [hae, hlt_top] with z hz hfin_z
      have hq_eq : q z = Real.exp (s z) :=
        (fenchel_klFun_eq_zero_iff ENNReal.toReal_nonneg (s z)).mp hz
      rw [← ENNReal.ofReal_toReal hfin_z.ne, gibbsDensity_apply]
      exact congrArg ENNReal.ofReal hq_eq
    · intro hae
      filter_upwards [hae] with z hz
      refine (fenchel_klFun_eq_zero_iff ENNReal.toReal_nonneg (s z)).mpr ?_
      have htoReal := congrArg ENNReal.toReal hz
      rw [htoReal, gibbsDensity_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      simp only [s, gibbsExponent_apply]
  · intro i _
    exact mul_nonneg (hlam_pos i).le
      (integral_nonneg fun z ↦ fenchel_klFun_nonneg ENNReal.toReal_nonneg _)

end DualityGap

end Papers.arxiv_2609_20316
