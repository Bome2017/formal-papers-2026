module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_06489.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Expected Coverage Depth of Simplex Codes

This module formalizes Section 3 (`Theorem thm_E_k_simplex`) of Bertuzzo–Ravagnani–Yaakobi
(`arXiv:2603.06489`):

* Projective subspace point-counting helpers `natCard_projectivization_rep_mem`,
  `card_filter_projectivization_rep_mem`, and `card_projectivization_fin`.
* The explicit `Fin k × Projectivization F (Fin k → F)` generator matrix
  `simplexGeneratorMatrix F k` of `TauCeti.simplexCode F (Fin k → F)` with linearly independent
  rows (`isGeneratorMatrix_simplexCode_fin`, `linearIndependent_row_simplexGeneratorMatrix`).
* `expectedCoverageDepth_simplexCode` (**Theorem `thm_E_k_simplex`**): over a finite field `F`
  of cardinality `q = Fintype.card F`, whenever `Projectivization F (Fin k → F)` is nonempty
  (equivalently `1 ≤ k`),
  $$\mathbb{E}[\mathcal{S}_k(F)] = k + \sum_{i=1}^k \frac{q^{i-1} - 1}{q^k - q^{i-1}}.$$
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2603_06489

/-! ### Projective point counting and explicit generator matrix for simplex codes -/

section ProjectiveCounting

/-- For `1 ≤ k`, the projective space `Projectivization F (Fin k → F)` is nonempty. -/
theorem nonempty_projectivization_fin {F : Type*} [Field F] {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (Projectivization F (Fin k → F)) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Projectivization.instNonemptyOfNontrivial F

/-- Cardinality of `Projectivization F (Fin k → F)` as the geometric sum `∑ i < k, |F| ^ i`. -/
theorem card_projectivization_fin {F : Type*} [Field F] [Fintype F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))] :
    Fintype.card (Projectivization F (Fin k → F)) =
      ∑ i ∈ Finset.range k, Fintype.card F ^ i := by
  rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F (Fin k → F)
    (Module.finrank_fin_fun F), Nat.card_eq_fintype_card]

/-- Clearing the denominator in `(q^k - 1) / (q - 1)`:
`(Fintype.card F - 1) * Fintype.card (Projectivization F (Fin k → F)) = Fintype.card F ^ k - 1`. -/
theorem card_sub_one_mul_card_projectivization_fin {F : Type*} [Field F] [Fintype F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))] :
    (Fintype.card F - 1) * Fintype.card (Projectivization F (Fin k → F)) =
      Fintype.card F ^ k - 1 := by
  have : Finite (Fin k → F) := inferInstance
  have h := Projectivization.card' F (Fin k → F)
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Projectivization F (Fin k → F))] at h
  rw [mul_comm] at h
  omega

/-- Number of projective points `p : Projectivization F V` whose representative `p.rep` lies in a
submodule `W : Submodule F V`. -/
theorem natCard_projectivization_rep_mem {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] (W : Submodule F V) :
    Nat.card {p : Projectivization F V // p.rep ∈ W} =
      ∑ i ∈ Finset.range (Module.finrank F W), Fintype.card F ^ i := by
  let ιW := Projectivization.map W.subtype W.subtype_injective
  have hιW_inj : Function.Injective ιW :=
    Projectivization.map_injective W.subtype W.subtype_injective
  have hrange : ∀ p : Projectivization F V, p.rep ∈ W ↔ p ∈ Set.range ιW := by
    intro p
    constructor
    · intro hp
      refine ⟨Projectivization.mk F ⟨p.rep, hp⟩
        (by simpa [Subtype.ext_iff] using p.rep_ne_zero), ?_⟩
      simp [ιW, Projectivization.map_mk]
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with | h w hw =>
      dsimp only [ιW]
      rw [Projectivization.map_mk]
      have hw' : W.subtype w ≠ 0 := by simpa using hw
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (W.subtype w) hw'
      have hrep : (Projectivization.mk F (W.subtype w) hw').rep = (a : F) • w.1 := by
        simpa [Units.smul_def] using ha.symm
      rw [hrep]
      exact W.smul_mem (a : F) w.2
  let e : Projectivization F W ≃ {p : Projectivization F V // p.rep ∈ W} :=
    { toFun := fun q ↦ ⟨ιW q, (hrange (ιW q)).mpr ⟨q, rfl⟩⟩
      invFun := fun p ↦ Projectivization.mk F ⟨p.1.rep, p.2⟩
        (by simpa [Subtype.ext_iff] using p.1.rep_ne_zero)
      left_inv := fun q ↦ by
        apply hιW_inj
        simp [ιW, Projectivization.map_mk]
      right_inv := fun p ↦ Subtype.ext (by simp [ιW, Projectivization.map_mk]) }
  rw [← Nat.card_congr e, Projectivization.card_of_finrank F W rfl, Nat.card_eq_fintype_card]

/-- `Finset.filter` count of projective points `p : Projectivization F V` with `p.rep ∈ W`. -/
theorem card_filter_projectivization_rep_mem {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] (W : Submodule F V) [Fintype (Projectivization F V)]
    [DecidablePred fun p : Projectivization F V ↦ p.rep ∈ W] :
    #(Finset.univ.filter fun p : Projectivization F V ↦ p.rep ∈ W) =
      ∑ i ∈ Finset.range (Module.finrank F W), Fintype.card F ^ i := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, natCard_projectivization_rep_mem]

end ProjectiveCounting

section SimplexMatrix

/-- Explicit `Fin k × Projectivization F (Fin k → F)` generator matrix of
`TauCeti.simplexCode F (Fin k → F)` whose `p`-th column is the representative vector `p.rep`. -/
def simplexGeneratorMatrix (F : Type*) [Field F] (k : ℕ) :
    Matrix (Fin k) (Projectivization F (Fin k → F)) F :=
  Matrix.of fun r p ↦ p.rep r

/-- Unfolding formula for `simplexGeneratorMatrix`. -/
theorem simplexGeneratorMatrix_def (F : Type*) [Field F] (k : ℕ) :
    simplexGeneratorMatrix F k = Matrix.of fun r p ↦ p.rep r :=
  (rfl)

/-- Entrywise formula for `simplexGeneratorMatrix`. -/
@[simp]
theorem simplexGeneratorMatrix_apply {F : Type*} [Field F] {k : ℕ} (r : Fin k)
    (p : Projectivization F (Fin k → F)) :
    simplexGeneratorMatrix F k r p = p.rep r := by
  rw [simplexGeneratorMatrix_def]
  rfl

/-- Every column of `simplexGeneratorMatrix F k` equals `p.rep`. -/
@[simp]
theorem simplexGeneratorMatrix_col {F : Type*} [Field F] {k : ℕ}
    (p : Projectivization F (Fin k → F)) :
    (simplexGeneratorMatrix F k).col p = p.rep := by
  ext r
  simp

private lemma dual_fin_apply_eq_dotProduct {F : Type*} [Field F] {k : ℕ}
    (φ : Module.Dual F (Fin k → F)) (v : Fin k → F) :
    φ v = (fun r : Fin k ↦ φ (Pi.single r 1)) ⬝ᵥ v := by
  have hv_sum : v = ∑ r : Fin k, v r • Pi.single r (1 : F) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]

/-- The row space of `simplexGeneratorMatrix F k` equals `TauCeti.simplexCode F (Fin k → F)`. -/
theorem generatedBy_simplexGeneratorMatrix (F : Type*) [Field F] (k : ℕ) :
    (simplexGeneratorMatrix F k).generatedBy = TauCeti.simplexCode F (Fin k → F) := by
  ext w
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_simplexCode]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨dotProductEquiv F (Fin k) a, ?_⟩
    ext p
    simp [Matrix.vecMul_apply]
  · rintro ⟨φ, rfl⟩
    refine ⟨fun r : Fin k ↦ φ (Pi.single r 1), ?_⟩
    ext p
    simp [Matrix.vecMul_apply, dual_fin_apply_eq_dotProduct φ p.rep, dotProduct_comm]

/-- `simplexGeneratorMatrix F k` is a generator matrix of `TauCeti.simplexCode F (Fin k → F)`. -/
theorem isGeneratorMatrix_simplexCode_fin (F : Type*) [Field F] (k : ℕ) :
    (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix (simplexGeneratorMatrix F k) :=
  (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr (generatedBy_simplexGeneratorMatrix F k)

/-- The rows of `simplexGeneratorMatrix F k` are linearly independent over `F`. -/
theorem linearIndependent_row_simplexGeneratorMatrix (F : Type*) [Field F] (k : ℕ) :
    LinearIndependent F (simplexGeneratorMatrix F k).row := by
  rw [Fintype.linearIndependent_iff]
  intro a hsum r
  have hv : (Pi.single r (1 : F) : Fin k → F) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 r
    simp at h1
  let p := Projectivization.mk F (Pi.single r (1 : F) : Fin k → F) hv
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F (Pi.single r (1 : F) : Fin k → F) hv
  have hrep : p.rep = (c : F) • Pi.single r (1 : F) := by
    simpa [p, Units.smul_def] using hc.symm
  have hcol := congrFun hsum p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    simplexGeneratorMatrix_apply, Pi.zero_apply] at hcol
  have hdot : (∑ s : Fin k, a s * p.rep s) = a r * (c : F) := by
    rw [hrep]
    simp [Pi.single_apply]
  rw [hdot] at hcol
  exact (mul_eq_zero.mp hcol).resolve_right c.ne_zero

end SimplexMatrix

/-! ### Residual hitting time recurrence and `Theorem thm_E_k_simplex` -/

section HittingTime

/-- Residual hitting time starting from an already-spanned subspace `W ≤ Fin k → F`: the least
`t : ℕ` for which `W ⊔ span {p_0.rep, ..., p_{t-1}.rep} = ⊤`. -/
private def residualCoverageTime {F : Type*} [Field F] {k : ℕ}
    (W : Submodule F (Fin k → F)) (ω : ℕ → Projectivization F (Fin k → F)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : W ⊔ Submodule.span F
      ((simplexGeneratorMatrix F k).col '' (ω '' {i : ℕ | i < t})) = ⊤), (t : ℕ∞)

private lemma residualCoverageTime_bot {F : Type*} [Field F] {k : ℕ}
    (ω : ℕ → Projectivization F (Fin k → F)) :
    residualCoverageTime (⊥ : Submodule F (Fin k → F)) ω =
      matrixCoverageTime (simplexGeneratorMatrix F k) ω := by
  simp [residualCoverageTime, matrixCoverageTime_def]

private lemma residualCoverageTime_top {F : Type*} [Field F] {k : ℕ}
    (ω : ℕ → Projectivization F (Fin k → F)) :
    residualCoverageTime (⊤ : Submodule F (Fin k → F)) ω = 0 :=
  le_antisymm (iInf₂_le 0 (by simp)) bot_le

private lemma natCast_lt_residualCoverageTime_iff {F : Type*} [Field F] {k : ℕ}
    (W : Submodule F (Fin k → F)) (ω : ℕ → Projectivization F (Fin k → F)) (t : ℕ) :
    (t : ℕ∞) < residualCoverageTime W ω ↔
      W ⊔ Submodule.span F ((simplexGeneratorMatrix F k).col '' (ω '' {i : ℕ | i < t})) ≠ ⊤ := by
  have hlt_iff : (t : ℕ∞) + 1 ≤ residualCoverageTime W ω ↔ (t : ℕ∞) < residualCoverageTime W ω :=
    ENat.add_one_le_iff (WithTop.coe_ne_top : (t : ℕ∞) ≠ ⊤)
  rw [← hlt_iff, residualCoverageTime, le_iInf_iff]
  constructor
  · intro h htop
    have hle := (le_iInf_iff.mp (h t)) htop
    norm_cast at hle
    omega
  · intro hne s
    refine le_iInf fun htop ↦ ?_
    have hlt : t < s := by
      by_contra hle
      have hsub : ω '' {i : ℕ | i < s} ⊆ ω '' {i : ℕ | i < t} :=
        Set.image_mono fun i hi ↦ lt_of_lt_of_le hi (not_lt.mp hle)
      have hspan :
          W ⊔ Submodule.span F ((simplexGeneratorMatrix F k).col '' (ω '' {i : ℕ | i < s})) ≤
          W ⊔ Submodule.span F ((simplexGeneratorMatrix F k).col '' (ω '' {i : ℕ | i < t})) :=
        sup_le_sup_left (Submodule.span_mono (Set.image_mono hsub)) W
      rw [htop] at hspan
      exact hne (eq_top_iff.mpr hspan)
    norm_cast

private lemma toENNReal_residualCoverageTime_eq_tsum {F : Type*} [Field F] {k : ℕ}
    (W : Submodule F (Fin k → F)) (ω : ℕ → Projectivization F (Fin k → F)) :
    ENat.toENNReal (residualCoverageTime W ω) =
      ∑' t : ℕ, {ω' | (t : ℕ∞) < residualCoverageTime W ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  cases hτ : residualCoverageTime W ω with
  | top =>
    simp only [ENat.toENNReal_top]
    have h1 : ∀ t : ℕ,
        {ω' | (t : ℕ∞) < residualCoverageTime W ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 :=
      fun t ↦ by rw [Set.indicator_of_mem]; simp [hτ]
    simp_rw [h1]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm
  | coe m =>
    simp only [ENat.toENNReal_coe]
    have hiff : ∀ t : ℕ,
        {ω' | (t : ℕ∞) < residualCoverageTime W ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
          if t < m then 1 else 0 := fun t ↦ by
      by_cases ht : t < m
      · simp [Set.indicator, hτ, ht]
      · simp [Set.indicator, hτ, ht]
    simp_rw [hiff]
    rw [tsum_eq_sum (s := Finset.range m) fun t ht ↦ by
      simp [Finset.mem_range.not.mp ht]]
    have hsum1 : ∀ t ∈ Finset.range m, (if t < m then (1 : ℝ≥0∞) else 0) = 1 :=
      fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) h
    rw [Finset.sum_congr rfl hsum1]
    simp

private lemma measurableSet_lt_residualCoverageTime {F : Type*} [Field F] {k : ℕ}
    [Finite (Projectivization F (Fin k → F))] (W : Submodule F (Fin k → F)) (t : ℕ) :
    @MeasurableSet (ℕ → Projectivization F (Fin k → F))
        (@MeasurableSpace.pi ℕ (fun _ ↦ Projectivization F (Fin k → F)) (fun _ ↦ ⊤))
        {ω | (t : ℕ∞) < residualCoverageTime W ω} := by
  let ι := Projectivization F (Fin k → F)
  let _ : MeasurableSpace ι := ⊤
  let _ : Fintype ι := Fintype.ofFinite ι
  let φ : (ℕ → ι) → (Fin t → ι) := fun ω i ↦ ω i.1
  let S : Set (Fin t → ι) :=
    {v | W ⊔ Submodule.span F ((simplexGeneratorMatrix F k).col '' Set.range v) ≠ ⊤}
  have hmeas_φ : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmeas_S : MeasurableSet S := by
    let _ : MeasurableSpace (Fin t → ι) := MeasurableSpace.pi
    have hpt : ∀ v : Fin t → ι, MeasurableSet ({v} : Set (Fin t → ι)) := fun v ↦ by
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun _ ↦ trivial
    have _ : MeasurableSingletonClass (Fin t → ι) := ⟨hpt⟩
    exact (Set.to_countable S).measurableSet
  have heq : {ω : ℕ → ι | (t : ℕ∞) < residualCoverageTime W ω} = φ ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, φ, natCast_lt_residualCoverageTime_iff]
    have himg : ω '' {i : ℕ | i < t} = Set.range (fun i : Fin t ↦ ω i.1) := by
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.1, i.2, h⟩⟩
    rw [himg]
  rw [heq]
  exact hmeas_S.preimage hmeas_φ

private noncomputable def badTupleFinset {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] (W : Submodule F (Fin k → F)) (t : ℕ) :
    Finset (Fin t → Projectivization F (Fin k → F)) := by
  classical
  exact Finset.univ.filter fun v ↦ W ⊔ Submodule.span F (Set.range fun i ↦ (v i).rep) ≠ ⊤

private lemma drawMeasure_lt_residualCoverageTime {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] [Nonempty (Projectivization F (Fin k → F))]
    (W : Submodule F (Fin k → F)) (t : ℕ) :
    drawMeasure (Projectivization F (Fin k → F)) {ω | (t : ℕ∞) < residualCoverageTime W ω} =
      ((badTupleFinset W t).card : ℝ≥0∞) *
        ((Fintype.card (Projectivization F (Fin k → F)) : ℝ≥0∞) ^ t)⁻¹ := by
  classical
  let ι := Projectivization F (Fin k → F)
  let _ : MeasurableSpace ι := ⊤
  let cyl : (Fin t → ι) → Set (ℕ → ι) := fun v ↦ {ω | ∀ i : Fin t, ω i.1 = v i}
  have heq_set : {ω : ℕ → ι | (t : ℕ∞) < residualCoverageTime W ω} =
      ⋃ v ∈ badTupleFinset W t, cyl v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, badTupleFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, cyl, natCast_lt_residualCoverageTime_iff]
    have himg : (simplexGeneratorMatrix F k).col '' (ω '' {i : ℕ | i < t}) =
        Set.range fun i : Fin t ↦ (ω i.1).rep := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, simplexGeneratorMatrix_col, Set.mem_range]
      exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨⟨i, hi⟩, h⟩,
        fun ⟨i, h⟩ ↦ ⟨ω i.1, ⟨i.1, i.2, rfl⟩, h⟩⟩
    rw [himg]
    exact ⟨fun hne ↦ ⟨fun i ↦ ω i.1, hne, fun _ ↦ rfl⟩,
      fun ⟨v, hv, hω⟩ ↦ by
        have hv' : (fun i : Fin t ↦ (ω i.1).rep) = fun i : Fin t ↦ (v i).rep :=
          funext fun i ↦ by rw [hω i]
        rwa [hv']⟩
  have hdisj : (badTupleFinset W t : Set (Fin t → ι)).PairwiseDisjoint cyl :=
    fun v₁ _ v₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h₁ h₂
      apply hne
      ext i
      exact (h₁ i).symm.trans (h₂ i)
  have hcyl_pi : ∀ v : Fin t → ι, cyl v = (Finset.range t : Set ℕ).pi
      (fun i ↦ if hi : i < t then {v ⟨i, hi⟩} else Set.univ) := fun v ↦ by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
  have hmeas : ∀ v ∈ badTupleFinset W t,
      @MeasurableSet (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)) (cyl v) :=
    fun v _ ↦ (hcyl_pi v) ▸ MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ trivial
  have hterm : ∀ v ∈ badTupleFinset W t,
      drawMeasure ι (cyl v) = ((Fintype.card ι : ℝ≥0∞) ^ t)⁻¹ := by
    intro v _
    rw [hcyl_pi v, drawMeasure_def]
    have hm : ∀ i ∈ Finset.range t,
        @MeasurableSet ι ⊤ (if hi : i < t then {v ⟨i, hi⟩} else Set.univ) := fun _ _ ↦ trivial
    have : ∀ _ : ℕ, IsProbabilityMeasure (@PMF.toMeasure ι ⊤ (PMF.uniformFintype ι)) :=
      fun _ ↦ PMF.toMeasure.isProbabilityMeasure _
    rw [@Measure.infinitePi_pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)
      (fun _ ↦ @PMF.toMeasure ι ⊤ (PMF.uniformFintype ι)) _ (Finset.range t) _ hm]
    have hprod : ∏ i ∈ Finset.range t,
        (@PMF.toMeasure ι ⊤ (PMF.uniformFintype ι))
          (if hi : i < t then {v ⟨i, hi⟩} else Set.univ) =
        ∏ _ ∈ Finset.range t, (Fintype.card ι : ℝ≥0∞)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.mp hi
      simp only [hit, ↓reduceDIte]
      rw [@PMF.toMeasure_apply_singleton ι ⊤ (PMF.uniformFintype ι) _ trivial,
        PMF.uniformFintype_apply]
    rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
  rw [heq_set, MeasureTheory.measure_biUnion_finset hdisj hmeas,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma card_badTupleFinset_zero {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] {W : Submodule F (Fin k → F)} (hW : W ≠ ⊤) :
    (badTupleFinset W 0).card = 1 := by
  classical
  have hmem : ∀ v : Fin 0 → Projectivization F (Fin k → F), v ∈ badTupleFinset W 0 := by
    intro v
    rw [badTupleFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hrange : (Set.range fun i : Fin 0 ↦ (v i).rep) = ∅ := Set.range_eq_empty _
    simpa [hrange] using hW
  have heq : badTupleFinset W 0 = Finset.univ := Finset.eq_univ_iff_forall.mpr hmem
  rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]

private lemma card_badTupleFinset_succ {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] (W : Submodule F (Fin k → F)) (t : ℕ) :
    (badTupleFinset W (t + 1)).card =
      ∑ p : Projectivization F (Fin k → F), (badTupleFinset (W ⊔ F ∙ p.rep) t).card := by
  classical
  let ι := Projectivization F (Fin k → F)
  let e : (Fin (t + 1) → ι) ≃ (p : ι) × (Fin t → ι) :=
    { toFun := fun v ↦ ⟨v 0, Fin.tail v⟩
      invFun := fun q ↦ Fin.cons q.1 q.2
      left_inv := Fin.cons_self_tail
      right_inv := fun ⟨p, w⟩ ↦ by
        ext
        · rfl
        · exact heq_of_eq (funext fun _ ↦ rfl) }
  have hspan_eq : ∀ v : Fin (t + 1) → ι,
      W ⊔ Submodule.span F (Set.range fun i : Fin (t + 1) ↦ (v i).rep) =
        (W ⊔ F ∙ (v 0).rep) ⊔ Submodule.span F (Set.range fun i : Fin t ↦ (Fin.tail v i).rep) := by
    intro v
    have hrange : (Set.range fun i : Fin (t + 1) ↦ (v i).rep) =
        insert (v 0).rep (Set.range fun i : Fin t ↦ (Fin.tail v i).rep) := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Fin.tail]
      constructor
      · rintro ⟨i, rfl⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    rw [hrange, Submodule.span_insert, sup_assoc]
  have heq : (badTupleFinset W (t + 1)).card =
      (Finset.univ.sigma fun p : ι ↦ badTupleFinset (W ⊔ F ∙ p.rep) t).card := by
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ ?_)
    · rw [badTupleFinset, Finset.mem_filter] at hv
      rw [Finset.mem_sigma, badTupleFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      simpa [e, ← hspan_eq v] using hv.2
    · rw [Finset.mem_sigma, badTupleFinset, Finset.mem_filter] at hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rw [badTupleFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : (e.symm q) 0 = q.1 := rfl
      have ht : Fin.tail (e.symm q) = q.2 := funext fun _ ↦ rfl
      rw [hspan_eq, h0, ht]
      exact hq.2.2
  rw [heq, Finset.card_sigma]

private noncomputable def expectedResidualTime {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] [Nonempty (Projectivization F (Fin k → F))]
    (W : Submodule F (Fin k → F)) : ℝ≥0∞ :=
  @MeasureTheory.lintegral (ℕ → Projectivization F (Fin k → F))
    (@MeasurableSpace.pi ℕ (fun _ ↦ Projectivization F (Fin k → F)) (fun _ ↦ ⊤))
    (drawMeasure (Projectivization F (Fin k → F)))
    fun ω ↦ ENat.toENNReal (residualCoverageTime W ω)

private lemma expectedResidualTime_eq_tsum {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] [Nonempty (Projectivization F (Fin k → F))]
    (W : Submodule F (Fin k → F)) :
    expectedResidualTime W =
      ∑' t : ℕ, drawMeasure (Projectivization F (Fin k → F))
        {ω | (t : ℕ∞) < residualCoverageTime W ω} := by
  let ι := Projectivization F (Fin k → F)
  let _ : MeasurableSpace ι := ⊤
  have hmeas_ind : ∀ t : ℕ,
      AEMeasurable ({ω' : ℕ → ι | (t : ℕ∞) < residualCoverageTime W ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞))) (drawMeasure ι) := fun t ↦
    (measurable_const.indicator (measurableSet_lt_residualCoverageTime W t)).aemeasurable
  calc expectedResidualTime W
      = @MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
          (drawMeasure ι) fun ω ↦
            ∑' t : ℕ, {ω' | (t : ℕ∞) < residualCoverageTime W ω'}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ω :=
          MeasureTheory.lintegral_congr fun ω ↦ toENNReal_residualCoverageTime_eq_tsum W ω
    _ = ∑' t : ℕ, drawMeasure ι {ω | (t : ℕ∞) < residualCoverageTime W ω} := by
          rw [MeasureTheory.lintegral_tsum hmeas_ind]
          exact tsum_congr fun t ↦ MeasureTheory.lintegral_indicator_one
            (measurableSet_lt_residualCoverageTime W t)

private lemma expectedResidualTime_top {F : Type*} [Field F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] [Nonempty (Projectivization F (Fin k → F))] :
    expectedResidualTime (⊤ : Submodule F (Fin k → F)) = 0 := by
  simp [expectedResidualTime, residualCoverageTime_top]

private lemma expectedResidualTime_lt_top_and_eq {F : Type*} [Field F] [Fintype F] {k : ℕ}
    [Fintype (Projectivization F (Fin k → F))] [Nonempty (Projectivization F (Fin k → F))]
    (m : ℕ) :
    ∀ W : Submodule F (Fin k → F), k - Module.finrank F W ≤ m →
      expectedResidualTime W ≠ ∞ ∧
        (expectedResidualTime W).toReal =
          ∑ i ∈ Finset.Icc (Module.finrank F W + 1) k,
            (1 + ((Fintype.card F : ℝ) ^ (i - 1) - 1) /
              ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ (i - 1))) := by
  classical
  let ι := Projectivization F (Fin k → F)
  let n : ℕ := Fintype.card ι
  let q : ℕ := Fintype.card F
  have hn_pos : 0 < n := Fintype.card_pos
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W hWm
    by_cases h0 : k - Module.finrank F W = 0
    · have hkW : k ≤ Module.finrank F W := by omega
      have hW_le : Module.finrank F W ≤ k := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
      have hW_top : W = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [le_antisymm hW_le hkW, Module.finrank_fin_fun]
      subst hW_top
      rw [expectedResidualTime_top]
      exact ⟨ENNReal.zero_ne_top, by simp [Finset.Icc_eq_empty_of_lt]⟩
    · set d : ℕ := Module.finrank F W
      have hdk : d < k := by omega
      have hW_ne : W ≠ ⊤ := by
        intro htop
        have hdk' : Module.finrank F W = k := by
          rw [htop, finrank_top, Module.finrank_fin_fun]
        omega
      let S_in : Finset ι := Finset.univ.filter fun p : ι ↦ p.rep ∈ W
      let S_out : Finset ι := Finset.univ.filter fun p : ι ↦ p.rep ∉ W
      let nd : ℕ := S_in.card
      have hnd_eq : nd = ∑ i ∈ Finset.range d, q ^ i :=
        card_filter_projectivization_rep_mem W
      have hpart_n : nd + S_out.card = n := by
        simpa [nd, S_in, S_out] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
            fun p : ι ↦ p.rep ∈ W
      have hnd_lt_n : nd < n := by
        dsimp only [n]
        rw [hnd_eq, card_projectivization_fin]
        dsimp only [q]
        have hlt_pow : Fintype.card F ^ d < Fintype.card F ^ k := pow_lt_pow_right₀ hq1 hdk
        have hsub :
            ∑ i ∈ Finset.range d, Fintype.card F ^ i <
              ∑ i ∈ Finset.range (d + 1), Fintype.card F ^ i := by
          rw [Finset.sum_range_succ]
          have hpow_pos : 0 < Fintype.card F ^ d := pow_pos (by omega) d
          omega
        have hle_k :
            ∑ i ∈ Finset.range (d + 1), Fintype.card F ^ i ≤
              ∑ i ∈ Finset.range k, Fintype.card F ^ i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hdk))
        omega
      have hSout_card : S_out.card = n - nd := by omega
      have hih_out : ∀ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) ≠ ∞ ∧
          (expectedResidualTime (W ⊔ F ∙ p.rep)).toReal =
            ∑ i ∈ Finset.Icc (d + 2) k,
              (1 + ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) := by
        intro p hp
        have hp_not : p.rep ∉ W := (Finset.mem_filter.mp hp).2
        have hdim_sup : Module.finrank F ↥(W ⊔ F ∙ p.rep) = d + 1 :=
          Submodule.finrank_sup_span_singleton hp_not
        have hm_lt : k - Module.finrank F ↥(W ⊔ F ∙ p.rep) < m := by omega
        have hih := ih (k - Module.finrank F ↥(W ⊔ F ∙ p.rep)) hm_lt (W ⊔ F ∙ p.rep) le_rfl
        rw [hdim_sup] at hih
        exact ⟨hih.1, hih.2⟩
      have hW_sup_in : ∀ p ∈ S_in, W ⊔ F ∙ p.rep = W := fun p hp ↦
        sup_eq_left.mpr (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hp).2))
      let a : Submodule F (Fin k → F) → ℕ → ℝ≥0∞ := fun U t ↦
        drawMeasure ι {ω | (t : ℕ∞) < residualCoverageTime U ω}
      have ha_eq : ∀ U t, a U t = ((badTupleFinset U t).card : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ :=
        fun U t ↦ drawMeasure_lt_residualCoverageTime U t
      have ha_zero : a W 0 = 1 := by
        rw [ha_eq, card_badTupleFinset_zero hW_ne, Nat.cast_one, pow_zero, inv_one, mul_one]
      have ha_step : ∀ t : ℕ,
          (n : ℝ≥0∞) * a W (t + 1) =
            (nd : ℝ≥0∞) * a W t + ∑ p ∈ S_out, a (W ⊔ F ∙ p.rep) t := by
        intro t
        rw [ha_eq, card_badTupleFinset_succ, Nat.cast_sum]
        have hsplit_p : (∑ p : ι, ((badTupleFinset (W ⊔ F ∙ p.rep) t).card : ℝ≥0∞)) =
            (∑ p ∈ S_in, ((badTupleFinset (W ⊔ F ∙ p.rep) t).card : ℝ≥0∞)) +
              ∑ p ∈ S_out, ((badTupleFinset (W ⊔ F ∙ p.rep) t).card : ℝ≥0∞) := by
          simpa [S_in, S_out] using
            (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
              (fun p : ι ↦ p.rep ∈ W)
              (fun p : ι ↦ ((badTupleFinset (W ⊔ F ∙ p.rep) t).card : ℝ≥0∞))).symm
        rw [pow_succ', ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop), ← mul_assoc,
          mul_comm (n : ℝ≥0∞) _, mul_assoc, ← mul_assoc (n : ℝ≥0∞),
          ENNReal.mul_inv_cancel hn0 hntop, one_mul, hsplit_p, add_mul, Finset.sum_mul,
          Finset.sum_mul]
        congr 1
        · have hcongr_in : ∑ p ∈ S_in,
              ((badTupleFinset (W ⊔ F ∙ p.rep) t).card : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ =
              ∑ _ ∈ S_in, a W t := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [hW_sup_in p hp, ← ha_eq]
          rw [hcongr_in, Finset.sum_const, nsmul_eq_mul]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← ha_eq]
      have hW_ne_top : expectedResidualTime W ≠ ∞ := by
        have _ : IsProbabilityMeasure (drawMeasure ι) := isProbabilityMeasure_drawMeasure ι
        let S_sum : ℕ → ℝ≥0∞ := fun N ↦ ∑ t ∈ Finset.range N, a W t
        have hS_mono : ∀ N : ℕ, S_sum N ≤ S_sum (N + 1) := fun N ↦ by
          dsimp only [S_sum]
          rw [Finset.sum_range_succ]
          exact le_self_add
        have hS_ne_top : ∀ N : ℕ, S_sum N ≠ ∞ := fun N ↦
          ENNReal.sum_ne_top.mpr fun t _ ↦ (measure_lt_top _ _).ne
        have hS_bound : ∀ N : ℕ,
            ((n - nd : ℕ) : ℝ≥0∞) * S_sum (N + 1) ≤
              (n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := by
          intro N
          have hstep_sum : (n : ℝ≥0∞) * S_sum (N + 1) =
              (n : ℝ≥0∞) + (nd : ℝ≥0∞) * S_sum N +
                ∑ p ∈ S_out, ∑ t ∈ Finset.range N, a (W ⊔ F ∙ p.rep) t := by
            dsimp only [S_sum]
            rw [Finset.sum_range_succ', ha_zero, mul_add, mul_one, Finset.mul_sum]
            simp_rw [ha_step]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
            ring
          have hle_rhs : (n : ℝ≥0∞) * S_sum (N + 1) ≤
              (nd : ℝ≥0∞) * S_sum (N + 1) +
                ((n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep)) := by
            rw [hstep_sum]
            have h1 : (nd : ℝ≥0∞) * S_sum N ≤ (nd : ℝ≥0∞) * S_sum (N + 1) := by
              gcongr; exact hS_mono N
            have h2 : ∑ p ∈ S_out, ∑ t ∈ Finset.range N, a (W ⊔ F ∙ p.rep) t ≤
                ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [expectedResidualTime_eq_tsum]
              exact sum_le_tsum (Finset.range N)
            calc (n : ℝ≥0∞) + (nd : ℝ≥0∞) * S_sum N +
                  ∑ p ∈ S_out, ∑ t ∈ Finset.range N, a (W ⊔ F ∙ p.rep) t
                ≤ (n : ℝ≥0∞) + (nd : ℝ≥0∞) * S_sum (N + 1) +
                    ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := by gcongr
              _ = (nd : ℝ≥0∞) * S_sum (N + 1) +
                    ((n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep)) := by ring
          have hsplit_n : (n : ℝ≥0∞) * S_sum (N + 1) =
              (nd : ℝ≥0∞) * S_sum (N + 1) + ((n - nd : ℕ) : ℝ≥0∞) * S_sum (N + 1) := by
            rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hnd_lt_n.le]
          rw [hsplit_n] at hle_rhs
          have hndS_ne_top : (nd : ℝ≥0∞) * S_sum (N + 1) ≠ ∞ :=
            ENNReal.mul_ne_top (ENNReal.natCast_ne_top nd) (hS_ne_top (N + 1))
          exact (ENNReal.add_le_add_iff_left hndS_ne_top).mp hle_rhs
        have hE_eq_iSup : expectedResidualTime W = ⨆ N : ℕ, S_sum N := by
          rw [expectedResidualTime_eq_tsum]
          exact ENNReal.tsum_eq_iSup_nat
        have hmul_bound : ((n - nd : ℕ) : ℝ≥0∞) * expectedResidualTime W ≤
            (n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := by
          rw [hE_eq_iSup, ENNReal.mul_iSup]
          refine iSup_le fun N ↦ le_trans (by gcongr; exact hS_mono N) (hS_bound N)
        have hle_mul :
            expectedResidualTime W ≤ ((n - nd : ℕ) : ℝ≥0∞) * expectedResidualTime W := by
          have h1 : (1 : ℝ≥0∞) ≤ ((n - nd : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by omega : 1 ≤ n - nd)
          calc expectedResidualTime W = 1 * expectedResidualTime W := (one_mul _).symm
            _ ≤ ((n - nd : ℕ) : ℝ≥0∞) * expectedResidualTime W := by gcongr
        have hrhs_lt_top :
            (n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) < ∞ := by
          refine ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ?_⟩
          exact ENNReal.sum_lt_top.mpr fun p hp ↦ lt_top_iff_ne_top.mpr (hih_out p hp).1
        exact (lt_of_le_of_lt (le_trans hle_mul hmul_bound) hrhs_lt_top).ne
      have hE_rec : (n : ℝ≥0∞) * expectedResidualTime W =
          (n : ℝ≥0∞) + (nd : ℝ≥0∞) * expectedResidualTime W +
            ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := by
        have hsplit : expectedResidualTime W = a W 0 + ∑' t : ℕ, a W (t + 1) := by
          rw [expectedResidualTime_eq_tsum]
          simpa [a] using
            (CompleteLattice.summable.sum_add_tsum_nat_add' (f := a W) (k := 1)).symm
        nth_rw 1 [hsplit]
        rw [ha_zero, mul_add, mul_one, ← ENNReal.tsum_mul_left]
        simp_rw [ha_step]
        rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left,
          Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        have ha_tsum : ∀ U : Submodule F (Fin k → F),
            (∑' t : ℕ, a U t) = expectedResidualTime U :=
          fun U ↦ (expectedResidualTime_eq_tsum U).symm
        simp_rw [ha_tsum]
        ring
      have hndE_ne_top : (nd : ℝ≥0∞) * expectedResidualTime W ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top nd) hW_ne_top
      have hdiff_enn : ((n - nd : ℕ) : ℝ≥0∞) * expectedResidualTime W =
          (n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := by
        refine (ENNReal.add_right_inj hndE_ne_top).mp ?_
        calc (nd : ℝ≥0∞) * expectedResidualTime W +
              ((n - nd : ℕ) : ℝ≥0∞) * expectedResidualTime W
            = (n : ℝ≥0∞) * expectedResidualTime W := by
                rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hnd_lt_n.le]
          _ = (n : ℝ≥0∞) + (nd : ℝ≥0∞) * expectedResidualTime W +
                ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep) := hE_rec
          _ = (nd : ℝ≥0∞) * expectedResidualTime W +
                ((n : ℝ≥0∞) + ∑ p ∈ S_out, expectedResidualTime (W ⊔ F ∙ p.rep)) := by ring
      have hdiff_real := congrArg ENNReal.toReal hdiff_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_add (ENNReal.natCast_ne_top n)
          (ENNReal.sum_ne_top.mpr fun p hp ↦ (hih_out p hp).1),
        ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun p hp ↦ (hih_out p hp).1)] at hdiff_real
      have hsum_out_real :
          ∑ p ∈ S_out, (expectedResidualTime (W ⊔ F ∙ p.rep)).toReal =
            ((n - nd : ℕ) : ℝ) *
              ∑ i ∈ Finset.Icc (d + 2) k,
                (1 + ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) := by
        have hcongr : ∑ p ∈ S_out, (expectedResidualTime (W ⊔ F ∙ p.rep)).toReal =
            ∑ _ ∈ S_out, ∑ i ∈ Finset.Icc (d + 2) k,
              (1 + ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) :=
          Finset.sum_congr rfl fun p hp ↦ (hih_out p hp).2
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hSout_card]
      rw [hsum_out_real] at hdiff_real
      have hndiff_pos : (0 : ℝ) < ((n - nd : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - nd)
      have hndiff_ne : ((n - nd : ℕ) : ℝ) ≠ 0 := hndiff_pos.ne'
      have hE_real : (expectedResidualTime W).toReal =
          (n : ℝ) / ((n - nd : ℕ) : ℝ) +
            ∑ i ∈ Finset.Icc (d + 2) k,
              (1 + ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) := by
        have hsub_div :
            (expectedResidualTime W).toReal -
              ∑ i ∈ Finset.Icc (d + 2) k,
                (1 + ((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) =
              (n : ℝ) / ((n - nd : ℕ) : ℝ) :=
          (eq_div_iff hndiff_ne).mpr (by linarith)
        linarith
      have hgeom_n : ((q : ℝ) - 1) * (n : ℝ) = (q : ℝ) ^ k - 1 := by
        have hcast : ((q - 1 : ℕ) : ℝ) * (n : ℝ) = ((q ^ k - 1 : ℕ) : ℝ) := by
          exact_mod_cast card_sub_one_mul_card_projectivization_fin (F := F) k
        rwa [Nat.cast_sub (by omega : 1 ≤ q),
          Nat.cast_sub (Nat.one_le_pow k q (by omega)), Nat.cast_pow, Nat.cast_one] at hcast
      have hgeom_nd : ((q : ℝ) - 1) * (nd : ℝ) = (q : ℝ) ^ d - 1 := by
        have h1 : (q - 1) * nd = q ^ d - 1 := by
          rw [hnd_eq]
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ d by exact Nat.one_le_pow d q (by omega)]
          rw [mul_comm, geom_sum_mul]
        have hcast : ((q - 1 : ℕ) : ℝ) * (nd : ℝ) = ((q ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub (by omega : 1 ≤ q),
          Nat.cast_sub (Nat.one_le_pow d q (by omega)), Nat.cast_pow, Nat.cast_one] at hcast
      have hstep_frac : (n : ℝ) / ((n - nd : ℕ) : ℝ) =
          1 + ((q : ℝ) ^ d - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ d) := by
        have hsubR : ((n - nd : ℕ) : ℝ) = (n : ℝ) - (nd : ℝ) := Nat.cast_sub hnd_lt_n.le
        have hqsub_ne : (q : ℝ) - 1 ≠ 0 := by linarith
        have hqk_qd_ne : (q : ℝ) ^ k - (q : ℝ) ^ d ≠ 0 := by
          have : (q : ℝ) ^ d < (q : ℝ) ^ k := pow_lt_pow_right₀ hqR1 hdk
          linarith
        have hmul_sub : ((q : ℝ) - 1) * ((n : ℝ) - (nd : ℝ)) = (q : ℝ) ^ k - (q : ℝ) ^ d := by
          linarith
        rw [hsubR]
        have hndiff_ne' : (n : ℝ) - (nd : ℝ) ≠ 0 := hsubR ▸ hndiff_ne
        calc (n : ℝ) / ((n : ℝ) - (nd : ℝ))
            = (((q : ℝ) - 1) * (n : ℝ)) / (((q : ℝ) - 1) * ((n : ℝ) - (nd : ℝ))) := by
                field_simp [hqsub_ne, hndiff_ne']
          _ = ((q : ℝ) ^ k - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ d) := by rw [hgeom_n, hmul_sub]
          _ = 1 + ((q : ℝ) ^ d - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ d) := by
                field_simp [hqk_qd_ne]; ring
      have hIcc_insert : Finset.Icc (d + 1) k = insert (d + 1) (Finset.Icc (d + 2) k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : d + 1 ∉ Finset.Icc (d + 2) k := by simp [Finset.mem_Icc]
      refine ⟨hW_ne_top, ?_⟩
      rw [hE_real, hstep_frac, hIcc_insert, Finset.sum_insert hnotmem]
      simp [d, q]

/-- **Theorem (`thm_E_k_simplex`)**: for a finite field `F` of cardinality `q = Fintype.card F`
and any `k : ℕ` with nonempty projective space `Projectivization F (Fin k → F)` (equivalently
`1 ≤ k`), the `k`-dimensional projective simplex code `TauCeti.simplexCode F (Fin k → F)` has
expected coverage depth
$$\mathbb{E}[\mathcal{S}_k(F)] = k + \sum_{i=1}^k \frac{q^{i-1} - 1}{q^k - q^{i-1}}.$$ -/
theorem expectedCoverageDepth_simplexCode (F : Type*) [Field F] [Fintype F] (k : ℕ)
    [Fintype (Projectivization F (Fin k → F))]
    [Nonempty (Projectivization F (Fin k → F))] :
    expectedCoverageDepth (TauCeti.simplexCode F (Fin k → F)) =
      (k : ℝ) + ∑ i ∈ Finset.Icc 1 k,
        (((Fintype.card F : ℝ) ^ (i - 1) - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ (i - 1))) := by
  rw [expectedCoverageDepth_eq_matrixExpectedCoverageDepth
    (isGeneratorMatrix_simplexCode_fin F k) (linearIndependent_row_simplexGeneratorMatrix F k),
    matrixExpectedCoverageDepth_def]
  have heq_time :
      (@MeasureTheory.lintegral (ℕ → Projectivization F (Fin k → F))
          (@MeasurableSpace.pi ℕ (fun _ ↦ Projectivization F (Fin k → F)) (fun _ ↦ ⊤))
          (drawMeasure (Projectivization F (Fin k → F)))
          fun ω ↦ ENat.toENNReal (matrixCoverageTime (simplexGeneratorMatrix F k) ω)).toReal =
        (expectedResidualTime (⊥ : Submodule F (Fin k → F))).toReal := by
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [residualCoverageTime_bot]
  rw [heq_time]
  have hbot := (expectedResidualTime_lt_top_and_eq (F := F) (k := k) k
    (⊥ : Submodule F (Fin k → F)) (by simp)).2
  rw [finrank_bot, zero_add] at hbot
  rw [hbot, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

/-- Specialization of `expectedCoverageDepth_simplexCode` at `k = 1`: `𝔼[𝒮_1(F)] = 1`. -/
theorem expectedCoverageDepth_simplexCode_fin_one (F : Type*) [Field F] [Finite F]
    [Fintype (Projectivization F (Fin 1 → F))]
    [Nonempty (Projectivization F (Fin 1 → F))] :
    expectedCoverageDepth (TauCeti.simplexCode F (Fin 1 → F)) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [expectedCoverageDepth_simplexCode]
  simp

end HittingTime

end Papers.arxiv_2603_06489
