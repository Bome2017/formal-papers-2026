module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Deng, Kenneth W. Shum, "From Lecture
   Notes to Lean: Formalizing a Textbook on Probability Theory", arXiv:2607.27298,
   https://arxiv.org/abs/2607.27298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.StrongLaw
import Cslib.Probability.PMF
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Strong Law of Large Numbers: Textbook Bridge

Formalizes the Section 3.1 Strong Law of Large Numbers bridge in
`main.tex` (`main.tex:210-223`, `arXiv:2607.27298`):

* Mutual independence (`ProbabilityTheory.iIndepFun`) implies the pairwise independence required
  by Mathlib's Etemadi strong law (`ProbabilityTheory.strong_law_ae` and
  `ProbabilityTheory.strong_law_ae_real`).
* Applying that bridge yields the standard textbook i.i.d. strong law of large numbers under
  mutual independence.
* Pairwise independence is strictly weaker than mutual independence (Bernstein's 3-variable
  counterexample on `Bool × Bool`), demonstrating why Mathlib's `ProbabilityTheory.strong_law_ae`
  strictly generalizes the mutual-independence textbook statement.
* A concrete non-degenerate i.i.d. Bernoulli sequence on `Measure.infinitePi` satisfies all
  hypotheses of the bridged textbook strong law.

## Main results

* `Papers.arxiv_2607_27298.pairwise_indepFun_of_iIndepFun`: mutual independence implies
  pairwise independence.
* `Papers.arxiv_2607_27298.strong_law_ae_of_iIndepFun`: Banach-space textbook strong law under
  mutual independence.
* `Papers.arxiv_2607_27298.strong_law_ae_real_of_iIndepFun`: real-valued textbook strong law
  under mutual independence.
* `Papers.arxiv_2607_27298.exists_pairwise_indepFun_not_iIndepFun`: Bernstein's counterexample
  showing pairwise independence does not imply mutual independence.
* `Papers.arxiv_2607_27298.exists_nondegenerate_iid_strong_law_witness`: non-degenerate i.i.d.
  witness satisfying all hypotheses of `strong_law_ae_real_of_iIndepFun`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2607_27298

/-- Mutual independence of a family of random variables implies pairwise independence
(`main.tex:218-221`). -/
theorem pairwise_indepFun_of_iIndepFun {Ω ι : Type*} {β : ι → Type*}
    {mΩ : MeasurableSpace Ω} {mβ : ∀ i, MeasurableSpace (β i)} {μ : Measure Ω}
    {X : ∀ i, Ω → β i} (hX : iIndepFun X μ) :
    Pairwise (fun i j ↦ X i ⟂ᵢ[μ] X j) :=
  fun _ _ hij ↦ hX.indepFun hij

/-- **Textbook Strong Law of Large Numbers (Banach-space form)**: mutually independent,
identically distributed, integrable random variables satisfy almost sure convergence of empirical
means to `𝔼[X 0]`, obtained by bridging mutual independence to Mathlib's Etemadi strong law
`ProbabilityTheory.strong_law_ae` (`main.tex:210-223`). -/
theorem strong_law_ae_of_iIndepFun {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (X : ℕ → Ω → E) (hint : Integrable (X 0) μ)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 μ[X 0]) :=
  ProbabilityTheory.strong_law_ae X hint (pairwise_indepFun_of_iIndepFun hindep) hident

/-- **Textbook Strong Law of Large Numbers (real-valued form)**: mutually independent,
identically distributed, integrable real-valued random variables satisfy
`(∑ i ∈ range n, X i ω) / n → 𝔼[X 0]` almost surely, bridged to
`ProbabilityTheory.strong_law_ae_real` (`main.tex:210-223`). -/
theorem strong_law_ae_real_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (𝓝 μ[X 0]) :=
  ProbabilityTheory.strong_law_ae_real X hint (pairwise_indepFun_of_iIndepFun hindep) hident

private noncomputable def bernsteinMeasure : Measure (Bool × Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)).toMeasure

private instance instIsProbBernstein : IsProbabilityMeasure bernsteinMeasure := by
  dsimp only [bernsteinMeasure]
  infer_instance

private def bernsteinX : Fin 3 → Bool × Bool → Bool
  | 0, p => p.1
  | 1, p => p.2
  | 2, p => xor p.1 p.2

private theorem bernsteinMeasure_apply (s : Set (Bool × Bool)) [DecidablePred (· ∈ s)] :
    bernsteinMeasure s = ((Finset.univ.filter (· ∈ s)).card : ENNReal) / 4 := by
  rw [bernsteinMeasure, PMF.toMeasure_apply_fintype _ s]
  have hsum :
      (∑ x : Bool × Bool,
          s.indicator (Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)) x) =
        ∑ _x ∈ Finset.univ.filter (· ∈ s), (4 : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · simp [hx, Cslib.Probability.PMF.uniformOfFintype_apply]
    · simp [hx]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem bernsteinX_preimage_card (i : Fin 3) (b : Bool) :
    (Finset.univ.filter (fun p : Bool × Bool ↦ bernsteinX i p = b)).card = 2 := by
  fin_cases i <;> cases b <;> decide

private theorem bernsteinX_pair_preimage_card {i j : Fin 3} (hij : i ≠ j) (b₁ b₂ : Bool) :
    (Finset.univ.filter
      (fun p : Bool × Bool ↦ bernsteinX i p = b₁ ∧ bernsteinX j p = b₂)).card = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
    cases b₁ <;> cases b₂ <;> decide

private theorem bernsteinX_indepFun {i j : Fin 3} (hij : i ≠ j) :
    bernsteinX i ⟂ᵢ[bernsteinMeasure] bernsteinX j := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hsingle : ∀ b₁ b₂ : Bool,
      bernsteinMeasure (bernsteinX i ⁻¹' {b₁} ∩ bernsteinX j ⁻¹' {b₂}) =
        bernsteinMeasure (bernsteinX i ⁻¹' {b₁}) * bernsteinMeasure (bernsteinX j ⁻¹' {b₂}) := by
    intro b₁ b₂
    rw [bernsteinMeasure_apply, bernsteinMeasure_apply, bernsteinMeasure_apply]
    have h1 : (Finset.univ.filter (· ∈ bernsteinX i ⁻¹' {b₁})).card = 2 := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using bernsteinX_preimage_card i b₁
    have h2 : (Finset.univ.filter (· ∈ bernsteinX j ⁻¹' {b₂})).card = 2 := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using bernsteinX_preimage_card j b₂
    have h12 :
        (Finset.univ.filter (· ∈ bernsteinX i ⁻¹' {b₁} ∩ bernsteinX j ⁻¹' {b₂})).card = 1 := by
      simpa [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] using
        bernsteinX_pair_preimage_card hij b₁ b₂
    rw [h1, h2, h12]
    have hhalf : (2 : ENNReal) / 4 = (2 : ENNReal)⁻¹ := by
      have h2ne : (2 : ENNReal) ≠ 0 := by norm_num
      have h2top : (2 : ENNReal) ≠ ⊤ := by simp
      calc (2 : ENNReal) / 4
          = (1 * 2 : ENNReal) / (2 * 2) := by norm_num
        _ = (1 : ENNReal) / 2 := ENNReal.mul_div_mul_right 1 2 h2ne h2top
        _ = (2 : ENNReal)⁻¹ := by simp
    norm_num
    rw [hhalf, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
    norm_num
  have hmeas_union : ∀ (f : Bool × Bool → Bool) (u : Set Bool),
      bernsteinMeasure (f ⁻¹' u) = ∑ b ∈ u.toFinite.toFinset, bernsteinMeasure (f ⁻¹' {b}) := by
    intro f u
    have hu : f ⁻¹' u = ⋃ b ∈ u.toFinite.toFinset, f ⁻¹' {b} := by
      ext x
      simp
    rw [hu, measure_biUnion_finset]
    · intro b₁ _ b₂ _ hne
      exact Disjoint.preimage f (Set.disjoint_singleton.mpr hne)
    · intro _ _
      exact MeasurableSet.of_discrete
  have hinter_union :
      bernsteinX i ⁻¹' s ∩ bernsteinX j ⁻¹' t =
        ⋃ p ∈ s.toFinite.toFinset ×ˢ t.toFinite.toFinset,
          bernsteinX i ⁻¹' {p.1} ∩ bernsteinX j ⁻¹' {p.2} := by
    ext x
    simp
  rw [hinter_union, measure_biUnion_finset]
  · rw [Finset.sum_product, hmeas_union (bernsteinX i) s, hmeas_union (bernsteinX j) t,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ hsingle b₁ b₂
  · intro p₁ _ p₂ _ hne
    change Disjoint (bernsteinX i ⁻¹' {p₁.1} ∩ bernsteinX j ⁻¹' {p₁.2})
      (bernsteinX i ⁻¹' {p₂.1} ∩ bernsteinX j ⁻¹' {p₂.2})
    rw [Set.disjoint_left]
    rintro x ⟨h1i, h1j⟩ ⟨h2i, h2j⟩
    exact hne (Prod.ext (h1i.symm.trans h2i) (h1j.symm.trans h2j))
  · intro _ _
    exact MeasurableSet.of_discrete

/-- **Strictness of the pairwise-vs-mutual independence bridge (Bernstein counterexample)**:
there exists a probability space and a family of three identically distributed random variables
that are pairwise independent yet not mutually independent, showing that Mathlib's
`ProbabilityTheory.strong_law_ae` strictly generalizes the mutual-independence textbook
formulation (`main.tex:215-218`). -/
theorem exists_pairwise_indepFun_not_iIndepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 3 → Ω → Bool),
      Pairwise (fun i j ↦ X i ⟂ᵢ[μ] X j) ∧
      (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧
      ¬ iIndepFun X μ := by
  classical
  refine ⟨Bool × Bool, inferInstance, bernsteinMeasure, inferInstance, bernsteinX, ?_, ?_, ?_⟩
  · intro i j hij
    exact bernsteinX_indepFun hij
  · intro i
    refine ⟨(measurable_of_finite (bernsteinX i)).aemeasurable,
      (measurable_of_finite (bernsteinX 0)).aemeasurable, ?_⟩
    ext s _
    rw [Measure.map_apply (measurable_of_finite (bernsteinX i)) MeasurableSet.of_discrete,
      Measure.map_apply (measurable_of_finite (bernsteinX 0)) MeasurableSet.of_discrete,
      bernsteinMeasure_apply, bernsteinMeasure_apply]
    congr 2
    have hcard_eq : ∀ (u : Finset Bool),
        (Finset.univ.filter (fun p : Bool × Bool ↦ bernsteinX i p ∈ u)).card =
          (Finset.univ.filter (fun p : Bool × Bool ↦ bernsteinX 0 p ∈ u)).card := by
      fin_cases i
      · intro _; rfl
      · decide
      · decide
    simpa [Set.mem_preimage] using hcard_eq s.toFinite.toFinset
  · intro hindep
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) Finset.univ
      (sets := fun _ : Fin 3 ↦ ({true} : Set Bool)) (fun _ _ ↦ MeasurableSet.of_discrete)
    have hempty : (⋂ i ∈ (Finset.univ : Finset (Fin 3)), bernsteinX i ⁻¹' {true}) = ∅ := by
      ext ⟨a, b⟩
      simp only [Set.mem_iInter, Finset.mem_univ, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_forall]
      cases a <;> cases b
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
    rw [hempty, measure_empty] at hprod
    have hpos : (∏ i ∈ (Finset.univ : Finset (Fin 3)),
        bernsteinMeasure (bernsteinX i ⁻¹' {true})) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [bernsteinMeasure_apply]
      have hcard : (Finset.univ.filter (· ∈ bernsteinX i ⁻¹' {true})).card = 2 := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using bernsteinX_preimage_card i true
      rw [hcard]
      norm_num
    exact hpos hprod.symm

/-- Non-degenerate witness showing that the hypotheses of `strong_law_ae_real_of_iIndepFun` are
jointly satisfied on a non-constant i.i.d. Bernoulli(1/2) sequence constructed via
`Measure.infinitePi`. -/
theorem exists_nondegenerate_iid_strong_law_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ),
      Integrable (X 0) μ ∧
      iIndepFun X μ ∧
      (∀ i, IdentDistrib (X i) (X 0) μ μ) ∧
      μ[X 0] = (1 : ℝ) / 2 ∧
      ¬ (X 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) / 2) := by
  let Q : Measure Bool := (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure
  have : IsProbabilityMeasure Q := by
    dsimp only [Q]
    infer_instance
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ Q
  have : IsProbabilityMeasure P := inferInstance
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : ℕ → (ℕ → Bool) → ℝ := fun i ω ↦ f (ω i)
  have hf_meas : Measurable f := measurable_of_finite f
  have heval0 : MeasurePreserving (fun ω : ℕ → Bool ↦ ω 0) P Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0
  have hintQ : Integrable f Q := Integrable.of_finite
  have hint0 : Integrable (X 0) P := heval0.integrable_comp_of_integrable hintQ
  have hindep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ f) (fun _ ↦ hf_meas)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ by
    have heval_eq : IdentDistrib (fun ω : ℕ → Bool ↦ ω i) (fun ω : ℕ → Bool ↦ ω 0) P P :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        simp [P, Measure.infinitePi_map_eval]⟩
    exact heval_eq.comp hf_meas
  have hmean : ∫ ω, X 0 ω ∂P = (1 : ℝ) / 2 := by
    have hmap : ∫ b, f b ∂(P.map (fun ω : ℕ → Bool ↦ ω 0)) = ∫ ω, X 0 ω ∂P :=
      integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable
    rw [← hmap, Measure.infinitePi_map_eval]
    dsimp only [Q]
    rw [PMF.integral_eq_sum]
    simp [f, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hnonconst : ¬ (X 0 =ᵐ[P] fun _ ↦ (1 : ℝ) / 2) := by
    intro hae
    have h0 : P {ω : ℕ → Bool | ¬ X 0 ω = (1 : ℝ) / 2} = 0 := ae_iff.mp hae
    have hall : {ω : ℕ → Bool | ¬ X 0 ω = (1 : ℝ) / 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, f]
      cases ω 0 <;> norm_num
    rw [hall, measure_univ] at h0
    exact one_ne_zero h0
  exact ⟨ℕ → Bool, inferInstance, P, inferInstance, X, hint0, hindep, hident, hmean, hnonconst⟩

end Papers.arxiv_2607_27298
