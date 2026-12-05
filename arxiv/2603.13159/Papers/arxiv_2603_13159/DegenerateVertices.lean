module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.Model
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Pareto.Basic

/-! # Isolated and Degree-1 Vertices, Incomplete Gamma, and Approximations

Formalizes the exact conditional fractions, incomplete gamma representation, and finite-size
approximations from Supplementary Information Section IV (`app:rzerouno`, lines 777–915) of
Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`):

1. Exact conditional expectations of the isolated-vertex fraction `r_0` (`condIsolatedFraction_eq`)
   and degree-1 vertex fraction `r_1` (`condDegreeOneFraction_eq`) given vertex weights `w`
   (eqs. `(S20)`, `(S25)`).
2. Upper incomplete gamma function `upperIncompleteGamma`, integration-by-parts identity
   `upperIncompleteGamma_neg_eq` linking `Γ(-α, a)` to `TauCeti.lowerIncompleteGamma (1 - α) a`,
   and the Pareto Laplace transform `pareto_laplace_eq_upperIncompleteGamma` (eq. `(S23)`).
3. Rescaled total weight `rescaledTotalWeight` and incomplete-gamma approximations `r0Approx` and
   `r1Approx` (`r0Approx_eq_pareto_laplace`, `r1Approx_eq`, eqs. `(S21)`, `(S24)`, `(S33)`), plus
   shared kernel bounds used for asymptotic convergence.

## Source correspondence

* Supplementary Information Section IV (`\label{app:rzerouno}`, lines 777–915) in
  `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Function
open MeasureTheory Real Set Filter SimpleGraph ProbabilityTheory

namespace Papers.arxiv_2603_13159

/-! ### 1. Exact Conditional Isolated and Degree-1 Vertex Fractions -/

private noncomputable def pairOf {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩

private lemma pairOf_inj {n : ℕ} (i : Fin n) {j₁ j₂ : Fin n}
    (hj₁ : i ≠ j₁) (hj₂ : i ≠ j₂) (h : pairOf hj₁ = pairOf hj₂) : j₁ = j₂ := by
  have h1 : s(i, j₁) = s(i, j₂) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h1 with ⟨_, h2⟩ | ⟨h2, _⟩
  · exact h2
  · exact absurd h2 hj₂

private lemma bernoulliProdMeasure_real_forall_mem_false {ι : Type*}
    (p : ι → unitInterval) (E : Finset ι) :
    (bernoulliProdMeasure p).real {ω : ι → Bool | ∀ e ∈ E, ω e = false} =
      ∏ e ∈ E, (1 - (p e : ℝ)) := by
  let S : Set ι := (E : Set ι)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({fun _ : S ↦ false} : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | ∀ e ∈ E, ω e = false} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool)) := by
    ext ω; simp [S, Set.domRestrict, funext_iff]
  rw [hpre, bernoulliProdMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    ← bernoulliProdMeasure_def, map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_singleton]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (Finset.prod_subtype E (fun _ ↦ Iff.rfl) (fun e ↦ 1 - (p e : ℝ))).symm

private lemma bernoulliProdMeasure_real_true_and_forall_false {ι : Type*}
    (p : ι → unitInterval) (e₀ : ι) (E : Finset ι) (he₀ : e₀ ∉ E) :
    (bernoulliProdMeasure p).real {ω : ι → Bool | ω e₀ = true ∧ ∀ e ∈ E, ω e = false} =
      (p e₀ : ℝ) * ∏ e ∈ E, (1 - (p e : ℝ)) := by
  classical
  let F : Finset ι := insert e₀ E
  let S : Set ι := (F : Set ι)
  let c : S → Bool := fun e ↦ if e.1 = e₀ then true else false
  let f : ι → ℝ := fun e ↦ if e = e₀ then (p e : ℝ) else 1 - (p e : ℝ)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({c} : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | ω e₀ = true ∧ ∀ e ∈ E, ω e = false} =
      S.domRestrict ⁻¹' ({c} : Set (S → Bool)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
      Set.domRestrict_apply, Subtype.forall, F, S, Finset.mem_coe, Finset.mem_insert, c]
    refine ⟨?_, ?_⟩
    · rintro ⟨h0, hE⟩ e (rfl | he)
      · simp [h0]
      · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
        simp [hne, hE e he]
    · intro h
      refine ⟨?_, fun e he ↦ ?_⟩
      · simpa using h e₀ (Or.inl rfl)
      · have hne : e ≠ e₀ := fun h' ↦ he₀ (h' ▸ he)
        simpa [hne] using h e (Or.inr he)
  rw [hpre, bernoulliProdMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    ← bernoulliProdMeasure_def, map_domRestrict_bernoulliProdMeasure, ← measureReal_def,
    bernoulliProdMeasure_real_singleton]
  have hsub : (∏ i : S, if c i = true then (p i : ℝ) else 1 - (p i : ℝ)) = ∏ e ∈ F, f e := by
    have hcongr : (∏ i : S, if c i = true then (p i : ℝ) else 1 - (p i : ℝ)) =
        ∏ i : S, f i.1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 = e₀ <;> simp [c, f, hi]
    rw [hcongr]
    exact (Finset.prod_subtype F (fun _ ↦ Iff.rfl) f).symm
  rw [hsub]
  simp only [F, Finset.prod_insert he₀, f, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
  simp [hne]

/-- Conditional expectation `𝔼[r_0 | W = w]` of the isolated-vertex fraction given vertex
weights `w : Fin n → ℝ`. -/
noncomputable def condIsolatedFraction (n : ℕ) (α : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∫ G, @isolatedFraction n G (Classical.decRel _) ∂(msmConditionalGraphMeasure n α w)

theorem condIsolatedFraction_def (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    condIsolatedFraction n α w =
      ∫ G, @isolatedFraction n G (Classical.decRel _) ∂(msmConditionalGraphMeasure n α w) := rfl

private def isolatedEvent {n : ℕ} (i : Fin n) :
    Set ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
  {ω | ∀ j : {j : Fin n // j ∈ Finset.univ.erase i},
    ω (pairOf (Finset.ne_of_mem_erase j.2).symm) = false}

private lemma isolatedFraction_edgeBoolEquiv (n : ℕ)
    (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :
    @isolatedFraction n (edgeBoolEquiv (Fin n) ω) (Classical.decRel _) =
      (1 / (n : ℝ)) * ∑ i : Fin n, (isolatedEvent i).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  rw [isolatedFraction_def, degreeCount_def]
  have hcard : ((Finset.univ.filter fun i : Fin n ↦
      (edgeBoolEquiv (Fin n) ω).degree i = 0).card : ℝ) =
      ∑ i : Fin n, (isolatedEvent i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (edgeBoolEquiv (Fin n) ω).degree i = 0 ↔ ω ∈ isolatedEvent i := by
      rw [SimpleGraph.degree_eq_zero, isolatedEvent, Set.mem_ofPred_eq]
      refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
      · have hij : i ≠ j.1 := (Finset.ne_of_mem_erase j.2).symm
        have hna := h j.1
        rw [edgeBoolEquiv_adj] at hna
        cases hval : ω (pairOf hij)
        · rfl
        · exact absurd ⟨hij, hval⟩ hna
      · by_cases hij : i = j
        · subst hij; exact SimpleGraph.irrefl _
        · rw [edgeBoolEquiv_adj]
          rintro ⟨_, hval⟩
          have hj : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          have hf := h ⟨j, hj⟩
          change ω ⟨s(i, j), _⟩ = false at hf
          change ω ⟨s(i, j), _⟩ = true at hval
          rw [hval] at hf
          exact Bool.false_ne_true hf.symm
    by_cases hi : (edgeBoolEquiv (Fin n) ω).degree i = 0
    · simp only [hi, ↓reduceIte, Nat.cast_one]
      exact (Set.indicator_of_mem (hiff.mp hi) (fun _ ↦ (1 : ℝ))).symm
    · have hni : ω ∉ isolatedEvent i := fun h ↦ hi (hiff.mpr h)
      simp only [hi, ↓reduceIte, Nat.cast_zero]
      exact (Set.indicator_of_notMem hni (fun _ ↦ (1 : ℝ))).symm
  rw [hcard, div_eq_inv_mul, one_div]

/-- Exact conditional expectation of the isolated-vertex fraction `r_0` given vertex weights `w`
(`\label{r0-computation-rep}`, eq. `(S20)`):
`𝔼[r_0 | W = w] = (1 / n) ∑_{i=1}^n exp(-δ_n w_i ∑_{j ≠ i} w_j)`. -/
theorem condIsolatedFraction_eq {n : ℕ} {α : ℝ} {w : Fin n → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∫ G, @isolatedFraction n G (Classical.decRel _) ∂(msmConditionalGraphMeasure n α w) =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        Real.exp (-(msmScale n α * w i * ∑ j ∈ Finset.univ.erase i, w j)) := by
  let p := pairEdgeProb n α w
  let μ := bernoulliProdMeasure p
  have hm_eq : msmConditionalGraphMeasure n α w = μ.map (edgeBoolMeasurableEquiv (Fin n)) := rfl
  have htop : (SimpleGraph.instMeasurableSpace : MeasurableSpace (SimpleGraph (Fin n))) = ⊤ :=
    SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)
  have hmeas_g : Measurable (fun G : SimpleGraph (Fin n) ↦
      @isolatedFraction n G (Classical.decRel _)) := fun s _ ↦ by
    rw [MeasurableSet, htop]; trivial
  rw [hm_eq, integral_map (edgeBoolMeasurableEquiv (Fin n)).measurable.aemeasurable
    hmeas_g.aestronglyMeasurable]
  have hcongr : (fun ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool ↦
      @isolatedFraction n (edgeBoolMeasurableEquiv (Fin n) ω) (Classical.decRel _)) =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
        (isolatedEvent i).indicator (fun _ ↦ (1 : ℝ)) ω :=
    funext fun ω ↦ isolatedFraction_edgeBoolEquiv n ω
  have hm_set : ∀ i : Fin n, MeasurableSet (isolatedEvent i) := fun _ ↦ by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ (isolatedEvent i).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (hm_set i)
  rw [hcongr, integral_const_mul, integral_finsetSum Finset.univ hint]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hind_one : ∫ a, (isolatedEvent i).indicator (fun _ ↦ (1 : ℝ)) a ∂μ =
      μ.real (isolatedEvent i) := by
    simpa only [Pi.one_def] using integral_indicator_one (hm_set i)
  rw [hind_one]
  let E : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    (Finset.univ.erase i).attach.image fun j ↦ pairOf (Finset.ne_of_mem_erase j.2).symm
  have hset : isolatedEvent i = {ω | ∀ e ∈ E, ω e = false} := by
    ext ω
    simp only [isolatedEvent, Set.mem_ofPred_eq, Subtype.forall, E, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro h a ha ⟨j, hj, hpair⟩
      rw [← hpair]; exact h j hj
    · rintro h j hj; exact h _ _ ⟨j, hj, rfl⟩
  rw [hset, bernoulliProdMeasure_real_forall_mem_false p E]
  have hinj : Set.InjOn
      (fun j : {j // j ∈ Finset.univ.erase i} ↦ pairOf (Finset.ne_of_mem_erase j.2).symm)
      ((Finset.univ.erase i).attach : Set {j // j ∈ Finset.univ.erase i}) := fun j₁ _ j₂ _ h ↦
    Subtype.ext (pairOf_inj i _ _ h)
  have hprod_eq : ∏ e ∈ E, (1 - (p e : ℝ)) =
      ∏ j ∈ (Finset.univ.erase i).attach,
        if hj : j.1 ∈ Finset.univ.erase i then
          1 - (p (pairOf (Finset.ne_of_mem_erase hj).symm) : ℝ) else 1 := by
    dsimp only [E]
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left j.2]
  rw [hprod_eq, Finset.prod_attach (Finset.univ.erase i)
    (fun j ↦ if hj : j ∈ Finset.univ.erase i then
      1 - (p (pairOf (Finset.ne_of_mem_erase hj).symm) : ℝ) else 1)]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (if hj : j ∈ Finset.univ.erase i then
        1 - (p (pairOf (Finset.ne_of_mem_erase hj).symm) : ℝ) else 1) =
        Real.exp (-(msmScale n α * w i * w j)) := by
    intro j hj
    rw [dite_eq_left hj]
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    change 1 - (pairEdgeProb n α w (pairOf hij) : ℝ) = _
    dsimp only [pairOf]
    rw [pairEdgeProb_mk hw hij, msmEdgeProb_def]
    ring
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Conditional expectation `𝔼[r_1 | W = w]` of the degree-1 vertex fraction given vertex
weights `w : Fin n → ℝ`. -/
noncomputable def condDegreeOneFraction (n : ℕ) (α : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∫ G, @degreeOneFraction n G (Classical.decRel _) ∂(msmConditionalGraphMeasure n α w)

theorem condDegreeOneFraction_def (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    condDegreeOneFraction n α w =
      ∫ G, @degreeOneFraction n G (Classical.decRel _) ∂(msmConditionalGraphMeasure n α w) := rfl

private lemma degree_eq_one_iff_exists_unique_neighbor {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    G.degree i = 1 ↔ ∃ k ∈ Finset.univ.erase i,
      G.Adj i k ∧ ∀ j ∈ (Finset.univ.erase i).erase k, ¬ G.Adj i j := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hadj : G.Adj i k := by
      rw [← SimpleGraph.mem_neighborFinset, hk]; exact Finset.mem_singleton_self k
    refine ⟨k, Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ k⟩, hadj, ?_⟩
    intro j hj hji
    have hmem : j ∈ ({k} : Finset (Fin n)) := hk ▸ (SimpleGraph.mem_neighborFinset G i j).mpr hji
    exact (Finset.ne_of_mem_erase hj) (Finset.mem_singleton.mp hmem)
  · rintro ⟨k, hk, hadj, hother⟩
    refine ⟨k, ?_⟩
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun hji ↦ ?_, fun hjk ↦ hjk ▸ hadj⟩
    by_contra hjk
    have hji_ne : j ≠ i := (G.ne_of_adj hji).symm
    exact hother j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hji_ne, Finset.mem_univ j⟩⟩)
      hji

private def degOneEvent {n : ℕ} (i k : Fin n) (hk : k ∈ Finset.univ.erase i) :
    Set ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
  {ω | ω (pairOf (Finset.ne_of_mem_erase hk).symm) = true ∧
    ∀ j : {j : Fin n // j ∈ (Finset.univ.erase i).erase k},
      ω (pairOf (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm) = false}

private lemma degreeOneFraction_edgeBoolEquiv (n : ℕ)
    (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :
    @degreeOneFraction n (edgeBoolEquiv (Fin n) ω) (Classical.decRel _) =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        if hk : k ∈ Finset.univ.erase i then
          (degOneEvent i k hk).indicator (fun _ ↦ (1 : ℝ)) ω
        else 0 := by
  classical
  rw [degreeOneFraction_def, degreeCount_def]
  have hcard : ((Finset.univ.filter fun i : Fin n ↦
      (edgeBoolEquiv (Fin n) ω).degree i = 1).card : ℝ) =
      ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        if hk : k ∈ Finset.univ.erase i then
          (degOneEvent i k hk).indicator (fun _ ↦ (1 : ℝ)) ω
        else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let S : Finset (Fin n) := Finset.univ.erase i
    let P : Fin n → Prop := fun k ↦ ∃ hk : k ∈ S, ω ∈ degOneEvent i k hk
    have huniq : ∀ k₁ ∈ S, ∀ k₂ ∈ S, P k₁ → P k₂ → k₁ = k₂ := by
      rintro k₁ hk₁ k₂ hk₂ ⟨_, ht₁, hf₁⟩ ⟨_, ht₂, _⟩
      by_contra hne
      have hk₂' : k₂ ∈ S.erase k₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hk₂⟩
      have hf := hf₁ ⟨k₂, hk₂'⟩
      rw [ht₂] at hf
      exact Bool.false_ne_true hf.symm
    have hiff : (edgeBoolEquiv (Fin n) ω).degree i = 1 ↔ ∃ k ∈ S, P k := by
      rw [degree_eq_one_iff_exists_unique_neighbor]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, hadj, hother⟩
        refine ⟨k, hk, hk, ((edgeBoolEquiv_adj _ _ _ _).mp hadj).2, fun j ↦ ?_⟩
        have hij : i ≠ j.1 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm
        cases hval : ω (pairOf hij)
        · rfl
        · exact absurd ((edgeBoolEquiv_adj _ _ _ _).mpr ⟨hij, hval⟩) (hother j.1 j.2)
      · rintro ⟨k, hk, _, ht, hf⟩
        have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        refine ⟨k, hk, (edgeBoolEquiv_adj _ _ _ _).mpr ⟨hik, ht⟩, fun j hj hadj ↦ ?_⟩
        obtain ⟨_, hval⟩ := (edgeBoolEquiv_adj _ _ _ _).mp hadj
        have hfv := hf ⟨j, hj⟩
        change ω ⟨s(i, j), _⟩ = true at hval
        change ω ⟨s(i, j), _⟩ = false at hfv
        rw [hval] at hfv
        exact Bool.false_ne_true hfv.symm
    by_cases hdeg : (edgeBoolEquiv (Fin n) ω).degree i = 1
    · obtain ⟨k₀, hk₀, hPk₀⟩ := hiff.mp hdeg
      simp only [hdeg, ↓reduceIte, Nat.cast_one]
      rw [Finset.sum_eq_single k₀]
      · rcases hPk₀ with ⟨_, hmem⟩
        rw [dite_eq_left hk₀]
        exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm
      · intro k hk hne
        rw [dite_eq_left hk]
        have hneg : ω ∉ degOneEvent i k hk := fun h ↦ hne (huniq k hk k₀ hk₀ ⟨hk, h⟩ hPk₀)
        rw [Set.indicator_of_notMem hneg]
      · intro hk₀'
        exact absurd hk₀ hk₀'
    · have hex : ¬ ∃ k ∈ S, P k := fun h ↦ hdeg (hiff.mpr h)
      simp only [hdeg, ↓reduceIte, Nat.cast_zero]
      rw [Eq.comm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [dite_eq_left hk]
      have hneg : ω ∉ degOneEvent i k hk := fun h ↦ hex ⟨k, hk, hk, h⟩
      rw [Set.indicator_of_notMem hneg]
  rw [hcard, div_eq_inv_mul, one_div]

/-- Exact conditional expectation of the degree-1 vertex fraction `r_1` given vertex weights `w`
(`\label{r1-first-step}`, eq. `(S25)`):
`𝔼[r_1 | W = w] = (1 / n) ∑_{i ≠ k} p_{ik} exp(-δ_n w_i ∑_{j ≠ i, k} w_j)`. -/
theorem condDegreeOneFraction_eq {n : ℕ} {α : ℝ} {w : Fin n → ℝ} (hw : ∀ x, 0 ≤ w x) :
    ∫ G, @degreeOneFraction n G (Classical.decRel _) ∂(msmConditionalGraphMeasure n α w) =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        msmEdgeProb n α (w i) (w k) *
          Real.exp (-(msmScale n α * w i * ∑ j ∈ (Finset.univ.erase i).erase k, w j)) := by
  let p := pairEdgeProb n α w
  let μ := bernoulliProdMeasure p
  have hm_eq : msmConditionalGraphMeasure n α w = μ.map (edgeBoolMeasurableEquiv (Fin n)) := rfl
  have htop : (SimpleGraph.instMeasurableSpace : MeasurableSpace (SimpleGraph (Fin n))) = ⊤ :=
    SimpleGraph.measurableSpace_simpleGraph_eq_top (Fin n)
  have hmeas_g : Measurable (fun G : SimpleGraph (Fin n) ↦
      @degreeOneFraction n G (Classical.decRel _)) := fun s _ ↦ by
    rw [MeasurableSet, htop]; trivial
  rw [hm_eq, integral_map (edgeBoolMeasurableEquiv (Fin n)).measurable.aemeasurable
    hmeas_g.aestronglyMeasurable]
  let fTerm : Fin n → Fin n → ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) → ℝ := fun i k ω ↦
    if hk : k ∈ Finset.univ.erase i then
      (degOneEvent i k hk).indicator (fun _ ↦ (1 : ℝ)) ω
    else 0
  have hint_ik : ∀ i k : Fin n, Integrable (fTerm i k) μ := by
    intro i k
    dsimp only [fTerm]
    by_cases hk : k ∈ Finset.univ.erase i
    · have hfn : (fun ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool ↦
          if hk' : k ∈ Finset.univ.erase i then
            (degOneEvent i k hk').indicator (fun _ ↦ (1 : ℝ)) ω
          else 0) = (degOneEvent i k hk).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [hk]
      rw [hfn]
      have hm_set : MeasurableSet (degOneEvent i k hk) := by
        rw [measurableSpace_pi_bool_eq_top]; trivial
      exact (integrable_const (1 : ℝ)).indicator hm_set
    · have hfn : (fun ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool ↦
          if hk' : k ∈ Finset.univ.erase i then
            (degOneEvent i k hk').indicator (fun _ ↦ (1 : ℝ)) ω
          else 0) = fun _ ↦ 0 := by
        ext ω; simp [hk]
      rw [hfn]; exact integrable_zero _ _ _
  have hcongr : (fun ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool ↦
      @degreeOneFraction n (edgeBoolMeasurableEquiv (Fin n) ω) (Classical.decRel _)) =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, fTerm i k ω :=
    funext fun ω ↦ degreeOneFraction_edgeBoolEquiv n ω
  rw [hcongr, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint_ik i k]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum (Finset.univ.erase i) fun k _ ↦ hint_ik i k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfn : (fun a ↦ fTerm i k a) = (degOneEvent i k hk).indicator (fun _ ↦ (1 : ℝ)) := by
    ext a; dsimp only [fTerm]; simp [hk]
  rw [hfn]
  have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
  have hm_set : MeasurableSet (degOneEvent i k hk) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hind_one : ∫ a, (degOneEvent i k hk).indicator (fun _ ↦ (1 : ℝ)) a ∂μ =
      μ.real (degOneEvent i k hk) := by
    simpa only [Pi.one_def] using integral_indicator_one hm_set
  rw [hind_one]
  let S_ik : Finset (Fin n) := (Finset.univ.erase i).erase k
  let E : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    S_ik.attach.image fun j ↦
      pairOf (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm
  have he₀ : pairOf hik ∉ E := by
    simp only [E, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro j hj hpair
    have hkj : k = j := pairOf_inj i hik _ hpair.symm
    exact (Finset.ne_of_mem_erase hj) hkj.symm
  have hset : degOneEvent i k hk = {ω | ω (pairOf hik) = true ∧ ∀ e ∈ E, ω e = false} := by
    ext ω
    simp only [degOneEvent, Set.mem_ofPred_eq, Subtype.forall, E, S_ik, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨ht, hf⟩
      refine ⟨ht, fun a ha ⟨j, hj, hpair⟩ ↦ ?_⟩
      rw [← hpair]; exact hf j hj
    · rintro ⟨ht, hf⟩
      exact ⟨ht, fun j hj ↦ hf _ _ ⟨j, hj, rfl⟩⟩
  rw [hset, bernoulliProdMeasure_real_true_and_forall_false p (pairOf hik) E he₀]
  have hp0 : (p (pairOf hik) : ℝ) = msmEdgeProb n α (w i) (w k) := by
    change (pairEdgeProb n α w (pairOf hik) : ℝ) = _
    dsimp only [pairOf]
    exact pairEdgeProb_mk hw hik
  have hinj : Set.InjOn
      (fun j : {j // j ∈ S_ik} ↦
        pairOf (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase j.2)).symm)
      (S_ik.attach : Set {j // j ∈ S_ik}) := fun j₁ _ j₂ _ h ↦
    Subtype.ext (pairOf_inj i _ _ h)
  have hprod_eq : ∏ e ∈ E, (1 - (p e : ℝ)) =
      ∏ j ∈ S_ik.attach,
        if hj : j.1 ∈ S_ik then
          1 - (p (pairOf (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm) : ℝ)
        else 1 := by
    dsimp only [E]
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left j.2]
  rw [hp0, hprod_eq, Finset.prod_attach S_ik
    (fun j ↦ if hj : j ∈ S_ik then
      1 - (p (pairOf (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm) : ℝ) else 1)]
  have hterm : ∀ j ∈ S_ik,
      (if hj : j ∈ S_ik then
        1 - (p (pairOf (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm) : ℝ) else 1) =
        Real.exp (-(msmScale n α * w i * w j)) := by
    intro j hj
    rw [dite_eq_left hj]
    have hij : i ≠ j := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
    change 1 - (pairEdgeProb n α w (pairOf hij) : ℝ) = _
    dsimp only [pairOf]
    rw [pairEdgeProb_mk hw hij, msmEdgeProb_def]
    ring
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-! ### 2. Upper Incomplete Gamma Function and Pareto Laplace Transform -/

/-- Upper incomplete gamma function `Γ(r, a) = ∫_a^∞ t^{r - 1} e^{-t} dt`. -/
noncomputable def upperIncompleteGamma (r a : ℝ) : ℝ :=
  ∫ t in Ioi a, t ^ (r - 1) * Real.exp (-t)

theorem upperIncompleteGamma_def (r a : ℝ) :
    upperIncompleteGamma r a = ∫ t in Ioi a, t ^ (r - 1) * Real.exp (-t) := rfl

private lemma integrableOn_rpow_mul_exp_neg_Ioi_of_neg {p a : ℝ} (hp : p < 0) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-t)) (Ioi a) := by
  refine ((exp_neg_integrableOn_Ioi a zero_lt_one).const_mul (a ^ p)).mono'
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_))
  have ht0 : 0 < t := ha.trans ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)]
  simpa only [one_mul, neg_mul] using
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha ht.le hp.le) (Real.exp_pos _).le

/-- Integration-by-parts identity linking `Γ(-α, a)` to `TauCeti.lowerIncompleteGamma (1 - α) a`
for `0 < α < 1` and `0 < a`:
`Γ(-α, a) = (a^{-α} e^{-a} - (Γ(1 - α) - γ(1 - α, a))) / α`. -/
theorem upperIncompleteGamma_neg_eq {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    upperIncompleteGamma (-α) a =
      (a ^ (-α) * Real.exp (-a) -
        (Real.Gamma (1 - α) - TauCeti.lowerIncompleteGamma (1 - α) a)) / α := by
  let F : ℝ → ℝ := fun t ↦ -(1 / α) * t ^ (-α) * Real.exp (-t)
  let g₁ : ℝ → ℝ := fun t ↦ t ^ (-α - 1) * Real.exp (-t)
  let g₂ : ℝ → ℝ := fun t ↦ (1 / α) * (t ^ (-α) * Real.exp (-t))
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt F (g₁ t + g₂ t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 / α) * x ^ (-α))
        (-(1 / α) * ((-α) * t ^ (-α - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert hd1.mul hd2 using 1
    dsimp only [g₁, g₂]; field_simp [hα0.ne']
  have hibp : ∀ b : ℝ, a ≤ b →
      (∫ t in a..b, t ^ (-α - 1) * Real.exp (-t)) +
        (1 / α) * (∫ t in a..b, t ^ (-α) * Real.exp (-t)) = F b - F a := by
    intro b hab
    have hcont1 : ContinuousOn g₁ (uIcc a b) := by
      rw [uIcc_of_le hab]
      refine fun t ht ↦ ((Real.continuousAt_rpow_const t _
        (Or.inl (ha.trans_le ht.1).ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    have hcont2 : ContinuousOn g₂ (uIcc a b) := by
      rw [uIcc_of_le hab]
      refine fun t ht ↦ (continuousAt_const.mul ((Real.continuousAt_rpow_const t _
        (Or.inl (ha.trans_le ht.1).ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)).continuousWithinAt
    have hint1 : IntervalIntegrable g₁ volume a b := hcont1.intervalIntegrable
    have hint2 : IntervalIntegrable g₂ volume a b := hcont2.intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) (hint1.add hint2)
    rw [uIcc_of_le hab] at ht; exact hderiv t (ha.trans_le ht.1)
  have ht1 : Tendsto (fun b : ℝ ↦ ∫ t in a..b, t ^ (-α - 1) * Real.exp (-t)) atTop
      (𝓝 (upperIncompleteGamma (-α) a)) := by
    rw [upperIncompleteGamma_def]
    exact intervalIntegral_tendsto_integral_Ioi a
      (integrableOn_rpow_mul_exp_neg_Ioi_of_neg (by linarith) ha) tendsto_id
  have ht2 : Tendsto (fun b : ℝ ↦ (1 / α) * ∫ t in a..b, t ^ (-α) * Real.exp (-t)) atTop
      (𝓝 ((1 / α) * ∫ t in Ioi a, t ^ (-α) * Real.exp (-t))) :=
    (intervalIntegral_tendsto_integral_Ioi a
      (integrableOn_rpow_mul_exp_neg_Ioi_of_neg (by linarith) ha) tendsto_id).const_mul (1 / α)
  have htF : Tendsto (fun b : ℝ ↦ F b - F a) atTop (𝓝 (0 - F a)) := by
    have hFb : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun b : ℝ ↦ -(1 / α) * b ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hα0).const_mul (-(1 / α))
      simpa [F] using h1.mul Real.tendsto_exp_neg_atTop_nhds_zero
    exact hFb.sub_const (F a)
  have hev : (fun b : ℝ ↦ (∫ t in a..b, t ^ (-α - 1) * Real.exp (-t)) +
      (1 / α) * (∫ t in a..b, t ^ (-α) * Real.exp (-t))) =ᶠ[atTop] fun b ↦ F b - F a :=
    eventually_atTop.mpr ⟨a, hibp⟩
  have hlim_eq : upperIncompleteGamma (-α) a +
      (1 / α) * ∫ t in Ioi a, t ^ (-α) * Real.exp (-t) = 0 - F a :=
    tendsto_nhds_unique ((ht1.add ht2).congr' hev) htF
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ (-α) * Real.exp (-t)) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith : 0 < 1 - α)).congr_fun
      (fun t _ ↦ by dsimp only; ring_nf) measurableSet_Ioi
  have hsplit : TauCeti.lowerIncompleteGamma (1 - α) a +
      ∫ t in Ioi a, t ^ (-α) * Real.exp (-t) = Real.Gamma (1 - α) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral ha.le, intervalIntegral.integral_of_le ha.le]
    have hsub : (1 - α) - 1 = -α := by ring
    simp_rw [hsub]
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_pos.mono_set Ioc_subset_Ioi_self) (hint_pos.mono_set (Ioi_subset_Ioi ha.le)),
      Ioc_union_Ioi_eq_Ioi ha.le, Real.Gamma_eq_integral (by linarith : 0 < 1 - α)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hsub, mul_comm]
  have htail : ∫ t in Ioi a, t ^ (-α) * Real.exp (-t) =
      Real.Gamma (1 - α) - TauCeti.lowerIncompleteGamma (1 - α) a := by linarith
  rw [htail] at hlim_eq; dsimp only [F] at hlim_eq; field_simp [hα0.ne'] at hlim_eq ⊢; linarith

/-- Exact Laplace transform of the unit-threshold `Pareto(1, α)` density (`\label{MGF-Pareto}`,
eq. `(S23)`): `𝔼[e^{-a W}] = α a^α Γ(-α, a)` for `0 < a`. -/
theorem pareto_laplace_eq_upperIncompleteGamma {α a : ℝ} (ha : 0 < a) :
    ∫ w in Ioi (1 : ℝ), Real.exp (-(a * w)) * paretoPDFReal 1 α w =
      α * a ^ α * upperIncompleteGamma (-α) a := by
  rw [upperIncompleteGamma_def]
  have himg : (fun w : ℝ ↦ a * w) '' Ioi (1 : ℝ) = Ioi a := by
    simpa [mul_one] using image_mul_left_Ioi ha (1 : ℝ)
  have hcov : ∫ t in Ioi a, t ^ (-α - 1) * Real.exp (-t) =
      ∫ w in Ioi (1 : ℝ), |a| • ((a * w) ^ (-α - 1) * Real.exp (-(a * w))) := by
    rw [← himg]
    have hder : ∀ w ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Ioi (1 : ℝ)) w :=
      fun w _ ↦ (hasDerivAt_const_mul a).hasDerivWithinAt
    exact integral_image_eq_integral_abs_deriv_smul (f := fun x : ℝ ↦ a * x) (f' := fun _ ↦ a)
      measurableSet_Ioi hder ((mul_right_injective₀ ha.ne').injOn)
      (fun t : ℝ ↦ t ^ (-α - 1) * Real.exp (-t))
  rw [hcov]
  have hcongr : EqOn (fun w : ℝ ↦ Real.exp (-(a * w)) * paretoPDFReal 1 α w)
      (fun w : ℝ ↦ (α * a ^ α) * (|a| • ((a * w) ^ (-α - 1) * Real.exp (-(a * w)))))
      (Ioi (1 : ℝ)) := by
    intro w hw
    have hw0 : 0 < w := zero_lt_one.trans hw
    have hpdf : paretoPDFReal 1 α w = α * w ^ (-(α + 1)) := by
      rw [paretoPDFReal, ite_eq_left hw.le, one_rpow, mul_one]
    dsimp only
    rw [hpdf, abs_of_pos ha, smul_eq_mul, Real.mul_rpow ha.le hw0.le]
    have hpow_a : a ^ α * (a * a ^ (-α - 1)) = 1 := by
      conv_lhs => rhs; lhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha, ← Real.rpow_add ha]
      have hexp : α + (1 + (-α - 1)) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hexp_w : -(α + 1) = -α - 1 := by ring
    rw [hexp_w]
    calc Real.exp (-(a * w)) * (α * w ^ (-α - 1))
        = (a ^ α * (a * a ^ (-α - 1))) * (Real.exp (-(a * w)) * (α * w ^ (-α - 1))) := by
            rw [hpow_a, one_mul]
      _ = α * a ^ α * (a * (a ^ (-α - 1) * w ^ (-α - 1) * Real.exp (-(a * w)))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-! ### 3. Rescaled Total Weight, Incomplete-Gamma Approximations, and Kernel Bounds -/

/-- Rescaled total vertex weight `S_n = δ_n ∑_{j=1}^n w_j` (`\label{rescaled-total-weight}`,
eq. `(S21)`). -/
noncomputable def rescaledTotalWeight (n : ℕ) (α : ℝ) (w : Fin n → ℝ) : ℝ :=
  msmScale n α * ∑ j : Fin n, w j

theorem rescaledTotalWeight_def (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    rescaledTotalWeight n α w = msmScale n α * ∑ j : Fin n, w j := rfl

/-- Incomplete-gamma approximation `r_0 ≈ α s^α Γ(-α, s)` (`\label{r0-approximation}`,
eq. `(S24)`). -/
noncomputable def r0Approx (α s : ℝ) : ℝ :=
  α * s ^ α * upperIncompleteGamma (-α) s

theorem r0Approx_def (α s : ℝ) :
    r0Approx α s = α * s ^ α * upperIncompleteGamma (-α) s := rfl

/-- Integral representation of `r0Approx α s` as the Pareto Laplace transform at `s > 0`. -/
theorem r0Approx_eq_pareto_laplace {α s : ℝ} (hs : 0 < s) :
    r0Approx α s = ∫ w in Ioi (1 : ℝ), Real.exp (-(s * w)) * paretoPDFReal 1 α w :=
  (pareto_laplace_eq_upperIncompleteGamma hs).symm

/-- Incomplete-gamma approximation to `r_1` (`\label{r1-approximation-rep2}`, eq. `(S33)`):
`α ∑_{k=1}^n [(S_n - y_k^{(n)})^α Γ(-α, S_n - y_k^{(n)}) - S_n^α Γ(-α, S_n)]`. -/
noncomputable def r1Approx (n : ℕ) (α : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n,
    (r0Approx α (rescaledTotalWeight n α w - msmScale n α * w k) -
      r0Approx α (rescaledTotalWeight n α w))

theorem r1Approx_def (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    r1Approx n α w = ∑ k : Fin n,
      (r0Approx α (rescaledTotalWeight n α w - msmScale n α * w k) -
        r0Approx α (rescaledTotalWeight n α w)) := rfl

theorem r1Approx_eq (n : ℕ) (α : ℝ) (w : Fin n → ℝ) :
    r1Approx n α w = α * ∑ k : Fin n,
      ((rescaledTotalWeight n α w - msmScale n α * w k) ^ α *
          upperIncompleteGamma (-α) (rescaledTotalWeight n α w - msmScale n α * w k) -
        (rescaledTotalWeight n α w) ^ α *
          upperIncompleteGamma (-α) (rescaledTotalWeight n α w)) := by
  rw [r1Approx_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [r0Approx_def, r0Approx_def]; ring

lemma measurable_rescaledTotalWeight (n : ℕ) (α : ℝ) :
    Measurable (rescaledTotalWeight n α) := by
  rw [show rescaledTotalWeight n α = fun w ↦ msmScale n α * ∑ j : Fin n, w j from rfl]
  fun_prop

/-- Pareto-Laplace kernel `∫_1^∞ e^{-s u} ρ(u) du` appearing in the limiting isolated-vertex
fraction `r_0` (eq. `(S11)`). -/
noncomputable def r0Kernel (α s : ℝ) : ℝ :=
  ∫ u in Ioi (1 : ℝ), Real.exp (-(s * u)) * paretoPDFReal 1 α u

theorem r0Kernel_def (α s : ℝ) :
    r0Kernel α s = ∫ u in Ioi (1 : ℝ), Real.exp (-(s * u)) * paretoPDFReal 1 α u := rfl

lemma measurable_r0Kernel (α : ℝ) : Measurable (r0Kernel α) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Ioi (1 : ℝ)} :=
    measurableSet_lt measurable_const measurable_snd
  have hF : Measurable fun q : ℝ × ℝ ↦
      (Ioi (1 : ℝ)).indicator (fun u ↦ Real.exp (-(q.1 * u)) * paretoPDFReal 1 α u) q.2 := by
    simp only [indicator_apply]; exact Measurable.ite hS (by fun_prop) measurable_const
  have hm : Measurable fun s : ℝ ↦
      ∫ u, (Ioi (1 : ℝ)).indicator (fun u ↦ Real.exp (-(s * u)) * paretoPDFReal 1 α u) u :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have heq : r0Kernel α = fun s : ℝ ↦
      ∫ u, (Ioi (1 : ℝ)).indicator (fun u ↦ Real.exp (-(s * u)) * paretoPDFReal 1 α u) u := by
    ext s; dsimp only [r0Kernel]; exact (integral_indicator measurableSet_Ioi).symm
  rwa [heq]

lemma one_sub_exp_neg_le_rpow {x q : ℝ} (hx : 0 ≤ x) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    1 - Real.exp (-x) ≤ x ^ q := by
  by_cases hx1 : x ≤ 1
  · have hlin : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    rcases hx.eq_or_lt with rfl | hx0
    · simpa using Real.rpow_nonneg le_rfl q
    · exact hlin.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hq1)
  · push Not at hx1
    exact (by linarith [Real.exp_pos (-x)] : 1 - Real.exp (-x) ≤ 1).trans
      (Real.one_le_rpow hx1.le hq0.le)

lemma exp_neg_sub_exp_neg_le_rpow {a b q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Real.exp (-a) - Real.exp (-b) ≤ (b - a) ^ q := by
  have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hfac]
  calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
      ≤ 1 * (1 - Real.exp (-(b - a))) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
          (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hab))])
    _ = 1 - Real.exp (-(b - a)) := one_mul _
    _ ≤ (b - a) ^ q := one_sub_exp_neg_le_rpow (sub_nonneg.mpr hab) hq0 hq1

lemma r0Kernel_nonneg {α s : ℝ} (hα : 0 < α) : 0 ≤ r0Kernel α s :=
  setIntegral_nonneg measurableSet_Ioi fun u _ ↦
    mul_nonneg (Real.exp_pos _).le (paretoPDFReal_nonneg zero_le_one hα.le u)

lemma r0Kernel_le_one {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) : r0Kernel α s ≤ 1 := by
  calc r0Kernel α s
      ≤ ∫ u in Ioi (1 : ℝ), 1 * paretoPDFReal 1 α u := by
        refine setIntegral_mono_on ?_ ((integrableOn_paretoPDFReal_Ioi hα).const_mul 1)
          measurableSet_Ioi fun u hu ↦ mul_le_mul_of_nonneg_right
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (zero_le_one.trans hu.le))))
            (paretoPDFReal_nonneg zero_le_one hα.le u)
        exact (integrableOn_paretoPDFReal_Ioi hα).bdd_mul (c := 1) (by fun_prop)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg hs (zero_le_one.trans hu.le)))))
    _ = 1 := by simp [integral_paretoPDFReal_Ioi hα]

lemma r0Kernel_sub_le {α s₁ s₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    0 ≤ r0Kernel α s₁ - r0Kernel α s₂ ∧
      r0Kernel α s₁ - r0Kernel α s₂ ≤ 2 * (s₂ - s₁) ^ (α / 4) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hint_pareto : Integrable (fun u : ℝ ↦ u ^ (α / 4)) (paretoMeasure 1 α) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hα0 (α / 4)).mpr
      (by linarith)
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (α / 4) * paretoPDFReal 1 α u) (Ioi (1 : ℝ)) := by
    have h1 := (TauCeti.Probability.integrable_paretoMeasure_iff zero_le_one hα0.le).mp hint_pareto
    refine (h1.integrableOn (s := Ioi 1)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, mul_comm]
  have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₁ * u)) * paretoPDFReal 1 α u)
      (Ioi (1 : ℝ)) :=
    (integrableOn_paretoPDFReal_Ioi hα0).bdd_mul (c := 1) (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs₁ (zero_le_one.trans hu.le)))))
  have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(s₂ * u)) * paretoPDFReal 1 α u)
      (Ioi (1 : ℝ)) :=
    (integrableOn_paretoPDFReal_Ioi hα0).bdd_mul (c := 1) (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (hs₁.trans hs) (zero_le_one.trans hu.le)))))
  rw [r0Kernel, r0Kernel, ← integral_sub hint1 hint2]
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_, ?_⟩
  · have hu0 : 0 ≤ u := zero_le_one.trans hu.le
    have hsub : Real.exp (-(s₁ * u)) * paretoPDFReal 1 α u -
        Real.exp (-(s₂ * u)) * paretoPDFReal 1 α u =
        (Real.exp (-(s₁ * u)) - Real.exp (-(s₂ * u))) * paretoPDFReal 1 α u := by ring
    rw [hsub]
    refine mul_nonneg ?_ (paretoPDFReal_nonneg zero_le_one hα0.le u)
    have hle : Real.exp (-(s₂ * u)) ≤ Real.exp (-(s₁ * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs hu0))
    linarith
  · calc ∫ u in Ioi (1 : ℝ), (Real.exp (-(s₁ * u)) * paretoPDFReal 1 α u -
          Real.exp (-(s₂ * u)) * paretoPDFReal 1 α u)
        ≤ ∫ u in Ioi (1 : ℝ), ((s₂ - s₁) ^ (α / 4)) * (u ^ (α / 4) * paretoPDFReal 1 α u) := by
          refine setIntegral_mono_on (hint1.sub hint2) (hint_u.const_mul _) measurableSet_Ioi
            fun u hu ↦ ?_
          have hu0 : 0 ≤ u := zero_le_one.trans hu.le
          have hsub : Real.exp (-(s₁ * u)) * paretoPDFReal 1 α u -
              Real.exp (-(s₂ * u)) * paretoPDFReal 1 α u =
              (Real.exp (-(s₁ * u)) - Real.exp (-(s₂ * u))) * paretoPDFReal 1 α u := by ring
          have hle1 : Real.exp (-(s₁ * u)) - Real.exp (-(s₂ * u)) ≤ ((s₂ - s₁) * u) ^ (α / 4) := by
            convert exp_neg_sub_exp_neg_le_rpow (mul_nonneg hs₁ hu0)
              (mul_le_mul_of_nonneg_right hs hu0) (by linarith : 0 < α / 4)
              (by linarith : α / 4 ≤ 1) using 2; ring
          rw [hsub]
          calc (Real.exp (-(s₁ * u)) - Real.exp (-(s₂ * u))) * paretoPDFReal 1 α u
              ≤ ((s₂ - s₁) * u) ^ (α / 4) * paretoPDFReal 1 α u :=
                mul_le_mul_of_nonneg_right hle1 (paretoPDFReal_nonneg zero_le_one hα0.le u)
            _ = (s₂ - s₁) ^ (α / 4) * (u ^ (α / 4) * paretoPDFReal 1 α u) := by
                rw [Real.mul_rpow (sub_nonneg.mpr hs) hu0]; ring
      _ = (s₂ - s₁) ^ (α / 4) * ∫ u in Ioi (1 : ℝ), u ^ (α / 4) * paretoPDFReal 1 α u :=
          integral_const_mul _ _
      _ ≤ 2 * (s₂ - s₁) ^ (α / 4) := by
          have hint_val : ∫ u in Ioi (1 : ℝ), u ^ (α / 4) * paretoPDFReal 1 α u ≤ 2 := by
            have hmom := TauCeti.Probability.integral_rpow_paretoMeasure
              zero_lt_one hα0 (by linarith : α / 4 < α)
            rw [TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hα0.le,
              one_rpow, mul_one] at hmom
            have heq : ∫ x : ℝ, paretoPDFReal 1 α x • x ^ (α / 4) =
                ∫ u in Ioi (1 : ℝ), u ^ (α / 4) * paretoPDFReal 1 α u := by
              rw [← integral_indicator measurableSet_Ioi]
              refine integral_congr_ae ?_
              filter_upwards [volume.ae_ne (1 : ℝ)] with u hu1
              by_cases hu : 1 < u
              · simp [hu, smul_eq_mul, mul_comm]
              · have hlt : ¬ 1 ≤ u := fun hle ↦ hu1 (le_antisymm (not_lt.mp hu) hle)
                simp [hu, paretoPDFReal, hlt]
            have hval : α / (α - α / 4) ≤ 2 := by
              have hd : 0 < α - α / 4 := by linarith
              rw [div_le_iff₀ hd]; linarith
            linarith
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hint_val (Real.rpow_nonneg (sub_nonneg.mpr hs) _)

end Papers.arxiv_2603_13159
