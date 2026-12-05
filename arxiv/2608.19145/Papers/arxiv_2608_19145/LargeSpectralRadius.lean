module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Patryk Morawski, Yuval
   Wigderson, "The critical probability for percolation on finite graphs", arXiv:2608.19145,
   https://arxiv.org/abs/2608.19145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19145.ExplorationProcess
public import Papers.arxiv_2608_19145.DeferredIteration
public import Papers.arxiv_2608_19145.SpectralWeights
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large Spectral Radius Regime (`thm:main large lambda`)

This module formalizes Theorem `thm:main large lambda` from Christoph–Morawski–Wigderson
(`arXiv:2608.19145`, `alternative.tex`, Sections 1 and 4.1) under standard Lean axioms, covering
both the supercritical phase (via the deferred-decision iterative exploration process) and the
subcritical phase (via the walk-count weight vector and vertex union bound).

## Main declarations

- `Papers.«arxiv-2608.19145».main_large_lambda_supercritical`: supercritical phase bound
  (`1 - exp(-c K)` lower bound on finding a component of order at least `γ λ(G)`).
- `Papers.«arxiv-2608.19145».main_large_lambda_subcritical_uniform`: subcritical phase bound with
  vertex threshold `N` independent of `K` when `0 < λ(G)`.
- `Papers.«arxiv-2608.19145».main_large_lambda_subcritical`: full subcritical phase bound
  (`o(1)` probability of a component of order at least `L √|V| log|V| / K`).
- `Papers.«arxiv-2608.19145».main_large_lambda`: bundled form of `thm:main large lambda`.
-/

public section

namespace Papers.arxiv_2608_19145

open MeasureTheory ProbabilityTheory unitInterval
open scoped Matrix

/-! ### 1. Induced Subgraph Isomorphisms and Step Eigenvector Selection -/

private lemma adjSpectralRadius_induce_empty_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype ↥((∅ : Finset V)ᶜ : Set V)]
    [DecidableRel (G.induce ((∅ : Finset V)ᶜ : Set V)).Adj] :
    (G.induce ((∅ : Finset V)ᶜ : Set V)).adjSpectralRadius = G.adjSpectralRadius := by
  let e : G.induce ((∅ : Finset V)ᶜ : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.adjSpectralRadius_eq

private lemma adjSpectralRadius_induce_union_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S C : Finset V)
    [Fintype ↥(Sᶜ : Set V)]
    [Fintype ↥((Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C) :
      Finset ↥(Sᶜ : Set V))ᶜ : Set ↥(Sᶜ : Set V))]
    [DecidableRel ((G.induce (Sᶜ : Set V)).induce
      ((Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C) :
        Finset ↥(Sᶜ : Set V))ᶜ : Set ↥(Sᶜ : Set V))).Adj]
    [Fintype ↥((S ∪ C : Finset V)ᶜ : Set V)]
    [DecidableRel (G.induce ((S ∪ C : Finset V)ᶜ : Set V)).Adj] :
    ((G.induce (Sᶜ : Set V)).induce
        ((Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C) :
          Finset ↥(Sᶜ : Set V))ᶜ : Set ↥(Sᶜ : Set V))).adjSpectralRadius =
      (G.induce ((S ∪ C : Finset V)ᶜ : Set V)).adjSpectralRadius := by
  let Csub : Finset ↥(Sᶜ : Set V) :=
    Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C)
  let e : (G.induce (Sᶜ : Set V)).induce (Csubᶜ : Set ↥(Sᶜ : Set V)) ≃g
      G.induce ((S ∪ C : Finset V)ᶜ : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, by
        intro hmem
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with hxS | hxC
        · exact x.1.2 hxS
        · exact x.2 (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC⟩))⟩
      invFun := fun y ↦
        ⟨⟨y.1, fun hyS ↦ y.2 (Finset.mem_coe.mpr (Finset.mem_union_left C hyS))⟩, by
          intro hyC
          have hyC' : y.1 ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hyC)).2
          exact y.2 (Finset.mem_coe.mpr (Finset.mem_union_right S hyC'))⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  exact e.adjSpectralRadius_eq

private noncomputable def stepEigvec {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (hS : Nonempty ↥(Sᶜ : Set V)) : ↥(Sᶜ : Set V) → ℝ :=
  Classical.choose
    (exists_linf_unit_nonneg_eigenvector_adjSpectralRadius (G.induce (Sᶜ : Set V)))

private noncomputable def stepVertex {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (hS : Nonempty ↥(Sᶜ : Set V)) : ↥(Sᶜ : Set V) :=
  Classical.choose
    (Classical.choose_spec
      (exists_linf_unit_nonneg_eigenvector_adjSpectralRadius (G.induce (Sᶜ : Set V)))).2.2

private lemma stepEigvec_mem_Icc {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (hS : Nonempty ↥(Sᶜ : Set V)) (x : ↥(Sᶜ : Set V)) :
    stepEigvec G S hS x ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec
    (exists_linf_unit_nonneg_eigenvector_adjSpectralRadius (G.induce (Sᶜ : Set V)))).1 x

private lemma stepEigvec_mulVec {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (hS : Nonempty ↥(Sᶜ : Set V)) :
    (G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ stepEigvec G S hS =
      (G.induce (Sᶜ : Set V)).adjSpectralRadius • stepEigvec G S hS :=
  (Classical.choose_spec
    (exists_linf_unit_nonneg_eigenvector_adjSpectralRadius (G.induce (Sᶜ : Set V)))).2.1

private lemma stepEigvec_vertex_eq_one {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (hS : Nonempty ↥(Sᶜ : Set V)) :
    stepEigvec G S hS (stepVertex G S hS) = 1 :=
  Classical.choose_spec
    (Classical.choose_spec
      (exists_linf_unit_nonneg_eigenvector_adjSpectralRadius (G.induce (Sᶜ : Set V)))).2.2

private lemma nonempty_compl_of_sdiff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : (Finset.univ \ S).Nonempty) : Nonempty ↥(Sᶜ : Set V) :=
  let ⟨a, ha⟩ := hS
  ⟨⟨a, (Finset.mem_sdiff.mp ha).2⟩⟩

/-! ### 2. Supercritical Phase (`thm:main large lambda`, Part I) -/

private lemma supercritical_large_K_exp_bound {ε' K : ℝ} (hε0 : 0 < ε') (hε1 : ε' ≤ 1)
    (hK0 : 331776 / (ε' ^ 4 * Real.sqrt ε') ≤ K) :
    let T := Nat.floor (Real.sqrt ε' * K / 8)
    Real.exp (-ε' ^ 2 / 72) ^ T + (T : ℝ) * Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576) ≤
      Real.exp (-(ε' ^ 2 * Real.sqrt ε' / 2304) * K) := by
  intro T
  have hsq_pos : 0 < Real.sqrt ε' := Real.sqrt_pos.mpr hε0
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (pow_pos hε0 4) hsq_pos)) hK0
  have hsqK_ge : 16 ≤ Real.sqrt ε' * K := by
    have hmul := mul_le_mul_of_nonneg_left hK0 hsq_pos.le
    have hid : Real.sqrt ε' * (331776 / (ε' ^ 4 * Real.sqrt ε')) = 331776 / ε' ^ 4 := by
      field_simp
    have hpow : ε' ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hdiv : (331776 : ℝ) ≤ 331776 / ε' ^ 4 :=
      (le_div_iff₀ (pow_pos hε0 4)).mpr (by linarith)
    linarith
  have hT_le : (T : ℝ) ≤ Real.sqrt ε' * K / 8 :=
    Nat.floor_le (by positivity)
  have hT_ge : Real.sqrt ε' * K / 16 ≤ (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt ε' * K / 8)
    change Real.sqrt ε' * K / 8 < (T : ℝ) + 1 at hlt
    linarith
  let u : ℝ := ε' ^ 2 * Real.sqrt ε' * K / 1152
  have hu_pos : 0 < u := by positivity
  have halpha : Real.exp (-ε' ^ 2 / 72) ^ T ≤ Real.exp (-u) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hmul : (Real.sqrt ε' * K / 16) * (ε' ^ 2 / 72) ≤ (T : ℝ) * (ε' ^ 2 / 72) :=
      mul_le_mul_of_nonneg_right hT_ge (by positivity)
    have hid : (Real.sqrt ε' * K / 16) * (ε' ^ 2 / 72) = u := by
      dsimp only [u]; ring
    linarith
  have hT_exp : (T : ℝ) * Real.exp (-u) ≤ 144 / ε' ^ 2 := by
    have hexp_ge : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hinv_le : Real.exp (-u) ≤ u⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos u) hu_pos).mpr hexp_ge
    have h1 : (T : ℝ) * Real.exp (-u) ≤ (T : ℝ) / u := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg T)
    have h2 : (T : ℝ) / u ≤ (Real.sqrt ε' * K / 8) / u :=
      div_le_div_of_nonneg_right hT_le hu_pos.le
    have hid : (Real.sqrt ε' * K / 8) / u = 144 / ε' ^ 2 := by
      dsimp only [u]
      have hε_ne : ε' ≠ 0 := hε0.ne'
      have hsq_ne : Real.sqrt ε' ≠ 0 := hsq_pos.ne'
      have hK_ne : K ≠ 0 := hK_pos.ne'
      field_simp
      ring
    linarith
  have hbeta :
      (T : ℝ) * Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576) ≤ (144 / ε' ^ 2) * Real.exp (-u) := by
    have heq : -ε' ^ 2 * Real.sqrt ε' * K / 576 = -u + -u := by dsimp only [u]; ring
    rw [heq, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hT_exp (Real.exp_pos (-u)).le
  have hsum :
      Real.exp (-ε' ^ 2 / 72) ^ T + (T : ℝ) * Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576) ≤
        (1 + 144 / ε' ^ 2) * Real.exp (-u) := by
    linarith
  have h144 : 144 / ε' ^ 2 ≤ u / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hK0 (show (0 : ℝ) ≤ ε' ^ 2 * Real.sqrt ε' / 2304 by
      positivity)
    have hid1 : (ε' ^ 2 * Real.sqrt ε' / 2304) * (331776 / (ε' ^ 4 * Real.sqrt ε')) =
        144 / ε' ^ 2 := by
      have hε_ne : ε' ≠ 0 := hε0.ne'
      have hsq_ne : Real.sqrt ε' ≠ 0 := hsq_pos.ne'
      field_simp
      ring
    have hid2 : (ε' ^ 2 * Real.sqrt ε' / 2304) * K = u / 2 := by dsimp only [u]; ring
    linarith
  have hpre : 1 + 144 / ε' ^ 2 ≤ Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  have hprod : (1 + 144 / ε' ^ 2) * Real.exp (-u) ≤ Real.exp (-u / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hpre (Real.exp_pos (-u)).le
    rw [← Real.exp_add] at hmul
    rwa [show u / 2 + -u = -u / 2 by ring] at hmul
  have hc_eq : -u / 2 = -(ε' ^ 2 * Real.sqrt ε' / 2304) * K := by dsimp only [u]; ring
  exact hsum.trans (hprod.trans (hc_eq ▸ le_rfl))

private lemma supercritical_small_K {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ε' K₀ K c γ : ℝ}
    (hε0 : 0 < ε') (hε1 : ε' ≤ 1) (hε' : ε' ≤ ε) (hK : 0 < K) (hK0 : 0 < K₀) (hKK0 : K ≤ K₀)
    (hc_le : c ≤ ε' ^ 2 / (72 * K₀)) (hγ : γ = (ε' / 2) / 6 / 2)
    (hlam_pos : 0 < G.adjSpectralRadius)
    {p : unitInterval} (hp : (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ)) :
    1 - Real.exp (-c * K) ≤ (G.bondMeasure p).real
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
        γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} := by
  classical
  obtain ⟨w, hw_icc, heig, ⟨v, hv⟩⟩ := exists_linf_unit_nonneg_eigenvector_adjSpectralRadius G
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw_icc x).1
  have hneig : ∀ x, G.adjSpectralRadius * w x ≤ ∑ y ∈ G.neighborFinset x, w y := fun x ↦
    (neighbor_sum_eq_of_adjMatrix_mulVec G heig x).ge
  have hp' : (1 + ε' / 2) / G.adjSpectralRadius ≤ (p : ℝ) := by
    have hnum : 1 + ε' / 2 ≤ 1 + ε := by linarith
    exact (div_le_div_of_nonneg_right hnum hlam_pos.le).trans hp
  have htail := supercritical_cluster_weight_tail G (by positivity : 0 < ε' / 2)
    (by linarith) hlam_pos hw_icc hp' hneig v 1
  let E : Set (G.edgeSet → Bool) :=
    {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
      γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)}
  have hsub : Eᶜ ⊆
      {ω | ((clusterFinset G ω v).card : ℝ) ≤ ((ε' / 2) / 6) * G.adjSpectralRadius ∧
        1 ≤ weightSum w (clusterFinset G ω v)} := by
    intro ω hω
    have hno : ∀ C : (G.bondOpenGraph ω).ConnectedComponent,
        (C.supp.ncard : ℝ) < γ * G.adjSpectralRadius := by
      intro C
      by_contra hle
      push Not at hle
      exact hω ⟨C, hle⟩
    refine ⟨?_, ?_⟩
    · have hC := hno ((G.bondOpenGraph ω).connectedComponentMk v)
      rw [cluster_eq_ncard G ω v] at hC
      have hγ_nn : 0 ≤ γ := by rw [hγ]; positivity
      have hhalf : γ * G.adjSpectralRadius ≤ ((ε' / 2) / 6) * G.adjSpectralRadius := by
        rw [hγ]; nlinarith [hlam_pos.le]
      exact hC.le.trans hhalf
    · have hmem : v ∈ clusterFinset G ω v := self_mem_clusterFinset G ω v
      have hle := le_weightSum_of_mem (fun x _ ↦ hw_nn x) hmem
      linarith
  have hmE : MeasurableSet E := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hcompl : (G.bondMeasure p).real Eᶜ = 1 - (G.bondMeasure p).real E := by
    rw [measureReal_compl hmE]
    simp
  have hprob_le : 1 - (G.bondMeasure p).real E ≤ Real.exp (-(ε' / 2) ^ 2 * 1 / 18) :=
    hcompl ▸ (measureReal_mono hsub).trans htail
  have hexp_le : Real.exp (-(ε' / 2) ^ 2 * 1 / 18) ≤ Real.exp (-c * K) := by
    rw [Real.exp_le_exp]
    have h1 : c * K ≤ (ε' ^ 2 / (72 * K₀)) * K := mul_le_mul_of_nonneg_right hc_le hK.le
    have h2 : (ε' ^ 2 / (72 * K₀)) * K ≤ (ε' ^ 2 / (72 * K₀)) * K₀ :=
      mul_le_mul_of_nonneg_left hKK0 (by positivity)
    have hid : (ε' ^ 2 / (72 * K₀)) * K₀ = ε' ^ 2 / 72 := by field_simp [hK0.ne']
    have hlt : -(ε' / 2) ^ 2 * 1 / 18 = -(ε' ^ 2 / 72) := by ring
    linarith
  linarith

private lemma supercritical_large_K {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε ε' K c γ : ℝ}
    (hε0 : 0 < ε') (hε1 : ε' ≤ 1) (hε' : ε' ≤ ε)
    (hK0 : 331776 / (ε' ^ 4 * Real.sqrt ε') ≤ K)
    (hc_le : c ≤ ε' ^ 2 * Real.sqrt ε' / 2304) (hγ : γ = (ε' / 2) / 6 / 2)
    (hlam_pos : 0 < G.adjSpectralRadius)
    (hlamK : K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius)
    {p : unitInterval} (hp : (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ)) :
    1 - Real.exp (-c * K) ≤ (G.bondMeasure p).real
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
        γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} := by
  classical
  have hsq_pos : 0 < Real.sqrt ε' := Real.sqrt_pos.mpr hε0
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (pow_pos hε0 4) hsq_pos)) hK0
  let T : ℕ := Nat.floor (Real.sqrt ε' * K / 8)
  have hT_le : (T : ℝ) ≤ Real.sqrt ε' * K / 8 := Nat.floor_le (by positivity)
  have hsq_le_one : Real.sqrt ε' ≤ 1 := by
    calc Real.sqrt ε' ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hK_ge_16 : 16 * Real.sqrt ε' ≤ K := by
    have hpow : ε' ^ 4 * Real.sqrt ε' ≤ 1 :=
      (mul_le_mul (pow_le_one₀ hε0.le hε1) hsq_le_one hsq_pos.le zero_le_one).trans_eq (one_mul 1)
    have hK_big : (331776 : ℝ) ≤ K := by
      have : (331776 : ℝ) ≤ 331776 / (ε' ^ 4 * Real.sqrt ε') :=
        (le_div_iff₀ (mul_pos (pow_pos hε0 4) hsq_pos)).mpr (by linarith)
      exact this.trans hK0
    linarith
  let hvPick_def :
      ∀ S : Finset V, (Finset.univ \ S).Nonempty → ↥(Sᶜ : Set V) :=
    fun S hS ↦ stepVertex G S (nonempty_compl_of_sdiff hS)
  let vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V :=
    fun S hS ↦ (hvPick_def S hS).1
  have hvPick : ∀ S hS, vPick S hS ∈ Finset.univ \ S := fun S hS ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hvPick_def S hS).2⟩
  let wExt : Finset V → V → ℝ := fun S x ↦
    if hS : Nonempty ↥(Sᶜ : Set V) then
      if hx : x ∉ S then stepEigvec G S hS ⟨x, hx⟩ else 0
    else 0
  let winPred : Finset V → Finset V → Prop :=
    fun _ C ↦ γ * G.adjSpectralRadius ≤ (C.card : ℝ)
  let failPred : Finset V → Finset V → Prop :=
    fun S C ↦ Real.sqrt ε' * K / 8 ≤ weightSum (wExt S) C
  let Inv : ℕ → Finset V → Prop := fun t S ↦
    (1 - (t : ℝ) * Real.sqrt ε' / K) * G.adjSpectralRadius ≤
      (G.induce (Sᶜ : Set V)).adjSpectralRadius
  have hwExt_eq : ∀ (S : Finset V) (hS : Nonempty ↥(Sᶜ : Set V)) (C : Finset V),
      weightSum (wExt S) C =
        weightSum (stepEigvec G S hS) (Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C)) := by
    intro S hS C
    let Csub : Finset ↥(Sᶜ : Set V) := Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C)
    rw [weightSum_def, weightSum_def]
    rw [← Finset.sum_filter_add_sum_filter_not C (fun x ↦ x ∉ S)]
    have hzero : ∑ x ∈ C with ¬ x ∉ S, wExt S x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxS : ¬ x ∉ S := (Finset.mem_filter.mp hx).2
      dsimp only [wExt]
      rw [dite_eq_left hS, dite_eq_right hxS]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · intro z hz
      exact ⟨z.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, z.2⟩, Subtype.ext rfl⟩
    · intro x hx
      have hxS : x ∉ S := (Finset.mem_filter.mp hx).2
      dsimp only [wExt]
      rw [dite_eq_left hS, dite_eq_left hxS]
  have hwExt_image :
      ∀ (S : Finset V) (hS : Nonempty ↥(Sᶜ : Set V)) (Csub : Finset ↥(Sᶜ : Set V)),
        weightSum (wExt S) (Csub.image Subtype.val) = weightSum (stepEigvec G S hS) Csub := by
    intro S hS Csub
    rw [weightSum_def, weightSum_def, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz : z.1 ∉ S := z.2
    dsimp only [wExt]
    rw [dite_eq_left hS, dite_eq_left hz]
  have hInv_half : ∀ {t : ℕ} {S : Finset V}, t ≤ T → Inv t S →
      (1 - ε' / 8) * G.adjSpectralRadius ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius ∧
      (1 / 2) * G.adjSpectralRadius ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
    intro t S ht hIS
    have ht_le : (t : ℝ) ≤ Real.sqrt ε' * K / 8 := (Nat.cast_le.mpr ht).trans hT_le
    have hfrac_le : (t : ℝ) * Real.sqrt ε' / K ≤ ε' / 8 := by
      have h1 : (t : ℝ) * Real.sqrt ε' / K ≤ (Real.sqrt ε' * K / 8) * Real.sqrt ε' / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hsq_pos.le) hK_pos.le
      have hid : (Real.sqrt ε' * K / 8) * Real.sqrt ε' / K = ε' / 8 := by
        calc (Real.sqrt ε' * K / 8) * Real.sqrt ε' / K
            = (Real.sqrt ε' * Real.sqrt ε') / 8 * (K / K) := by ring
          _ = ε' / 8 * 1 := by rw [Real.mul_self_sqrt hε0.le, div_self hK_pos.ne']
          _ = ε' / 8 := mul_one _
      linarith
    have h1 : 1 - ε' / 8 ≤ 1 - (t : ℝ) * Real.sqrt ε' / K := by linarith
    have h2 : 1 / 2 ≤ 1 - ε' / 8 := by linarith
    have hm1 : (1 - ε' / 8) * G.adjSpectralRadius ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
      (mul_le_mul_of_nonneg_right h1 hlam_pos.le).trans hIS
    have hm2 : (1 / 2) * G.adjSpectralRadius ≤ (1 - ε' / 8) * G.adjSpectralRadius :=
      mul_le_mul_of_nonneg_right h2 hlam_pos.le
    exact ⟨hm1, hm2.trans hm1⟩
  have hI_init : Inv 0 ∅ := by
    dsimp only [Inv]
    rw [Nat.cast_zero, zero_mul, zero_div, sub_zero, one_mul, adjSpectralRadius_induce_empty_eq]
  have hI_nonempty : ∀ t ≤ T, ∀ S, Inv t S → (Finset.univ \ S).Nonempty := by
    intro t ht S hIS
    have hhalf := (hInv_half ht hIS).2
    have hpos : 0 < (G.induce (Sᶜ : Set V)).adjSpectralRadius := by linarith
    by_contra hne
    have hEmp : IsEmpty ↥(Sᶜ : Set V) := ⟨fun x ↦ hne ⟨x.1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, x.2⟩⟩⟩
    rw [SimpleGraph.adjSpectralRadius_isEmpty] at hpos
    exact lt_irrefl 0 hpos
  have hI_step : ∀ t < T, ∀ S C, Inv t S → ¬ winPred S C → ¬ failPred S C →
      Inv (t + 1) (S ∪ C) := by
    intro t ht S C hIS _ hnf
    have hS : (Finset.univ \ S).Nonempty := hI_nonempty t ht.le S hIS
    have hne : Nonempty ↥(Sᶜ : Set V) := nonempty_compl_of_sdiff hS
    have hhalf := (hInv_half ht.le hIS).2
    let Csub : Finset ↥(Sᶜ : Set V) := Finset.univ.filter (fun z : ↥(Sᶜ : Set V) ↦ z.1 ∈ C)
    have hmax_le : ((G.induce (Sᶜ : Set V)).maxDegree : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (maxDegree_induce_compl_le G S)
    have hlamK_sub : (K / 2) * Real.sqrt ((G.induce (Sᶜ : Set V)).maxDegree : ℝ) ≤
        (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
      have hsq : Real.sqrt ((G.induce (Sᶜ : Set V)).maxDegree : ℝ) ≤
          Real.sqrt (G.maxDegree : ℝ) :=
        Real.sqrt_le_sqrt hmax_le
      calc (K / 2) * Real.sqrt ((G.induce (Sᶜ : Set V)).maxDegree : ℝ)
          ≤ (K / 2) * Real.sqrt (G.maxDegree : ℝ) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (1 / 2) * (K * Real.sqrt (G.maxDegree : ℝ)) := by ring
        _ ≤ (1 / 2) * G.adjSpectralRadius :=
            mul_le_mul_of_nonneg_left hlamK (by positivity)
        _ ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius := hhalf
    have hstab := adjSpectralRadius_induce_compl_ge (G.induce (Sᶜ : Set V))
      (stepEigvec_mem_Icc G S hne) (stepEigvec_mulVec G S hne)
      ⟨stepVertex G S hne, stepEigvec_vertex_eq_one G S hne⟩
      (by positivity : 0 < K / 2) hlamK_sub Csub
    have hw_lt : weightSum (stepEigvec G S hne) Csub < Real.sqrt ε' * K / 8 := by
      rw [← hwExt_eq S hne C]
      exact lt_of_not_ge hnf
    have hcoef_step :
        1 - Real.sqrt ε' / K ≤ 1 - 2 * weightSum (stepEigvec G S hne) Csub / (K / 2) ^ 2 := by
      have hdiv : 2 * weightSum (stepEigvec G S hne) Csub / (K / 2) ^ 2 ≤
          2 * (Real.sqrt ε' * K / 8) / (K / 2) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hid : 2 * (Real.sqrt ε' * K / 8) / (K / 2) ^ 2 = Real.sqrt ε' / K := by
        field_simp [hK_pos.ne']
        ring
      linarith
    have h1a_nn : 0 ≤ 1 - Real.sqrt ε' / K := by
      have hfrac : Real.sqrt ε' / K ≤ 1 / 16 := (div_le_div_iff₀ hK_pos (by norm_num)).mpr
        (by linarith)
      linarith
    have hsub_nn : 0 ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
      SimpleGraph.adjSpectralRadius_nonneg _
    have hprod_ge : (1 - ((t + 1 : ℕ) : ℝ) * Real.sqrt ε' / K) * G.adjSpectralRadius ≤
        (1 - Real.sqrt ε' / K) * ((1 - (t : ℝ) * Real.sqrt ε' / K) * G.adjSpectralRadius) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hid : (1 - Real.sqrt ε' / K) * (1 - (t : ℝ) * Real.sqrt ε' / K) -
          (1 - ((t : ℝ) + 1) * Real.sqrt ε' / K) = (t : ℝ) * (Real.sqrt ε' / K) ^ 2 := by
        ring
      have hsq_nn : 0 ≤ (t : ℝ) * (Real.sqrt ε' / K) ^ 2 := by positivity
      have hcoeff : 1 - ((t : ℝ) + 1) * Real.sqrt ε' / K ≤
          (1 - Real.sqrt ε' / K) * (1 - (t : ℝ) * Real.sqrt ε' / K) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hlam_pos.le
      linarith
    calc (1 - ((t + 1 : ℕ) : ℝ) * Real.sqrt ε' / K) * G.adjSpectralRadius
        ≤ (1 - Real.sqrt ε' / K) * ((1 - (t : ℝ) * Real.sqrt ε' / K) * G.adjSpectralRadius) :=
          hprod_ge
      _ ≤ (1 - Real.sqrt ε' / K) * (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
          mul_le_mul_of_nonneg_left hIS h1a_nn
      _ ≤ (1 - 2 * weightSum (stepEigvec G S hne) Csub / (K / 2) ^ 2) *
            (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
          mul_le_mul_of_nonneg_right hcoef_step hsub_nn
      _ ≤ ((G.induce (Sᶜ : Set V)).induce (Csubᶜ : Set ↥(Sᶜ : Set V))).adjSpectralRadius :=
          hstab
      _ = (G.induce ((S ∪ C : Finset V)ᶜ : Set V)).adjSpectralRadius :=
          adjSpectralRadius_induce_union_eq G S C
  have hsub_cond : ∀ t (ht : t < T) S (hIS : Inv t S),
      let hS := hI_nonempty t ht.le S hIS
      let hne := nonempty_compl_of_sdiff hS
      let lamSub := (G.induce (Sᶜ : Set V)).adjSpectralRadius
      0 < lamSub ∧ (1 + ε' / 2) / lamSub ≤ (p : ℝ) ∧
        (1 / 2) * G.adjSpectralRadius ≤ lamSub := by
    intro t ht S hIS
    obtain ⟨h8, hhalf⟩ := hInv_half ht.le hIS
    have hpos : 0 < (G.induce (Sᶜ : Set V)).adjSpectralRadius := by linarith
    have h18_pos : 0 < 1 - ε' / 8 := by linarith
    have hp_sub : (1 + ε' / 2) / (G.induce (Sᶜ : Set V)).adjSpectralRadius ≤ (p : ℝ) := by
      have h1 : (1 + ε' / 2) / (G.induce (Sᶜ : Set V)).adjSpectralRadius ≤
          (1 + ε' / 2) / ((1 - ε' / 8) * G.adjSpectralRadius) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h18_pos hlam_pos) h8
      have hpoly : 1 + ε' / 2 ≤ (1 + ε') * (1 - ε' / 8) := by
        have hdiff : (1 + ε') * (1 - ε' / 8) - (1 + ε' / 2) = ε' * (3 - ε') / 8 := by ring
        have hnn : 0 ≤ ε' * (3 - ε') / 8 :=
          div_nonneg (mul_nonneg hε0.le (by linarith)) (by norm_num)
        linarith
      have h2 : (1 + ε' / 2) / ((1 - ε' / 8) * G.adjSpectralRadius) ≤
          ((1 + ε') * (1 - ε' / 8)) / ((1 - ε' / 8) * G.adjSpectralRadius) :=
        div_le_div_of_nonneg_right hpoly (mul_pos h18_pos hlam_pos).le
      have hcancel : ((1 + ε') * (1 - ε' / 8)) / ((1 - ε' / 8) * G.adjSpectralRadius) =
          (1 + ε') / G.adjSpectralRadius := by
        have h18_ne : 1 - ε' / 8 ≠ 0 := h18_pos.ne'
        have hlam_ne : G.adjSpectralRadius ≠ 0 := hlam_pos.ne'
        field_simp
        exact div_self (by linarith)
      have h3 : (1 + ε') / G.adjSpectralRadius ≤ (1 + ε) / G.adjSpectralRadius :=
        div_le_div_of_nonneg_right (by linarith) hlam_pos.le
      linarith
    exact ⟨hpos, hp_sub, hhalf⟩
  have hwin_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p).real
        {η | ¬ winPred S
          ((clusterFinset (G.induce (Sᶜ : Set V)) η
            ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
              (Finset.mem_sdiff.mp
                (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
            Subtype.val)} ≤ Real.exp (-ε' ^ 2 / 72) := by
    intro t ht S hIS
    obtain ⟨hlamSub_pos, hpSub, hhalf⟩ := hsub_cond t ht S hIS
    let hS := hI_nonempty t (Nat.le_of_lt ht) S hIS
    let hne := nonempty_compl_of_sdiff hS
    let w := stepEigvec G S hne
    let vSub : ↥(Sᶜ : Set V) := ⟨vPick S hS, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩
    have hvSub_eq : vSub = stepVertex G S hne := Subtype.ext rfl
    have htail := supercritical_cluster_weight_tail (G.induce (Sᶜ : Set V))
      (by positivity : 0 < ε' / 2) (by linarith) hlamSub_pos
      (stepEigvec_mem_Icc G S hne) hpSub
      (fun x ↦ (neighbor_sum_eq_of_adjMatrix_mulVec (G.induce (Sᶜ : Set V))
        (stepEigvec_mulVec G S hne) x).ge) vSub 1
    have hsub :
        {η | ¬ winPred S
          ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val)} ⊆
        {η | ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).card : ℝ) ≤
            ((ε' / 2) / 6) * (G.induce (Sᶜ : Set V)).adjSpectralRadius ∧
          1 ≤ weightSum w (clusterFinset (G.induce (Sᶜ : Set V)) η vSub)} := by
      intro η hη
      dsimp only [Set.mem_ofPred_eq, winPred] at hη ⊢
      push Not at hη
      refine ⟨?_, ?_⟩
      · have hcard : (clusterFinset (G.induce (Sᶜ : Set V)) η vSub).card =
            ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        rw [hcard]
        have hγ_le : γ * G.adjSpectralRadius ≤
            ((ε' / 2) / 6) * (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
          rw [hγ]
          nlinarith [hhalf]
        exact hη.le.trans hγ_le
      · have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (stepEigvec_mem_Icc G S hne x).1
        have hmem := self_mem_clusterFinset (G.induce (Sᶜ : Set V)) η vSub
        have h1 := le_weightSum_of_mem (fun x _ ↦ hw_nn x) hmem
        have hv1 : w vSub = 1 := by rw [hvSub_eq]; exact stepEigvec_vertex_eq_one G S hne
        linarith
    have hexp : Real.exp (-(ε' / 2) ^ 2 * 1 / 18) = Real.exp (-ε' ^ 2 / 72) := by
      congr 1; ring
    exact (measureReal_mono hsub).trans (htail.trans_eq hexp)
  have hfail_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p).real
        {η | ¬ winPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η
              ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
                (Finset.mem_sdiff.mp
                  (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
              Subtype.val) ∧
          failPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η
              ⟨vPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS),
                (Finset.mem_sdiff.mp
                  (hvPick S (hI_nonempty t (Nat.le_of_lt ht) S hIS))).2⟩).image
              Subtype.val)} ≤ Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576) := by
    intro t ht S hIS
    obtain ⟨hlamSub_pos, hpSub, hhalf⟩ := hsub_cond t ht S hIS
    let hS := hI_nonempty t (Nat.le_of_lt ht) S hIS
    let hne := nonempty_compl_of_sdiff hS
    let w := stepEigvec G S hne
    let vSub : ↥(Sᶜ : Set V) := ⟨vPick S hS, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩
    have htail := supercritical_cluster_weight_tail (G.induce (Sᶜ : Set V))
      (by positivity : 0 < ε' / 2) (by linarith) hlamSub_pos
      (stepEigvec_mem_Icc G S hne) hpSub
      (fun x ↦ (neighbor_sum_eq_of_adjMatrix_mulVec (G.induce (Sᶜ : Set V))
        (stepEigvec_mulVec G S hne) x).ge) vSub (Real.sqrt ε' * K / 8)
    have hsub :
        {η | ¬ winPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val) ∧
          failPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val)} ⊆
        {η | ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).card : ℝ) ≤
            ((ε' / 2) / 6) * (G.induce (Sᶜ : Set V)).adjSpectralRadius ∧
          Real.sqrt ε' * K / 8 ≤ weightSum w (clusterFinset (G.induce (Sᶜ : Set V)) η vSub)} := by
      intro η ⟨hηw, hηf⟩
      dsimp only [Set.mem_ofPred_eq, winPred, failPred] at hηw hηf ⊢
      push Not at hηw
      refine ⟨?_, ?_⟩
      · have hcard : (clusterFinset (G.induce (Sᶜ : Set V)) η vSub).card =
            ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        rw [hcard]
        have hγ_le : γ * G.adjSpectralRadius ≤
            ((ε' / 2) / 6) * (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
          rw [hγ]
          nlinarith [hhalf]
        exact hηw.le.trans hγ_le
      · rw [← hwExt_image S hne]
        exact hηf
    have hexp : Real.exp (-(ε' / 2) ^ 2 * (Real.sqrt ε' * K / 8) / 18) =
        Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576) := by
      congr 1; ring
    exact (measureReal_mono hsub).trans (htail.trans_eq hexp)
  have hiter := iterRun_nowin_measureReal_le G p vPick hvPick winPred failPred T
    (Real.exp (-ε' ^ 2 / 72)) (Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576))
    (Real.exp_pos _).le (Real.exp_pos _).le Inv hI_init hI_nonempty hI_step hwin_prob hfail_prob
  have hno_giant := no_giant_subset_iterRun_nowin G vPick winPred failPred
    (fun C ↦ γ * G.adjSpectralRadius ≤ (C.card : ℝ)) (fun _ _ h ↦ h) T
  let E : Set (G.edgeSet → Bool) :=
    {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
      γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)}
  have hsub_compl : Eᶜ ⊆ {ω | (iterRun G vPick winPred failPred ω T).nowin = true} := by
    intro ω hω
    refine hno_giant (fun C hC ↦ ?_)
    rw [← Set.ncard_eq_toFinset_card] at hC
    exact hω ⟨C, hC⟩
  have hmE : MeasurableSet E := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hcompl : (G.bondMeasure p).real Eᶜ = 1 - (G.bondMeasure p).real E := by
    rw [measureReal_compl hmE]
    simp
  have hbound :
      Real.exp (-ε' ^ 2 / 72) ^ T + (T : ℝ) * Real.exp (-ε' ^ 2 * Real.sqrt ε' * K / 576) ≤
        Real.exp (-c * K) := by
    have hraw := supercritical_large_K_exp_bound hε0 hε1 hK0
    dsimp only at hraw
    have hcK : -(ε' ^ 2 * Real.sqrt ε' / 2304) * K ≤ -c * K := by
      have hmul := mul_le_mul_of_nonneg_right hc_le hK_pos.le
      linarith
    exact hraw.trans (Real.exp_le_exp.mpr hcK)
  have hprob_le : 1 - (G.bondMeasure p).real E ≤ Real.exp (-c * K) :=
    hcompl ▸ ((measureReal_mono hsub_compl).trans hiter).trans hbound
  linarith

/-- **Theorem (`thm:main large lambda`, Part I — Supercritical phase)**: For every `ε > 0`, there
exist `γ, c > 0` such that if `K > 0`, `G` is a nonempty finite simple graph with
`K √Δ(G) ≤ λ(G)`, and `(1 + ε) / λ(G) ≤ p`, then `G_p` contains a connected component of order at
least `γ λ(G)` with probability at least `1 - exp(-c K)`. -/
theorem main_large_lambda_supercritical.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {K : ℝ}, 0 < K → K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
        ∀ {p : unitInterval}, (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ) →
        1 - Real.exp (-c * K) ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} := by
  let ε' : ℝ := min ε 1
  have hε0 : 0 < ε' := lt_min hε zero_lt_one
  have hε1 : ε' ≤ 1 := min_le_right ε 1
  have hε' : ε' ≤ ε := min_le_left ε 1
  let γ : ℝ := (ε' / 2) / 6 / 2
  have hγ_pos : 0 < γ := by positivity
  let K₀ : ℝ := 331776 / (ε' ^ 4 * Real.sqrt ε')
  have hK0_pos : 0 < K₀ := div_pos (by norm_num) (mul_pos (pow_pos hε0 4) (Real.sqrt_pos.mpr hε0))
  let c : ℝ := min (ε' ^ 2 / (72 * K₀)) (ε' ^ 2 * Real.sqrt ε' / 2304)
  have hc_pos : 0 < c := lt_min (div_pos (sq_pos_of_pos hε0) (mul_pos (by norm_num) hK0_pos))
    (div_pos (mul_pos (sq_pos_of_pos hε0) (Real.sqrt_pos.mpr hε0)) (by norm_num))
  refine ⟨γ, c, hγ_pos, hc_pos, ?_⟩
  intro V _ _ G _ K hK hlamK p hp
  rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with hlam0 | hlam_pos
  · have huniv :
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← hlam0, mul_zero]
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨(G.bondOpenGraph ω).connectedComponentMk v, Nat.cast_nonneg _⟩
    have huniv_val : (G.bondMeasure p).real Set.univ = 1 := by simp
    rw [huniv, huniv_val]
    linarith [Real.exp_pos (-c * K)]
  · by_cases hKK0 : K ≤ K₀
    · exact supercritical_small_K G hε0 hε1 hε' hK hK0_pos hKK0 (min_le_left _ _) rfl hlam_pos hp
    · exact supercritical_large_K G hε0 hε1 hε' (le_of_not_ge hKK0) (min_le_right _ _) rfl
        hlam_pos hlamK hp

/-! ### 3. Subcritical Phase (`thm:main large lambda`, Part II) and Combined Theorem -/

private lemma subcritical_uniform_explicit.{u} {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    let ε' := min ε 1
    let L := 512 / ε' ^ 3
    let N := max 3 (Nat.ceil (Real.sqrt δ⁻¹))
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {K : ℝ}, 0 < K → K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
      ∀ {p : unitInterval},
      N ≤ Fintype.card V →
      0 < G.adjSpectralRadius →
      (p : ℝ) ≤ (1 - ε) / G.adjSpectralRadius →
      (G.bondMeasure p).real
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          L * Real.sqrt (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / K ≤
            (C.supp.ncard : ℝ)} ≤ δ := by
  intro ε' L N V _ G _ K hK hlamK p hNV hlam_pos hp
  have hε0 : 0 < ε' := lt_min hε zero_lt_one
  have hε1 : ε' ≤ 1 := min_le_right ε 1
  have hε' : ε' ≤ ε := min_le_left ε 1
  have h3_le : 3 ≤ Fintype.card V := (le_max_left 3 _).trans hNV
  have hceil_le : Nat.ceil (Real.sqrt δ⁻¹) ≤ Fintype.card V := (le_max_right 3 _).trans hNV
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ge3 : 3 ≤ n := by
    dsimp only [n]
    exact_mod_cast h3_le
  have hn_pos : 0 < n := by linarith
  have hexp_lt : Real.exp 1 < n := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn_ge3
  have hlog_gt1 : 1 < Real.log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_lt
  have hlog_nn : 0 ≤ Real.log n := by linarith
  have hmax_pos : 0 < (G.maxDegree : ℝ) := hlam_pos.trans_le G.adjSpectralRadius_le_maxDegree
  have hsqmax_pos : 0 < Real.sqrt (G.maxDegree : ℝ) := Real.sqrt_pos.mpr hmax_pos
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  obtain ⟨w, hw_icc, hw_low, hw_eig⟩ :=
    exists_subcritical_weight_vector G (by positivity : 0 < ε' / 4) (by linarith)
  let lam : ℝ := (1 + ε' / 4) * G.adjSpectralRadius
  have hlam'_pos : 0 < lam := mul_pos (by linarith) hlam_pos
  have hp' : (p : ℝ) ≤ (1 - ε' / 2) / lam := by
    have h1 : (p : ℝ) ≤ (1 - ε') / G.adjSpectralRadius :=
      hp.trans (div_le_div_of_nonneg_right (by linarith) hlam_pos.le)
    have hpoly : (1 - ε') * (1 + ε' / 4) ≤ 1 - ε' / 2 := by
      have hid : (1 - ε' / 2) - (1 - ε') * (1 + ε' / 4) = ε' / 4 + ε' ^ 2 / 4 := by ring
      have hnn : 0 ≤ ε' / 4 + ε' ^ 2 / 4 := by positivity
      linarith
    have h2 : (1 - ε') / G.adjSpectralRadius ≤ (1 - ε' / 2) / lam := by
      dsimp only [lam]
      rw [div_le_div_iff₀ hlam_pos hlam'_pos]
      calc (1 - ε') * ((1 + ε' / 4) * G.adjSpectralRadius)
          = ((1 - ε') * (1 + ε' / 4)) * G.adjSpectralRadius := by ring
        _ ≤ (1 - ε' / 2) * G.adjSpectralRadius :=
            mul_le_mul_of_nonneg_right hpoly hlam_pos.le
    exact h1.trans h2
  let thr : ℝ := L * Real.sqrt n * Real.log n / K
  let C_bd : ℝ := (64 / ε' ^ 2) * Real.log n
  have h_union :
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)} ⊆
        ⋃ v ∈ (Finset.univ : Finset V),
          {ω | C_bd ≤ weightSum w (clusterFinset G ω v)} := by
    rintro ω ⟨C, hC⟩
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have hCeq : C = (G.bondOpenGraph ω).connectedComponentMk v := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
      exact hv.symm
    have hcard : thr ≤ ((clusterFinset G ω v).card : ℝ) := by
      rwa [← cluster_eq_ncard G ω v, ← hCeq]
    have hw_pt : ∀ x, ε' * K / (8 * Real.sqrt n) ≤ w x := fun x ↦ by
      have h1 := hw_low x
      have hsqmul : Real.sqrt (n * (G.maxDegree : ℝ)) =
          Real.sqrt n * Real.sqrt (G.maxDegree : ℝ) :=
        Real.sqrt_mul hn_pos.le (G.maxDegree : ℝ)
      have h2 : ε' * K / (8 * Real.sqrt n) ≤
          (ε' / 4) * G.adjSpectralRadius / (2 * Real.sqrt (n * (G.maxDegree : ℝ))) := by
        rw [hsqmul]
        have hmul : ε' * (K * Real.sqrt (G.maxDegree : ℝ)) ≤ ε' * G.adjSpectralRadius :=
          mul_le_mul_of_nonneg_left hlamK hε0.le
        have hden : 0 < 8 * (Real.sqrt n * Real.sqrt (G.maxDegree : ℝ)) := by positivity
        have heq1 : ε' * K / (8 * Real.sqrt n) =
            (ε' * (K * Real.sqrt (G.maxDegree : ℝ))) /
              (8 * (Real.sqrt n * Real.sqrt (G.maxDegree : ℝ))) := by
          field_simp [hsqmax_pos.ne', hsqn_pos.ne']
        have heq2 : (ε' / 4) * G.adjSpectralRadius /
            (2 * (Real.sqrt n * Real.sqrt (G.maxDegree : ℝ))) =
            (ε' * G.adjSpectralRadius) /
              (8 * (Real.sqrt n * Real.sqrt (G.maxDegree : ℝ))) := by
          ring
        rw [heq1, heq2]
        exact div_le_div_of_nonneg_right hmul hden.le
      exact h2.trans h1
    have hwt : C_bd ≤ weightSum w (clusterFinset G ω v) := by
      have hmul_wt := card_mul_le_weightSum (S := clusterFinset G ω v) fun x _ ↦ hw_pt x
      have hmul_thr : thr * (ε' * K / (8 * Real.sqrt n)) ≤
          ((clusterFinset G ω v).card : ℝ) * (ε' * K / (8 * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have hid : thr * (ε' * K / (8 * Real.sqrt n)) = C_bd := by
        dsimp only [thr, C_bd, L]
        have hε_ne : ε' ≠ 0 := hε0.ne'
        have hK_ne : K ≠ 0 := hK.ne'
        have hsq_ne : Real.sqrt n ≠ 0 := hsqn_pos.ne'
        field_simp
        ring
      linarith
    exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hwt⟩
  have hvertex : ∀ v : V,
      (G.bondMeasure p).real {ω | C_bd ≤ weightSum w (clusterFinset G ω v)} ≤ n⁻¹ ^ 3 := by
    intro v
    have htail := subcritical_cluster_weight_tail G (by positivity : 0 < ε' / 2)
      (by linarith) hlam'_pos hw_icc hp' hw_eig v C_bd
    have hexp_eq : 1 - (ε' / 2) ^ 2 * C_bd / 4 = 1 - 4 * Real.log n := by
      dsimp only [C_bd]
      have hε_ne : ε' ≠ 0 := hε0.ne'
      field_simp
      ring
    have hexp_le : 1 - 4 * Real.log n ≤ -3 * Real.log n := by linarith
    have hn_inv : Real.exp (-3 * Real.log n) = n⁻¹ ^ 3 := by
      rw [show (-3 : ℝ) * Real.log n = -((3 : ℕ) * Real.log n) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, inv_pow]
    exact htail.trans (by rw [hexp_eq, ← hn_inv]; exact Real.exp_le_exp.mpr hexp_le)
  have hsum_le :
      (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)} ≤
        n⁻¹ ^ 2 := by
    calc (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)}
        ≤ (G.bondMeasure p).real (⋃ v ∈ (Finset.univ : Finset V),
            {ω | C_bd ≤ weightSum w (clusterFinset G ω v)}) :=
          measureReal_mono h_union (measure_ne_top _ _)
      _ ≤ ∑ v ∈ (Finset.univ : Finset V),
            (G.bondMeasure p).real {ω | C_bd ≤ weightSum w (clusterFinset G ω v)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), n⁻¹ ^ 3 :=
          Finset.sum_le_sum fun v _ ↦ hvertex v
      _ = n * n⁻¹ ^ 3 := by simp [n]
      _ = n⁻¹ ^ 2 := by field_simp [hn_pos.ne']
  have hdelta : n⁻¹ ^ 2 ≤ δ := by
    have hsq_le : Real.sqrt δ⁻¹ ≤ n := (Nat.ceil_le.mp hceil_le)
    have hsq2 : δ⁻¹ ≤ n ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
      rwa [Real.sq_sqrt (inv_pos.mpr hδ).le] at hpow
    have hinv := (inv_le_inv₀ (pow_pos hn_pos 2) (inv_pos.mpr hδ)).mpr hsq2
    simpa [inv_pow] using hinv
  exact hsum_le.trans hdelta

/-- **Theorem (`thm:main large lambda`, Part II — Uniform nondegenerate subcritical case)**:
For every `ε > 0`, there exists `L > 0` such that when `0 < λ(G)`, the vertex threshold `N` for
the `δ`-tail of a component of order at least `L √|V| log|V| / K` depends only on `ε` and `δ`,
independently of `K`. -/
theorem main_large_lambda_subcritical_uniform.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {δ : ℝ}, 0 < δ →
      ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {K : ℝ}, 0 < K → K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
        ∀ {p : unitInterval},
        N ≤ Fintype.card V →
        0 < G.adjSpectralRadius →
        (p : ℝ) ≤ (1 - ε) / G.adjSpectralRadius →
        (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            L * Real.sqrt (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / K ≤
              (C.supp.ncard : ℝ)} ≤ δ := by
  let ε' : ℝ := min ε 1
  have hε0 : 0 < ε' := lt_min hε zero_lt_one
  let L : ℝ := 512 / ε' ^ 3
  refine ⟨L, by positivity, fun {δ} hδ ↦ ⟨max 3 (Nat.ceil (Real.sqrt δ⁻¹)), ?_⟩⟩
  intro V _ G _ K hK hlamK p hNV hlam_pos hp
  exact subcritical_uniform_explicit hε hδ G hK hlamK hNV hlam_pos hp

private lemma reachable_bot_iff {V : Type*} {u v : V} :
    (⊥ : SimpleGraph V).Reachable u v ↔ u = v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b _ h _ _ => exact False.elim h
  · rintro rfl
    exact SimpleGraph.Reachable.refl u

/-- **Theorem (`thm:main large lambda`, Part II — Subcritical phase)**: For every `ε > 0`, there
exists `L > 0` such that for every `K > 0`, as `|V| → ∞` among finite simple graphs satisfying
`K √Δ(G) ≤ λ(G)` and `p ≤ (1 - ε) / λ(G)`, the probability that `G_p` contains a component of
order at least `L √|V| log|V| / K` tends to `0`. -/
theorem main_large_lambda_subcritical.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {K : ℝ}, 0 < K → ∀ {δ : ℝ}, 0 < δ →
      ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {p : unitInterval},
        N ≤ Fintype.card V →
        K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
        (p : ℝ) ≤ (1 - ε) / G.adjSpectralRadius →
        (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            L * Real.sqrt (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / K ≤
              (C.supp.ncard : ℝ)} ≤ δ := by
  let ε' : ℝ := min ε 1
  have hε0 : 0 < ε' := lt_min hε zero_lt_one
  have hε1 : ε' ≤ 1 := min_le_right ε 1
  let L : ℝ := 512 / ε' ^ 3
  refine ⟨L, by positivity, fun {K} hK {δ} hδ ↦ ?_⟩
  let N₁ : ℕ := max 3 (Nat.ceil (Real.sqrt δ⁻¹))
  refine ⟨max N₁ (Nat.ceil (K ^ 2)), ?_⟩
  intro V _ G _ p hNV hlamK hp
  rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with hlam0 | hlam_pos
  · have hp0 : p = 0 := by
      apply Subtype.ext
      rw [← hlam0, div_zero] at hp
      exact le_antisymm hp p.2.1
    have hN₁ : 3 ≤ Fintype.card V := (le_max_left 3 _).trans ((le_max_left _ _).trans hNV)
    have hK2 : Nat.ceil (K ^ 2) ≤ Fintype.card V := (le_max_right _ _).trans hNV
    let n : ℝ := (Fintype.card V : ℝ)
    have hn_ge3 : 3 ≤ n := by
      dsimp only [n]
      exact_mod_cast hN₁
    have hn_pos : 0 < n := by linarith
    have hlog_gt1 : 1 < Real.log n :=
      (Real.lt_log_iff_exp_lt hn_pos).mpr (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn_ge3)
    have hK_le_sq : K ≤ Real.sqrt n := by
      have hk2_le : K ^ 2 ≤ n := Nat.ceil_le.mp hK2
      exact (Real.sqrt_sq hK.le).symm.trans_le (Real.sqrt_le_sqrt hk2_le)
    have hL_gt1 : 1 < L := by
      have hpow : ε' ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
      have : (512 : ℝ) ≤ L := (le_div_iff₀ (pow_pos hε0 3)).mpr (by linarith)
      linarith
    have hthr_gt1 : 1 < L * Real.sqrt n * Real.log n / K := by
      have h1 : 1 ≤ Real.sqrt n / K := (one_le_div hK).mpr hK_le_sq
      have heq : L * Real.sqrt n * Real.log n / K = L * (Real.sqrt n / K) * Real.log n := by ring
      rw [heq]
      have h12 : 1 < L * (Real.sqrt n / K) := by nlinarith
      nlinarith
    let ω₀ : G.edgeSet → Bool := fun _ ↦ false
    let E : Set (G.edgeSet → Bool) :=
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
        L * Real.sqrt n * Real.log n / K ≤ (C.supp.ncard : ℝ)}
    have hnot : ω₀ ∉ E := by
      rintro ⟨C, hC⟩
      obtain ⟨v, hv⟩ := C.nonempty_supp
      have hCeq : C = (G.bondOpenGraph ω₀).connectedComponentMk v := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
        exact hv.symm
      have hsupp : C.supp = {v} := by
        ext u
        rw [hCeq, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq]
        rw [show G.bondOpenGraph ω₀ = ⊥ from G.bondOpenGraph_false, reachable_bot_iff,
          Set.mem_singleton_iff]
      rw [hsupp, Set.ncard_singleton] at hC
      norm_num at hC
      linarith
    have hmeas_zero : (G.bondMeasure p).real E = 0 := by
      rw [hp0, G.bondMeasure_def, ProbabilityTheory.bernoulliHomMeasure_zero,
        measureReal_def, Measure.dirac_apply' _ (by
          rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top)]
      rw [Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    rw [hmeas_zero]
    exact hδ.le
  · exact subcritical_uniform_explicit hε hδ G hK hlamK ((le_max_left _ _).trans hNV) hlam_pos hp

/-- **Theorem (`thm:main large lambda`)**: Bundled supercritical and subcritical phase transition
for bond percolation on finite graphs satisfying `K √Δ(G) ≤ λ(G)`. -/
theorem main_large_lambda.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ γ L c : ℝ, 0 < γ ∧ 0 < L ∧ 0 < c ∧
      (∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {K : ℝ}, 0 < K → K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
        ∀ {p : unitInterval}, (1 + ε) / G.adjSpectralRadius ≤ (p : ℝ) →
        1 - Real.exp (-c * K) ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)}) ∧
      (∀ {K : ℝ}, 0 < K → ∀ {δ : ℝ}, 0 < δ →
        ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
          {p : unitInterval},
          N ≤ Fintype.card V →
          K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
          (p : ℝ) ≤ (1 - ε) / G.adjSpectralRadius →
          (G.bondMeasure p).real
            {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
              L * Real.sqrt (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / K ≤
                (C.supp.ncard : ℝ)} ≤ δ) := by
  obtain ⟨γ, c, hγ, hc, hsup⟩ := main_large_lambda_supercritical.{u} hε
  obtain ⟨L, hL, hsub⟩ := main_large_lambda_subcritical.{u} hε
  exact ⟨γ, L, c, hγ, hL, hc, hsup, hsub⟩

end Papers.arxiv_2608_19145
