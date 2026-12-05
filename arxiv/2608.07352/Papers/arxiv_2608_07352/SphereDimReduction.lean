module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.Defs
public import Papers.arxiv_2608_07352.UpperBound
public import Papers.arxiv_2608_07352.SphereRandomTest
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Dimension Reduction and Specialized Algorithm on the Euclidean Sphere

This module formalizes Lemma `lem:dim-reduction` and Corollary `cor:sphere-alg` from Sections 1.1
and 4 (`sec:dim-reduction`) of arXiv:2608.07352, building on the one-step random test in
`SphereRandomTest`:

* `dimReductionAlg` and `dim_reduction_sphere` (Lemma `lem:dim-reduction`): a randomized adaptive
  algorithm (not knowing `k`) that uses at most `k + 2` rounds and `2k + 3` queries and almost
  surely returns an affine basis `u₁, ..., u_{k+1} ∈ H` of `affineSpan ℝ H`.
* `sphereSpecializedAlg` and `sphere_specialized_alg` (Corollary `cor:sphere-alg`): combining
  `dimReductionAlg` with the seeded Voronoi cell-covering algorithm `voronoiCoveringFromInitAlg`
  inside `affineSpan ℝ H` yields a randomized adaptive algorithm (not knowing `n`) that almost
  surely recovers any `n`-point hidden set `H ⊆ S^{d-1}` within `3n + 1` rounds and at most
  `(2n + 3) + 2n * min {κ_{2, n}, κ_{2, d}}` queries.
-/

public section

open MeasureTheory Metric Set ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2608_07352

/-! ### Lemma `lem:dim-reduction` (Randomized Dimension Reduction on `S^{d-1}`) -/

section DimReduction

/-- Convert a finite set `s` into an injective `FinSeq` of exact length `s.card`. -/
private noncomputable def ofFinsetInjective {α : Type*} (s : Finset α) : FinSeq α :=
  ⟨s.card, fun i ↦ (s.equivFin.symm i).1⟩

private theorem ofFinsetInjective_fst {α : Type*} (s : Finset α) :
    (ofFinsetInjective s).1 = s.card := by rfl

private theorem ofFinsetInjective_toSet {α : Type*} (s : Finset α) :
    (ofFinsetInjective s).toSet = (s : Set α) := by
  ext a
  rw [FinSeq.mem_toSet_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  · intro ha
    refine ⟨s.equivFin ⟨a, ha⟩, ?_⟩
    simp [ofFinsetInjective]

private theorem ofFinsetInjective_injective {α : Type*} (s : Finset α) :
    Function.Injective (ofFinsetInjective s).2 := by
  intro i j hij
  have : s.equivFin.symm i = s.equivFin.symm j := Subtype.ext hij
  exact (s.equivFin.symm).injective this

/-- Extend an affinely independent finite set `X` by greedily inserting `y₁` and `y₂` whenever they
lie outside the current affine span. -/
private noncomputable def extendAffineSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Finset E) (y₁ y₂ : E) : Finset E := by
  classical
  let X₁ := if y₁ ∈ affineSpan ℝ (X : Set E) then X else insert y₁ X
  exact if y₂ ∈ affineSpan ℝ (X₁ : Set E) then X₁ else insert y₂ X₁

private theorem subset_extendAffineSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Finset E) (y₁ y₂ : E) : X ⊆ extendAffineSet X y₁ y₂ := by
  classical
  unfold extendAffineSet
  dsimp only
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _
  · exact Finset.subset_insert _ _
  · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)

private theorem extendAffineSet_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X H : Finset E} (hXH : X ⊆ H) {y₁ y₂ : E} (hy₁ : y₁ ∈ H) (hy₂ : y₂ ∈ H) :
    extendAffineSet X y₁ y₂ ⊆ H := by
  classical
  unfold extendAffineSet
  dsimp only
  split_ifs
  · exact hXH
  · exact Finset.insert_subset hy₂ hXH
  · exact Finset.insert_subset hy₁ hXH
  · exact Finset.insert_subset hy₂ (Finset.insert_subset hy₁ hXH)

private theorem extendAffineSet_affineIndepOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Finset E} (hX : AffineIndepOn ℝ id (X : Set E)) (y₁ y₂ : E) :
    AffineIndepOn ℝ id (extendAffineSet X y₁ y₂ : Set E) := by
  classical
  unfold extendAffineSet
  dsimp only
  split_ifs with h1 h2 h2'
  · exact hX
  · simpa [Finset.coe_insert] using hX.id_insert h2
  · simpa [Finset.coe_insert] using hX.id_insert h1
  · have hX₁ : AffineIndepOn ℝ id ((insert y₁ X : Finset E) : Set E) := by
      simpa [Finset.coe_insert] using hX.id_insert h1
    simpa [Finset.coe_insert] using hX₁.id_insert h2'

private theorem extendAffineSet_eq_self_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Finset E) (y₁ y₂ : E) :
    extendAffineSet X y₁ y₂ = X ↔
      y₁ ∈ affineSpan ℝ (X : Set E) ∧ y₂ ∈ affineSpan ℝ (X : Set E) := by
  classical
  unfold extendAffineSet
  dsimp only
  by_cases h1 : y₁ ∈ affineSpan ℝ (X : Set E)
  · simp only [h1, ↓reduceIte, true_and]
    by_cases h2 : y₂ ∈ affineSpan ℝ (X : Set E)
    · simp [h2]
    · simp only [h2, ↓reduceIte, iff_false]
      intro heq
      have hy₂X : y₂ ∈ X := heq ▸ Finset.mem_insert_self y₂ X
      exact h2 (subset_affineSpan ℝ (X : Set E) hy₂X)
  · simp only [h1, ↓reduceIte, false_and, iff_false]
    have hy₁X : y₁ ∉ X := fun h ↦ h1 (subset_affineSpan ℝ (X : Set E) h)
    split_ifs
    · intro heq
      exact hy₁X (heq ▸ Finset.mem_insert_self y₁ X)
    · intro heq
      have : y₁ ∈ insert y₂ (insert y₁ X) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self y₁ X)
      exact hy₁X (heq ▸ this)

private theorem card_lt_extendAffineSet_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Finset E} {y₁ y₂ : E} (hne : extendAffineSet X y₁ y₂ ≠ X) :
    X.card < (extendAffineSet X y₁ y₂).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_extendAffineSet X y₁ y₂, hne.symm⟩)

private theorem affineIndepOn_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) : AffineIndepOn ℝ id ({x₀} : Set E) := by
  have _ : Subsingleton ({x₀} : Set E) := Set.subsingleton_singleton.coe_sort
  exact affineIndependent_of_subsingleton ℝ (fun x : ({x₀} : Set E) ↦ (x : E))

/-- Any finite nonempty `AffineIndepOn` set `X` satisfies `finrank (vectorSpan X) + 1 = X.card`. -/
private theorem finrank_vectorSpan_add_one_of_affineIndepOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Finset E} (hXne : X.Nonempty)
    (hX : AffineIndepOn ℝ id (X : Set E)) :
    Module.finrank ℝ (vectorSpan ℝ (X : Set E)) + 1 = X.card := by
  have h1 := hX.finrank_vectorSpan X.finite_toSet (Finset.coe_nonempty.mpr hXne)
  rw [Set.ncard_coe_finset] at h1
  have hpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
  omega

/-- Deterministic choice of a unit vector in a nontrivial subspace `N`. -/
private noncomputable def unitInSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Submodule ℝ E} (hN : N ≠ ⊥) : sphere (0 : N) 1 := by
  have _ : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  let v : N := Classical.choose (exists_ne (0 : N))
  have hv : v ≠ 0 := Classical.choose_spec (exists_ne (0 : N))
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Canonical initial query `e₀ ∈ S^{d-1}` for `1 ≤ d`. -/
private noncomputable def sphereInitQuery {d : ℕ} (hd : 1 ≤ d) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

/-- Parse answer pairs starting at index `1` of a sphere transcript `hist`. Returns
`(pairsUsed, X, halted)` where `pairsUsed` is the number of 2-query rounds consumed in Phase 1,
`X` is the current affinely independent discovered set, and `halted` is `true` once Phase 1
terminates (either because `N = ⊥`, `d ≤ pairsUsed`, or a pair produced no new affine direction).
-/
private noncomputable def parsePhase1Pairs (d : ℕ)
    (hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))) :
    ℕ → ℕ → Finset (EuclideanSpace ℝ (Fin d)) →
      ℕ × Finset (EuclideanSpace ℝ (Fin d)) × Bool
  | 0, j, X => (j, X, false)
  | fuel + 1, j, X =>
    let N : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ
    @dite _ (N = ⊥ ∨ d ≤ j) (Classical.propDecidable _)
      (fun _ ↦ (j, X, true))
      (fun _ ↦
        if hidx : 1 + 2 * j + 1 < hist.1 then
          let y₁ := (hist.2 ⟨1 + 2 * j, by omega⟩).2
          let y₂ := (hist.2 ⟨1 + 2 * j + 1, hidx⟩).2
          let X' := extendAffineSet X y₁ y₂
          @ite _ (X' = X) (Classical.propDecidable _)
            (j + 1, X, true)
            (parsePhase1Pairs d hist fuel (j + 1) X')
        else
          (j, X, false))

/-- Pair query `[w, -w]` generated from Gaussian coordinate `g_j` projected onto `N = (span X)ᗮ`. -/
private noncomputable def spherePairBatch {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hN : (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥)
    (g : EuclideanSpace ℝ (Fin d)) :
    FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  let N : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ
  let w : sphere (0 : N) 1 :=
    TauCeti.sphereDirection (unitInSubspace hN) (N.orthogonalProjectionOnto g)
  let qPlus : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨((w : N) : EuclideanSpace ℝ (Fin d)), coe_mem_sphere_of_subspace w⟩
  let qMinus : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨-((w : N) : EuclideanSpace ℝ (Fin d)), neg_coe_mem_sphere_of_subspace w⟩
  ⟨2, fun i ↦ if i.1 = 0 then qPlus else qMinus⟩

private theorem spherePairBatch_fst {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hN : (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥)
    (g : EuclideanSpace ℝ (Fin d)) :
    (spherePairBatch X hN g).1 = 2 := by rfl

/-- Branch selector for `dimReductionStep`, factored by parsed Phase-1 state `res`. -/
private noncomputable def dimReductionBranch {d : ℕ}
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    (res : ℕ × Finset (EuclideanSpace ℝ (Fin d)) × Bool) :
    FinSeq (EuclideanSpace ℝ (Fin d)) ⊕
      FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  @dite _ (res.2.2 = false ∧ (vectorSpan ℝ (res.2.1 : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧
      res.1 < d) (Classical.propDecidable _)
    (fun h ↦ Sum.inr (spherePairBatch res.2.1 h.2.1 (g ⟨res.1, h.2.2⟩)))
    (fun _ ↦ Sum.inl (ofFinsetInjective res.2.1))

/-- Step function for `dimReductionAlg` (Lemma `lem:dim-reduction`). -/
private noncomputable def dimReductionStep {d : ℕ} (hd : 1 ≤ d)
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    (hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))) :
    FinSeq (EuclideanSpace ℝ (Fin d)) ⊕
      FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  if h0 : 0 < hist.1 then
    dimReductionBranch g (parsePhase1Pairs d hist (d + 1) 0 {(hist.2 ⟨0, h0⟩).2})
  else
    Sum.inr (FinSeq.singleton (sphereInitQuery hd))

/-- **Algorithm for Lemma `lem:dim-reduction`**: randomized adaptive dimension-reduction algorithm
on `S^{d-1}` using independent standard Gaussian draws projected onto `N = (vectorSpan X)ᗮ`. Does
not require knowing the affine rank `k` beforehand. -/
noncomputable def dimReductionAlg {d : ℕ} (hd : 1 ≤ d) :
    RandomizedQueryAlg (Fin d → EuclideanSpace ℝ (Fin d))
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (EuclideanSpace ℝ (Fin d))
      (FinSeq (EuclideanSpace ℝ (Fin d))) where
  prob := Measure.pi (fun _ : Fin d ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  isProbabilityMeasure := Measure.pi.instIsProbabilityMeasure _
  step := dimReductionStep hd

/-- Prefix-invariance of `parsePhase1Pairs` once it returns `halted = true`. -/
private theorem parsePhase1Pairs_append_of_halted {d : ℕ}
    {hist tail : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))}
    {fuel j : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {m : ℕ} {X₁ : Finset (EuclideanSpace ℝ (Fin d))}
    (hres : parsePhase1Pairs d hist fuel j X = (m, X₁, true)) :
    parsePhase1Pairs d (FinSeq.append hist tail) fuel j X = (m, X₁, true) := by
  induction fuel generalizing j X with
  | zero =>
    simp [parsePhase1Pairs] at hres
  | succ fuel ih =>
    unfold parsePhase1Pairs at hres ⊢
    dsimp only at hres ⊢
    by_cases hstop : (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ ∨ d ≤ j
    · simp only [hstop, ↓reduceDIte] at hres ⊢
      exact hres
    · simp only [hstop, ↓reduceDIte] at hres ⊢
      by_cases hidx : 1 + 2 * j + 1 < hist.1
      · simp only [hidx, ↓reduceDIte] at hres
        have hlen : (FinSeq.append hist tail).1 = hist.1 + tail.1 := FinSeq.append_fst hist tail
        have hidx' : 1 + 2 * j + 1 < (FinSeq.append hist tail).1 := by omega
        simp only [hidx', ↓reduceDIte]
        have hget1 : ((FinSeq.append hist tail).2 ⟨1 + 2 * j, by omega⟩).2 =
            (hist.2 ⟨1 + 2 * j, by omega⟩).2 := by
          have heq : (⟨1 + 2 * j, by omega⟩ : Fin (FinSeq.append hist tail).1) =
              Fin.castAdd tail.1 ⟨1 + 2 * j, by omega⟩ := Fin.ext rfl
          rw [heq, FinSeq.append_snd_castAdd]
        have hget2 : ((FinSeq.append hist tail).2 ⟨1 + 2 * j + 1, hidx'⟩).2 =
            (hist.2 ⟨1 + 2 * j + 1, hidx⟩).2 := by
          have heq : (⟨1 + 2 * j + 1, hidx'⟩ : Fin (FinSeq.append hist tail).1) =
              Fin.castAdd tail.1 ⟨1 + 2 * j + 1, hidx⟩ := Fin.ext rfl
          rw [heq, FinSeq.append_snd_castAdd]
        rw [hget1, hget2]
        by_cases hEq' :
            extendAffineSet X (hist.2 ⟨1 + 2 * j, by omega⟩).2
              (hist.2 ⟨1 + 2 * j + 1, hidx⟩).2 = X
        · simp only [hEq', ↓reduceIte] at hres ⊢
          exact hres
        · simp only [hEq', ↓reduceIte] at hres ⊢
          exact ih hres
      · simp only [hidx, ↓reduceDIte] at hres
        simp at hres

/-- Agreement of `parsePhase1Pairs` on two transcripts that coincide on all indices `< 1 + 2 * m`
and satisfy `parsePhase1Pairs ... = (m, X', false)` on the shorter transcript. -/
private theorem parsePhase1Pairs_step_pair {d : ℕ}
    {hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))}
    (p₁ p₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))
    {fuel j m : ℕ} {X Xm : Finset (EuclideanSpace ℝ (Fin d))}
    (hfuel : j + fuel = d + 1) (hjle : j ≤ d)
    (hlen : hist.1 = 1 + 2 * m)
    (hres : parsePhase1Pairs d hist fuel j X = (m, Xm, false)) :
    let pairSeq : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)) :=
      ⟨2, fun i ↦ if i.1 = 0 then p₁ else p₂⟩
    let X' := extendAffineSet Xm p₁.2 p₂.2
    parsePhase1Pairs d (FinSeq.append hist pairSeq) fuel j X =
      if X' = Xm then (m + 1, Xm, true)
      else if (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ ∨ d ≤ m + 1 then
        (m + 1, X', true)
      else (m + 1, X', false) := by
  intro pairSeq X'
  induction fuel generalizing j X with
  | zero => omega
  | succ fuel ih =>
    unfold parsePhase1Pairs at hres ⊢
    dsimp only at hres ⊢
    have hlen_app : (FinSeq.append hist pairSeq).1 = hist.1 + 2 := FinSeq.append_fst hist pairSeq
    by_cases hstop : (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ ∨ d ≤ j
    · simp only [hstop, ↓reduceDIte] at hres
      simp at hres
    · simp only [hstop, ↓reduceDIte] at hres ⊢
      have hjlt : j < d := by omega
      by_cases hidx : 1 + 2 * j + 1 < hist.1
      · simp only [hidx, ↓reduceDIte] at hres
        have hidx_app : 1 + 2 * j + 1 < (FinSeq.append hist pairSeq).1 := by omega
        simp only [hidx_app, ↓reduceDIte]
        have hget1 : ((FinSeq.append hist pairSeq).2 ⟨1 + 2 * j, by omega⟩).2 =
            (hist.2 ⟨1 + 2 * j, by omega⟩).2 := by
          have heq : (⟨1 + 2 * j, by omega⟩ : Fin (FinSeq.append hist pairSeq).1) =
              Fin.castAdd pairSeq.1 ⟨1 + 2 * j, by omega⟩ := Fin.ext rfl
          rw [heq, FinSeq.append_snd_castAdd]
        have hget2 : ((FinSeq.append hist pairSeq).2 ⟨1 + 2 * j + 1, hidx_app⟩).2 =
            (hist.2 ⟨1 + 2 * j + 1, hidx⟩).2 := by
          have heq : (⟨1 + 2 * j + 1, hidx_app⟩ : Fin (FinSeq.append hist pairSeq).1) =
              Fin.castAdd pairSeq.1 ⟨1 + 2 * j + 1, hidx⟩ := Fin.ext rfl
          rw [heq, FinSeq.append_snd_castAdd]
        rw [hget1, hget2]
        by_cases hEq :
            extendAffineSet X (hist.2 ⟨1 + 2 * j, by omega⟩).2
              (hist.2 ⟨1 + 2 * j + 1, hidx⟩).2 = X
        · simp only [hEq, ↓reduceIte] at hres
          simp at hres
        · simp only [hEq, ↓reduceIte] at hres ⊢
          exact ih (by omega) (by omega) hres
      · simp only [hidx, ↓reduceDIte, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, _⟩ := hres
        have hidx_app : 1 + 2 * j + 1 < (FinSeq.append hist pairSeq).1 := by omega
        simp only [hidx_app, ↓reduceDIte]
        have hget1 : ((FinSeq.append hist pairSeq).2 ⟨1 + 2 * j, by omega⟩).2 = p₁.2 := by
          have heq : (⟨1 + 2 * j, by omega⟩ : Fin (FinSeq.append hist pairSeq).1) =
              Fin.natAdd hist.1 ⟨0, by simp [pairSeq]⟩ := Fin.ext (by simp [hlen])
          rw [heq, FinSeq.append_snd_natAdd]
          rfl
        have hget2 : ((FinSeq.append hist pairSeq).2 ⟨1 + 2 * j + 1, hidx_app⟩).2 = p₂.2 := by
          have heq : (⟨1 + 2 * j + 1, hidx_app⟩ : Fin (FinSeq.append hist pairSeq).1) =
              Fin.natAdd hist.1 ⟨1, by simp [pairSeq]⟩ :=
            Fin.ext (by change 1 + 2 * j + 1 = hist.1 + 1; omega)
          rw [heq, FinSeq.append_snd_natAdd]
          rfl
        rw [hget1, hget2]
        by_cases hEq : extendAffineSet X p₁.2 p₂.2 = X
        · simp only [hEq, ↓reduceIte, X']
        · simp only [hEq, ↓reduceIte, X']
          have hfuel_pos : 0 < fuel := by omega
          obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
          unfold parsePhase1Pairs
          dsimp only
          have hnot_next : ¬ 1 + 2 * (j + 1) + 1 < (FinSeq.append hist pairSeq).1 := by omega
          by_cases hstop' :
              (vectorSpan ℝ (extendAffineSet X p₁.2 p₂.2 :
                Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ ∨ d ≤ j + 1
          · simp only [hstop', ↓reduceDIte, ↓reduceIte]
          · simp only [hstop', ↓reduceDIte, ↓reduceIte, hnot_next]

/-- The good Gaussian event for `dimReductionAlg`: for every coordinate `j : Fin d` and every
nonempty subset `X ⊆ H` whose affine span does not yet contain `H`, some `z ∈ H \ aff(X)` has
nonzero orthogonal projection inner product with `g j` in `(vectorSpan ℝ X)ᗮ`. -/
private def IsGoodSphereSample {d : ℕ} (H : Finset (EuclideanSpace ℝ (Fin d)))
    (g : Fin d → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (j : Fin d) (X : Finset (EuclideanSpace ℝ (Fin d))),
    X ⊆ H → X.Nonempty →
    ¬ (H : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) →
    ∃ z ∈ H,
      z ∉ (affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ x₀ ∈ X,
        let N : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ
        ⟪N.orthogonalProjectionOnto (z - x₀), N.orthogonalProjectionOnto (g j)⟫ ≠ 0

/-- Clean unfolding lemma for `dimReductionStep` on any nonempty transcript. -/
private theorem dimReductionStep_of_pos {d : ℕ} (hd : 1 ≤ d)
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    {hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))}
    (h0 : 0 < hist.1) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : (hist.2 ⟨0, h0⟩).2 = x₀)
    {m : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {halted : Bool}
    (hp : parsePhase1Pairs d hist (d + 1) 0 {x₀} = (m, X, halted)) :
    dimReductionStep hd g hist =
      if hact : halted = false ∧
          (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧ m < d then
        Sum.inr (spherePairBatch X hact.2.1 (g ⟨m, hact.2.2⟩))
      else
        Sum.inl (ofFinsetInjective X) := by
  subst hx₀
  unfold dimReductionStep
  rw [dite_eq_left_of_eq_true (eq_true h0), hp]
  unfold dimReductionBranch
  split_ifs <;> rfl

/-- Structural invariant of `parsePhase1Pairs` along an execution of `dimReductionAlg`:
whenever `dimReductionAlg` has not halted after `1 + m` rounds (i.e. `m` pair rounds), its
transcript has exact length `1 + 2 * m`, `parsePhase1Pairs` returns `(m, X_m, false)` with
`X_m ⊆ H`, `X_m` affinely independent, `1 + m ≤ X_m.card`, and `N ≠ ⊥`, `m < d`; and once it
halts at `m` pair rounds with output `X_m`, we have `X_m ⊆ H`, `X_m` affinely independent,
`hist.1 = 1 + 2 * m`, `m ≤ X_m.card`, and `parsePhase1Pairs = (m, X_m, true)`. -/
private theorem dimReductionAlg_run_inv {d : ℕ} (hd : 1 ≤ d)
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    (hHS : (H : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hf : IsNearestNeighborMap (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (H : Set (EuclideanSpace ℝ (Fin d))) f)
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    (hGood : IsGoodSphereSample H g) :
    ∀ t : ℕ,
      let st := ((dimReductionAlg hd).alg g).run f (t + 1)
      ∃ (m : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) (h0 : 0 < st.1.1),
        st.1.1 = 1 + 2 * m ∧
        st.2.1 = m + 1 ∧
        (st.1.2 ⟨0, h0⟩).2 ∈ X ∧
        X ⊆ H ∧
        AffineIndepOn ℝ id (X : Set (EuclideanSpace ℝ (Fin d))) ∧
        (match st.2.2 with
        | none =>
          m = t ∧
          1 + m ≤ X.card ∧
          m < d ∧
          (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧
          parsePhase1Pairs d st.1 (d + 1) 0 {(st.1.2 ⟨0, h0⟩).2} = (m, X, false)
        | some out =>
          m ≤ t ∧
          m ≤ X.card ∧
          out = ofFinsetInjective X ∧
          (H : Set (EuclideanSpace ℝ (Fin d))) ⊆
            (affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) :
              Set (EuclideanSpace ℝ (Fin d))) ∧
          parsePhase1Pairs d st.1 (d + 1) 0 {(st.1.2 ⟨0, h0⟩).2} = (m, X, true)) := by
  intro t
  let alg := (dimReductionAlg hd).alg g
  have hstep0 : alg.step FinSeq.empty = Sum.inr (FinSeq.singleton (sphereInitQuery hd)) := by
    simp [alg, dimReductionAlg, dimReductionStep]
  have hsub_of_orth_bot : ∀ {X : Finset (EuclideanSpace ℝ (Fin d))}, X.Nonempty →
      (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ →
      (H : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) := by
    intro X hXne hNbot z _
    obtain ⟨x₀, hx₀⟩ := hXne
    have hLtop : vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      have := congrArg Submodule.orthogonal hNbot
      simpa [Submodule.orthogonal_orthogonal] using this
    have hx₀A : x₀ ∈ affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_affineSpan ℝ _ hx₀
    have hdir : z -ᵥ x₀ ∈ (affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d)))).direction := by
      rw [direction_affineSpan, hLtop]
      trivial
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀A z).mp hdir
  induction t with
  | zero =>
    set q₀ := sphereInitQuery hd
    set x₀ := f q₀
    set hist₁ : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)) :=
      FinSeq.append FinSeq.empty ((FinSeq.singleton q₀).map fun q ↦ (q, f q))
    have hlen₁ : hist₁.1 = 1 := by simp [hist₁]
    have h0₁ : 0 < hist₁.1 := by omega
    have hget0 : (hist₁.2 ⟨0, h0₁⟩).2 = x₀ := by
      have heq : (⟨0, h0₁⟩ : Fin hist₁.1) = Fin.natAdd FinSeq.empty.1 ⟨0, by simp⟩ :=
        Fin.ext (by simp)
      rw [heq, FinSeq.append_snd_natAdd]
      rfl
    have hx₀H : x₀ ∈ H := hf.mem_hidden q₀
    have hXsub : ({x₀} : Finset (EuclideanSpace ℝ (Fin d))) ⊆ H :=
      Finset.singleton_subset_iff.mpr hx₀H
    have hXind :
        AffineIndepOn ℝ id
          (({x₀} : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
      simp
    have hrun1 : alg.run f 1 =
        match alg.step hist₁ with
        | .inl out => (hist₁, 1, some out)
        | .inr _ => (hist₁, 1, none) := by
      rw [AdaptiveQueryAlg.run_succ, AdaptiveQueryAlg.run_zero, hstep0]
      dsimp only
      rw [hstep0]
      dsimp only
      cases alg.step hist₁ <;> rfl
    have hNne :
        (vectorSpan ℝ (({x₀} : Finset (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ := by
      intro hbot
      have h0 :
          EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈
            (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
        rw [← hbot, Finset.coe_singleton, vectorSpan_singleton, Submodule.bot_orthogonal_eq_top]
        trivial
      rw [Submodule.mem_bot] at h0
      have h1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
      dsimp only at h1
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hparse1 : parsePhase1Pairs d hist₁ (d + 1) 0 {x₀} = (0, {x₀}, false) := by
      unfold parsePhase1Pairs
      dsimp only
      have hstop : ¬ ((vectorSpan ℝ (({x₀} : Finset (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ ∨ d ≤ 0) :=
        not_or.mpr ⟨hNne, by omega⟩
      have hidx : ¬ 1 + 2 * 0 + 1 < hist₁.1 := by omega
      simp only [hstop, ↓reduceDIte, hidx]
    have hstep1 : alg.step hist₁ = Sum.inr (spherePairBatch {x₀} hNne (g ⟨0, hd⟩)) := by
      rw [show alg.step hist₁ = dimReductionStep hd g hist₁ from
        congrFun (RandomizedQueryAlg.alg_step (dimReductionAlg hd) g) hist₁,
        dimReductionStep_of_pos hd g h0₁ hget0 hparse1]
      have hact : (false : Bool) = false ∧
          (vectorSpan ℝ (({x₀} : Finset (EuclideanSpace ℝ (Fin d))) :
            Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧ 0 < d := ⟨rfl, hNne, hd⟩
      rw [dite_eq_left_of_eq_true (eq_true hact)]
    change let st := alg.run f 1; _
    rw [hrun1, hstep1]
    dsimp only
    refine ⟨0, {x₀}, h0₁, hlen₁, rfl, by simp [hget0], hXsub, hXind, ?_⟩
    exact ⟨rfl, by simp, hd, hNne, by rwa [hget0]⟩
  | succ k ih =>
    obtain ⟨m, X, h0, hlen, hr, hx₀X, hXH, hXind, hcase⟩ := ih
    change let st := alg.run f (k + 1 + 1); _
    rcases hrun : alg.run f (k + 1) with ⟨hist, r, res⟩
    revert h0 hlen hr hx₀X hcase
    rw [hrun]
    intro h0 hlen hr hx₀X hcase
    dsimp only at h0 hlen hr hx₀X hcase
    cases res with
    | some out =>
      have hrun_next : alg.run f (k + 1 + 1) = (hist, r, some out) := by
        rw [AdaptiveQueryAlg.run_succ, hrun]
      rw [hrun_next]
      obtain ⟨hm_le, hm_X, hout, hHsub, hparse⟩ := hcase
      exact ⟨m, X, h0, hlen, hr, hx₀X, hXH, hXind,
        Nat.le_succ_of_le hm_le, hm_X, hout, hHsub, hparse⟩
    | none =>
      obtain ⟨rfl, hcard_ge, hm_lt, hNne, hparse⟩ := hcase
      set x₀ := (hist.2 ⟨0, h0⟩).2
      have hstep_eq : alg.step hist = Sum.inr (spherePairBatch X hNne (g ⟨m, hm_lt⟩)) := by
        rw [show alg.step hist = dimReductionStep hd g hist from
          congrFun (RandomizedQueryAlg.alg_step (dimReductionAlg hd) g) hist,
          dimReductionStep_of_pos hd g h0 rfl hparse]
        have hact : (false : Bool) = false ∧
            (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧ m < d := ⟨rfl, hNne, hm_lt⟩
        rw [dite_eq_left_of_eq_true (eq_true hact)]
      let batch := spherePairBatch X hNne (g ⟨m, hm_lt⟩)
      let q₁ := batch.2 ⟨0, by simp [batch, spherePairBatch]⟩
      let q₂ := batch.2 ⟨1, by simp [batch, spherePairBatch]⟩
      let hist' := FinSeq.append hist (batch.map fun q ↦ (q, f q))
      have hrun_next : alg.run f (m + 1 + 1) =
          match alg.step hist' with
          | .inl out => (hist', r + 1, some out)
          | .inr _ => (hist', r + 1, none) := by
        rw [AdaptiveQueryAlg.run_succ, hrun]
        dsimp only
        rw [hstep_eq]
        dsimp only
        cases alg.step hist' <;> rfl
      have hmap_eq : batch.map (fun q ↦ (q, f q)) =
          (⟨2, fun i ↦ if i.1 = 0 then (q₁, f q₁) else (q₂, f q₂)⟩ :
            FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))) := by
        refine Sigma.ext (by simp [batch, spherePairBatch]) ?_
        rw [Fin.heq_fun_iff (by simp [batch, spherePairBatch])]
        intro i
        fin_cases i <;> rfl
      have hlen' : hist'.1 = 1 + 2 * (m + 1) := by
        simp only [hist', FinSeq.append_fst, FinSeq.map_fst, hlen, batch, spherePairBatch_fst]
        omega
      have h0' : 0 < hist'.1 := by omega
      have hget0' : (hist'.2 ⟨0, h0'⟩).2 = x₀ := by
        have heq : (⟨0, h0'⟩ : Fin hist'.1) = Fin.castAdd _ ⟨0, h0⟩ := Fin.ext rfl
        dsimp only [hist']
        rw [heq, FinSeq.append_snd_castAdd]
      have hparse' :=
        parsePhase1Pairs_step_pair (d := d) (hist := hist) (q₁, f q₁) (q₂, f q₂)
          (by omega : 0 + (d + 1) = d + 1) (Nat.zero_le d) hlen hparse
      rw [← hmap_eq] at hparse'
      set X' := extendAffineSet X (f q₁) (f q₂)
      have hX'sub : X' ⊆ H := extendAffineSet_subset hXH (hf.mem_hidden q₁) (hf.mem_hidden q₂)
      have hX'ind : AffineIndepOn ℝ id (X' : Set (EuclideanSpace ℝ (Fin d))) :=
        extendAffineSet_affineIndepOn hXind _ _
      have hx₀X' : x₀ ∈ X' := subset_extendAffineSet X _ _ hx₀X
      have hN_of_good :
          X' = X →
            (H : Set (EuclideanSpace ℝ (Fin d))) ⊆
              (affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) :
                Set (EuclideanSpace ℝ (Fin d))) := by
        intro hEq
        by_contra hnotSub
        obtain ⟨z, hzH, _, hzp⟩ := hGood ⟨m, hm_lt⟩ X hXH ⟨x₀, hx₀X⟩ hnotSub
        have hinner_proj := hzp x₀ hx₀X
        set N : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))))ᗮ
        set p : N := N.orthogonalProjectionOnto (z - x₀)
        set v : N := N.orthogonalProjectionOnto (g ⟨m, hm_lt⟩)
        set w : sphere (0 : N) 1 := TauCeti.sphereDirection (unitInSubspace hNne) v
        have hpw_ne : ⟪p, (w : N)⟫ ≠ 0 := by
          intro h0w
          have hnorm := TauCeti.norm_smul_sphereDirection (e := unitInSubspace hNne) v
          have : ⟪p, v⟫ = 0 := by
            rw [← hnorm, real_inner_smul_right, h0w, mul_zero]
          exact hinner_proj this
        have hout_any :=
          exists_query_outside_affineSpan_of_inner_ne_zero hHS hx₀X hzH hf w hpw_ne
        have hmem_both := (extendAffineSet_eq_self_iff X (f q₁) (f q₂)).mp hEq
        have hq₁_eq : q₁ =
            ⟨((w : N) : EuclideanSpace ℝ (Fin d)), coe_mem_sphere_of_subspace w⟩ := rfl
        have hq₂_eq : q₂ =
            ⟨-((w : N) : EuclideanSpace ℝ (Fin d)), neg_coe_mem_sphere_of_subspace w⟩ := rfl
        rw [← hq₁_eq, ← hq₂_eq] at hout_any
        rcases hout_any with h1 | h2
        · exact h1 hmem_both.1
        · exact h2 hmem_both.2
      by_cases hEq : X' = X
      · simp only [hEq, ↓reduceIte] at hparse'
        have hstep' : alg.step hist' = Sum.inl (ofFinsetInjective X) := by
          rw [show alg.step hist' = dimReductionStep hd g hist' from
            congrFun (RandomizedQueryAlg.alg_step (dimReductionAlg hd) g) hist',
            dimReductionStep_of_pos hd g h0' hget0' hparse']
          simp only [Bool.true_eq_false, false_and, ↓reduceDIte]
        rw [hrun_next, hstep']
        dsimp only
        refine ⟨m + 1, X, h0', hlen', by omega, by rwa [hget0'], hXH, hXind, ?_⟩
        refine ⟨le_rfl, by omega, rfl, hN_of_good hEq, ?_⟩
        rwa [hget0']
      · simp only [hEq, ↓reduceIte] at hparse'
        have hcard_lt : X.card < X'.card := card_lt_extendAffineSet_of_ne hEq
        have hcard'_ge : 1 + (m + 1) ≤ X'.card := by omega
        by_cases hstop' : (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ ∨ d ≤ m + 1
        · simp only [hstop', ↓reduceIte] at hparse'
          have hN'bot : (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))))ᗮ = ⊥ := by
            rcases hstop' with hbot | hdle
            · exact hbot
            · have hfin := finrank_vectorSpan_add_one_of_affineIndepOn ⟨x₀, hx₀X'⟩ hX'ind
              have hle_fin :
                  Module.finrank ℝ (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d)))) ≤ d := by
                simpa [finrank_euclideanSpace_fin] using
                  Submodule.finrank_le (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))))
              have heq_fin :
                  Module.finrank ℝ (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d)))) =
                    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
                simp only [finrank_euclideanSpace_fin]
                omega
              have htop : vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))) = ⊤ :=
                Submodule.eq_top_of_finrank_eq heq_fin
              rw [htop, Submodule.top_orthogonal_eq_bot]
          have hstep' : alg.step hist' = Sum.inl (ofFinsetInjective X') := by
            rw [show alg.step hist' = dimReductionStep hd g hist' from
              congrFun (RandomizedQueryAlg.alg_step (dimReductionAlg hd) g) hist',
              dimReductionStep_of_pos hd g h0' hget0' hparse']
            simp only [Bool.true_eq_false, false_and, ↓reduceDIte]
          rw [hrun_next, hstep']
          dsimp only
          refine ⟨m + 1, X', h0', hlen', by omega, by rwa [hget0'], hX'sub, hX'ind, ?_⟩
          refine ⟨le_rfl, by omega, rfl, hsub_of_orth_bot ⟨x₀, hx₀X'⟩ hN'bot, ?_⟩
          rwa [hget0']
        · simp only [hstop', ↓reduceIte] at hparse'
          push Not at hstop'
          obtain ⟨hN'ne, hm'_lt⟩ := hstop'
          have hstep' : alg.step hist' =
              Sum.inr (spherePairBatch X' hN'ne (g ⟨m + 1, hm'_lt⟩)) := by
            rw [show alg.step hist' = dimReductionStep hd g hist' from
              congrFun (RandomizedQueryAlg.alg_step (dimReductionAlg hd) g) hist',
              dimReductionStep_of_pos hd g h0' hget0' hparse']
            have hact : (false : Bool) = false ∧
                (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧ m + 1 < d :=
              ⟨rfl, hN'ne, hm'_lt⟩
            rw [dite_eq_left_of_eq_true (eq_true hact)]
          rw [hrun_next, hstep']
          dsimp only
          refine ⟨m + 1, X', h0', hlen', by omega, by rwa [hget0'], hX'sub, hX'ind, ?_⟩
          refine ⟨rfl, hcard'_ge, hm'_lt, hN'ne, ?_⟩
          rwa [hget0']

/-- The good Gaussian event for `dimReductionAlg` has probability `1`. -/
private theorem dimReductionAlg_good_event_prob_one {d : ℕ} (hd : 1 ≤ d)
    (H : Finset (EuclideanSpace ℝ (Fin d))) :
    (dimReductionAlg hd).prob {g | IsGoodSphereSample H g} = 1 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (Fin d → E) := Measure.pi (fun _ : Fin d ↦ stdGaussian E)
  change μ _ = 1
  -- For each nonempty `X ⊆ H` with `¬ (H ⊆ affineSpan ℝ X)`, pick one witness `z_X ∈ H \ aff(X)`
  -- and `x₀_X ∈ X`, and define `p_X = proj_{N_X}(z_X - x₀_X) ≠ 0`.
  let S_X : Finset (Finset E) := H.powerset.filter fun X ↦
    X.Nonempty ∧ ¬ (H : Set E) ⊆ (affineSpan ℝ (X : Set E) : Set E)
  let badPair (j : Fin d) (X : Finset E) : Set (Fin d → E) :=
    if hX : X.Nonempty ∧ ¬ (H : Set E) ⊆ (affineSpan ℝ (X : Set E) : Set E) then
      let x₀ := hX.1.choose
      let z := (Set.not_subset.mp hX.2).choose
      let N : Submodule ℝ E := (vectorSpan ℝ (X : Set E))ᗮ
      let p : E := (N.orthogonalProjectionOnto (z - x₀) : E)
      {g | ⟪p, g j⟫ = 0}
    else
      ∅
  let Bad : Set (Fin d → E) := ⋃ j : Fin d, ⋃ X ∈ S_X, badPair j X
  have hBad_null : μ Bad = 0 := by
    refine measure_iUnion_null fun j ↦
      (measure_biUnion_null_iff (Finset.countable_toSet S_X)).mpr fun X hXmem ↦ ?_
    have hX : X.Nonempty ∧ ¬ (H : Set E) ⊆ (affineSpan ℝ (X : Set E) : Set E) :=
      (Finset.mem_filter.mp hXmem).2
    dsimp only [badPair]
    split_ifs
    set x₀ := hX.1.choose
    have hx₀ : x₀ ∈ X := hX.1.choose_spec
    set z := (Set.not_subset.mp hX.2).choose
    have hzA : z ∉ (affineSpan ℝ (X : Set E) : Set E) := (Set.not_subset.mp hX.2).choose_spec.2
    set N : Submodule ℝ E := (vectorSpan ℝ (X : Set E))ᗮ
    set p : E := (N.orthogonalProjectionOnto (z - x₀) : E)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hproj0 : N.orthogonalProjectionOnto (z - x₀) = 0 := Subtype.ext hp0
      have hmem_L : z - x₀ ∈ vectorSpan ℝ (X : Set E) := by
        have hmem_orth := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj0
        simpa [N, Submodule.orthogonal_orthogonal] using hmem_orth
      have hx₀A : x₀ ∈ affineSpan ℝ (X : Set E) := subset_affineSpan ℝ _ hx₀
      have hdir : z -ᵥ x₀ ∈ (affineSpan ℝ (X : Set E)).direction := by
        rw [direction_affineSpan]
        exact hmem_L
      exact hzA ((AffineSubspace.vsub_right_mem_direction_iff_mem hx₀A z).mp hdir)
    have hpre : {g : Fin d → E | ⟪p, g j⟫ = 0} =
        (fun g : Fin d → E ↦ g j) ⁻¹' {v : E | ⟪p, v⟫ = 0} := rfl
    have hmeas_v : MeasurableSet {v : E | ⟪p, v⟫ = 0} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    have hmp : MeasurePreserving (fun g : Fin d → E ↦ g j) μ (stdGaussian E) :=
      measurePreserving_eval (fun _ : Fin d ↦ stdGaussian E) j
    rw [hpre, hmp.measure_preimage hmeas_v.nullMeasurableSet]
    exact stdGaussian_inner_eq_zero hp_ne
  set Good : Set (Fin d → E) := {g | IsGoodSphereSample H g}
  have hsub : Goodᶜ ⊆ Bad := by
    intro g hg
    by_contra hnotBad
    apply hg
    intro j X hXH hXne hnotSub
    have hXmem : X ∈ S_X :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXH, hXne, hnotSub⟩
    have hnot_pair : g ∉ badPair j X := fun hmem ↦
      hnotBad (mem_iUnion.mpr ⟨j, mem_biUnion hXmem hmem⟩)
    have hXcond : X.Nonempty ∧ ¬ (H : Set E) ⊆ (affineSpan ℝ (X : Set E) : Set E) :=
      ⟨hXne, hnotSub⟩
    dsimp only [badPair] at hnot_pair
    split_ifs at hnot_pair
    swap
    · contradiction
    set x₀_ref := hXcond.1.choose
    have hx₀_ref : x₀_ref ∈ X := hXcond.1.choose_spec
    set z := (Set.not_subset.mp hXcond.2).choose
    have hzH : z ∈ H := (Set.not_subset.mp hXcond.2).choose_spec.1
    have hzA : z ∉ (affineSpan ℝ (X : Set E) : Set E) :=
      (Set.not_subset.mp hXcond.2).choose_spec.2
    refine ⟨z, hzH, hzA, fun x₀ hx₀ ↦ ?_⟩
    dsimp only
    set N : Submodule ℝ E := (vectorSpan ℝ (X : Set E))ᗮ
    have hdiff_L : x₀_ref - x₀ ∈ vectorSpan ℝ (X : Set E) := vsub_mem_vectorSpan ℝ hx₀_ref hx₀
    have hproj_eq : N.orthogonalProjectionOnto (z - x₀) =
        N.orthogonalProjectionOnto (z - x₀_ref) := by
      have hdecomp : z - x₀ = (z - x₀_ref) + (x₀_ref - x₀) := by abel
      rw [hdecomp, map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hdiff_L,
        add_zero]
    rw [hproj_eq, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hnot_pair
  have hcompl0 : μ Goodᶜ = 0 := measure_mono_null hsub hBad_null
  have hnull : NullMeasurableSet Good μ := (NullMeasurableSet.of_null hcompl0).of_compl
  rw [prob_compl_eq_zero_iff₀ hnull] at hcompl0
  exact hcompl0

/-- **Lemma `lem:dim-reduction` (Randomized dimension reduction in `S^{d-1}`)**:
for any nonempty finite hidden set `H ⊆ S^{d-1}` of affine rank
`k = dim(aff(H)) = Module.finrank ℝ (vectorSpan ℝ H)` and any nearest-neighbor oracle `f` for `H`,
`dimReductionAlg` (which does not know `k` beforehand) terminates within `k + 2` rounds and at most
`2k + 3` queries and almost surely outputs an affine basis `u₁, ..., u_{k+1} ∈ H` whose affine span
contains `H`. -/
theorem dim_reduction_sphere {d : ℕ} (hd : 1 ≤ d) :
    ∀ (H : Finset (EuclideanSpace ℝ (Fin d))), H.Nonempty →
      (H : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)),
        IsNearestNeighborMap (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (H : Set _) f →
        let k := Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))))
        (dimReductionAlg hd).prob
          {g | ∃ u : FinSeq (EuclideanSpace ℝ (Fin d)),
            u.1 = k + 1 ∧
            AffineIndependent ℝ u.2 ∧
            u.toSet ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) ∧
            (H : Set (EuclideanSpace ℝ (Fin d))) ⊆
              (affineSpan ℝ u.toSet : Set (EuclideanSpace ℝ (Fin d))) ∧
            ((dimReductionAlg hd).alg g).TerminatesWith f (k + 2) (2 * k + 3) u} = 1 := by
  intro H hHne hHS f hf
  dsimp only
  have _ : IsProbabilityMeasure (dimReductionAlg hd).prob :=
    (dimReductionAlg hd).isProbabilityMeasure
  set k := Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))))
  have hprob1 := dimReductionAlg_good_event_prob_one hd H
  refine le_antisymm prob_le_one (hprob1 ▸ measure_mono ?_)
  intro g hg
  have hinv := dimReductionAlg_run_inv hd hHS hf g hg (k + 1)
  obtain ⟨m, X, h0, hlen, hr, hx₀X, hXH, hXind, hcase⟩ := hinv
  have hXle : X.card ≤ k + 1 := by
    have hfinX := finrank_vectorSpan_add_one_of_affineIndepOn ⟨_, hx₀X⟩ hXind
    have hsub_span :
        vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) ≤
          vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))) :=
      vectorSpan_mono ℝ (Finset.coe_subset.mpr hXH)
    have hfin_le : Module.finrank ℝ (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) ≤ k :=
      Submodule.finrank_mono hsub_span
    omega
  cases hres : (((dimReductionAlg hd).alg g).run f (k + 2)).2.2 with
  | none =>
    rw [hres] at hcase
    obtain ⟨rfl, hge, _, _, _⟩ := hcase
    omega
  | some out =>
    rw [hres] at hcase
    obtain ⟨hm_le, hm_X, rfl, hHsub, _⟩ := hcase
    have hspan_eq :
        vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) =
          vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      apply le_antisymm (vectorSpan_mono ℝ (Finset.coe_subset.mpr hXH))
      have haff_le :
          affineSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))) ≤
            affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) :=
        affineSpan_le.mpr hHsub
      have hdir_le := AffineSubspace.direction_le haff_le
      rwa [direction_affineSpan, direction_affineSpan] at hdir_le
    have hcard_eq : X.card = k + 1 := by
      have hfinX := finrank_vectorSpan_add_one_of_affineIndepOn ⟨_, hx₀X⟩ hXind
      rw [hspan_eq] at hfinX
      omega
    have hind_u : AffineIndependent ℝ (ofFinsetInjective X).2 := by
      let emb : Fin X.card ↪ (X : Set (EuclideanSpace ℝ (Fin d))) :=
        ⟨fun i ↦ ⟨(X.equivFin.symm i).1, (X.equivFin.symm i).2⟩, fun i j hij ↦ by
          exact (X.equivFin.symm).injective (Subtype.ext (congrArg Subtype.val hij))⟩
      exact hXind.comp_embedding emb
    refine ⟨ofFinsetInjective X, ?_, hind_u, ?_, ?_, ?_⟩
    · rw [ofFinsetInjective_fst, hcard_eq]
    · rw [ofFinsetInjective_toSet]
      exact Finset.coe_subset.mpr hXH
    · rw [ofFinsetInjective_toSet]
      exact hHsub
    · have hr' : (((dimReductionAlg hd).alg g).run f (k + 2)).2.1 = m + 1 := hr
      have hlen' : (((dimReductionAlg hd).alg g).run f (k + 2)).1.1 = 1 + 2 * m := hlen
      exact AdaptiveQueryAlg.terminatesWith_iff.mpr
        ⟨k + 2, hres, by omega, by omega⟩

end DimReduction

/-! ### Corollary `cor:sphere-alg` (Specialized Algorithm on `S^{d-1}`) -/

section SphereAlgorithm

/-- Translated unit-sphere slice `{v : L | x₀ + v ∈ S^{d-1}}` inside a linear subspace `L`. -/
private def shiftedSphereSlice {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set L :=
  {v : L | x₀ + (v : EuclideanSpace ℝ (Fin d)) ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1}

private theorem isCompact_shiftedSphereSlice {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsCompact (shiftedSphereSlice x₀ L) := by
  have hclosed : IsClosed (shiftedSphereSlice x₀ L) :=
    isClosed_sphere.preimage (continuous_const.add continuous_subtype_val)
  have hbdd : Bornology.IsBounded (shiftedSphereSlice x₀ L) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : L)]
    refine ⟨‖x₀‖ + 1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hv1 : ‖x₀ + (v : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp hv
    have hnorm : ‖(v : EuclideanSpace ℝ (Fin d))‖ ≤ ‖x₀‖ + 1 := by
      calc
        ‖(v : EuclideanSpace ℝ (Fin d))‖ =
            ‖(x₀ + (v : EuclideanSpace ℝ (Fin d))) - x₀‖ := by abel_nf
        _ ≤ ‖x₀ + (v : EuclideanSpace ℝ (Fin d))‖ + ‖x₀‖ := norm_sub_le _ _
        _ = ‖x₀‖ + 1 := by rw [hv1]; ring
    exact hnorm
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private theorem shiftedSphereSlice_nonempty {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (shiftedSphereSlice x₀ L).Nonempty :=
  ⟨0, by simpa [shiftedSphereSlice] using hx₀⟩

/-- Phase-2 step function of `sphereSpecializedAlg`, separated by explicit `(x₀, m, X₁)` arguments
so Phase-1 parsing rewrites cleanly without dependent-proof transport. -/
private noncomputable def spherePhase2Step {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (X₁ : Finset (EuclideanSpace ℝ (Fin d)))
    (hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))) :
    FinSeq (EuclideanSpace ℝ (Fin d)) ⊕
      FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  let L₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    vectorSpan ℝ (X₁ : Set (EuclideanSpace ℝ (Fin d)))
  let p1Len := 1 + 2 * m
  if hok : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ x₀ ∈ X₁ ∧ p1Len ≤ hist.1 ∧
      ∀ j : Fin (hist.1 - p1Len),
        ((hist.2 ⟨p1Len + j.1, by omega⟩).1 : EuclideanSpace ℝ (Fin d)) - x₀ ∈ L₁ ∧
        (hist.2 ⟨p1Len + j.1, by omega⟩).2 - x₀ ∈ L₁ then
    let K₁' := shiftedSphereSlice x₀ L₁
    let hK₁'comp : IsCompact K₁' := isCompact_shiftedSphereSlice x₀ L₁
    let hK₁'ne : K₁'.Nonempty := shiftedSphereSlice_nonempty hok.1 L₁
    let X₁' : Finset L₁ :=
      X₁.attach.image fun x ↦ ⟨x.1 - x₀, vsub_mem_vectorSpan ℝ x.2 hok.2.1⟩
    let hist₂' : FinSeq (K₁' × L₁) :=
      ⟨hist.1 - p1Len, fun j ↦
        let entry := hist.2 ⟨p1Len + j.1, by omega⟩
        (⟨⟨(entry.1 : EuclideanSpace ℝ (Fin d)) - x₀, (hok.2.2.2 j).1⟩, by
          simp [K₁', shiftedSphereSlice, add_sub_cancel]⟩,
         ⟨entry.2 - x₀, (hok.2.2.2 j).2⟩)⟩
    match (voronoiCoveringFromInitAlg K₁' hK₁'comp hK₁'ne X₁').step hist₂' with
    | .inl out' => exact Sum.inl (out'.map fun v : L₁ ↦ x₀ + (v : EuclideanSpace ℝ (Fin d)))
    | .inr batch' =>
      exact Sum.inr (batch'.map fun q' : K₁' ↦
        (⟨x₀ + (q'.1 : EuclideanSpace ℝ (Fin d)), q'.2⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
  else
    exact Sum.inl (ofFinsetInjective X₁)

/-- Branch selector for `sphereSpecializedStep`, factored by `(x₀, res)`. -/
private noncomputable def sphereSpecializedBranch {d : ℕ}
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)))
    (res : ℕ × Finset (EuclideanSpace ℝ (Fin d)) × Bool) :
    FinSeq (EuclideanSpace ℝ (Fin d)) ⊕
      FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  @dite _ (res.2.2 = false ∧ (vectorSpan ℝ (res.2.1 : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧
      res.1 < d) (Classical.propDecidable _)
    (fun h ↦ Sum.inr (spherePairBatch res.2.1 h.2.1 (g ⟨res.1, h.2.2⟩)))
    (fun _ ↦ spherePhase2Step x₀ res.1 res.2.1 hist)

/-- Step function for `sphereSpecializedAlg` (Corollary `cor:sphere-alg`):
Phase 1 runs `dimReductionStep` until `parsePhase1Pairs` reports `halted = true` at prefix length
`p1Len = 1 + 2 * m` with affine basis `X₁`. Phase 2 then runs `voronoiCoveringFromInitAlg` on the
translated sphere slice `shiftedSphereSlice x₀ L₁` inside `L₁ = vectorSpan ℝ X₁`, seeded with the
translated basis `X₁'`. -/
private noncomputable def sphereSpecializedStep {d : ℕ} (hd : 1 ≤ d)
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    (hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))) :
    FinSeq (EuclideanSpace ℝ (Fin d)) ⊕
      FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  if h0 : 0 < hist.1 then
    sphereSpecializedBranch g (hist.2 ⟨0, h0⟩).2 hist
      (parsePhase1Pairs d hist (d + 1) 0 {(hist.2 ⟨0, h0⟩).2})
  else
    Sum.inr (FinSeq.singleton (sphereInitQuery hd))

/-- Clean unfolding lemma for `sphereSpecializedStep` on any nonempty transcript. -/
private theorem sphereSpecializedStep_of_pos {d : ℕ} (hd : 1 ≤ d)
    (g : Fin d → EuclideanSpace ℝ (Fin d))
    {hist : FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d))}
    (h0 : 0 < hist.1) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : (hist.2 ⟨0, h0⟩).2 = x₀)
    {m : ℕ} {X₁ : Finset (EuclideanSpace ℝ (Fin d))} {halted : Bool}
    (hp : parsePhase1Pairs d hist (d + 1) 0 {x₀} = (m, X₁, halted)) :
    sphereSpecializedStep hd g hist =
      if hact : halted = false ∧
          (vectorSpan ℝ (X₁ : Set (EuclideanSpace ℝ (Fin d))))ᗮ ≠ ⊥ ∧ m < d then
        Sum.inr (spherePairBatch X₁ hact.2.1 (g ⟨m, hact.2.2⟩))
      else
        spherePhase2Step x₀ m X₁ hist := by
  subst hx₀
  unfold sphereSpecializedStep
  rw [dite_eq_left_of_eq_true (eq_true h0), hp]
  unfold sphereSpecializedBranch
  split_ifs <;> rfl

/-- **Algorithm for Corollary `cor:sphere-alg`**: randomized adaptive algorithm on `S^{d-1}`
combining `dimReductionAlg` (Phase 1) with `voronoiCoveringFromInitAlg` inside `aff(H)` (Phase 2).
Does not require knowing `n = |H|` beforehand. -/
noncomputable def sphereSpecializedAlg {d : ℕ} (hd : 1 ≤ d) :
    RandomizedQueryAlg (Fin d → EuclideanSpace ℝ (Fin d))
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (EuclideanSpace ℝ (Fin d))
      (FinSeq (EuclideanSpace ℝ (Fin d))) where
  prob := Measure.pi (fun _ : Fin d ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
  isProbabilityMeasure := Measure.pi.instIsProbabilityMeasure _
  step := sphereSpecializedStep hd

/-- Helper: every finite nonempty subset `H` of `EuclideanSpace ℝ (Fin d)` has affine rank
`finrank (vectorSpan H) ≤ H.card - 1` and `≤ d`. -/
private theorem finrank_vectorSpan_le_card_sub_one {d : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))} (hHne : H.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d)))) ≤ H.card - 1 ∧
      Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d)))) ≤ d := by
  classical
  obtain ⟨x₀, hx₀⟩ := hHne
  constructor
  · have hspan := vectorSpan_eq_span_vsub_finset_right_ne (k := ℝ) hx₀
    rw [hspan]
    have h1 := finrank_span_le_card (R := ℝ)
      (((H.erase x₀).image (· -ᵥ x₀) : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))
    have htoF :
        ((((H.erase x₀).image (· -ᵥ x₀) : Finset (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d)))).toFinset = (H.erase x₀).image (· -ᵥ x₀) := by
      ext v; simp [and_comm]
    rw [htoF] at h1
    have h2 : ((H.erase x₀).image (· -ᵥ x₀)).card ≤ (H.erase x₀).card := Finset.card_image_le
    have h3 : (H.erase x₀).card = H.card - 1 := Finset.card_erase_of_mem hx₀
    omega
  · simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))))

/-- Helper: the kissing number of any linear subspace `L ≤ EuclideanSpace ℝ (Fin d)` equals
`euclideanKissingNumber (Module.finrank ℝ L)`. -/
private theorem kissingNumber_submodule_eq {d : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    kissingNumber L = euclideanKissingNumber (Module.finrank ℝ L) := by
  let b := stdOrthonormalBasis ℝ L
  exact kissingNumber_eq_of_linearIsometryEquiv b.repr

/-- **Corollary `cor:sphere-alg` (Specialized algorithm in `S^{d-1}`)**:
for `1 ≤ d`, `sphereSpecializedAlg hd` (which does not know `n` beforehand) almost surely recovers
any nonempty `n`-point hidden set `H ⊆ S^{d-1}` within `3n + 1` rounds and at most
`(2n + 3) + 2n * min {κ_{2, n}, κ_{2, d}}` nearest-neighbor queries. -/
theorem sphere_specialized_alg {d : ℕ} (hd : 1 ≤ d) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (H : Finset (EuclideanSpace ℝ (Fin d))), H.card = n →
        (H : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)),
          IsNearestNeighborMap (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (H : Set _) f →
          (sphereSpecializedAlg hd).prob
            {g | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
              out.toSet = (H : Set _) ∧
              ((sphereSpecializedAlg hd).alg g).TerminatesWith f (3 * n + 1)
                ((2 * n + 3) +
                  2 * n * min (euclideanKissingNumber n) (euclideanKissingNumber d)) out} = 1 := by
  classical
  intro n hn H hHcard hHS f hf
  have _ : IsProbabilityMeasure (sphereSpecializedAlg hd).prob :=
    (sphereSpecializedAlg hd).isProbabilityMeasure
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  set k := Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))))
  have hprob1 : (sphereSpecializedAlg hd).prob {g | IsGoodSphereSample H g} = 1 :=
    dimReductionAlg_good_event_prob_one hd H
  refine le_antisymm prob_le_one (hprob1 ▸ measure_mono ?_)
  intro g hg
  let alg1 := (dimReductionAlg hd).alg g
  let algS := (sphereSpecializedAlg hd).alg g
  -- Step 1: Identify the exact step `r₁ ≤ k + 2` at which Phase 1 (`alg1`) first halts.
  have hinv_k := dimReductionAlg_run_inv hd hHS hf g hg (k + 1)
  have hhalted_k : (alg1.run f (k + 2)).2.2.isSome := by
    obtain ⟨m, X, _, _, _, hx₀X, hXH, hXind, hcase⟩ := hinv_k
    have hXle : X.card ≤ k + 1 := by
      have hfinX := finrank_vectorSpan_add_one_of_affineIndepOn ⟨_, hx₀X⟩ hXind
      have hfin_le :
          Module.finrank ℝ (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) ≤ k :=
        Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.mpr hXH))
      omega
    cases hres : (alg1.run f (k + 2)).2.2 with
    | none =>
      rw [hres] at hcase
      obtain ⟨rfl, hge, _, _, _⟩ := hcase
      omega
    | some _ => simp
  have hex_halt : ∃ t, (alg1.run f (t + 1)).2.2.isSome := ⟨k + 1, hhalted_k⟩
  let t₁ := Nat.find hex_halt
  have ht₁_halt : (alg1.run f (t₁ + 1)).2.2.isSome := Nat.find_spec hex_halt
  have ht₁_min : ∀ s < t₁, (alg1.run f (s + 1)).2.2 = none := by
    intro s hs
    have hnot : ¬ (alg1.run f (s + 1)).2.2.isSome := Nat.find_min hex_halt hs
    cases h : (alg1.run f (s + 1)).2.2 with
    | none => rfl
    | some _ => simp [h] at hnot
  -- Agreement of `algS` and `alg1` on all active Phase-1 steps `0, ..., t₁`.
  have hstep_agree_active : ∀ hist, (∃ b, alg1.step hist = Sum.inr b) →
      algS.step hist = alg1.step hist := by
    intro hist ⟨b, hb⟩
    by_cases h0 : 0 < hist.1
    · simp only [alg1, algS, dimReductionAlg, sphereSpecializedAlg,
        RandomizedQueryAlg.alg_step, dimReductionStep, sphereSpecializedStep,
        dimReductionBranch, sphereSpecializedBranch, h0, ↓reduceDIte] at hb ⊢
      split_ifs at hb ⊢
      rfl
    · simp [alg1, algS, dimReductionAlg, sphereSpecializedAlg, dimReductionStep,
        sphereSpecializedStep, h0]
  have hprefix_agree : ∀ s ≤ t₁,
      (algS.run f s).1 = (alg1.run f s).1 ∧
      (algS.run f s).2.1 = (alg1.run f s).2.1 ∧
      (algS.run f s).2.2 = none := by
    intro s hs
    induction s with
    | zero =>
      have hstep0_1 : alg1.step FinSeq.empty = Sum.inr (FinSeq.singleton (sphereInitQuery hd)) := by
        simp [alg1, dimReductionAlg, dimReductionStep]
      have hstep0_S : algS.step FinSeq.empty = Sum.inr (FinSeq.singleton (sphereInitQuery hd)) := by
        simp [algS, sphereSpecializedAlg, sphereSpecializedStep]
      rw [AdaptiveQueryAlg.run_zero, AdaptiveQueryAlg.run_zero, hstep0_1, hstep0_S]
      exact ⟨rfl, rfl, rfl⟩
    | succ s' ih =>
      obtain ⟨ih_h, ih_r, ih_none⟩ := ih (Nat.le_of_succ_le hs)
      have h1_none_s' : (alg1.run f s').2.2 = none := by
        cases s' with
        | zero =>
          have hstep0_1 :
              alg1.step FinSeq.empty = Sum.inr (FinSeq.singleton (sphereInitQuery hd)) := by
            simp [alg1, dimReductionAlg, dimReductionStep]
          rw [AdaptiveQueryAlg.run_zero, hstep0_1]
        | succ s'' => exact ht₁_min s'' (by omega)
      have h1_none_succ : (alg1.run f (s' + 1)).2.2 = none := ht₁_min s' (by omega)
      obtain ⟨b, hb⟩ := alg1.step_isRight_of_run_none f h1_none_s'
      have hbS : algS.step (algS.run f s').1 = Sum.inr b := by
        rw [ih_h]
        exact (hstep_agree_active _ ⟨b, hb⟩).trans hb
      rw [AdaptiveQueryAlg.run_succ, AdaptiveQueryAlg.run_succ]
      rcases hrunS : algS.run f s' with ⟨hS, rS, resS⟩
      rcases hrun1 : alg1.run f s' with ⟨h1, r1, res1⟩
      rw [hrunS] at ih_h ih_r ih_none hbS
      rw [hrun1] at ih_h ih_r h1_none_s' hb
      dsimp only at ih_h ih_r ih_none h1_none_s' hb hbS
      subst ih_none; subst h1_none_s'; subst hS; subst rS
      simp only [hbS, hb]
      have h1_next_none : (alg1.run f (s' + 1)).2.2 = none := h1_none_succ
      rw [AdaptiveQueryAlg.run_succ, hrun1] at h1_next_none
      simp only [hb] at h1_next_none
      obtain ⟨b', hb'⟩ :
          ∃ b', alg1.step (FinSeq.append h1 (b.map fun q ↦ (q, f q))) = Sum.inr b' := by
        cases hst' : alg1.step (FinSeq.append h1 (b.map fun q ↦ (q, f q))) with
        | inl _ => simp [hst'] at h1_next_none
        | inr b' => exact ⟨b', rfl⟩
      have hb'S := (hstep_agree_active _ ⟨b', hb'⟩).trans hb'
      simp [hb', hb'S]
  -- Extract Phase-1 halting state at `t₁ + 1`:
  obtain ⟨m₁, X₁, h0₁, hlen₁, hr₁, hx₀X₁, hX₁H, hX₁ind, hcase₁⟩ :=
    dimReductionAlg_run_inv hd hHS hf g hg t₁
  obtain ⟨out₁, hout₁⟩ := Option.isSome_iff_exists.mp ht₁_halt
  rw [hout₁] at hcase₁
  obtain ⟨hm₁_le, hm₁_X₁, _, hHsubX₁, hparse₁⟩ := hcase₁
  set hist₁ := (alg1.run f (t₁ + 1)).1
  set x₀ := (hist₁.2 ⟨0, h0₁⟩).2
  have hx₀S : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := hHS (hX₁H hx₀X₁)
  -- Show `algS.run f (t₁ + 1)` reaches `hist₁` with `m₁ + 1` rounds and enters Phase 2.
  have h1_none_t₁ : (alg1.run f t₁).2.2 = none := by
    cases ht₁ : t₁ with
    | zero =>
      have hstep0_1 : alg1.step FinSeq.empty = Sum.inr (FinSeq.singleton (sphereInitQuery hd)) := by
        simp [alg1, dimReductionAlg, dimReductionStep]
      rw [AdaptiveQueryAlg.run_zero, hstep0_1]
    | succ s'' => exact ht₁_min s'' (by omega)
  obtain ⟨b₁, hb₁⟩ := alg1.step_isRight_of_run_none f h1_none_t₁
  have hpre_t₁ := hprefix_agree t₁ le_rfl
  have hhist₁_eq : hist₁ = FinSeq.append (alg1.run f t₁).1 (b₁.map fun q ↦ (q, f q)) := by
    change (alg1.run f (t₁ + 1)).1 = _
    rw [AdaptiveQueryAlg.run_succ]
    rcases hrun1 : alg1.run f t₁ with ⟨h1, r1, res1⟩
    rw [hrun1] at h1_none_t₁ hb₁
    dsimp only at h1_none_t₁ hb₁
    subst h1_none_t₁
    simp only [hb₁]
    cases alg1.step (FinSeq.append h1 (b₁.map fun q ↦ (q, f q))) <;> rfl
  have hr₁_eq : (alg1.run f t₁).2.1 + 1 = m₁ + 1 := by
    have hr₁' : (alg1.run f (t₁ + 1)).2.1 = m₁ + 1 := hr₁
    have : (alg1.run f (t₁ + 1)).2.1 = (alg1.run f t₁).2.1 + 1 := by
      rw [AdaptiveQueryAlg.run_succ]
      rcases hrun1 : alg1.run f t₁ with ⟨h1, r1, res1⟩
      rw [hrun1] at h1_none_t₁ hb₁
      dsimp only at h1_none_t₁ hb₁
      subst h1_none_t₁
      simp only [hb₁]
      cases alg1.step (FinSeq.append h1 (b₁.map fun q ↦ (q, f q))) <;> rfl
    omega
  have hrunS_t₁_succ : algS.run f (t₁ + 1) =
      match algS.step hist₁ with
      | .inl out => (hist₁, m₁ + 1, some out)
      | .inr _ => (hist₁, m₁ + 1, none) := by
    rw [AdaptiveQueryAlg.run_succ]
    rcases hrunS : algS.run f t₁ with ⟨hS, rS, resS⟩
    rw [hrunS] at hpre_t₁
    obtain ⟨ih_h, ih_r, ih_none⟩ := hpre_t₁
    dsimp only at ih_h ih_r ih_none
    subst ih_none
    have hb₁S : algS.step hS = Sum.inr b₁ := by
      rw [ih_h]
      exact (hstep_agree_active _ ⟨b₁, hb₁⟩).trans hb₁
    dsimp only
    rw [hb₁S]
    dsimp only
    rw [ih_h, ← hhist₁_eq, ih_r, hr₁_eq]
    cases algS.step hist₁ <;> rfl
  -- Now set up Phase 2 inside `L₁ = vectorSpan ℝ X₁`!
  let L₁ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    vectorSpan ℝ (X₁ : Set (EuclideanSpace ℝ (Fin d)))
  let K₁' := shiftedSphereSlice x₀ L₁
  have hK₁'comp : IsCompact K₁' := isCompact_shiftedSphereSlice x₀ L₁
  have hK₁'ne : K₁'.Nonempty := shiftedSphereSlice_nonempty hx₀S L₁
  let X₁' : Finset L₁ := X₁.attach.image fun x ↦ ⟨x.1 - x₀, vsub_mem_vectorSpan ℝ x.2 hx₀X₁⟩
  have hX₁'ne : X₁'.Nonempty :=
    ⟨⟨x₀ - x₀, vsub_mem_vectorSpan ℝ hx₀X₁ hx₀X₁⟩,
      Finset.mem_image.mpr ⟨⟨x₀, hx₀X₁⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hX₁'card : X₁'.card = X₁.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨a, _⟩ ⟨b, _⟩ hab
      have : a - x₀ = b - x₀ := congrArg Subtype.val hab
      exact Subtype.ext (sub_left_inj.mp this)
  -- Every point `h ∈ H` satisfies `h - x₀ ∈ L₁` because `H ⊆ affineSpan ℝ X₁`.
  have hH_sub_L₁ : ∀ h ∈ H, h - x₀ ∈ L₁ := by
    intro h hhH
    have hx₀A : x₀ ∈ affineSpan ℝ (X₁ : Set (EuclideanSpace ℝ (Fin d))) :=
      subset_affineSpan ℝ _ hx₀X₁
    have hdir := (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀A h).mpr (hHsubX₁ hhH)
    rwa [direction_affineSpan] at hdir
  let H' : Finset L₁ := H.attach.image fun h ↦ ⟨h.1 - x₀, hH_sub_L₁ h.1 h.2⟩
  have hH'card : H'.card = H.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨a, _⟩ ⟨b, _⟩ hab
      have : a - x₀ = b - x₀ := congrArg Subtype.val hab
      exact Subtype.ext (sub_left_inj.mp this)
  have hX₁'H' : X₁' ⊆ H' := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨x, hx⟩, _, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨x, hX₁H hx⟩, Finset.mem_attach _ _, rfl⟩
  have hH'K₁' : (H' : Set L₁) ⊆ K₁' := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨h, hhH⟩, _, rfl⟩
    simpa [K₁', shiftedSphereSlice, add_sub_cancel] using hHS hhH
  let liftQ : K₁' → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun q' ↦ ⟨x₀ + (q'.1 : EuclideanSpace ℝ (Fin d)), q'.2⟩
  let f' : K₁' → L₁ := fun q' ↦ ⟨f (liftQ q') - x₀, hH_sub_L₁ _ (hf.mem_hidden _)⟩
  have hf' : IsNearestNeighborMap K₁' (H' : Set L₁) f' := by
    refine isNearestNeighborMap_iff.mpr fun q' ↦ ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨f (liftQ q'), hf.mem_hidden _⟩, Finset.mem_attach _ _, rfl⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨h, hhH⟩, _, rfl⟩
      have hdist := hf.dist_le (liftQ q') hhH
      change dist (q'.1 : EuclideanSpace ℝ (Fin d)) (f (liftQ q') - x₀) ≤
        dist (q'.1 : EuclideanSpace ℝ (Fin d)) (h - x₀)
      rw [dist_eq_norm, dist_eq_norm] at hdist ⊢
      have heq1 : (q'.1 : EuclideanSpace ℝ (Fin d)) - (f (liftQ q') - x₀) =
          (liftQ q' : EuclideanSpace ℝ (Fin d)) - f (liftQ q') := by
        simp [liftQ]; abel
      have heq2 : (q'.1 : EuclideanSpace ℝ (Fin d)) - (h - x₀) =
          (liftQ q' : EuclideanSpace ℝ (Fin d)) - h := by
        simp [liftQ]; abel
      rw [heq1, heq2]
      exact hdist
  let alg2 := voronoiCoveringFromInitAlg K₁' hK₁'comp hK₁'ne X₁'
  let liftHist : FinSeq (K₁' × L₁) →
      FinSeq (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × EuclideanSpace ℝ (Fin d)) :=
    fun h2 ↦ h2.map fun p ↦ (liftQ p.1, x₀ + (p.2 : EuclideanSpace ℝ (Fin d)))
  -- Key handoff lemma: on `FinSeq.append hist₁ (liftHist h2)`, `algS.step` delegates directly to
  -- `alg2.step h2`!
  have hstep_phase2 : ∀ h2 : FinSeq (K₁' × L₁),
      algS.step (FinSeq.append hist₁ (liftHist h2)) =
        match alg2.step h2 with
        | .inl out' => Sum.inl (out'.map fun v : L₁ ↦ x₀ + (v : EuclideanSpace ℝ (Fin d)))
        | .inr batch' => Sum.inr (batch'.map liftQ) := by
    intro h2
    let histApp := FinSeq.append hist₁ (liftHist h2)
    have h0App : 0 < histApp.1 := by simp [histApp, FinSeq.append_fst]; omega
    have hget0App : (histApp.2 ⟨0, h0App⟩).2 = x₀ := by
      have heq : (⟨0, h0App⟩ : Fin histApp.1) = Fin.castAdd _ ⟨0, h0₁⟩ := Fin.ext rfl
      dsimp only [histApp]
      rw [heq, FinSeq.append_snd_castAdd]
    have hparseApp : parsePhase1Pairs d histApp (d + 1) 0 {x₀} = (m₁, X₁, true) :=
      parsePhase1Pairs_append_of_halted hparse₁
    have hlen_sub : histApp.1 - (1 + 2 * m₁) = h2.1 := by
      simp only [histApp, liftHist, FinSeq.append_fst, FinSeq.map_fst, hlen₁]
      omega
    have hokApp : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ x₀ ∈ X₁ ∧
        1 + 2 * m₁ ≤ histApp.1 ∧
        ∀ j : Fin (histApp.1 - (1 + 2 * m₁)),
          ((histApp.2 ⟨1 + 2 * m₁ + j.1, by omega⟩).1 : EuclideanSpace ℝ (Fin d)) - x₀ ∈ L₁ ∧
          (histApp.2 ⟨1 + 2 * m₁ + j.1, by omega⟩).2 - x₀ ∈ L₁ := by
      refine ⟨hx₀S, hx₀X₁, by simp [histApp, FinSeq.append_fst, hlen₁], fun j ↦ ?_⟩
      have hj : j.1 < (liftHist h2).1 := by simpa [liftHist] using (by omega : j.1 < h2.1)
      have heq : (⟨1 + 2 * m₁ + j.1, by omega⟩ : Fin histApp.1) =
          Fin.natAdd hist₁.1 ⟨j.1, hj⟩ := Fin.ext (by simp [hlen₁])
      dsimp only [histApp]
      rw [heq, FinSeq.append_snd_natAdd]
      have hj' : j.1 < h2.1 := by simpa [liftHist] using hj
      have hmap_eq : (liftHist h2).2 ⟨j.1, hj⟩ =
          (liftQ (h2.2 ⟨j.1, hj'⟩).1, x₀ + ((h2.2 ⟨j.1, hj'⟩).2 : EuclideanSpace ℝ (Fin d))) :=
        FinSeq.map_snd _ h2 ⟨j.1, hj'⟩
      rw [hmap_eq]
      dsimp only [liftQ]
      simp only [add_sub_cancel_left]
      exact ⟨(h2.2 ⟨j.1, hj'⟩).1.1.2, (h2.2 ⟨j.1, hj'⟩).2.2⟩
    have hproj_eq :
        (⟨histApp.1 - (1 + 2 * m₁), fun j ↦
          let entry := histApp.2 ⟨1 + 2 * m₁ + j.1, by omega⟩
          (⟨⟨(entry.1 : EuclideanSpace ℝ (Fin d)) - x₀, (hokApp.2.2.2 j).1⟩, by
            simp [K₁', shiftedSphereSlice, add_sub_cancel]⟩,
           ⟨entry.2 - x₀, (hokApp.2.2.2 j).2⟩)⟩ : FinSeq (K₁' × L₁)) = h2 := by
      refine Sigma.ext hlen_sub ?_
      rw [Fin.heq_fun_iff hlen_sub]
      intro j
      have hj : j.1 < (liftHist h2).1 := by simpa [liftHist] using (by omega : j.1 < h2.1)
      have heq : (⟨1 + 2 * m₁ + j.1, by omega⟩ : Fin histApp.1) =
          Fin.natAdd hist₁.1 ⟨j.1, hj⟩ := Fin.ext (by simp [hlen₁])
      have hentry : histApp.2 ⟨1 + 2 * m₁ + j.1, by omega⟩ =
          (liftQ (h2.2 ⟨j.1, hj⟩).1, x₀ + ((h2.2 ⟨j.1, hj⟩).2 : EuclideanSpace ℝ (Fin d))) := by
        dsimp only [histApp]
        rw [heq, FinSeq.append_snd_natAdd]
        rfl
      refine Prod.ext ?_ ?_
      · apply Subtype.ext
        apply Subtype.ext
        simp [hentry, liftQ]
      · apply Subtype.ext
        simp [hentry]
    rw [show algS.step histApp = sphereSpecializedStep hd g histApp from
      congrFun (RandomizedQueryAlg.alg_step (sphereSpecializedAlg hd) g) histApp,
      sphereSpecializedStep_of_pos hd g h0App hget0App hparseApp]
    simp only [Bool.true_eq_false, false_and, ↓reduceDIte]
    unfold spherePhase2Step
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hokApp)]
    change (match alg2.step _ with
      | .inl out' => Sum.inl (out'.map fun v : L₁ ↦ x₀ + (v : EuclideanSpace ℝ (Fin d)))
      | .inr batch' => Sum.inr (batch'.map liftQ)) = _
    rw [hproj_eq]
  -- Induction on Phase 2 rounds `s`: `algS.run f (t₁ + 1 + s)` tracks `alg2.run f' s`!
  have hphase2_sim : ∀ s : ℕ,
      algS.run f (t₁ + 1 + s) =
        (FinSeq.append hist₁ (liftHist (alg2.run f' s).1),
         m₁ + 1 + (alg2.run f' s).2.1,
         (alg2.run f' s).2.2.map fun out' ↦
           out'.map fun v : L₁ ↦ x₀ + (v : EuclideanSpace ℝ (Fin d))) := by
    intro s
    have hlhs0 : FinSeq.append hist₁ (liftHist FinSeq.empty) = hist₁ := by
      refine Sigma.ext (by simp [liftHist]) ?_
      rw [Fin.heq_fun_iff (by simp [liftHist])]
      intro i
      have hi' : i.1 < hist₁.1 := by simpa [liftHist] using i.2
      have heq : i = Fin.castAdd (liftHist FinSeq.empty).1 ⟨i.1, hi'⟩ := Fin.ext rfl
      rw [heq, FinSeq.append_snd_castAdd]
      rfl
    induction s with
    | zero =>
      rw [Nat.add_zero, hrunS_t₁_succ, AdaptiveQueryAlg.run_zero]
      have hst0 := hstep_phase2 FinSeq.empty
      rw [hlhs0] at hst0
      rw [hst0]
      cases alg2.step FinSeq.empty <;> simp [hlhs0]
    | succ s ih =>
      have hstep_eq : t₁ + 1 + (s + 1) = (t₁ + 1 + s) + 1 := by omega
      rw [hstep_eq, AdaptiveQueryAlg.run_succ, ih, AdaptiveQueryAlg.run_succ]
      rcases hrun2 : alg2.run f' s with ⟨h2, r2, res2⟩
      cases res2 with
      | some out' => rfl
      | none =>
        dsimp only [Option.map]
        rw [hstep_phase2 h2]
        cases hst2 : alg2.step h2 with
        | inl out' => rfl
        | inr batch' =>
          dsimp only
          have happ_eq :
              FinSeq.append (FinSeq.append hist₁ (liftHist h2))
                ((batch'.map liftQ).map fun q ↦ (q, f q)) =
              FinSeq.append hist₁
                (liftHist (FinSeq.append h2 (batch'.map fun q' ↦ (q', f' q')))) := by
            rw [FinSeq.append_assoc]
            congr 1
            dsimp only [liftHist]
            rw [FinSeq.map_append]
            congr 1
            rw [FinSeq.map_map, FinSeq.map_map]
            congr 1
            funext q'
            dsimp only [Function.comp_apply, f']
            simp [add_sub_cancel]
          rw [happ_eq, hstep_phase2]
          cases alg2.step (FinSeq.append h2 (batch'.map fun q' ↦ (q', f' q'))) <;>
            simp [Nat.add_assoc]
  -- Apply `voronoiCoveringFromInitAlg_terminates` to `alg2` on `(K₁', X₁', H', f')`!
  obtain ⟨out', hout'_set, hterm2⟩ :=
    voronoiCoveringFromInitAlg_terminates hK₁'comp hK₁'ne hX₁'ne hX₁'H' hH'K₁' hf'
  obtain ⟨s₂, hs₂_out, hs₂_r, hs₂_q⟩ := AdaptiveQueryAlg.terminatesWith_iff.mp hterm2
  -- Compute exact affine rank & kissing number bounds!
  have hspan_eq :
      vectorSpan ℝ (X₁ : Set (EuclideanSpace ℝ (Fin d))) =
        vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin d))) := by
    apply le_antisymm (vectorSpan_mono ℝ (Finset.coe_subset.mpr hX₁H))
    have hdir_le := AffineSubspace.direction_le (affineSpan_le.mpr hHsubX₁)
    rwa [direction_affineSpan, direction_affineSpan] at hdir_le
  have hX₁_card : X₁.card = k + 1 := by
    have hfinX := finrank_vectorSpan_add_one_of_affineIndepOn ⟨x₀, hx₀X₁⟩ hX₁ind
    rw [hspan_eq] at hfinX
    omega
  have hk_bounds := finrank_vectorSpan_le_card_sub_one hHne
  have hk_le_n : k ≤ n := by omega
  have hk_le_d : k ≤ d := hk_bounds.2
  have hκ_L₁ : kissingNumber L₁ ≤ min (euclideanKissingNumber n) (euclideanKissingNumber d) := by
    rw [kissingNumber_submodule_eq L₁]
    have hfinL₁ : Module.finrank ℝ L₁ = k :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hspan_eq)
    rw [hfinL₁]
    exact le_min (euclideanKissingNumber_mono hk_le_n) (euclideanKissingNumber_mono hk_le_d)
  -- Assemble the final output, round bound, and query bound!
  let out := out'.map fun v : L₁ ↦ x₀ + (v : EuclideanSpace ℝ (Fin d))
  have hout_set : out.toSet = (H : Set _) := by
    ext y
    rw [FinSeq.mem_toSet_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem' : out'.2 i ∈ (H' : Set L₁) := hout'_set ▸ FinSeq.mem_toSet_self out' i
      rcases Finset.mem_image.mp hmem' with ⟨⟨h, hhH⟩, _, hheq⟩
      have : ((out'.2 i : L₁) : EuclideanSpace ℝ (Fin d)) = h - x₀ :=
        (congrArg Subtype.val hheq).symm
      change x₀ + ((out'.2 i : L₁) : EuclideanSpace ℝ (Fin d)) ∈ (H : Set _)
      rw [this, add_sub_cancel]
      exact hhH
    · intro hyH
      have hv_mem : (⟨y - x₀, hH_sub_L₁ y hyH⟩ : L₁) ∈ out'.toSet := by
        rw [hout'_set]
        exact Finset.mem_image.mpr ⟨⟨y, hyH⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨i, hi⟩ := FinSeq.mem_toSet_iff.mp hv_mem
      refine ⟨i, ?_⟩
      have : ((out'.2 i : L₁) : EuclideanSpace ℝ (Fin d)) = y - x₀ := congrArg Subtype.val hi
      change x₀ + ((out'.2 i : L₁) : EuclideanSpace ℝ (Fin d)) = y
      rw [this, add_sub_cancel]
  have hsim_s₂ := hphase2_sim s₂
  have hs₂_out' : (alg2.run f' s₂).2.2 = some out' := hs₂_out
  have hs₂_r' : (alg2.run f' s₂).2.1 ≤ 2 * H'.card - X₁'.card := hs₂_r
  have hs₂_q' : (alg2.run f' s₂).1.1 ≤ (2 * H'.card - X₁'.card) * kissingNumber L₁ := hs₂_q
  refine ⟨out, hout_set, AdaptiveQueryAlg.terminatesWith_iff.mpr ⟨t₁ + 1 + s₂, ?_, ?_, ?_⟩⟩
  · rw [hsim_s₂]
    dsimp only
    rw [hs₂_out']
    rfl
  · rw [hsim_s₂]
    dsimp only
    rw [hH'card, hHcard, hX₁'card, hX₁_card] at hs₂_r'
    omega
  · rw [hsim_s₂]
    dsimp only
    rw [FinSeq.append_fst]
    dsimp only [liftHist]
    rw [FinSeq.map_fst]
    rw [hH'card, hHcard, hX₁'card, hX₁_card] at hs₂_q'
    have hq1_le : hist₁.1 ≤ 2 * n + 3 := by omega
    have hq2_le : (alg2.run f' s₂).1.1 ≤
        2 * n * min (euclideanKissingNumber n) (euclideanKissingNumber d) := by
      calc
        (alg2.run f' s₂).1.1 ≤ (2 * n - (k + 1)) * kissingNumber L₁ := hs₂_q'
        _ ≤ (2 * n) * kissingNumber L₁ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ (2 * n) * min (euclideanKissingNumber n) (euclideanKissingNumber d) :=
          Nat.mul_le_mul_left _ hκ_L₁
    omega

end SphereAlgorithm

end Papers.arxiv_2608_07352

