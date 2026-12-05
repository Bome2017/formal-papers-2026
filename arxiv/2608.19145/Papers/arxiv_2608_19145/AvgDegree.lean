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

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Data.Set.Card

import Papers.arxiv_2608_19145.LargeSpectralRadius
import Papers.arxiv_2608_19145.ExplorationProcess
import Papers.arxiv_2608_19145.DeferredIteration
import Papers.arxiv_2608_19145.SpectralWeights
import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Supercritical Percolation Threshold by Average Degree (`thm:main avg degree`)

This module formalizes Theorem `thm:main avg degree` from Christoph–Morawski–Wigderson
(`arXiv:2608.19145`, `alternative.tex`, Sections 1.1 and 4.2) under standard Lean axioms, proving
that for every `ε > 0` there exists `γ > 0` such that on finite graphs of average degree `d > 0`
with `p ≥ (1 + ε) / d`, the percolated graph `G_p` contains a connected component of order at
least `γ d` with probability `1 - o(1)` as `|V| → ∞`.

## Main declarations

- `Papers.«arxiv-2608.19145».isUpperSet_exists_component_ncard_ge`: upper-set property of the
  event that `G.bondOpenGraph ω` has a connected component of `ncard` at least `thr`.
- `Papers.«arxiv-2608.19145».bondMeasure_real_exists_component_ncard_ge_mono`: monotonicity in `p`
  of the probability of having a connected component of `ncard` at least `thr`.
- `Papers.«arxiv-2608.19145».main_avg_degree`: main theorem (`thm:main avg degree`).
-/

public section

namespace Papers.arxiv_2608_19145

open scoped Matrix
open MeasureTheory ProbabilityTheory unitInterval

/-! ### 1. Monotonicity of the Giant-Component Event -/

/-- Over a finite vertex type, having a connected component of `G.bondOpenGraph ω` with `ncard`
at least `thr` is an upper set in the edge configuration `ω`. -/
theorem isUpperSet_exists_component_ncard_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    (thr : ℝ) :
    IsUpperSet {ω : G.edgeSet → Bool |
      ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)} := by
  intro ω₁ ω₂ hle ⟨C, hC⟩
  obtain ⟨v, hv⟩ := C.nonempty_supp
  have hCeq : C = (G.bondOpenGraph ω₁).connectedComponentMk v :=
    ((SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv).symm
  refine ⟨(G.bondOpenGraph ω₂).connectedComponentMk v, hC.trans (Nat.cast_le.mpr ?_)⟩
  refine Set.ncard_le_ncard (fun u hu ↦ ?_) (Set.toFinite _)
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hCeq, SimpleGraph.ConnectedComponent.eq] at hu
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact hu.mono (G.bondOpenGraph_mono hle)

/-- Over a finite vertex type, the `G.bondMeasure p` probability of having a connected component
of `ncard` at least `thr` is monotone in `p : unitInterval`. -/
theorem bondMeasure_real_exists_component_ncard_ge_mono {V : Type*} [Finite V]
    (G : SimpleGraph V) {p q : unitInterval} (hpq : p ≤ q) (thr : ℝ) :
    (G.bondMeasure p).real
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)} ≤
      (G.bondMeasure q).real
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)} := by
  have : Finite G.edgeSet := inferInstance
  have hm :
      MeasurableSet {ω : G.edgeSet → Bool |
        ∃ C : (G.bondOpenGraph ω).ConnectedComponent, thr ≤ (C.supp.ncard : ℝ)} := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  rw [G.bondMeasure_def, G.bondMeasure_def]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq
    (isUpperSet_exists_component_ncard_ge G thr) hm

/-! ### 2. Step Eigenvector Selection and Quantitative Regime Helpers -/

private noncomputable def stepEigvec {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (_hS : Nonempty ↥(Sᶜ : Set V)) : ↥(Sᶜ : Set V) → ℝ :=
  Classical.choose
    (exists_linf_unit_nonneg_eigenvector_adjSpectralRadius (G.induce (Sᶜ : Set V)))

private noncomputable def stepVertex {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj]
    (_hS : Nonempty ↥(Sᶜ : Set V)) : ↥(Sᶜ : Set V) :=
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

private lemma exp_neg_max_zero_log_le {a : ℝ} (ha : 0 < a) :
    Real.exp (-max 0 (Real.log a⁻¹)) ≤ a := by
  have h1 : -max 0 (Real.log a⁻¹) ≤ Real.log a := by
    rw [← neg_neg (Real.log a), ← Real.log_inv]
    exact neg_le_neg (le_max_right _ _)
  exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log ha)

private lemma avg_degree_dense {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε' γ₁ c₁ γ δ : ℝ} (hε0 : 0 < ε') (hγ_pos : 0 < γ) (hγγ₁ : γ ≤ γ₁)
    (hn1 : 1 ≤ Fintype.card V) (hd_pos : 0 < G.averageDegree)
    (hn3 : (Fintype.card V : ℝ) ^ 3 ≤ G.averageDegree ^ 4)
    (hK_exp : Real.exp (-c₁ * Real.sqrt (Real.sqrt (Fintype.card V : ℝ))) ≤ δ)
    {p₀ : unitInterval} (hp₀ : (p₀ : ℝ) = (1 + ε') / G.averageDegree)
    (hsup : ∀ {K : ℝ}, 0 < K → K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius →
      ∀ {p : unitInterval}, (1 + ε') / G.adjSpectralRadius ≤ (p : ℝ) →
      1 - Real.exp (-c₁ * K) ≤ (G.bondMeasure p).real
        {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ₁ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)}) :
    1 - δ ≤ (G.bondMeasure p₀).real
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
        γ * G.averageDegree ≤ (C.supp.ncard : ℝ)} := by
  let n : ℝ := (Fintype.card V : ℝ)
  let d : ℝ := G.averageDegree
  let K : ℝ := Real.sqrt (Real.sqrt n)
  have hn_ge1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hn1
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hK4 : K ^ 4 = n := by
    dsimp only [K]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg n),
      Real.sq_sqrt (by linarith)]
  have hmax_le_n : (G.maxDegree : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast G.maxDegree_lt_card_verts.le
  have hK_max_nn : 0 ≤ K * Real.sqrt (G.maxDegree : ℝ) :=
    mul_nonneg hK_pos.le (Real.sqrt_nonneg _)
  have hpow4 : (K * Real.sqrt (G.maxDegree : ℝ)) ^ 4 ≤ d ^ 4 := by
    have hsq4 : (Real.sqrt (G.maxDegree : ℝ)) ^ 4 = (G.maxDegree : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [mul_pow, hK4, hsq4]
    have hmax2 : (G.maxDegree : ℝ) ^ 2 ≤ n ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le_n 2
    have hmul : n * (G.maxDegree : ℝ) ^ 2 ≤ n * n ^ 2 :=
      mul_le_mul_of_nonneg_left hmax2 (by linarith)
    have hn3' : n * n ^ 2 ≤ d ^ 4 := by nlinarith [hn3]
    exact hmul.trans hn3'
  have hKd : K * Real.sqrt (G.maxDegree : ℝ) ≤ d :=
    (pow_le_pow_iff_left₀ hK_max_nn hd_pos.le (by norm_num : 4 ≠ 0)).mp hpow4
  have hd_lam : d ≤ G.adjSpectralRadius := averageDegree_le_adjSpectralRadius G
  have hK_lam : K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius := hKd.trans hd_lam
  have hp_lam : (1 + ε') / G.adjSpectralRadius ≤ (p₀ : ℝ) := by
    rw [hp₀]
    exact div_le_div_of_nonneg_left (by linarith) hd_pos hd_lam
  have hprob := hsup hK_pos hK_lam hp_lam
  have hsub :
      {ω : G.edgeSet → Bool |
        ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ₁ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} ⊆
      {ω : G.edgeSet → Bool |
        ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
          γ * d ≤ (C.supp.ncard : ℝ)} := by
    rintro ω ⟨C, hC⟩
    have hγ_mul : γ * d ≤ γ₁ * G.adjSpectralRadius :=
      mul_le_mul hγγ₁ hd_lam hd_pos.le (hγ_pos.le.trans hγγ₁)
    exact ⟨C, hγ_mul.trans hC⟩
  have hmono :
      (G.bondMeasure p₀).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ₁ * G.adjSpectralRadius ≤ (C.supp.ncard : ℝ)} ≤
        (G.bondMeasure p₀).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * d ≤ (C.supp.ncard : ℝ)} :=
    measureReal_mono hsub
  linarith

private lemma avg_degree_sparse {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε' γ δ : ℝ} (hε0 : 0 < ε') (hε1 : ε' ≤ 1) (hγ0 : 0 < γ) (hγ_le : γ ≤ (ε' / 2) / 6 / 2)
    (hn1 : 1 ≤ Fintype.card V) (hd_pos : 0 < G.averageDegree)
    (h1εd : 1 + ε' ≤ G.averageDegree)
    (hd4 : G.averageDegree ^ 4 < (Fintype.card V : ℝ) ^ 3)
    {p₀ : unitInterval} (hp₀ : (p₀ : ℝ) = (1 + ε') / G.averageDegree)
    (h6_le : 6 ≤ Real.sqrt (ε' / 16) * Real.sqrt (Real.sqrt (Real.sqrt (Fintype.card V : ℝ))))
    (hexp1 : Real.exp (-(ε' ^ 2 / 72) *
      ((1 / 2) * Real.sqrt (ε' / 16) *
        Real.sqrt (Real.sqrt (Real.sqrt (Fintype.card V : ℝ))))) ≤ δ / 2)
    (hexp2 : 32 * Real.exp (-((1 / 2) * Real.sqrt (ε' / 16) *
      Real.sqrt (Real.sqrt (Real.sqrt (Fintype.card V : ℝ)))) / 32) ≤ δ / 2) :
    1 - δ ≤ (G.bondMeasure p₀).real
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
        γ * G.averageDegree ≤ (C.supp.ncard : ℝ)} := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  let d : ℝ := G.averageDegree
  let n8 : ℝ := Real.sqrt (Real.sqrt (Real.sqrt n))
  have hn_pos : 0 < n := by
    have : 0 < Fintype.card V := by omega
    exact Nat.cast_pos.mpr this
  have hn8_nn : 0 ≤ n8 := Real.sqrt_nonneg _
  have hn8_sq : n8 ^ 2 = Real.sqrt (Real.sqrt n) := by
    dsimp only [n8]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hn8_4 : n8 ^ 4 = Real.sqrt n := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hn8_sq]
    exact Real.sq_sqrt (Real.sqrt_nonneg n)
  have hn8_8 : n8 ^ 8 = n := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hn8_4]
    exact Real.sq_sqrt hn_pos.le
  have hnd_gt : (n8 ^ 2) ^ 4 < (n / d) ^ 4 := by
    have heq : (n8 ^ 2) ^ 4 = n := by
      rw [← pow_mul, hn8_8]
    rw [heq, div_pow]
    refine (lt_div_iff₀ (pow_pos hd_pos 4)).mpr ?_
    have hmul : n * d ^ 4 < n * n ^ 3 := mul_lt_mul_of_pos_left hd4 hn_pos
    have hid : n * n ^ 3 = n ^ 4 := by ring
    linarith
  have hn8_sq_lt : n8 ^ 2 < n / d :=
    (pow_lt_pow_iff_left₀ (sq_nonneg n8) (div_nonneg hn_pos.le hd_pos.le)
      (by norm_num : 4 ≠ 0)).mp hnd_gt
  have hn8_le_sqnd : n8 ≤ Real.sqrt (n / d) := by
    have hsq := Real.sqrt_le_sqrt hn8_sq_lt.le
    rwa [Real.sqrt_sq hn8_nn] at hsq
  let x : ℝ := Real.sqrt (ε' * n / (16 * d))
  have hx_eq : x = Real.sqrt (ε' / 16) * Real.sqrt (n / d) := by
    dsimp only [x]
    rw [show ε' * n / (16 * d) = (ε' / 16) * (n / d) by ring]
    exact Real.sqrt_mul (by positivity) (n / d)
  have hx_ge_n8 : Real.sqrt (ε' / 16) * n8 ≤ x := by
    rw [hx_eq]
    exact mul_le_mul_of_nonneg_left hn8_le_sqnd (Real.sqrt_nonneg _)
  have hx_ge6 : 6 ≤ x := h6_le.trans hx_ge_n8
  let T : ℕ := Nat.floor x
  have hT_ge6 : (6 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Nat.le_floor (by exact_mod_cast hx_ge6) : 6 ≤ T)
  have hT_le_x : (T : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hT_ge_half : (1 / 2) * Real.sqrt (ε' / 16) * n8 ≤ (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    change x < (T : ℝ) + 1 at hlt
    have h1 : (1 / 2) * x ≤ (T : ℝ) := by linarith
    have h2 : (1 / 2) * Real.sqrt (ε' / 16) * n8 ≤ (1 / 2) * x := by linarith
    exact h2.trans h1
  have hT_sq : (T : ℝ) ^ 2 ≤ ε' * n / (16 * d) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le_x 2
    have hxsq : x ^ 2 = ε' * n / (16 * d) := Real.sq_sqrt (by positivity)
    linarith
  have hp₀_pos : 0 < (p₀ : ℝ) := by rw [hp₀]; positivity
  have hd_ge1 : 1 ≤ d := by linarith
  let vPick : (S : Finset V) → (Finset.univ \ S).Nonempty → V :=
    fun S hS ↦ (stepVertex G S (nonempty_compl_of_sdiff hS)).1
  have hvPick : ∀ S hS, vPick S hS ∈ Finset.univ \ S := fun S hS ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (stepVertex G S (nonempty_compl_of_sdiff hS)).2⟩
  let winPred : Finset V → Finset V → Prop := fun _ C ↦ γ * d ≤ (C.card : ℝ)
  let failPred : Finset V → Finset V → Prop :=
    fun S C ↦ (T : ℝ) * d ^ 2 ≤ ∑ x ∈ C with x ∉ S, ((G.neighborFinset x \ S).card : ℝ)
  let Inv : ℕ → Finset V → Prop := fun t S ↦
    (G.edgeFinset.card : ℝ) - (t : ℝ) * ((T : ℝ) * d ^ 2) ≤
      ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ)
  have hI_init : Inv 0 ∅ := by
    dsimp only [Inv]
    have h := card_edgeFinset_induce_compl_ge G ∅
    simp only [Finset.sum_empty, sub_zero] at h
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact h
  have hInv_avg : ∀ {t : ℕ} {S : Finset V}, t ≤ T → Inv t S →
      0 < (G.induce (Sᶜ : Set V)).edgeFinset.card ∧
      (1 - ε' / 8) * d ≤ (G.induce (Sᶜ : Set V)).averageDegree := by
    intro t S ht hIS
    have havg_eq : n * d / 2 = (G.edgeFinset.card : ℝ) := by
      dsimp only [n, d]
      rw [G.averageDegree_def]
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_ne]
    have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    have hdel_le : (t : ℝ) * ((T : ℝ) * d ^ 2) ≤ (ε' / 8) * (G.edgeFinset.card : ℝ) := by
      have h1 : (t : ℝ) * ((T : ℝ) * d ^ 2) ≤ (T : ℝ) ^ 2 * d ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ (T : ℝ) * d ^ 2)
        linarith
      have h2 : (T : ℝ) ^ 2 * d ^ 2 ≤ (ε' * n / (16 * d)) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hT_sq (sq_nonneg d)
      have hid : (ε' * n / (16 * d)) * d ^ 2 = (ε' / 8) * (n * d / 2) := by
        field_simp [hd_pos.ne']
        ring
      have h3 : (ε' / 8) * (n * d / 2) = (ε' / 8) * (G.edgeFinset.card : ℝ) := by
        rw [havg_eq]
      linarith
    have hcard_ge : (1 - ε' / 8) * (n * d / 2) ≤
        ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) := by
      have hid : (1 - ε' / 8) * (n * d / 2) =
          (G.edgeFinset.card : ℝ) - (ε' / 8) * (G.edgeFinset.card : ℝ) := by
        rw [← havg_eq]
        ring
      rw [hid]
      linarith [hIS, hdel_le]
    have h18_pos : 0 < 1 - ε' / 8 := by linarith
    have hcard_pos_r : (0 : ℝ) < ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) :=
      lt_of_lt_of_le (by positivity) hcard_ge
    have hcard_pos : 0 < (G.induce (Sᶜ : Set V)).edgeFinset.card := by exact_mod_cast hcard_pos_r
    have hsub_ne : Nonempty ↥(Sᶜ : Set V) := by
      obtain ⟨e, _⟩ := Finset.card_pos.mp hcard_pos
      induction e using Sym2.ind with
      | _ a _ => exact ⟨a⟩
    have hsub_card_pos : (0 : ℝ) < (Fintype.card ↥(Sᶜ : Set V) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsub_card_le : (Fintype.card ↥(Sᶜ : Set V) : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast card_induce_compl_le S
    have havg_ge : (1 - ε' / 8) * d ≤ (G.induce (Sᶜ : Set V)).averageDegree := by
      rw [(G.induce (Sᶜ : Set V)).averageDegree_def]
      have h1 : (1 - ε' / 8) * d = (2 * ((1 - ε' / 8) * (n * d / 2))) / n := by
        field_simp [hn_pos.ne']
      have h2 : (2 * ((1 - ε' / 8) * (n * d / 2))) / n ≤
          (2 * ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ)) / n :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have h3 : (2 * ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ)) / n ≤
          (2 * ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ)) /
            (Fintype.card ↥(Sᶜ : Set V) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hsub_card_pos hsub_card_le
      linarith
    exact ⟨hcard_pos, havg_ge⟩
  have hI_nonempty : ∀ t ≤ T, ∀ S, Inv t S → (Finset.univ \ S).Nonempty := by
    intro t ht S hIS
    obtain ⟨hcard_pos, _⟩ := hInv_avg ht hIS
    obtain ⟨e, _⟩ := Finset.card_pos.mp hcard_pos
    induction e using Sym2.ind with
    | _ a _ => exact ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
  have hI_step : ∀ t < T, ∀ S C, Inv t S → ¬ winPred S C → ¬ failPred S C →
      Inv (t + 1) (S ∪ C) := by
    intro t _ S C hIS _ hnf
    dsimp only [failPred] at hnf
    push Not at hnf
    have hdel := card_edgeFinset_induce_union_compl_ge' G S C
    dsimp only [Inv] at hIS ⊢
    push_cast
    linarith
  have hsub_cond : ∀ t (ht : t < T) S (hIS : Inv t S),
      let lamSub := (G.induce (Sᶜ : Set V)).adjSpectralRadius
      0 < lamSub ∧ (1 + ε' / 2) / lamSub ≤ (p₀ : ℝ) ∧ (1 / 2) * d ≤ lamSub := by
    intro t ht S hIS
    have havg_ge := (hInv_avg ht.le hIS).2
    have hlam_ge : (1 - ε' / 8) * d ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
      havg_ge.trans (averageDegree_le_adjSpectralRadius (G.induce (Sᶜ : Set V)))
    have h18_pos : 0 < 1 - ε' / 8 := by linarith
    have hlam_pos : 0 < (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
      have : 0 < (1 - ε' / 8) * d := mul_pos h18_pos hd_pos
      linarith
    have hhalf : (1 / 2) * d ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
      have : (1 / 2) * d ≤ (1 - ε' / 8) * d := mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
      exact this.trans hlam_ge
    have hp_sub : (1 + ε' / 2) / (G.induce (Sᶜ : Set V)).adjSpectralRadius ≤ (p₀ : ℝ) := by
      have h1 : (1 + ε' / 2) / (G.induce (Sᶜ : Set V)).adjSpectralRadius ≤
          (1 + ε' / 2) / ((1 - ε' / 8) * d) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h18_pos hd_pos) hlam_ge
      have hpoly : 1 + ε' / 2 ≤ (1 + ε') * (1 - ε' / 8) := by
        have hdiff : (1 + ε') * (1 - ε' / 8) - (1 + ε' / 2) = ε' * (3 - ε') / 8 := by ring
        have hnn : 0 ≤ ε' * (3 - ε') / 8 :=
          div_nonneg (mul_nonneg hε0.le (by linarith)) (by norm_num)
        linarith
      have h2 : (1 + ε' / 2) / ((1 - ε' / 8) * d) ≤
          ((1 + ε') * (1 - ε' / 8)) / ((1 - ε' / 8) * d) :=
        div_le_div_of_nonneg_right hpoly (mul_pos h18_pos hd_pos).le
      have hcancel : ((1 + ε') * (1 - ε' / 8)) / ((1 - ε' / 8) * d) = (1 + ε') / d := by
        have h18_ne : 1 - ε' / 8 ≠ 0 := h18_pos.ne'
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp
        exact div_self (by linarith)
      rw [hp₀]
      exact (h1.trans h2).trans_eq hcancel
    exact ⟨hlam_pos, hp_sub, hhalf⟩
  have hwin_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p₀).real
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
      (fun y ↦ (neighbor_sum_eq_of_adjMatrix_mulVec (G.induce (Sᶜ : Set V))
        (stepEigvec_mulVec G S hne) y).ge) vSub 1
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
        have hγ_mul : γ * d ≤ ((ε' / 2) / 6) * (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
          have h1 : γ * d ≤ (((ε' / 2) / 6) / 2) * d := mul_le_mul_of_nonneg_right hγ_le hd_pos.le
          have h2 : (((ε' / 2) / 6) / 2) * d = ((ε' / 2) / 6) * ((1 / 2) * d) := by ring
          have h3 : ((ε' / 2) / 6) * ((1 / 2) * d) ≤
              ((ε' / 2) / 6) * (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
            mul_le_mul_of_nonneg_left hhalf (by positivity)
          linarith
        exact hη.le.trans hγ_mul
      · have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ (stepEigvec_mem_Icc G S hne y).1
        have hmem := self_mem_clusterFinset (G.induce (Sᶜ : Set V)) η vSub
        have h1 := le_weightSum_of_mem (fun y _ ↦ hw_nn y) hmem
        have hv1 : w vSub = 1 := by rw [hvSub_eq]; exact stepEigvec_vertex_eq_one G S hne
        linarith
    have hexp : Real.exp (-(ε' / 2) ^ 2 * 1 / 18) = Real.exp (-ε' ^ 2 / 72) := by
      congr 1; ring
    exact (measureReal_mono hsub).trans (htail.trans_eq hexp)
  have hfail_prob : ∀ t (ht : t < T) S (hIS : Inv t S),
      ((G.induce (Sᶜ : Set V)).bondMeasure p₀).real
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
              Subtype.val)} ≤ Real.exp (-(T : ℝ) * d / 16) := by
    intro t ht S hIS
    let hS := hI_nonempty t (Nat.le_of_lt ht) S hIS
    let vSub : ↥(Sᶜ : Set V) := ⟨vPick S hS, (Finset.mem_sdiff.mp (hvPick S hS)).2⟩
    have htail := cluster_degree_sum_tail (G.induce (Sᶜ : Set V)) hp₀_pos vSub hT_ge6
    have hp₀_inv_eq : (p₀ : ℝ)⁻¹ = d / (1 + ε') := by rw [hp₀, inv_div]
    have hp₀_inv_le_d : (p₀ : ℝ)⁻¹ ≤ d := by
      rw [hp₀_inv_eq]
      exact div_le_self hd_pos.le (by linarith)
    have hsub :
        {η | ¬ winPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val) ∧
          failPred S
            ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).image Subtype.val)} ⊆
        {η | ((clusterFinset (G.induce (Sᶜ : Set V)) η vSub).card : ℝ) ≤ (p₀ : ℝ)⁻¹ ∧
          (T : ℝ) * (p₀ : ℝ)⁻¹ ^ 2 ≤
            ∑ y ∈ clusterFinset (G.induce (Sᶜ : Set V)) η vSub,
              ((G.induce (Sᶜ : Set V)).degree y : ℝ)} := by
      intro η ⟨hηw, hηf⟩
      dsimp only [Set.mem_ofPred_eq, winPred, failPred] at hηw hηf ⊢
      push Not at hηw
      let Csub := clusterFinset (G.induce (Sᶜ : Set V)) η vSub
      refine ⟨?_, ?_⟩
      · have hcard : Csub.card = (Csub.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        rw [hcard]
        have hγ_inv : γ * d ≤ (p₀ : ℝ)⁻¹ := by
          rw [hp₀_inv_eq]
          have hγ_half : γ ≤ 1 / 2 := hγ_le.trans (by linarith)
          have hfrac : 1 / 2 ≤ 1 / (1 + ε') :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have h1 : γ * d ≤ (1 / (1 + ε')) * d :=
            mul_le_mul_of_nonneg_right (hγ_half.trans hfrac) hd_pos.le
          linarith [show (1 / (1 + ε')) * d = d / (1 + ε') by ring]
        exact hηw.le.trans hγ_inv
      · have hsum_eq :
            ∑ y ∈ Csub, ((G.induce (Sᶜ : Set V)).degree y : ℝ) =
              ∑ y ∈ Csub.image Subtype.val with y ∉ S, ((G.neighborFinset y \ S).card : ℝ) := by
          refine Finset.sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
          · intro y hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy, y.2⟩
          · intro y hy
            obtain ⟨hy_img, _⟩ := Finset.mem_filter.mp hy
            obtain ⟨z, hzC, rfl⟩ := Finset.mem_image.mp hy_img
            exact ⟨z, hzC, rfl⟩
          · intro y _
            exact congrArg Nat.cast (degree_induce_compl_eq G S y)
        have hsq_le : (p₀ : ℝ)⁻¹ ^ 2 ≤ d ^ 2 :=
          pow_le_pow_left₀ (inv_pos.mpr hp₀_pos).le hp₀_inv_le_d 2
        have hT_mul : (T : ℝ) * (p₀ : ℝ)⁻¹ ^ 2 ≤ (T : ℝ) * d ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg T)
        rw [hsum_eq]
        exact hT_mul.trans hηf
    have hexp_le : Real.exp (-(T : ℝ) / (8 * (p₀ : ℝ))) ≤ Real.exp (-(T : ℝ) * d / 16) := by
      rw [Real.exp_le_exp, hp₀]
      change -(T : ℝ) / (8 * ((1 + ε') / d)) ≤ -(T : ℝ) * d / 16
      have hp_le : 8 * ((1 + ε') / d) ≤ 16 / d := by
        have hid : 8 * ((1 + ε') / d) = (8 * (1 + ε')) / d := by ring
        rw [hid]
        exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
      have hdiv1 : (T : ℝ) * d / 16 = (T : ℝ) / (16 / d) := by
        field_simp [hd_pos.ne']
      have hdiv2 : (T : ℝ) / (16 / d) ≤ (T : ℝ) / (8 * ((1 + ε') / d)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by positivity) hp_le
      rw [neg_div]
      have hdiv3 : -((T : ℝ) * d / 16) = -(T : ℝ) * d / 16 := by ring
      linarith
    exact (measureReal_mono hsub).trans (htail.trans hexp_le)
  have hiter := iterRun_nowin_measureReal_le G p₀ vPick hvPick winPred failPred T
    (Real.exp (-ε' ^ 2 / 72)) (Real.exp (-(T : ℝ) * d / 16))
    (Real.exp_pos _).le (Real.exp_pos _).le Inv hI_init hI_nonempty hI_step hwin_prob hfail_prob
  have hno_giant := no_giant_subset_iterRun_nowin G vPick winPred failPred
    (fun C ↦ γ * d ≤ (C.card : ℝ)) (fun _ _ h ↦ h) T
  let E : Set (G.edgeSet → Bool) :=
    {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, γ * d ≤ (C.supp.ncard : ℝ)}
  have hsub_compl : Eᶜ ⊆ {ω | (iterRun G vPick winPred failPred ω T).nowin = true} := by
    intro ω hω
    refine hno_giant (fun C hC ↦ ?_)
    rw [← Set.ncard_eq_toFinset_card] at hC
    exact hω ⟨C, hC⟩
  have hmE : MeasurableSet E := by
    rw [measurableSpace_pi_bool_eq_top]
    exact MeasurableSpace.measurableSet_top
  have hcompl : (G.bondMeasure p₀).real Eᶜ = 1 - (G.bondMeasure p₀).real E := by
    rw [measureReal_compl hmE]
    simp
  have hterm1 : Real.exp (-ε' ^ 2 / 72) ^ T ≤ δ / 2 := by
    rw [← Real.exp_nat_mul]
    have hmul : -(ε' ^ 2 / 72) * ((1 / 2) * Real.sqrt (ε' / 16) * n8) ≥
        (T : ℝ) * (-ε' ^ 2 / 72) := by
      have h1 := mul_le_mul_of_nonneg_right hT_ge_half (by positivity : 0 ≤ ε' ^ 2 / 72)
      linarith
    exact (Real.exp_le_exp.mpr hmul).trans hexp1
  have hterm2 : (T : ℝ) * Real.exp (-(T : ℝ) * d / 16) ≤ δ / 2 := by
    let u : ℝ := (T : ℝ) * d / 32
    have hu_pos : 0 < u := by positivity
    have hT_exp : (T : ℝ) * Real.exp (-u) ≤ 32 := by
      have hexp_ge : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hinv : Real.exp (-u) ≤ u⁻¹ := by
        rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos u) hu_pos).mpr hexp_ge
      have h1 : (T : ℝ) * Real.exp (-u) ≤ (T : ℝ) / u := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg T)
      have hid : (T : ℝ) / u = 32 / d := by
        dsimp only [u]
        have hT_ne : (T : ℝ) ≠ 0 := by linarith
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp
      have h32 : 32 / d ≤ 32 := div_le_self (by norm_num) hd_ge1
      linarith
    have hexp_u : Real.exp (-u) ≤ Real.exp (-((1 / 2) * Real.sqrt (ε' / 16) * n8) / 32) := by
      rw [Real.exp_le_exp]
      have h1 : (1 / 2) * Real.sqrt (ε' / 16) * n8 ≤ (T : ℝ) * d := by
        have hd_mul : (T : ℝ) * 1 ≤ (T : ℝ) * d := mul_le_mul_of_nonneg_left hd_ge1 (by linarith)
        linarith
      dsimp only [u]
      linarith
    have hsplit : -(T : ℝ) * d / 16 = -u + -u := by dsimp only [u]; ring
    have hprod : (T : ℝ) * Real.exp (-(T : ℝ) * d / 16) ≤
        32 * Real.exp (-((1 / 2) * Real.sqrt (ε' / 16) * n8) / 32) := by
      rw [hsplit, Real.exp_add, ← mul_assoc]
      exact mul_le_mul hT_exp hexp_u (Real.exp_pos (-u)).le (by norm_num)
    exact hprod.trans hexp2
  have hprob_le : 1 - (G.bondMeasure p₀).real E ≤ δ :=
    hcompl ▸ ((measureReal_mono hsub_compl).trans hiter).trans (by linarith)
  linarith

/-! ### 3. Main Theorem (`thm:main avg degree`) -/

/-- **Theorem (`thm:main avg degree`)**: For every `ε > 0`, there exists `γ > 0` such that if `G`
is a finite graph with average degree `d(G) > 0` and `(1 + ε) / d(G) ≤ p`, then `G_p` contains a
connected component of order at least `γ d(G)` with probability `1 - o(1)` as `|V| → ∞`. -/
theorem main_avg_degree.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {p : unitInterval},
        N ≤ Fintype.card V → 0 < G.averageDegree → (1 + ε) / G.averageDegree ≤ (p : ℝ) →
        1 - δ ≤ (G.bondMeasure p).real
          {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent,
            γ * G.averageDegree ≤ (C.supp.ncard : ℝ)} := by
  let ε' : ℝ := min ε 1
  have hε0 : 0 < ε' := lt_min hε zero_lt_one
  have hε1 : ε' ≤ 1 := min_le_right ε 1
  have hε' : ε' ≤ ε := min_le_left ε 1
  obtain ⟨γ₁, c₁, hγ₁, hc₁, hsup⟩ := main_large_lambda_supercritical.{u} hε0
  let γ : ℝ := min γ₁ ((ε' / 2) / 6 / 2)
  have hγ_pos : 0 < γ := lt_min hγ₁ (by positivity)
  refine ⟨γ, hγ_pos, fun {δ} hδ ↦ ?_⟩
  let s : ℝ := Real.sqrt (ε' / 16)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let B₁ : ℝ := max 0 (Real.log δ⁻¹)
  let B₂ : ℝ := max 0 (Real.log (2 / δ))
  let B₃ : ℝ := max 0 (Real.log (64 / δ))
  let M : ℝ := max (max 1 (B₁ / c₁))
    (max (6 / s) (max (B₂ / ((ε' ^ 2 / 72) * (1 / 2) * s)) (32 * B₃ / ((1 / 2) * s))))
  have hM_ge1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_nn : 0 ≤ M := by linarith
  let N : ℕ := Nat.ceil (M ^ 8)
  refine ⟨N, ?_⟩
  intro V _ G _ p hNV hd_pos hp
  let d : ℝ := G.averageDegree
  have h1εd_le_p : (1 + ε') / d ≤ (p : ℝ) := by
    have h1 : (1 + ε') / d ≤ (1 + ε) / d :=
      div_le_div_of_nonneg_right (by linarith) hd_pos.le
    exact h1.trans hp
  have h1εd : 1 + ε' ≤ d := (div_le_one hd_pos).mp (h1εd_le_p.trans p.2.2)
  let p₀ : unitInterval := ⟨(1 + ε') / d, by positivity, (div_le_one hd_pos).mpr h1εd⟩
  have hp₀_le : p₀ ≤ p := h1εd_le_p
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (pow_pos (by linarith) 8)
  have hn1 : 1 ≤ Fintype.card V := hN1.trans hNV
  let n : ℝ := (Fintype.card V : ℝ)
  let n8 : ℝ := Real.sqrt (Real.sqrt (Real.sqrt n))
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hn8_nn : 0 ≤ n8 := Real.sqrt_nonneg _
  have hn8_sq : n8 ^ 2 = Real.sqrt (Real.sqrt n) :=
    Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt n))
  have hn8_8 : n8 ^ 8 = n := by
    rw [show (8 : ℕ) = 2 * 2 * 2 by rfl, pow_mul, pow_mul, hn8_sq,
      Real.sq_sqrt (Real.sqrt_nonneg n), Real.sq_sqrt hn_nn]
  have hM_le_n8 : M ≤ n8 := by
    have hM8 : M ^ 8 ≤ n8 ^ 8 := by
      have hceil : M ^ 8 ≤ n := Nat.ceil_le.mp hNV
      linarith [hn8_8]
    exact (pow_le_pow_iff_left₀ hM_nn hn8_nn (by norm_num : 8 ≠ 0)).mp hM8
  have hmono_p := bondMeasure_real_exists_component_ncard_ge_mono G hp₀_le (γ * d)
  suffices h0 : 1 - δ ≤ (G.bondMeasure p₀).real
      {ω | ∃ C : (G.bondOpenGraph ω).ConnectedComponent, γ * d ≤ (C.supp.ncard : ℝ)} from
    h0.trans hmono_p
  by_cases hregime : n ^ 3 ≤ d ^ 4
  · have hK_exp : Real.exp (-c₁ * Real.sqrt (Real.sqrt n)) ≤ δ := by
      have hB1 : B₁ / c₁ ≤ n8 := ((le_max_right 1 _).trans (le_max_left _ _)).trans hM_le_n8
      have hn8_le_sq : n8 ≤ n8 ^ 2 := by
        have h1_le_n8 : 1 ≤ n8 := hM_ge1.trans hM_le_n8
        nlinarith
      have hc1_le : B₁ ≤ c₁ * (n8 ^ 2) := by
        have h1 : B₁ ≤ c₁ * n8 := by linarith [(div_le_iff₀ hc₁).mp hB1]
        have h2 : c₁ * n8 ≤ c₁ * (n8 ^ 2) := mul_le_mul_of_nonneg_left hn8_le_sq hc₁.le
        exact h1.trans h2
      have hexp : Real.exp (-c₁ * Real.sqrt (Real.sqrt n)) ≤ Real.exp (-B₁) := by
        rw [← hn8_sq, Real.exp_le_exp]
        linarith
      exact hexp.trans (exp_neg_max_zero_log_le hδ)
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact avg_degree_dense G hε0 hγ_pos (min_le_left _ _) hn1 hd_pos hregime hK_exp rfl (hsup G)
  · have hd4 : d ^ 4 < n ^ 3 := lt_of_not_ge hregime
    have h6_le : 6 ≤ s * n8 := by
      have h1 : 6 / s ≤ n8 := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le_n8
      have h2 := (div_le_iff₀ hs_pos).mp h1
      linarith [show n8 * s = s * n8 by ring]
    have hexp1 : Real.exp (-(ε' ^ 2 / 72) * ((1 / 2) * s * n8)) ≤ δ / 2 := by
      have hcoef_pos : 0 < (ε' ^ 2 / 72) * (1 / 2) * s := by positivity
      have h1 : B₂ / ((ε' ^ 2 / 72) * (1 / 2) * s) ≤ n8 :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_le_n8
      have h2 := (div_le_iff₀ hcoef_pos).mp h1
      have hid : -(ε' ^ 2 / 72) * ((1 / 2) * s * n8) ≤ -B₂ := by linarith
      have hexp := Real.exp_le_exp.mpr hid
      have hlog := exp_neg_max_zero_log_le (by positivity : 0 < δ / 2)
      rw [inv_div] at hlog
      exact hexp.trans hlog
    have hexp2 : 32 * Real.exp (-((1 / 2) * s * n8) / 32) ≤ δ / 2 := by
      have hcoef_pos : 0 < (1 / 2) * s := by positivity
      have h1 : 32 * B₃ / ((1 / 2) * s) ≤ n8 :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hM_le_n8
      have h2 := (div_le_iff₀ hcoef_pos).mp h1
      have hid : -((1 / 2) * s * n8) / 32 ≤ -B₃ := by linarith
      have hexp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hid) (by norm_num : (0 : ℝ) ≤ 32)
      have hlog := exp_neg_max_zero_log_le (by positivity : 0 < δ / 64)
      rw [inv_div] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 32)
      linarith
    exact avg_degree_sparse G hε0 hε1 hγ_pos (min_le_right _ _) hn1 hd_pos h1εd hd4 rfl
      h6_le hexp1 hexp2

end Papers.arxiv_2608_19145
