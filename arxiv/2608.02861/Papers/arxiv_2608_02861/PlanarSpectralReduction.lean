module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2608_02861.GenusSeries
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Finsupp.Weight
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecificLimits.Catalan
import TauCeti.Combinatorics.Enumerative.Catalan
import TauCeti.Probability.Distributions.Semicircle.Moments
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Planar Spectral Reduction, Abelianization, and Semicircle Resolvent

This module formalizes the commutative spectral reduction and one-dimensional Wigner semicircle
identities from Sections 3.2 and 4 (`\label{eq:curve}`, `\label{ex:d1}`,
`\label{eq:semicircle-res-eq}`, `\label{eq:Gaussian-spectral-curve}`, `\label{eq:contour-intro}`)
of Aniceto, Cass, and Crew, "Topological Recursion and Quantum Path Signatures"
(`arXiv:2608.02861v1`), under standard Lean axioms:

- Abelianization homomorphism `abelianizeSeries` from `NCSeries d` to `MvPowerSeries (Fin d) ℂ`
  sending `planarMGF d` to a solution of the formal Gaussian spectral curve
  `q * W_ab ^ 2 + W_ab - 1 = 0` (`\label{eq:curve}`), together with the analytic Catalan evaluation
  `planarAbelianEval`, word-sum identity `planarAbelianEval_eq_tsum_words`, and square-root branch
  `planarAbelianEval_eq_sqrt`.
- Dimension $d = 1$ Wigner semicircle resolvent `semicircleResolvent`, its quadratic spectral curve
  `R ^ 2 - z * R + 1 = 0` (`\label{eq:semicircle-res-eq}`), identification with
  `z⁻¹ * planarAbelianEval 1 (fun _ ↦ I / z)` (Section 3.2, `\label{ex:d1}`), explicit square-root
  branches (`\label{eq:Gaussian-spectral-curve}`), characteristic-function identity against the
  semicircle law, and Cauchy contour integral representation (`\label{eq:contour-intro}`).

## Main declarations

- `Papers.«arxiv-2608.02861».wordMultiIndex`, `Papers.«arxiv-2608.02861».abelianizeSeries`,
  `Papers.«arxiv-2608.02861».abelianizeSeries_ncVar`,
  `Papers.«arxiv-2608.02861».abelianizeSeries_planarMGF_spectral_curve`
- `Papers.«arxiv-2608.02861».planarAbelianEval`,
  `Papers.«arxiv-2608.02861».sum_planarMGF_mul_prod_even`,
  `Papers.«arxiv-2608.02861».planarAbelianEval_eq_tsum_words`,
  `Papers.«arxiv-2608.02861».planarAbelianEval_spectral_curve`,
  `Papers.«arxiv-2608.02861».planarAbelianEval_eq_sqrt`
- `Papers.«arxiv-2608.02861».semicircleResolvent`,
  `Papers.«arxiv-2608.02861».semicircleResolvent_quadratic`,
  `Papers.«arxiv-2608.02861».semicircleResolvent_eq_abelian`,
  `Papers.«arxiv-2608.02861».semicircleResolvent_eq_mul_sub_sqrt`,
  `Papers.«arxiv-2608.02861».semicircleResolvent_eq_sqrt`,
  `Papers.«arxiv-2608.02861».semicircleResolvent_eq_sqrt_of_gt`,
  `Papers.«arxiv-2608.02861».planarWilsonLine_unitLinePath_eq_semicircle`,
  `Papers.«arxiv-2608.02861».planarWilsonLine_unitLinePath_eq_circleIntegral`

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory Real TauCeti TauCeti.Probability
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

/-! ### Abelianization and the Gaussian Spectral Curve -/

section AbelianizationAndSpectralCurve

variable {d : ℕ}

/-- Commutative multi-index counting letter occurrences in a word `w : List (Fin d)`. -/
noncomputable def wordMultiIndex {d : ℕ} (w : List (Fin d)) : Fin d →₀ ℕ :=
  (w.map fun μ ↦ Finsupp.single μ 1).sum

theorem wordMultiIndex_def {d : ℕ} (w : List (Fin d)) :
    wordMultiIndex w = (w.map fun μ ↦ Finsupp.single μ 1).sum := by
  unfold wordMultiIndex; rfl

@[simp]
theorem wordMultiIndex_nil : wordMultiIndex ([] : List (Fin d)) = 0 := by
  simp [wordMultiIndex_def]

@[simp]
theorem wordMultiIndex_singleton (μ : Fin d) : wordMultiIndex [μ] = Finsupp.single μ 1 := by
  simp [wordMultiIndex_def]

@[simp]
theorem wordMultiIndex_append (u v : List (Fin d)) :
    wordMultiIndex (u ++ v) = wordMultiIndex u + wordMultiIndex v := by
  simp [wordMultiIndex_def, List.map_append, List.sum_append]

@[simp]
theorem degree_wordMultiIndex (w : List (Fin d)) : (wordMultiIndex w).degree = w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, wordMultiIndex_append, wordMultiIndex_singleton,
      map_add, Finsupp.degree_single, ih]
    simp [Nat.add_comm]

private noncomputable def abelianizeCoeff (d : ℕ) (Ω : NCSeries d) (m : Fin d →₀ ℕ) : ℂ :=
  ∑ f : Fin m.degree → Fin d,
    if wordMultiIndex (List.ofFn f) = m then wordCoeff Ω (List.ofFn f) else 0

private lemma abelianizeCoeff_eq_sum (Ω : NCSeries d) {m : Fin d →₀ ℕ} {n : ℕ}
    (hn : m.degree = n) :
    abelianizeCoeff d Ω m =
      ∑ f : Fin n → Fin d,
        if wordMultiIndex (List.ofFn f) = m then wordCoeff Ω (List.ofFn f) else 0 := by
  unfold abelianizeCoeff; subst hn; rfl

private def finSplitEquiv (n k : ℕ) (hk : k ≤ n) :
    ((Fin k → Fin d) × (Fin (n - k) → Fin d)) ≃ (Fin n → Fin d) where
  toFun p i :=
    if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
  invFun f := (fun i ↦ f ⟨i.1, by omega⟩, fun j ↦ f ⟨k + j.1, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.2]
    · simp [show ¬(k + i.1 < k) by omega]
  right_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · have hi : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hi]

private lemma ofFn_finSplitEquiv {n k : ℕ} (hk : k ≤ n)
    (p : (Fin k → Fin d) × (Fin (n - k) → Fin d)) :
    List.ofFn (finSplitEquiv (d := d) n k hk p) = List.ofFn p.1 ++ List.ofFn p.2 := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]
  have hi_lt : i < n := by simpa using hi₁
  change (if h : i < k then p.1 ⟨i, h⟩ else p.2 ⟨i - k, by omega⟩) = _
  by_cases h : i < k
  · have hlen : i < (List.ofFn p.1).length := by simpa using h
    rw [dite_eq_left h, List.getElem_append_left hlen, List.getElem_ofFn]
  · have hlen : (List.ofFn p.1).length ≤ i := by simpa using Nat.le_of_not_lt h
    rw [dite_eq_right h, List.getElem_append_right hlen, List.getElem_ofFn]
    simp [List.length_ofFn]

private lemma abelianizeCoeff_mul (A B : NCSeries d) (m : Fin d →₀ ℕ) :
    abelianizeCoeff d (A * B) m =
      ∑ p ∈ Finset.antidiagonal m, abelianizeCoeff d A p.1 * abelianizeCoeff d B p.2 := by
  classical
  have h1 : abelianizeCoeff d (A * B) m =
      ∑ k : Fin (m.degree + 1),
        ∑ p : (Fin k.1 → Fin d) × (Fin (m.degree - k.1) → Fin d),
          if wordMultiIndex (List.ofFn p.1) + wordMultiIndex (List.ofFn p.2) = m then
            wordCoeff A (List.ofFn p.1) * wordCoeff B (List.ofFn p.2)
          else 0 := by
    unfold abelianizeCoeff
    have hstep : ∀ f : Fin m.degree → Fin d,
        (if wordMultiIndex (List.ofFn f) = m then wordCoeff (A * B) (List.ofFn f) else 0) =
          ∑ k : Fin (m.degree + 1),
            if wordMultiIndex (List.ofFn f) = m then
              wordCoeff A ((List.ofFn f).take k.1) * wordCoeff B ((List.ofFn f).drop k.1)
            else 0 := fun f ↦ by
      split_ifs with hm
      · rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits]
        refine Finset.sum_bij
          (fun i _ ↦ (⟨i.1, by simpa [List.length_ofFn] using i.2⟩ : Fin (m.degree + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun k _ ↦ ⟨⟨k.1, by rw [List.length_ofFn]; exact k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      · simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : k.1 ≤ m.degree := Nat.lt_succ_iff.mp k.2
    rw [← (finSplitEquiv (d := d) m.degree k.1 hk).sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ofFn_finSplitEquiv hk p, wordMultiIndex_append,
      List.take_left' (by simp), List.drop_left' (by simp)]
  rw [h1]
  have hpart : (∑ p ∈ Finset.antidiagonal m, abelianizeCoeff d A p.1 * abelianizeCoeff d B p.2) =
      ∑ k : Fin (m.degree + 1),
        ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.1.degree = k.1),
          abelianizeCoeff d A p.1 * abelianizeCoeff d B p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦
        (⟨min p.1.degree m.degree, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m.degree + 1)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Fin.ext_iff]
    constructor
    · rintro ⟨hp, hmin⟩
      have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← map_add, hp]
      exact ⟨hp, by rw [Nat.min_eq_left (by omega)] at hmin; exact hmin⟩
    · rintro ⟨hp, hdeg1⟩
      have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← map_add, hp]
      exact ⟨hp, by rw [Nat.min_eq_left (by omega)]; exact hdeg1⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ p ∈ (Finset.antidiagonal m).filter (fun p ↦ p.1.degree = k.1),
      abelianizeCoeff d A p.1 * abelianizeCoeff d B p.2 =
        ∑ q : (Fin k.1 → Fin d) × (Fin (m.degree - k.1) → Fin d),
          if wordMultiIndex (List.ofFn q.1) = p.1 ∧ wordMultiIndex (List.ofFn q.2) = p.2 then
            wordCoeff A (List.ofFn q.1) * wordCoeff B (List.ofFn q.2)
          else 0 := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hdeg2 : p.2.degree = m.degree - k.1 := by
      have hsum : p.1.degree + p.2.degree = m.degree := by rw [← map_add, hp.1]
      omega
    rw [abelianizeCoeff_eq_sum A hp.2, abelianizeCoeff_eq_sum B hdeg2, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqm : wordMultiIndex (List.ofFn q.1) + wordMultiIndex (List.ofFn q.2) = m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hqm).elim]
    let p₀ : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) :=
      (wordMultiIndex (List.ofFn q.1), wordMultiIndex (List.ofFn q.2))
    have hp₀_mem : p₀ ∈ (Finset.antidiagonal m).filter (fun p ↦ p.1.degree = k.1) := by
      simp [p₀, Finset.mem_filter, Finset.mem_antidiagonal, hqm]
    rw [Finset.sum_eq_single p₀]
    · simp [p₀]
    · intro p _ hne
      rw [ite_eq_right_iff]
      intro h
      exact (hne (Prod.ext h.1.symm h.2.symm)).elim
    · intro h; exact (h hp₀_mem).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hqm h).elim]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact (hqm (by rw [h1, h2, hp.1])).elim

private lemma abelianizeCoeff_algebraMap (c : ℂ) (m : Fin d →₀ ℕ) :
    abelianizeCoeff d (algebraMap ℂ (NCSeries d) c) m = if m = 0 then c else 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [abelianizeCoeff_eq_sum _ (map_zero Finsupp.degree)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin d)]
    · simp
    · intro f _ hf; exact (hf (funext fun i ↦ i.elim0)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    unfold abelianizeCoeff
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    split_ifs with hmf
    · have hne : List.ofFn f ≠ [] := by
        intro hnil
        have h0 : m.degree = 0 := by rw [← hmf, hnil, wordMultiIndex_nil, map_zero]
        apply hm
        ext a
        by_contra ha
        have hle : m a ≤ m.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr ha)
        have hpos : 0 < m a := Nat.pos_of_ne_zero ha
        omega
      simp [hne]
    · rfl

private noncomputable def abelianizeFun (d : ℕ) (Ω : NCSeries d) : MvPowerSeries (Fin d) ℂ :=
  abelianizeCoeff d Ω

private lemma coeff_abelianizeFun (Ω : NCSeries d) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (abelianizeFun d Ω) = abelianizeCoeff d Ω m := rfl

/-- Abelianization $\mathbb{C}$-algebra homomorphism
$\mathbb{C}\langle\langle\hat{x}_1, \dots, \hat{x}_d\rangle\rangle \to
\mathbb{C}[[x_1, \dots, x_d]]$ sending $\hat{x}_\mu \mapsto x_\mu$ (`\label{eq:curve}`). -/
noncomputable def abelianizeSeries (d : ℕ) : NCSeries d →ₐ[ℂ] MvPowerSeries (Fin d) ℂ where
  toFun := abelianizeFun d
  map_one' := by
    ext m
    rw [coeff_abelianizeFun, MvPowerSeries.coeff_one]
    simpa only [map_one] using abelianizeCoeff_algebraMap (d := d) 1 m
  map_mul' A B := by
    ext m
    rw [coeff_abelianizeFun, MvPowerSeries.coeff_mul]
    simp_rw [coeff_abelianizeFun]
    exact abelianizeCoeff_mul A B m
  map_zero' := by
    ext m
    rw [coeff_abelianizeFun, map_zero]
    simp [abelianizeCoeff]
  map_add' A B := by
    ext m
    rw [coeff_abelianizeFun, map_add, coeff_abelianizeFun, coeff_abelianizeFun]
    unfold abelianizeCoeff
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by simp only [add_wordCoeff]; split_ifs <;> simp
  commutes' c := by
    ext m
    rw [coeff_abelianizeFun, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    exact abelianizeCoeff_algebraMap c m

theorem abelianizeSeries_coeff (Ω : NCSeries d) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (abelianizeSeries d Ω) =
      ∑ f : Fin m.degree → Fin d,
        if wordMultiIndex (List.ofFn f) = m then wordCoeff Ω (List.ofFn f) else 0 := by
  unfold abelianizeSeries abelianizeFun abelianizeCoeff
  rfl

/-- `abelianizeSeries d` maps the non-commutative generator $\hat{x}_\mu$ to the commuting
variable $x_\mu \in \mathbb{C}[[x_1, \dots, x_d]]$. -/
@[simp]
theorem abelianizeSeries_ncVar (μ : Fin d) :
    abelianizeSeries d (ncVar μ) = MvPowerSeries.X μ := by
  ext m
  rw [abelianizeSeries_coeff, MvPowerSeries.coeff_X]
  by_cases hm : m = Finsupp.single μ 1
  · subst hm
    simp only [↓reduceIte]
    have hsum : (∑ f : Fin (Finsupp.single μ 1).degree → Fin d,
        if wordMultiIndex (List.ofFn f) = Finsupp.single μ 1 then
          wordCoeff (ncVar μ) (List.ofFn f)
        else 0) =
        ∑ f : Fin 1 → Fin d,
          if wordMultiIndex (List.ofFn f) = Finsupp.single μ 1 then
            wordCoeff (ncVar μ) (List.ofFn f)
          else 0 :=
      abelianizeCoeff_eq_sum (ncVar μ) (Finsupp.degree_single μ 1)
    rw [hsum, Finset.sum_eq_single (fun _ ↦ μ)]
    · simp [List.ofFn_succ]
    · intro f _ hf
      have hf0 : f 0 ≠ μ := fun h ↦ hf (funext fun i ↦ by rw [Fin.eq_zero i, h])
      simp [List.ofFn_succ, hf0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    split_ifs with hmf
    · rw [ncVar_wordCoeff, ite_eq_right_iff]
      intro hEq
      exact (hm (by rw [← hmf, hEq, wordMultiIndex_singleton])).elim
    · rfl

/-- Abelianization of the spectral insertion operator:
$\mathrm{ab}(\Phi(\Omega)) = \bigl(\sum_\mu x_\mu^2\bigr)\,\mathrm{ab}(\Omega)$. -/
theorem abelianizeSeries_ncPhi (Ω : NCSeries d) :
    abelianizeSeries d (ncPhi Ω) =
      (∑ μ : Fin d, (MvPowerSeries.X μ : MvPowerSeries (Fin d) ℂ) ^ 2) *
        abelianizeSeries d Ω := by
  rw [ncPhi_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, map_mul, abelianizeSeries_ncVar]
  ring

/-- **Formal Gaussian spectral curve (`\label{eq:curve}`)**: abelianizing `planarMGF d` yields a
formal power series solving $q\,W_{\mathrm{ab}}^2 + W_{\mathrm{ab}} - 1 = 0$, where
$q = \sum_{\mu} x_\mu^2$. -/
theorem abelianizeSeries_planarMGF_spectral_curve (d : ℕ) :
    let q : MvPowerSeries (Fin d) ℂ := ∑ μ : Fin d, (MvPowerSeries.X μ) ^ 2
    q * (abelianizeSeries d (planarMGF d)) ^ 2 + abelianizeSeries d (planarMGF d) - 1 = 0 := by
  intro q
  have h := congrArg (abelianizeSeries d) (planarMGF_solves_ncSpectral d)
  rw [map_sub, map_one, map_mul, abelianizeSeries_ncPhi] at h
  change abelianizeSeries d (planarMGF d) =
    1 - abelianizeSeries d (planarMGF d) * (q * abelianizeSeries d (planarMGF d)) at h
  linear_combination h

/-- Analytic abelian evaluation $W_{\mathrm{ab}}(x) = \sum_{n=0}^\infty (-1)^n C_n
\bigl(\sum_\mu x_\mu^2\bigr)^n$ (`\label{eq:curve}`). -/
noncomputable def planarAbelianEval (d : ℕ) (x : Fin d → ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * (catalan n : ℂ) * (∑ μ : Fin d, x μ ^ 2) ^ n

theorem planarAbelianEval_def (d : ℕ) (x : Fin d → ℂ) :
    planarAbelianEval d x =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (catalan n : ℂ) * (∑ μ : Fin d, x μ ^ 2) ^ n := by
  unfold planarAbelianEval; rfl

@[simp]
theorem planarAbelianEval_zero (d : ℕ) : planarAbelianEval d 0 = 1 := by
  rw [planarAbelianEval_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

private lemma card_lt_partner_eq {n : ℕ} (pm : PerfectMatching (Fin (2 * n))) :
    (Finset.univ.filter fun k : Fin (2 * n) ↦ k < pm.val k).card = n := by
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun k ↦ k < pm.val k
  let T : Finset (Fin (2 * n)) := Finset.univ.filter fun k ↦ ¬ (k < pm.val k)
  have hcard_eq : S.card = T.card := by
    refine Finset.card_nbij pm.val (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ pm.val.injective h)
      (fun y hy ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hk
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [pm.apply_apply]; exact not_lt_of_gt hk.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hy
      refine ⟨pm.val y, ?_, pm.apply_apply y⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        rw [pm.apply_apply]; exact lt_of_le_of_ne (not_lt.mp hy.2) (pm.apply_ne y)⟩
  have hadd : S.card + T.card = 2 * n := by
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : S ∪ T = Finset.univ := by
      ext k
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  change S.card = n
  omega

/-- Homogeneous degree-$2n$ abelian contraction of `planarMGF d`:
$\sum_{f : \mathrm{Fin}(2n) \to \mathrm{Fin}\,d} M_f \prod_k x_{f(k)} =
(-1)^n C_n \bigl(\sum_\mu x_\mu^2\bigr)^n$. -/
theorem sum_planarMGF_mul_prod_even (d n : ℕ) (x : Fin d → ℂ) :
    (∑ f : Fin (2 * n) → Fin d,
      wordCoeff (planarMGF d) (List.ofFn f) * ∏ k : Fin (2 * n), x (f k)) =
      (-1 : ℂ) ^ n * (catalan n : ℂ) * (∑ μ : Fin d, x μ ^ 2) ^ n := by
  simp_rw [planarMGF_wordCoeff, planarMoment_eq_nc2Coeff, nc2Coeff_ofFn, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ pm : PerfectMatching (Fin (2 * n)),
      (∑ f : Fin (2 * n) → Fin d,
        (if ∀ k : Fin (2 * n), f (pm.val k) = f k then (1 : ℂ) else 0) *
          ∏ k : Fin (2 * n), x (f k)) = (∑ μ : Fin d, x μ ^ 2) ^ n := fun pm ↦ by
    have hite : ∀ f : Fin (2 * n) → Fin d,
        (if ∀ k : Fin (2 * n), f (pm.val k) = f k then (1 : ℂ) else 0) *
          ∏ k : Fin (2 * n), x (f k) =
        if ∀ k : Fin (2 * n), f (pm.val k) = f k then ∏ k : Fin (2 * n), x (f k) else 0 :=
      fun f ↦ by split_ifs <;> simp
    simp_rw [hite]
    rw [sum_colourMatched_prod_general pm (fun _ c ↦ x c)]
    simp_rw [← sq, Finset.prod_const, card_lt_partner_eq pm]
  simp_rw [hinner, Finset.sum_const, card_isNoncrossingMatching_fin_eq_catalan n, nsmul_eq_mul]

/-- Absolute word-sum representation of `planarAbelianEval d x` on the $\ell^1$-ball
$\sum_\mu \|x_\mu\| < 1/2$. -/
theorem planarAbelianEval_eq_tsum_words {d : ℕ} {x : Fin d → ℂ}
    (hx : ∑ μ : Fin d, ‖x μ‖ < 1 / 2) :
    (∑' w : List (Fin d), wordCoeff (planarMGF d) w * (w.map x).prod) =
      planarAbelianEval d x := by
  set S : ℝ := ∑ μ : Fin d, ‖x μ‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2S_lt : 2 * S < 1 := by linarith
  have hsum_sigma_norm : Summable (fun p : Σ m : ℕ, (Fin m → Fin d) ↦
      ‖wordCoeff (planarMGF d) (listSigmaEquiv d p) * ((listSigmaEquiv d p).map x).prod‖) := by
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) h2S_lt)
    rw [tsum_fintype]
    calc (∑ f : Fin m → Fin d,
            ‖wordCoeff (planarMGF d) (List.ofFn f) * ((List.ofFn f).map x).prod‖)
        ≤ ∑ f : Fin m → Fin d, (2 : ℝ) ^ m * ∏ k : Fin m, ‖x (f k)‖ := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          rw [norm_mul, List.map_ofFn, List.prod_ofFn, norm_prod, planarMGF_wordCoeff]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          simpa [List.length_ofFn] using norm_planarMoment_le d (List.ofFn f)
      _ = (2 : ℝ) ^ m * ∑ f : Fin m → Fin d, ∏ k : Fin m, ‖x (f k)‖ := by rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ m * S ^ m := by
          rw [← Fintype.prod_sum (fun (_ : Fin m) (μ : Fin d) ↦ ‖x μ‖), Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ = (2 * S) ^ m := by rw [mul_pow]
  have hsum_sigma : Summable (fun p : Σ m : ℕ, (Fin m → Fin d) ↦
      wordCoeff (planarMGF d) (listSigmaEquiv d p) * ((listSigmaEquiv d p).map x).prod) :=
    hsum_sigma_norm.of_norm
  have hdeg : (∑' w : List (Fin d), wordCoeff (planarMGF d) w * (w.map x).prod) =
      ∑' m : ℕ, ∑ f : Fin m → Fin d,
        wordCoeff (planarMGF d) (List.ofFn f) * ∏ k : Fin m, x (f k) := by
    rw [← (listSigmaEquiv d).tsum_eq, hsum_sigma.tsum_sigma' fun _ ↦ Summable.of_finite]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun f _ ↦ by simp [List.map_ofFn, List.prod_ofFn]
  rw [hdeg, planarAbelianEval_def]
  symm
  let degSum : ℕ → ℂ := fun m ↦
    ∑ f : Fin m → Fin d, wordCoeff (planarMGF d) (List.ofFn f) * ∏ k : Fin m, x (f k)
  change (∑' n : ℕ, (-1 : ℂ) ^ n * (catalan n : ℂ) * (∑ μ : Fin d, x μ ^ 2) ^ n) = ∑' m, degSum m
  refine (tsum_congr fun n ↦ (sum_planarMGF_mul_prod_even d n x).symm).trans ?_
  refine Function.Injective.tsum_eq (f := degSum) (g := fun n : ℕ ↦ 2 * n)
    (fun _ _ h ↦ by dsimp at h; omega) ?_
  intro m hm
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | hodd
  · exact ⟨n, by ring⟩
  · exfalso
    apply hm
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [planarMGF_wordCoeff, planarMoment_odd (by simpa [List.length_ofFn] using hodd), zero_mul]

/-- **Analytic Gaussian spectral curve (`\label{eq:curve}`)**: for
$\|\sum_\mu x_\mu^2\| < 1/4$, $W_{\mathrm{ab}}(x)$ solves
$\bigl(\sum_\mu x_\mu^2\bigr) W_{\mathrm{ab}}(x)^2 + W_{\mathrm{ab}}(x) - 1 = 0$. -/
theorem planarAbelianEval_spectral_curve {d : ℕ} {x : Fin d → ℂ}
    (hx : ‖∑ μ : Fin d, x μ ^ 2‖ < 1 / 4) :
    (∑ μ : Fin d, x μ ^ 2) * (planarAbelianEval d x) ^ 2 + planarAbelianEval d x - 1 = 0 := by
  set q : ℂ := ∑ μ : Fin d, x μ ^ 2
  have hq : ‖-q‖ < 4⁻¹ := by simpa [one_div] using hx
  have heq : planarAbelianEval d x = ∑' n : ℕ, (catalan n : ℂ) * (-q) ^ n := by
    rw [planarAbelianEval_def]
    refine tsum_congr fun n ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]; ring
  have hcat := TauCeti.tsum_catalan_mul_pow_sq_mul_add_one hq
  rw [← heq] at hcat
  linear_combination -hcat

private lemma sum_catalan_div_four_pow_le_two (N : ℕ) :
    ∑ n ∈ Finset.range N, (catalan n : ℝ) / (4 : ℝ) ^ n ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ (catalan n : ℝ) / (4 : ℝ) ^ n
  have htele : ∀ n : ℕ, a n = 2 * ((n : ℝ) + 1) * a n - 2 * ((n : ℝ) + 2) * a (n + 1) := by
    intro n
    have hrec : ((n + 2 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ n
    have h4 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    dsimp only [a]
    rw [h4]
    have hrec' : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by push_cast at hrec; exact hrec
    field_simp
    linarith
  have hsum_eq : ∑ n ∈ Finset.range N, a n = 2 - 2 * ((N : ℝ) + 1) * a N := by
    induction N with
    | zero => simp [a]
    | succ N ih =>
      have h := htele N
      rw [Finset.sum_range_succ, ih]
      push_cast; linarith
  have haN : 0 ≤ 2 * ((N : ℝ) + 1) * a N := by dsimp [a]; positivity
  change ∑ n ∈ Finset.range N, a n ≤ 2
  linarith

private lemma norm_tsum_catalan_mul_pow_le_two {q : ℂ} (hq : ‖q‖ < 4⁻¹) :
    ‖∑' n : ℕ, (catalan n : ℂ) * q ^ n‖ ≤ 2 := by
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(catalan n : ℂ) * q ^ n‖) :=
    TauCeti.summable_norm_catalan_mul_pow hq
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  refine hsum_norm.tsum_le_of_sum_range_le fun N ↦ ?_
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_catalan_div_four_pow_le_two N)
  rw [norm_mul, Complex.norm_natCast, norm_pow, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq.le n) (Nat.cast_nonneg _)

private lemma sq_complex_sqrt (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.sqrt, sq, ← Complex.cpow_add _ _ hz]
    norm_num

private lemma re_complex_sqrt_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  refine Real.sqrt_pos.mpr ?_
  have hnorm : 0 ≤ ‖z‖ := norm_nonneg z
  linarith

/-- **Explicit square-root branch of $W_{\mathrm{ab}}(x)$ (`\label{eq:curve}`)**:
for $q = \sum_\mu x_\mu^2$ with $q \ne 0$ and $\|q\| < 1/4$,
$W_{\mathrm{ab}}(x) = (\sqrt{1 + 4q} - 1) / (2q)$. -/
theorem planarAbelianEval_eq_sqrt {d : ℕ} {x : Fin d → ℂ}
    (hx : ‖∑ μ : Fin d, x μ ^ 2‖ < 1 / 4) (hq0 : ∑ μ : Fin d, x μ ^ 2 ≠ 0) :
    planarAbelianEval d x =
      (Complex.sqrt (1 + 4 * ∑ μ : Fin d, x μ ^ 2) - 1) / (2 * ∑ μ : Fin d, x μ ^ 2) := by
  set q : ℂ := ∑ μ : Fin d, x μ ^ 2
  set W : ℂ := planarAbelianEval d x
  set s : ℂ := Complex.sqrt (1 + 4 * q)
  have hcurve : q * W ^ 2 + W - 1 = 0 := planarAbelianEval_spectral_curve hx
  have hsq : (2 * q * W + 1) ^ 2 = s ^ 2 := by
    rw [sq_complex_sqrt]; linear_combination 4 * q * hcurve
  have h14_re : 0 < (1 + 4 * q).re := by
    have hre : -‖q‖ ≤ q.re := neg_le_of_abs_le (Complex.abs_re_le_norm q)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hs_re : 0 < s.re := re_complex_sqrt_pos_of_re_pos h14_re
  have hW_eq : W = ∑' n : ℕ, (catalan n : ℂ) * (-q) ^ n := by
    rw [show W = planarAbelianEval d x from rfl, planarAbelianEval_def]
    exact tsum_congr fun n ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring
  have hW_norm : ‖W‖ ≤ 2 := by
    rw [hW_eq]
    exact norm_tsum_catalan_mul_pow_le_two (by simpa [one_div] using hx)
  have h2qW_lt : ‖2 * q * W‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hq_nonneg : 0 ≤ ‖q‖ := norm_nonneg q
    nlinarith
  have hpos_re : 0 < (2 * q * W + 1).re := by
    have hre : -‖2 * q * W‖ ≤ (2 * q * W).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hbranch : 2 * q * W + 1 = s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have hre := congrArg Complex.re h
      rw [Complex.neg_re] at hre
      linarith
  have h2q : 2 * q ≠ 0 := mul_ne_zero two_ne_zero hq0
  rw [eq_div_iff h2q]
  linear_combination hbranch

end AbelianizationAndSpectralCurve

/-! ### Dimension $d = 1$ Wigner Semicircle, Resolvent, and Contour Integral -/

section SemicircleAndContour

/-- Wigner semicircle resolvent $R(z) = \int_{-2}^{2} (z - y)^{-1}\,\mathrm{d}\rho_{\mathrm{sc}}(y)
= -\mathrm{resolventTransform}(\mathrm{semicircleReal}\,0\,1,\,z)$
(`\label{eq:semicircle-res-eq}`, `\label{eq:Gaussian-spectral-curve}`). -/
noncomputable def semicircleResolvent (z : ℂ) : ℂ :=
  -MeasureTheory.resolventTransform (TauCeti.Probability.semicircleReal 0 1) z

theorem semicircleResolvent_def (z : ℂ) :
    semicircleResolvent z =
      -MeasureTheory.resolventTransform (TauCeti.Probability.semicircleReal 0 1) z := by
  unfold semicircleResolvent; rfl

/-- **Semicircle spectral curve (`\label{eq:semicircle-res-eq}`)**:
$R(z)^2 - z R(z) + 1 = 0$ for every $z \in \mathbb{C} \setminus [-2, 2]$. -/
theorem semicircleResolvent_quadratic {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2) 2) :
    semicircleResolvent z ^ 2 - z * semicircleResolvent z + 1 = 0 := by
  have hz' : z ∉ ((↑) : ℝ → ℂ) ''
      Set.Icc (0 - 2 * √((1 : ℝ≥0) : ℝ)) (0 + 2 * √((1 : ℝ≥0) : ℝ)) := by
    simpa using hz
  have hq := TauCeti.Probability.resolventTransform_semicircleReal_quadratic_eq_zero hz'
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at hq
  rw [semicircleResolvent_def]
  linear_combination hq

private lemma planarAbelianEval_one_I_div (z : ℂ) :
    planarAbelianEval 1 (fun _ ↦ Complex.I / z) =
      ∑' n : ℕ, (catalan n : ℂ) * (z⁻¹ ^ 2) ^ n := by
  rw [planarAbelianEval_def]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.sum_univ_one, div_pow, Complex.I_sq, mul_right_comm, ← mul_pow]
  have hterm : (-1 : ℂ) * (-1 / z ^ 2) = z⁻¹ ^ 2 := by rw [inv_pow]; ring
  rw [hterm, mul_comm]

/-- **Abelian identification in $d = 1$ (Section 3.2, `\label{ex:d1}`)**:
for $\|z\| > 2$, $R(z) = z^{-1} W_{\mathrm{ab}}(i / z)$. -/
theorem semicircleResolvent_eq_abelian {z : ℂ} (hz : 2 < ‖z‖) :
    semicircleResolvent z = z⁻¹ * planarAbelianEval 1 (fun _ ↦ Complex.I / z) := by
  have hz' : 2 * √((1 : ℝ≥0) : ℝ) < ‖z - (0 : ℝ)‖ := by simpa using hz
  have hres := (TauCeti.Probability.hasSum_resolventTransform_semicircleReal hz').neg
  have hq : ‖(z⁻¹ ^ 2 : ℂ)‖ < 4⁻¹ := by
    rw [norm_pow, norm_inv, inv_pow]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hsum : HasSum (fun n : ℕ ↦ (catalan n : ℂ) * z⁻¹ ^ (2 * n))
      (planarAbelianEval 1 (fun _ ↦ Complex.I / z)) := by
    rw [planarAbelianEval_one_I_div]
    exact (TauCeti.summable_norm_catalan_mul_pow hq).of_norm.hasSum.congr_fun fun n ↦ by
      rw [← pow_mul]
  have hmul := hsum.mul_left z⁻¹
  rw [semicircleResolvent_def]
  refine hres.unique (hmul.congr_fun fun n ↦ ?_)
  simp only [NNReal.coe_one, Complex.ofReal_one, one_pow, one_mul, Complex.ofReal_zero, sub_zero,
    neg_mul, neg_neg]
  rw [pow_succ']
  ring

/-- Complex exterior square-root formula: for $\|z\| > 2$,
$R(z) = \frac{z}{2}\bigl(1 - \sqrt{1 - 4/z^2}\bigr)$. -/
theorem semicircleResolvent_eq_mul_sub_sqrt {z : ℂ} (hz : 2 < ‖z‖) :
    semicircleResolvent z = z * (1 - Complex.sqrt (1 - 4 / z ^ 2)) / 2 := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsum_eq : (∑ _ : Fin 1, (Complex.I / z) ^ 2) = -(1 / z ^ 2) := by
    rw [Fin.sum_univ_one, div_pow, Complex.I_sq, neg_div]
  have hx : ‖∑ _ : Fin 1, (Complex.I / z) ^ 2‖ < 1 / 4 := by
    rw [hsum_eq, norm_neg, one_div, norm_inv, norm_pow, one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hq0 : ∑ _ : Fin 1, (Complex.I / z) ^ 2 ≠ 0 := by
    rw [hsum_eq]; exact neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 hz0))
  rw [semicircleResolvent_eq_abelian hz, planarAbelianEval_eq_sqrt hx hq0, hsum_eq]
  have h4 : 1 + 4 * -(1 / z ^ 2) = 1 - 4 / z ^ 2 := by ring
  rw [h4]
  field_simp [hz0]
  ring

/-- **Gaussian spectral curve branch (`\label{eq:Gaussian-spectral-curve}`)**:
for $\|z\| > 2$ with $\mathrm{Re}(z) > 0$,
$R(z) = (z - \sqrt{z^2 - 4}) / 2$. -/
theorem semicircleResolvent_eq_sqrt {z : ℂ} (hz : 2 < ‖z‖) (hre : 0 < z.re) :
    semicircleResolvent z = (z - Complex.sqrt (z ^ 2 - 4)) / 2 := by
  have hz_not_mem : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2) 2 := by
    rintro ⟨y, hy, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs] at hz
    linarith [abs_le.mpr hy]
  have hq := semicircleResolvent_quadratic hz_not_mem
  set R := semicircleResolvent z
  have hR0 : R ≠ 0 := by
    intro h0; rw [h0] at hq; norm_num at hq
  have hW_norm : ‖planarAbelianEval 1 (fun _ ↦ Complex.I / z)‖ ≤ 2 := by
    have hq_norm : ‖(z⁻¹ ^ 2 : ℂ)‖ < 4⁻¹ := by
      rw [norm_pow, norm_inv, inv_pow]
      exact inv_strictAnti₀ (by positivity) (by nlinarith)
    rw [planarAbelianEval_one_I_div]
    exact norm_tsum_catalan_mul_pow_le_two hq_norm
  have hR_lt_one : ‖R‖ < 1 := by
    rw [show R = semicircleResolvent z from rfl, semicircleResolvent_eq_abelian hz, norm_mul,
      norm_inv]
    calc ‖z‖⁻¹ * ‖planarAbelianEval 1 (fun _ ↦ Complex.I / z)‖
        ≤ ‖z‖⁻¹ * 2 := mul_le_mul_of_nonneg_left hW_norm (by positivity)
      _ < 1 := by rw [inv_mul_lt_iff₀ (by linarith)]; linarith
  have hz_jouk : z = R⁻¹ + R := by
    field_simp [hR0]; linear_combination -hq
  have hw_jouk : z - 2 * R = R⁻¹ - R := by linear_combination hz_jouk
  have hR_inv_re : (R⁻¹).re = R.re / ‖R‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hR_re_pos : 0 < R.re := by
    have hzr : z.re = R.re * (1 / ‖R‖ ^ 2 + 1) := by
      rw [hz_jouk, Complex.add_re, hR_inv_re]; ring
    have hfac : 0 < 1 / ‖R‖ ^ 2 + 1 := by positivity
    nlinarith
  have hw_re_pos : 0 < (z - 2 * R).re := by
    have hwr : (z - 2 * R).re = R.re * (1 / ‖R‖ ^ 2 - 1) := by
      rw [hw_jouk, Complex.sub_re, hR_inv_re]; ring
    have hRnorm_pos : 0 < ‖R‖ ^ 2 := by positivity
    have hRsq_lt : ‖R‖ ^ 2 < 1 := by nlinarith [norm_nonneg R]
    have hfac : 0 < 1 / ‖R‖ ^ 2 - 1 := by
      rw [sub_pos, lt_div_iff₀ hRnorm_pos, one_mul]; exact hRsq_lt
    nlinarith
  have hsq : (z - 2 * R) ^ 2 = (Complex.sqrt (z ^ 2 - 4)) ^ 2 := by
    rw [sq_complex_sqrt]; linear_combination 4 * hq
  have hsqrt_re_nonneg : 0 ≤ (Complex.sqrt (z ^ 2 - 4)).re := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]; exact Real.sqrt_nonneg _
  have hw_eq : z - 2 * R = Complex.sqrt (z ^ 2 - 4) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      have := congrArg Complex.re h
      rw [Complex.neg_re] at this
      linarith
  linear_combination -hw_eq / 2

/-- Real specialization of `\label{eq:Gaussian-spectral-curve}`: for real $x > 2$,
$R(x) = (x - \sqrt{x^2 - 4}) / 2$. -/
theorem semicircleResolvent_eq_sqrt_of_gt {x : ℝ} (hx : 2 < x) :
    semicircleResolvent (x : ℂ) = (((x - Real.sqrt (x ^ 2 - 4)) / 2 : ℝ) : ℂ) := by
  have hnorm : 2 < ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hx
  rw [semicircleResolvent_eq_sqrt hnorm (by simpa using (by linarith : 0 < x))]
  have hnonneg : (0 : ℝ) ≤ x ^ 2 - 4 := by nlinarith
  have hsqrt : Complex.sqrt (((x : ℂ) ^ 2 - 4)) = (Real.sqrt (x ^ 2 - 4) : ℂ) := by
    open scoped ComplexOrder in
    have heq : (x : ℂ) ^ 2 - 4 = ((x ^ 2 - 4 : ℝ) : ℂ) := by push_cast; ring
    have hle : (0 : ℂ) ≤ ((x ^ 2 - 4 : ℝ) : ℂ) := by
      rw [Complex.le_def]
      exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hnonneg,
        by rw [Complex.zero_im, Complex.ofReal_im]⟩
    rw [heq, Complex.sqrt_of_nonneg hle, Complex.ofReal_re]
  rw [hsqrt]; push_cast; ring

private lemma hasSum_planarWilsonLine_unitLinePath (τ : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (catalan n : ℂ) *
        ((τ ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ))
      (planarWilsonLine 1 unitLinePath 0 τ) := by
  have hbase := hasSum_evSeries_nc2Series_even unitLinePath 0 τ
  rw [← planarMGF_eq_nc2Series, ← planarWilsonLine_def] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hterm : ∀ f : Fin (2 * n) → Fin 1,
      nc2Coeff 1 (List.ofFn f) * (pathSig unitLinePath.1 0 τ (List.ofFn f) : ℂ) =
      (wordCoeff (planarMGF 1) (List.ofFn f) * ∏ _k : Fin (2 * n), (1 : ℂ)) *
        ((τ ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ) := fun f ↦ by
    rw [pathSig_unitLinePath_zero, List.length_ofFn, planarMGF_wordCoeff, planarMoment_eq_nc2Coeff]
    push_cast; simp only [Finset.prod_const_one, mul_one]
  rw [Finset.sum_congr rfl fun f _ ↦ hterm f, ← Finset.sum_mul,
    sum_planarMGF_mul_prod_even 1 n (fun _ ↦ (1 : ℂ))]
  have h1 : (∑ _ : Fin 1, (1 : ℂ) ^ 2) ^ n = 1 := by simp
  rw [h1, mul_one]

/-- **Semicircle characteristic function (`\label{eq:contour-intro}`, `\label{ex:d1}`)**:
for every $\tau \in \mathbb{R}$,
$\mathcal{W}(\gamma_{\mathrm{line}}; 0, \tau) = \int e^{i y \tau}\,\mathrm{d}\rho_{\mathrm{sc}}(y)
= \int_{-2}^{2} e^{i y \tau}\,\frac{\sqrt{4 - y^2}}{2\pi}\,\mathrm{d}y$. -/
theorem planarWilsonLine_unitLinePath_eq_semicircle (τ : ℝ) :
    planarWilsonLine 1 unitLinePath 0 τ =
      ∫ y, Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) ∂(TauCeti.Probability.semicircleReal 0 1) ∧
    (∫ y, Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) ∂(TauCeti.Probability.semicircleReal 0 1)) =
      ∫ y in (-2 : ℝ)..2,
        Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) *
          (((2 * Real.pi)⁻¹ * Real.sqrt (4 - y ^ 2) : ℝ) : ℂ) := by
  set μ : Measure ℝ := TauCeti.Probability.semicircleReal 0 1
  have hIcc : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa [μ] using TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1
  have hfirst : planarWilsonLine 1 unitLinePath 0 τ =
      ∫ y, Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) ∂μ := by
    have hdom : HasSum (fun k : ℕ ↦
        ∫ y, (Complex.I * (y : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ) ∂μ)
        (∫ y, Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) ∂μ) := by
      refine hasSum_integral_of_dominated_convergence
        (fun k _ ↦ (2 * |τ|) ^ k / (k.factorial : ℝ)) (fun k ↦ ?_) (fun k ↦ ?_)
        (ae_of_all _ fun _ ↦ Real.summable_pow_div_factorial (2 * |τ|)) (integrable_const _) ?_
      · exact (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).pow k
          |>.div_const _).aestronglyMeasurable
      · filter_upwards [hIcc] with y hy
        rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have hy2 : |y| ≤ 2 := abs_le.mpr hy
        gcongr
      · exact ae_of_all _ fun y ↦ by
          simpa [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using
            (NormedSpace.expSeries_div_hasSum_exp (Complex.I * (y : ℂ) * (τ : ℂ)))
    have hmom : ∀ k : ℕ,
        ((Complex.I * (τ : ℂ)) ^ k / (k.factorial : ℂ)) * ((∫ y, y ^ k ∂μ : ℝ) : ℂ) =
        ∫ y, (Complex.I * (y : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ) ∂μ := fun k ↦ by
      have hfn : (fun y : ℝ ↦ (Complex.I * (y : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ)) =
          fun y : ℝ ↦ ((Complex.I * (τ : ℂ)) ^ k / (k.factorial : ℂ)) * ((y ^ k : ℝ) : ℂ) := by
        ext y; push_cast; ring
      rw [hfn, integral_const_mul, integral_complex_ofReal]
    have hdom' := hdom.congr_fun hmom
    have heven : HasSum (fun n : ℕ ↦
        (-1 : ℂ) ^ n * (catalan n : ℂ) * ((τ ^ (2 * n) / ((2 * n).factorial : ℝ)) : ℂ))
        (∫ y, Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) ∂μ) := by
      have hsub := (Function.Injective.hasSum_iff (g := fun n : ℕ ↦ 2 * n)
        (fun _ _ h ↦ by dsimp at h; omega) ?_).mpr hdom'
      · refine hsub.congr_fun fun n ↦ ?_
        dsimp only [Function.comp_apply]
        have hm := TauCeti.Probability.integral_pow_two_mul_semicircleReal_zero (1 : ℝ≥0) n
        simp only [NNReal.coe_one, one_pow, one_mul] at hm
        have hI2n : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by rw [pow_mul, Complex.I_sq]
        rw [show μ = TauCeti.Probability.semicircleReal 0 1 from rfl, hm, mul_pow, hI2n]
        push_cast; ring
      · intro k hk
        rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact (hk ⟨n, by ring⟩).elim
        · have hm := TauCeti.Probability.integral_pow_two_mul_add_one_semicircleReal_zero
            (1 : ℝ≥0) n
          rw [show μ = TauCeti.Probability.semicircleReal 0 1 from rfl, hm]
          simp
    exact (hasSum_planarWilsonLine_unitLinePath τ).unique heven
  refine ⟨hfirst, ?_⟩
  have hwd : μ = volume.withDensity
      (fun x : ℝ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2))) := by
    simpa [μ] using TauCeti.Probability.semicircleReal_eq_withDensity 0
      (by norm_num : (0 : ℝ≥0) < 1)
  have hmeas : Measurable
      (fun x : ℝ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2))) :=
    Measurable.ennreal_ofReal (measurable_const.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))
  rw [hwd, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : ∀ y : ℝ,
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - y ^ 2))).toReal •
        Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) *
        (((2 * Real.pi)⁻¹ * Real.sqrt (4 - y ^ 2) : ℝ) : ℂ) := fun y ↦ by
    have hnn : 0 ≤ (2 * Real.pi)⁻¹ * Real.sqrt (4 - y ^ 2) := by positivity
    rw [ENNReal.toReal_ofReal hnn, Complex.real_smul, mul_comm]
  simp_rw [hsmul]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ (-2 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hae_ne] with y hy_ne
  by_cases hy : y ∈ Set.Ioc (-2 : ℝ) 2
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    have hle : 4 - y ^ 2 ≤ 0 := by
      rw [Set.mem_Ioc] at hy
      push Not at hy
      by_cases h1 : -2 < y
      · have h2 : 2 < y := hy h1; nlinarith
      · have h2 : y < -2 := lt_of_le_of_ne (not_lt.mp h1) hy_ne; nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero, Complex.ofReal_zero, mul_zero]

/-- **Cauchy contour integral representation (`\label{eq:contour-intro}`, `\label{ex:d1}`)**:
for any radius $R_0 > 2$ and $\tau \in \mathbb{R}$,
$\mathcal{W}(\gamma_{\mathrm{line}}; 0, \tau) =
\frac{1}{2\pi i} \oint_{|z| = R_0} R(z)\,e^{i z \tau}\,\mathrm{d}z$. -/
theorem planarWilsonLine_unitLinePath_eq_circleIntegral {R₀ : ℝ} (hR₀ : 2 < R₀) (τ : ℝ) :
    planarWilsonLine 1 unitLinePath 0 τ =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, R₀), semicircleResolvent z * Complex.exp (Complex.I * z * (τ : ℂ)) := by
  set μ : Measure ℝ := TauCeti.Probability.semicircleReal 0 1
  have hIcc : ∀ᵐ y ∂μ, y ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa [μ] using TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1
  have hR₀_pos : 0 < R₀ := by linarith
  have hneg_res : ∀ (z : ℂ) (y : ℝ), -resolvent z y = (z - (y : ℂ))⁻¹ := fun z y ↦ by
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]
  let F : ℝ × ℝ → ℂ := fun p ↦
    deriv (circleMap 0 R₀) p.1 * ((circleMap 0 R₀ p.1 - (p.2 : ℂ))⁻¹ *
      Complex.exp (Complex.I * circleMap 0 R₀ p.1 * (τ : ℂ)))
  have hsub_ge : ∀ (θ : ℝ) {y : ℝ}, y ∈ Set.Icc (-2 : ℝ) 2 →
      R₀ - 2 ≤ ‖circleMap 0 R₀ θ - (y : ℂ)‖ := fun θ {y} hy ↦ by
    have hc : ‖circleMap 0 R₀ θ‖ = R₀ := by
      rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hy2 : ‖(y : ℂ)‖ ≤ 2 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hy
    have htri := norm_sub_norm_le (circleMap 0 R₀ θ) (y : ℂ)
    linarith
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μ) := by
    have hderiv_eq : ∀ θ : ℝ, deriv (circleMap 0 R₀) θ = circleMap 0 R₀ θ * Complex.I :=
      fun θ ↦ by rw [deriv_circleMap]
    have hF_eq : F = fun p : ℝ × ℝ ↦
        (circleMap 0 R₀ p.1 * Complex.I) * ((circleMap 0 R₀ p.1 - (p.2 : ℂ))⁻¹ *
          Complex.exp (Complex.I * circleMap 0 R₀ p.1 * (τ : ℂ))) := by
      ext p; simp [F, hderiv_eq]
    rw [hF_eq]
    have hc1 : Measurable (fun p : ℝ × ℝ ↦ circleMap 0 R₀ p.1) :=
      (continuous_circleMap 0 R₀).measurable.comp measurable_fst
    have hc2 : Measurable (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp measurable_snd
    exact ((hc1.mul measurable_const).mul
      (((hc1.sub hc2).inv).mul
        (Complex.continuous_exp.measurable.comp ((measurable_const.mul hc1).mul measurable_const))))
      |>.aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hF_int : Integrable F ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod μ) := by
    let C : ℝ := R₀ * ((R₀ - 2)⁻¹ * Real.exp (R₀ * |τ|))
    refine (integrable_const C).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hIcc] with p hp
    have hcmap : ‖circleMap 0 R₀ p.1‖ = R₀ := by
      rw [circleMap_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hderiv_norm : ‖deriv (circleMap 0 R₀) p.1‖ = R₀ := by
      rw [deriv_circleMap, norm_mul, hcmap, Complex.norm_I, mul_one]
    have hinv_le : ‖(circleMap 0 R₀ p.1 - (p.2 : ℂ))⁻¹‖ ≤ (R₀ - 2)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ (by linarith) (hsub_ge p.1 hp)
    have hexp_le : ‖Complex.exp (Complex.I * circleMap 0 R₀ p.1 * (τ : ℂ))‖ ≤
        Real.exp (R₀ * |τ|) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre := (Complex.abs_re_le_norm (Complex.I * circleMap 0 R₀ p.1 * (τ : ℂ)))
      have hnorm : ‖Complex.I * circleMap 0 R₀ p.1 * (τ : ℂ)‖ = R₀ * |τ| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hcmap, Complex.norm_real, Real.norm_eq_abs]
      exact (le_abs_self _).trans (hre.trans_eq hnorm)
    dsimp only [F, C]
    rw [norm_mul, norm_mul, hderiv_norm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hinv_le hexp_le (norm_nonneg _) (by positivity)) hR₀_pos.le
  have hcirc_eq :
      (∮ z in C(0, R₀), semicircleResolvent z * Complex.exp (Complex.I * z * (τ : ℂ))) =
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ y, F (θ, y) ∂μ := by
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [semicircleResolvent_def, MeasureTheory.resolventTransform_apply, smul_eq_mul,
      ← MeasureTheory.integral_neg, ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]
    rw [hneg_res]
  rw [hcirc_eq, MeasureTheory.integral_integral_swap hF_int]
  have hcauchy : ∀ᵐ y ∂μ,
      (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F (θ, y)) =
        (2 * Real.pi * Complex.I : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (τ : ℂ)) := by
    filter_upwards [hIcc] with y hy
    have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) R₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.mpr hy).trans_lt hR₀
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z * (τ : ℂ)))
        (Metric.ball 0 R₀) :=
      ((differentiable_const Complex.I |>.mul differentiable_id |>.mul
        (differentiable_const (τ : ℂ))).cexp).diffContOnCl
    have hci := hdiff.circleIntegral_sub_inv_smul hy_ball
    rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at hci
    simpa [F, smul_eq_mul] using hci
  rw [integral_congr_ae hcauchy, integral_const_mul, ← mul_assoc]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [inv_mul_cancel₀ h2piI, one_mul, (planarWilsonLine_unitLinePath_eq_semicircle τ).1]

end SemicircleAndContour

end Papers.arxiv_2608_02861
