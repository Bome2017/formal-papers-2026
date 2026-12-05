module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.PoissonIncrements

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Martingale.Basic

/-!
# Compensated Poisson $L^2$ Isometry and Witness-Sequence Builder (`arXiv:2606.18433`)

Establishes the exact $L^2(\mathbb{P})$ isometry between elementary compensated Poisson integrals
`simplePoissonGain` and `simplePoissonEval`, almost-everywhere uniqueness of
`IsCompensatedPoissonIntegral` and `IsVecCompensatedPoissonIntegral`, zero integral evaluations,
and the witness-sequence builder `IsCompensatedPoissonIntegral.of_seq`.

## Main declarations

* `Papers.«arxiv-2606.18433».integral_sq_simplePoissonGain_eq`,
  `Papers.«arxiv-2606.18433».eLpNorm_simplePoissonGain_eq`,
  `Papers.«arxiv-2606.18433».eLpNorm_simplePoissonGain_sub_eq`: exact $L^2$ isometry for
  elementary compensated Poisson integrals and their differences.
* `Papers.«arxiv-2606.18433».IsCompensatedPoissonIntegral.ae_eq_of`,
  `Papers.«arxiv-2606.18433».IsVecCompensatedPoissonIntegral.ae_eq_of`: almost-everywhere
  uniqueness.
* `Papers.«arxiv-2606.18433».isCompensatedPoissonIntegral_zero`,
  `Papers.«arxiv-2606.18433».isVecCompensatedPoissonIntegral_zero`: zero integrand evaluations.
* `Papers.«arxiv-2606.18433».IsCompensatedPoissonIntegral.of_seq`: derives adaptedness,
  martingale property, and arbitrary-sequence $L^2$ convergence from a single approximating
  sequence of valid simple predictable terms.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 2 (`\label{sec2}`), compensated
  Poisson martingale measure $\tilde{N}(dr, de) = N(dr, de) - dr\,\lambda(de)$.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_18433

/-! ### 1. Elementary $L^2$ Isometry -/

section ElementaryIsometry

private def termEval {k : ℕ} {Ω : Type*} (term : SimplePoissonTerm k Ω)
    (p : (ℝ≥0 × NonZeroEuclidean k) × Ω) : ℝ :=
  (Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator (fun _ ↦ term.coeff p.2) p.1

private lemma memLp_termEval {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    [SigmaFinite lam] (t : ℝ≥0) {term : SimplePoissonTerm k Ω}
    (ht : IsValidSimplePoissonTerm ℱ lam P term) :
    MemLp (termEval term) 2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
  rcases isValidSimplePoissonTerm_iff.mp ht with ⟨_, hB, hlam, hc, hL⟩
  have hm_ind : Measurable (fun q : ℝ≥0 × NonZeroEuclidean k ↦
      (Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator (fun _ ↦ (1 : ℝ)) q) :=
    measurable_one.indicator (measurableSet_Ioc.prod hB)
  have hm_c : StronglyMeasurable term.coeff := hc.mono (ℱ.le term.tStart)
  have hmeas : AEStronglyMeasurable (termEval term)
      (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
    have heq : termEval term =
        fun p ↦ ((Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator (fun _ ↦ (1 : ℝ)) p.1) *
          term.coeff p.2 := by
      ext p
      by_cases hp : p.1 ∈ Set.Ioc term.tStart term.tEnd ×ˢ term.setE <;>
        simp [termEval, hp]
    rw [heq]
    exact (hm_ind.comp measurable_fst).stronglyMeasurable.aestronglyMeasurable.mul
      (hm_c.comp_measurable measurable_snd).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  have hsq_eq : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ (termEval term p) ^ 2) =
      fun p ↦
        ((Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator (fun _ ↦ (1 : ℝ)) p.1) *
        (term.coeff p.2 ^ 2) := by
    ext p
    by_cases hp : p.1 ∈ Set.Ioc term.tStart term.tEnd ×ˢ term.setE <;>
      simp [termEval, hp]
  rw [hsq_eq]
  have hint_ind : Integrable
      (fun q : ℝ≥0 × NonZeroEuclidean k ↦
        (Set.Ioc term.tStart term.tEnd ×ˢ term.setE).indicator (fun _ ↦ (1 : ℝ)) q)
      ((nnvolume.restrict (Set.Ioc 0 t)).prod lam) := by
    rw [integrable_indicator_iff (measurableSet_Ioc.prod hB)]
    refine integrableOn_const ?_
    have hprod : ((nnvolume.restrict (Set.Ioc 0 t)).prod lam)
        (Set.Ioc term.tStart term.tEnd ×ˢ term.setE) =
        nnvolume (Set.Ioc term.tStart term.tEnd ∩ Set.Ioc 0 t) * lam term.setE := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc]
    rw [hprod]
    have hfin_Ioc : nnvolume (Set.Ioc 0 t) < ⊤ := by
      rw [nnvolume_Ioc 0 t]
      exact ENNReal.coe_lt_top
    exact (ENNReal.mul_lt_top
      (lt_of_le_of_lt (measure_mono
        (Set.inter_subset_right (s := Set.Ioc term.tStart term.tEnd) (t := Set.Ioc 0 t)))
        hfin_Ioc)
      hlam).ne
  have hint_c : Integrable (fun ω ↦ term.coeff ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  exact hint_ind.mul_prod hint_c

/-- Product-$L^2$ membership of `simplePoissonEval` over `(0, t] × E × Ω`. -/
theorem memLp_simplePoissonEval {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    [SigmaFinite lam] (t : ℝ≥0) (terms : List (SimplePoissonTerm k Ω))
    (ht : ∀ term ∈ terms, IsValidSimplePoissonTerm ℱ lam P term) :
    MemLp (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval terms p.1.1 p.1.2 p.2)
      2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
  induction terms with
  | nil =>
    have h0 : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
        simplePoissonEval [] p.1.1 p.1.2 p.2) = fun _ ↦ (0 : ℝ) := by
      ext p; simp [simplePoissonEval_def]
    rw [h0]
    exact MemLp.zero'
  | cons hd tl ih =>
    have heq : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (hd :: tl) p.1.1 p.1.2 p.2) =
        fun p ↦ termEval hd p + simplePoissonEval tl p.1.1 p.1.2 p.2 := by
      ext p
      simp [simplePoissonEval_def, termEval]
    rw [heq]
    exact (memLp_termEval t (ht hd List.mem_cons_self)).add
      (ih fun x hx ↦ ht x (List.mem_cons_of_mem _ hx))

private lemma Ioc_inter_Ioc_zero {a b t : ℝ≥0} :
    Set.Ioc a b ∩ Set.Ioc 0 t = Set.Ioc (min a t) (min b t) := by
  ext r
  simp only [Set.mem_inter_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨har, hrb⟩, ⟨_, hrt⟩⟩
    exact ⟨lt_of_le_of_lt (min_le_left _ _) har, le_min hrb hrt⟩
  · rintro ⟨hmin, hmax⟩
    have hrb : r ≤ b := hmax.trans (min_le_left _ _)
    have hrt : r ≤ t := hmax.trans (min_le_right _ _)
    have har : a < r := (min_lt_iff.mp hmin).resolve_right (not_lt.mpr hrt)
    exact ⟨⟨har, hrb⟩, ⟨lt_of_le_of_lt zero_le har, hrt⟩⟩

private lemma integral_termEval_mul {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    [SigmaFinite lam] [SFinite P] (t : ℝ≥0) {term₁ term₂ : SimplePoissonTerm k Ω}
    (ht₁ : IsValidSimplePoissonTerm ℱ lam P term₁)
    (ht₂ : IsValidSimplePoissonTerm ℱ lam P term₂) :
    ∫ p : (ℝ≥0 × NonZeroEuclidean k) × Ω, termEval term₁ p * termEval term₂ p
        ∂(((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) =
      (∫ ω, term₁.coeff ω * term₂.coeff ω ∂P) *
        (((max (max (min term₁.tStart t) (min term₂.tStart t))
            (min (min term₁.tEnd t) (min term₂.tEnd t)) : ℝ) -
          (max (min term₁.tStart t) (min term₂.tStart t) : ℝ)) *
          (lam (term₁.setE ∩ term₂.setE)).toReal) := by
  rcases isValidSimplePoissonTerm_iff.mp ht₁ with ⟨_, hB₁, _, _, _⟩
  rcases isValidSimplePoissonTerm_iff.mp ht₂ with ⟨_, hB₂, _, _, _⟩
  let a₁ := min term₁.tStart t
  let b₁ := min term₁.tEnd t
  let a₂ := min term₂.tStart t
  let b₂ := min term₂.tEnd t
  let A := Set.Ioc term₁.tStart term₁.tEnd ∩ Set.Ioc term₂.tStart term₂.tEnd
  let B := term₁.setE ∩ term₂.setE
  have heq : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ termEval term₁ p * termEval term₂ p) =
      fun p ↦ ((A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) p.1) *
        (term₁.coeff p.2 * term₂.coeff p.2) := by
    ext ⟨⟨r, e⟩, ω⟩
    by_cases hr1 : r ∈ Set.Ioc term₁.tStart term₁.tEnd <;>
      by_cases he1 : e ∈ term₁.setE <;>
      by_cases hr2 : r ∈ Set.Ioc term₂.tStart term₂.tEnd <;>
      by_cases he2 : e ∈ term₂.setE <;>
      simp [termEval, A, B, hr1, he1, hr2, he2]
  rw [heq, integral_prod_mul
    (f := fun q : ℝ≥0 × NonZeroEuclidean k ↦ (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) q)
    (g := fun ω : Ω ↦ term₁.coeff ω * term₂.coeff ω)]
  have h1_ind : ∫ q : ℝ≥0 × NonZeroEuclidean k, (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) q
      ∂((nnvolume.restrict (Set.Ioc 0 t)).prod lam) =
      ((max (max (a₁ : ℝ) a₂) (min b₁ b₂)) - (max (a₁ : ℝ) a₂)) * (lam B).toReal := by
    have hAB : MeasurableSet (A ×ˢ B) :=
      (measurableSet_Ioc.inter measurableSet_Ioc).prod (hB₁.inter hB₂)
    rw [integral_indicator hAB, setIntegral_const, smul_eq_mul, mul_one]
    have hreal : ((nnvolume.restrict (Set.Ioc 0 t)).prod lam).real (A ×ˢ B) =
        ((nnvolume.restrict (Set.Ioc 0 t)) A).toReal * (lam B).toReal := by
      simp [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    rw [hreal]
    congr 1
    have hinter : A ∩ Set.Ioc 0 t = Set.Ioc (max a₁ a₂) (min b₁ b₂) := by
      calc A ∩ Set.Ioc 0 t
          = (Set.Ioc term₁.tStart term₁.tEnd ∩ Set.Ioc 0 t) ∩
              (Set.Ioc term₂.tStart term₂.tEnd ∩ Set.Ioc 0 t) := by ext x; simp [A]; tauto
        _ = Set.Ioc a₁ b₁ ∩ Set.Ioc a₂ b₂ := by
            rw [Ioc_inter_Ioc_zero, Ioc_inter_Ioc_zero]
        _ = Set.Ioc (max a₁ a₂) (min b₁ b₂) := Set.Ioc_inter_Ioc
    rw [Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc), hinter,
      nnvolume_Ioc (max a₁ a₂) (min b₁ b₂), ENNReal.coe_toReal]
    rcases le_total (max a₁ a₂) (min b₁ b₂) with h | h
    · have hmax : max (max (a₁ : ℝ) a₂) (min b₁ b₂) = min (b₁ : ℝ) b₂ := by
        exact_mod_cast max_eq_right h
      rw [hmax, NNReal.coe_sub h]
      simp only [NNReal.coe_min, NNReal.coe_max]
    · have hmax : max (max (a₁ : ℝ) a₂) (min b₁ b₂) = max (a₁ : ℝ) a₂ := by
        exact_mod_cast max_eq_left h
      rw [hmax, tsub_eq_zero_iff_le.mpr h, NNReal.coe_zero, sub_self]
  rw [h1_ind]
  have ha₁ : (a₁ : ℝ) = min (term₁.tStart : ℝ) t := by
    exact_mod_cast (rfl : a₁ = min term₁.tStart t)
  have hb₁ : (b₁ : ℝ) = min (term₁.tEnd : ℝ) t := by
    exact_mod_cast (rfl : b₁ = min term₁.tEnd t)
  have ha₂ : (a₂ : ℝ) = min (term₂.tStart : ℝ) t := by
    exact_mod_cast (rfl : a₂ = min term₂.tStart t)
  have hb₂ : (b₂ : ℝ) = min (term₂.tEnd : ℝ) t := by
    exact_mod_cast (rfl : b₂ = min term₂.tEnd t)
  rw [ha₁, hb₁, ha₂, hb₂]
  ring

/-- Inner-product $L^2(\mathbb{P})$ identity for two `simplePoissonGain` lists. -/
theorem integral_simplePoissonGain_mul_eq {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (t : ℝ≥0) (terms₁ terms₂ : List (SimplePoissonTerm k Ω))
    (ht₁ : ∀ term ∈ terms₁, IsValidSimplePoissonTerm ℱ lam P term)
    (ht₂ : ∀ term ∈ terms₂, IsValidSimplePoissonTerm ℱ lam P term) :
    ∫ ω, simplePoissonGain N lam terms₁ t ω * simplePoissonGain N lam terms₂ t ω ∂P =
      ∫ p : (ℝ≥0 × NonZeroEuclidean k) × Ω,
        simplePoissonEval terms₁ p.1.1 p.1.2 p.2 *
          simplePoissonEval terms₂ p.1.1 p.1.2 p.2
        ∂(((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
  have := hN.isProbabilityMeasure
  induction terms₁ generalizing terms₂ with
  | nil => simp [simplePoissonGain_def, simplePoissonEval_def]
  | cons hd₁ tl₁ ih₁ =>
    have hhd₁ : IsValidSimplePoissonTerm ℱ lam P hd₁ := ht₁ hd₁ List.mem_cons_self
    have htl₁ : ∀ x ∈ tl₁, IsValidSimplePoissonTerm ℱ lam P x :=
      fun x hx ↦ ht₁ x (List.mem_cons_of_mem _ hx)
    have hm_gain_hd₁ : MemLp (simplePoissonGain N lam [hd₁] t) 2 P :=
      memLp_simplePoissonGain hN hN_indep t [hd₁] (by simpa using hhd₁)
    have hm_gain_tl₁ : MemLp (simplePoissonGain N lam tl₁ t) 2 P :=
      memLp_simplePoissonGain hN hN_indep t tl₁ htl₁
    have hm_gain₂ : MemLp (simplePoissonGain N lam terms₂ t) 2 P :=
      memLp_simplePoissonGain hN hN_indep t terms₂ ht₂
    have hm_eval_hd₁ : MemLp
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval [hd₁] p.1.1 p.1.2 p.2) 2
        (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) :=
      memLp_simplePoissonEval t [hd₁] (by simpa using hhd₁)
    have hm_eval_tl₁ : MemLp
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval tl₁ p.1.1 p.1.2 p.2) 2
        (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) :=
      memLp_simplePoissonEval t tl₁ htl₁
    have hm_eval₂ : MemLp
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval terms₂ p.1.1 p.1.2 p.2) 2
        (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) :=
      memLp_simplePoissonEval t terms₂ ht₂
    have hgain_split :
        (fun ω ↦ simplePoissonGain N lam (hd₁ :: tl₁) t ω *
          simplePoissonGain N lam terms₂ t ω) =
        fun ω ↦
          simplePoissonGain N lam [hd₁] t ω * simplePoissonGain N lam terms₂ t ω +
            simplePoissonGain N lam tl₁ t ω * simplePoissonGain N lam terms₂ t ω := by
      ext ω
      simp only [simplePoissonGain_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      ring
    have heval_split :
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (hd₁ :: tl₁) p.1.1 p.1.2 p.2 *
            simplePoissonEval terms₂ p.1.1 p.1.2 p.2) =
        fun p ↦
          simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval terms₂ p.1.1 p.1.2 p.2 +
            simplePoissonEval tl₁ p.1.1 p.1.2 p.2 * simplePoissonEval terms₂ p.1.1 p.1.2 p.2 := by
      ext p
      simp only [simplePoissonEval_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      ring
    rw [hgain_split, heval_split,
      integral_add
        (f := fun ω ↦ simplePoissonGain N lam [hd₁] t ω * simplePoissonGain N lam terms₂ t ω)
        (g := fun ω ↦ simplePoissonGain N lam tl₁ t ω * simplePoissonGain N lam terms₂ t ω)
        (hm_gain_hd₁.integrable_mul hm_gain₂) (hm_gain_tl₁.integrable_mul hm_gain₂),
      integral_add
        (f := fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval terms₂ p.1.1 p.1.2 p.2)
        (g := fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval tl₁ p.1.1 p.1.2 p.2 * simplePoissonEval terms₂ p.1.1 p.1.2 p.2)
        (hm_eval_hd₁.integrable_mul hm_eval₂) (hm_eval_tl₁.integrable_mul hm_eval₂),
      ih₁ terms₂ htl₁ ht₂]
    congr 1
    clear ih₁ hm_gain_tl₁ hm_eval_tl₁ htl₁ hm_gain₂ hm_eval₂ hgain_split heval_split
    induction terms₂ with
    | nil => simp [simplePoissonGain_def, simplePoissonEval_def]
    | cons hd₂ tl₂ ih₂ =>
      have hhd₂ : IsValidSimplePoissonTerm ℱ lam P hd₂ := ht₂ hd₂ List.mem_cons_self
      have htl₂ : ∀ x ∈ tl₂, IsValidSimplePoissonTerm ℱ lam P x :=
        fun x hx ↦ ht₂ x (List.mem_cons_of_mem _ hx)
      have hm_gain_hd₂ : MemLp (simplePoissonGain N lam [hd₂] t) 2 P :=
        memLp_simplePoissonGain hN hN_indep t [hd₂] (by simpa using hhd₂)
      have hm_gain_tl₂ : MemLp (simplePoissonGain N lam tl₂ t) 2 P :=
        memLp_simplePoissonGain hN hN_indep t tl₂ htl₂
      have hm_eval_hd₂ : MemLp
          (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval [hd₂] p.1.1 p.1.2 p.2) 2
          (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) :=
        memLp_simplePoissonEval t [hd₂] (by simpa using hhd₂)
      have hm_eval_tl₂ : MemLp
          (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval tl₂ p.1.1 p.1.2 p.2) 2
          (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) :=
        memLp_simplePoissonEval t tl₂ htl₂
      have hg2 :
          (fun ω ↦ simplePoissonGain N lam [hd₁] t ω *
            simplePoissonGain N lam (hd₂ :: tl₂) t ω) =
          fun ω ↦
            simplePoissonGain N lam [hd₁] t ω * simplePoissonGain N lam [hd₂] t ω +
              simplePoissonGain N lam [hd₁] t ω * simplePoissonGain N lam tl₂ t ω := by
        ext ω
        simp only [simplePoissonGain_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        ring
      have he2 :
          (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 *
              simplePoissonEval (hd₂ :: tl₂) p.1.1 p.1.2 p.2) =
          fun p ↦
            simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval [hd₂] p.1.1 p.1.2 p.2 +
              simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval tl₂ p.1.1 p.1.2 p.2 := by
        ext p
        simp only [simplePoissonEval_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        ring
      rw [hg2, he2,
        integral_add
          (f := fun ω ↦ simplePoissonGain N lam [hd₁] t ω * simplePoissonGain N lam [hd₂] t ω)
          (g := fun ω ↦ simplePoissonGain N lam [hd₁] t ω * simplePoissonGain N lam tl₂ t ω)
          (hm_gain_hd₁.integrable_mul hm_gain_hd₂) (hm_gain_hd₁.integrable_mul hm_gain_tl₂),
        integral_add
          (f := fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval [hd₂] p.1.1 p.1.2 p.2)
          (g := fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval tl₂ p.1.1 p.1.2 p.2)
          (hm_eval_hd₁.integrable_mul hm_eval_hd₂) (hm_eval_hd₁.integrable_mul hm_eval_tl₂),
        ih₂ htl₂]
      congr 1
      have hpair_e : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            simplePoissonEval [hd₁] p.1.1 p.1.2 p.2 * simplePoissonEval [hd₂] p.1.1 p.1.2 p.2) =
          fun p ↦ termEval hd₁ p * termEval hd₂ p := by
        ext p
        simp [simplePoissonEval_def, termEval]
      rw [hpair_e, integral_simplePoissonGain_singleton_mul hN hN_adapt hN_indep t hhd₁ hhd₂,
        integral_termEval_mul t hhd₁ hhd₂]

/-- Exact $L^2(\mathbb{P})$ second-moment isometry for `simplePoissonGain`. -/
theorem integral_sq_simplePoissonGain_eq {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (t : ℝ≥0) (terms : List (SimplePoissonTerm k Ω))
    (ht : ∀ term ∈ terms, IsValidSimplePoissonTerm ℱ lam P term) :
    ∫ ω, (simplePoissonGain N lam terms t ω) ^ 2 ∂P =
      ∫ p : (ℝ≥0 × NonZeroEuclidean k) × Ω, (simplePoissonEval terms p.1.1 p.1.2 p.2) ^ 2
        ∂(((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
  simp_rw [sq]
  exact integral_simplePoissonGain_mul_eq hN hN_adapt hN_indep t terms terms ht ht

/-- Exact `eLpNorm · 2` isometry between `simplePoissonGain` and `simplePoissonEval`. -/
theorem eLpNorm_simplePoissonGain_eq {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (t : ℝ≥0) (terms : List (SimplePoissonTerm k Ω))
    (ht : ∀ term ∈ terms, IsValidSimplePoissonTerm ℱ lam P term) :
    eLpNorm (simplePoissonGain N lam terms t) 2 P =
      eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval terms p.1.1 p.1.2 p.2)
        2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
  have := hN.isProbabilityMeasure
  exact (eLpNorm_two_eq_iff_integral_sq_eq
    (memLp_simplePoissonGain hN hN_indep t terms ht)
    (memLp_simplePoissonEval t terms ht)).mpr
    (integral_sq_simplePoissonGain_eq hN hN_adapt hN_indep t terms ht)

private def negSimplePoissonTerm {k : ℕ} {Ω : Type*} (term : SimplePoissonTerm k Ω) :
    SimplePoissonTerm k Ω :=
  { term with coeff := -term.coeff }

private lemma isValidSimplePoissonTerm_neg {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    {term : SimplePoissonTerm k Ω} (ht : IsValidSimplePoissonTerm ℱ lam P term) :
    IsValidSimplePoissonTerm ℱ lam P (negSimplePoissonTerm term) := by
  rcases isValidSimplePoissonTerm_iff.mp ht with ⟨hle, hB, hlam, hc, hL⟩
  exact isValidSimplePoissonTerm_iff.mpr ⟨hle, hB, hlam, hc.neg, hL.neg⟩

private lemma simplePoissonEval_append {k : ℕ} {Ω : Type*}
    (terms₁ terms₂ : List (SimplePoissonTerm k Ω)) (r : ℝ≥0) (e : NonZeroEuclidean k) (ω : Ω) :
    simplePoissonEval (terms₁ ++ terms₂) r e ω =
      simplePoissonEval terms₁ r e ω + simplePoissonEval terms₂ r e ω := by
  simp [simplePoissonEval_def]

private lemma simplePoissonEval_map_neg {k : ℕ} {Ω : Type*}
    (terms : List (SimplePoissonTerm k Ω)) (r : ℝ≥0) (e : NonZeroEuclidean k) (ω : Ω) :
    simplePoissonEval (terms.map negSimplePoissonTerm) r e ω =
      -simplePoissonEval terms r e ω := by
  induction terms with
  | nil => simp [simplePoissonEval_def]
  | cons hd tl ih =>
    simp only [simplePoissonEval_def, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hind : (Set.Ioc (negSimplePoissonTerm hd).tStart (negSimplePoissonTerm hd).tEnd ×ˢ
          (negSimplePoissonTerm hd).setE).indicator (fun _ ↦ (negSimplePoissonTerm hd).coeff ω)
          (r, e) =
        -(Set.Ioc hd.tStart hd.tEnd ×ˢ hd.setE).indicator (fun _ ↦ hd.coeff ω) (r, e) := by
      by_cases h : (r, e) ∈ Set.Ioc hd.tStart hd.tEnd ×ˢ hd.setE <;>
        simp [negSimplePoissonTerm, h]
    rw [hind]
    ring

private lemma simplePoissonGain_append {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (terms₁ terms₂ : List (SimplePoissonTerm k Ω)) (t : ℝ≥0) (ω : Ω) :
    simplePoissonGain N lam (terms₁ ++ terms₂) t ω =
      simplePoissonGain N lam terms₁ t ω + simplePoissonGain N lam terms₂ t ω := by
  simp [simplePoissonGain_def]

private lemma simplePoissonGain_map_neg {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (terms : List (SimplePoissonTerm k Ω)) (t : ℝ≥0) (ω : Ω) :
    simplePoissonGain N lam (terms.map negSimplePoissonTerm) t ω =
      -simplePoissonGain N lam terms t ω := by
  induction terms with
  | nil => simp [simplePoissonGain_def]
  | cons hd tl ih =>
    simp only [simplePoissonGain_def, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [negSimplePoissonTerm, Pi.neg_apply]
    ring

/-- Exact `eLpNorm · 2` isometry for differences `simplePoissonGain N lam terms₁ t - ... terms₂`. -/
theorem eLpNorm_simplePoissonGain_sub_eq {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (t : ℝ≥0) (terms₁ terms₂ : List (SimplePoissonTerm k Ω))
    (ht₁ : ∀ term ∈ terms₁, IsValidSimplePoissonTerm ℱ lam P term)
    (ht₂ : ∀ term ∈ terms₂, IsValidSimplePoissonTerm ℱ lam P term) :
    eLpNorm (fun ω ↦ simplePoissonGain N lam terms₁ t ω - simplePoissonGain N lam terms₂ t ω) 2 P =
      eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
        simplePoissonEval terms₁ p.1.1 p.1.2 p.2 - simplePoissonEval terms₂ p.1.1 p.1.2 p.2)
        2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := by
  let combined := terms₁ ++ terms₂.map negSimplePoissonTerm
  have hvalid : ∀ term ∈ combined, IsValidSimplePoissonTerm ℱ lam P term := by
    intro term hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ht₁ term h1
    · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
      exact isValidSimplePoissonTerm_neg (ht₂ x hx)
  have hgain : simplePoissonGain N lam combined t =
      fun ω ↦ simplePoissonGain N lam terms₁ t ω - simplePoissonGain N lam terms₂ t ω := by
    ext ω
    simp [combined, simplePoissonGain_append, simplePoissonGain_map_neg, sub_eq_add_neg]
  have heval :
      (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ simplePoissonEval combined p.1.1 p.1.2 p.2) =
      fun p ↦ simplePoissonEval terms₁ p.1.1 p.1.2 p.2 -
        simplePoissonEval terms₂ p.1.1 p.1.2 p.2 := by
    ext p
    simp [combined, simplePoissonEval_append, simplePoissonEval_map_neg, sub_eq_add_neg]
  rw [← hgain, ← heval]
  exact eLpNorm_simplePoissonGain_eq hN hN_adapt hN_indep t combined hvalid

end ElementaryIsometry

/-! ### 2. Uniqueness, Zero Integral, and Witness-Sequence Builder -/

section UniquenessAndBuilder

/-- Almost-everywhere uniqueness of `IsCompensatedPoissonIntegral`. -/
theorem IsCompensatedPoissonIntegral.ae_eq_of {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    {H : ℝ≥0 → NonZeroEuclidean k → Ω → ℝ} {I₁ I₂ : ℝ≥0 → Ω → ℝ}
    (hI₁ : IsCompensatedPoissonIntegral ℱ N lam P H I₁)
    (hI₂ : IsCompensatedPoissonIntegral ℱ N lam P H I₂) (t : ℝ≥0) :
    I₁ t =ᵐ[P] I₂ t := by
  rcases isCompensatedPoissonIntegral_iff.mp hI₁ with ⟨_, _, hL₁, _, hEx, hLim₁⟩
  rcases isCompensatedPoissonIntegral_iff.mp hI₂ with ⟨_, _, hL₂, _, _, hLim₂⟩
  rcases hEx t with ⟨terms, hvalid, htend⟩
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ memLp_simplePoissonGain hN hN_indep t (terms m) (hvalid m))
    (hL₁ t) (hL₂ t)
    (hLim₁ t terms hvalid htend)
    (hLim₂ t terms hvalid htend)

/-- Almost-everywhere uniqueness of `IsVecCompensatedPoissonIntegral`. -/
theorem IsVecCompensatedPoissonIntegral.ae_eq_of {d k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    {H : ℝ≥0 → NonZeroEuclidean k → Ω → EuclideanSpace ℝ (Fin d)}
    {I₁ I₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hI₁ : IsVecCompensatedPoissonIntegral ℱ N lam P H I₁)
    (hI₂ : IsVecCompensatedPoissonIntegral ℱ N lam P H I₂) (t : ℝ≥0) :
    I₁ t =ᵐ[P] I₂ t := by
  have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, (I₁ t ω).ofLp i = (I₂ t ω).ofLp i := fun i ↦
    IsCompensatedPoissonIntegral.ae_eq_of hN hN_indep
      (isVecCompensatedPoissonIntegral_iff.mp hI₁ i)
      (isVecCompensatedPoissonIntegral_iff.mp hI₂ i) t
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with ω hω
  ext i
  exact hω i

/-- The identically zero process is the compensated Poisson integral of `H = 0`. -/
theorem isCompensatedPoissonIntegral_zero {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω} [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P) :
    IsCompensatedPoissonIntegral ℱ N lam P (fun _ _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
  have := hN.isProbabilityMeasure
  refine isCompensatedPoissonIntegral_iff.mpr
    ⟨martingale_zero ℝ ℱ P, ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
      fun _ ↦ MemLp.zero', ae_of_all P fun _ ↦ rfl, ?_, ?_⟩
  · intro t
    refine ⟨fun _ ↦ [], fun _ _ hmem ↦ by simp at hmem, ?_⟩
    simp [simplePoissonEval_def]
  · intro t terms hvalid htend
    have hnorm : ∀ m,
        eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) t ω) 2 P =
        eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2) 2
          (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P) := fun m ↦
      eLpNorm_simplePoissonGain_eq hN hN_adapt hN_indep t (terms m) (hvalid m)
    simpa [hnorm] using htend

/-- The identically zero vector process is the vector compensated Poisson integral of `H = 0`. -/
theorem isVecCompensatedPoissonIntegral_zero {d k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω} [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P) :
    IsVecCompensatedPoissonIntegral ℱ N lam P (fun _ _ _ ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) :=
  isVecCompensatedPoissonIntegral_iff.mpr fun _ ↦
    isCompensatedPoissonIntegral_zero hN hN_adapt hN_indep

/-- Constructs `IsCompensatedPoissonIntegral` from a single $L^2$-approximating sequence of valid
simple predictable lists for each horizon `t`, deriving adaptedness, the martingale property, and
convergence along every approximating sequence. -/
theorem IsCompensatedPoissonIntegral.of_seq {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω} [SigmaFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (hnull : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {H : ℝ≥0 → NonZeroEuclidean k → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t : ℝ≥0, Measurable (I t))
    (hcad : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ I t ω))
    (hL : ∀ t : ℝ≥0, MemLp (I t) 2 P)
    (hzero : ∀ᵐ ω ∂P, I 0 ω = 0)
    (hseq : ∀ t : ℝ≥0, ∃ terms : ℕ → List (SimplePoissonTerm k Ω),
      (∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term) ∧
      Tendsto (fun m ↦ eLpNorm
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
        2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ eLpNorm
        (fun ω ↦ simplePoissonGain N lam (terms m) t ω - I t ω) 2 P) atTop (𝓝 0)) :
    IsCompensatedPoissonIntegral ℱ N lam P H I := by
  have := hN.isProbabilityMeasure
  have hadapt : StronglyAdapted ℱ I := by
    intro t
    rcases hseq t with ⟨terms, hvalid, _, htend_I⟩
    have htm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero htend_I
    rcases htm.exists_seq_tendsto_ae with ⟨ns, _, hae⟩
    let g : Ω → ℝ := fun ω ↦
      EReal.toReal (Filter.limsup (fun i ↦ ((simplePoissonGain N lam (terms (ns i)) t ω : ℝ) :
        EReal)) atTop)
    have hg_meas : Measurable[ℱ t] g := by
      have hm_lim : Measurable[ℱ t]
          (fun ω ↦ Filter.limsup (fun i ↦ ((simplePoissonGain N lam (terms (ns i)) t ω : ℝ) :
            EReal)) atTop) :=
        Measurable.limsup fun i ↦ measurable_coe_real_ereal.comp
          (stronglyAdapted_simplePoissonGain hN hN_adapt hnull (terms (ns i))
            (hvalid (ns i)) t).measurable
      exact measurable_ereal_toReal.comp hm_lim
    have hae_eq : I t =ᵐ[P] g := by
      filter_upwards [hae] with ω hω
      have hωE : Tendsto (fun i ↦ ((simplePoissonGain N lam (terms (ns i)) t ω : ℝ) : EReal))
          atTop (𝓝 ((I t ω : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto (I t ω)).comp hω
      simp [g, hωE.limsup_eq]
    exact stronglyMeasurable_of_ae_eq_of_null_le (P := P) (ℱ.le t) (hnull t)
      (hmeas t) hg_meas.stronglyMeasurable hae_eq
  have harb : ∀ (t : ℝ≥0) (terms : ℕ → List (SimplePoissonTerm k Ω)),
      (∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term) →
      Tendsto (fun m ↦ eLpNorm
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)
        2 (((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P)) atTop (𝓝 0) →
      Tendsto (fun m ↦ eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) t ω - I t ω) 2 P)
        atTop (𝓝 0) := by
    intro t terms hvalid htend
    rcases hseq t with ⟨terms₀, hvalid₀, htend₀_eval, htend₀_gain⟩
    let μt := ((nnvolume.restrict (Set.Ioc 0 t)).prod lam).prod P
    have hsub_tend : Tendsto (fun m ↦ eLpNorm
        (fun ω ↦ simplePoissonGain N lam (terms m) t ω -
          simplePoissonGain N lam (terms₀ m) t ω) 2 P) atTop (𝓝 0) := by
      have heq_norm : ∀ m, eLpNorm
          (fun ω ↦ simplePoissonGain N lam (terms m) t ω -
            simplePoissonGain N lam (terms₀ m) t ω) 2 P =
          eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
            simplePoissonEval (terms₀ m) p.1.1 p.1.2 p.2) 2 μt := fun m ↦
        eLpNorm_simplePoissonGain_sub_eq hN hN_adapt hN_indep t (terms m) (terms₀ m)
          (hvalid m) (hvalid₀ m)
      simp_rw [heq_norm]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htend.add htend₀_eval) (fun _ ↦ zero_le) fun m ↦ ?_
      calc eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
            simplePoissonEval (terms₀ m) p.1.1 p.1.2 p.2) 2 μt
          = eLpNorm ((fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
              simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2) -
              (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
                simplePoissonEval (terms₀ m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2)) 2 μt := by
            congr 1; ext p; dsimp only [Pi.sub_apply]; ring
        _ ≤ eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
              simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2) 2 μt +
            eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
              simplePoissonEval (terms₀ m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2) 2 μt :=
            eLpNorm_sub_le one_le_two
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hsub_tend.add htend₀_gain) (fun _ ↦ zero_le) fun m ↦ ?_
    calc eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) t ω - I t ω) 2 P
        = eLpNorm ((fun ω ↦ simplePoissonGain N lam (terms m) t ω -
              simplePoissonGain N lam (terms₀ m) t ω) +
            (fun ω ↦ simplePoissonGain N lam (terms₀ m) t ω - I t ω)) 2 P := by
          congr 1; ext ω; dsimp only [Pi.add_apply]; ring
      _ ≤ eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) t ω -
              simplePoissonGain N lam (terms₀ m) t ω) 2 P +
            eLpNorm (fun ω ↦ simplePoissonGain N lam (terms₀ m) t ω - I t ω) 2 P :=
          eLpNorm_add_le one_le_two
  have hmart : Martingale I ℱ P := by
    rw [StronglyAdapted.martingale_iff_setIntegral_eq hadapt
      fun t ↦ (hL t).integrable one_le_two]
    intro s u hsu A hA
    rcases hseq u with ⟨terms, hvalid, htend_eval, htend_u⟩
    let μs := ((nnvolume.restrict (Set.Ioc 0 s)).prod lam).prod P
    let μu := ((nnvolume.restrict (Set.Ioc 0 u)).prod lam).prod P
    have hμ_le : μs ≤ μu :=
      Measure.prod_mono
        (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsu) le_rfl) le_rfl)
        le_rfl
    have htend_eval_s : Tendsto (fun m ↦ eLpNorm
        (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H p.1.1 p.1.2 p.2) 2 μs) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_eval
        (fun _ ↦ zero_le) fun m ↦ eLpNorm_mono_measure _ hμ_le
    have htend_s := harb s terms hvalid htend_eval_s
    have htend_L1_s : Tendsto (fun m ↦ eLpNorm
        (simplePoissonGain N lam (terms m) s - I s) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_s
        (fun _ ↦ zero_le) fun m ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have htend_L1_u : Tendsto (fun m ↦ eLpNorm
        (simplePoissonGain N lam (terms m) u - I u) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_u
        (fun _ ↦ zero_le) fun m ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have hs_lim := tendsto_setIntegral_of_L1' (I s)
      (Eventually.of_forall fun m ↦
        (memLp_simplePoissonGain hN hN_indep s (terms m) (hvalid m)).integrable one_le_two)
      htend_L1_s A
    have hu_lim := tendsto_setIntegral_of_L1' (I u)
      (Eventually.of_forall fun m ↦
        (memLp_simplePoissonGain hN hN_indep u (terms m) (hvalid m)).integrable one_le_two)
      htend_L1_u A
    have hmart_eq : ∀ m, ∫ ω in A, simplePoissonGain N lam (terms m) s ω ∂P =
        ∫ ω in A, simplePoissonGain N lam (terms m) u ω ∂P := fun m ↦
      (martingale_simplePoissonGain hN hN_adapt hN_indep hnull (terms m) (hvalid m)).setIntegral_eq
        hsu hA
    exact tendsto_nhds_unique hs_lim (hu_lim.congr fun m ↦ (hmart_eq m).symm)
  refine isCompensatedPoissonIntegral_iff.mpr ⟨hmart, hcad, hL, hzero, fun t ↦ ?_, harb⟩
  rcases hseq t with ⟨terms, hvalid, htend, _⟩
  exact ⟨terms, hvalid, htend⟩

end UniquenessAndBuilder

end Papers.arxiv_2606_18433
