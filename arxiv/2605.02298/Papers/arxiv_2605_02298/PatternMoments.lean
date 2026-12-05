module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.Empirical

import PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Monomial-Moment Identifiability of Permutons via Pattern Densities

This module proves that the sequence of sampled finite pattern-permutation probabilities
`((μ.sampledPermLaw k hk).real {σ})` uniquely determines a permuton `μ : ProbabilityTheory.Permuton`
(Section 1 of Balázs Maga, *"On the approximation of permutons"*, `arXiv:2605.02298v1`):

1. **Corner-sampling formula**: expresses every bivariate monomial moment
   `∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂μ.toMeasure` as the `(1 + a + b)`-sample corner-ordering
   probability `(Measure.pi fun _ : Fin (1 + a + b) ↦ μ.toMeasure).real (cornerSampleEvent a b)`.
2. **`Sym(1 + a + b)` orbit decomposition**: decomposes the corner-ordering probability into a
   universal linear combination of `(μ.sampledPermLaw (1 + a + b) _).real {σ}` over all patterns
   `σ ∈ PatternPerm.permsOfSize (1 + a + b)`.
3. **Compact moment determinacy**: transfers along `MeasurableEquiv.finTwoArrow.symm` to `[0, 1]^2`
   via `TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support` to deduce `μ = ν`.

## Main declarations

* `Papers.«arxiv-2605.02298».eq_of_forall_sampledPermLaw_eq`: pattern-density uniqueness of
  permutons.

## Source correspondence

* Section 1 (Hoppen et al. 2013 uniqueness of permutons from pattern densities):
  `eq_of_forall_sampledPermLaw_eq`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

private def cornerSampleEvent (a b : ℕ) : Set (Fin (1 + a + b) → ℝ × ℝ) :=
  {z | (∀ r : Fin a, (z ⟨1 + r.1, by have := r.isLt; omega⟩).1 < (z ⟨0, by omega⟩).1) ∧
    (∀ s : Fin b, (z ⟨1 + a + s.1, by have := s.isLt; omega⟩).2 < (z ⟨0, by omega⟩).2)}

private def splitSampleEquiv (a b : ℕ) :
    (Fin (1 + a + b) → ℝ × ℝ) ≃ᵐ
      (ℝ × ℝ) × ((Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ)) where
  toFun z :=
    (z ⟨0, by omega⟩,
      (fun r ↦ z ⟨1 + r.1, by have := r.isLt; omega⟩,
       fun s ↦ z ⟨1 + a + s.1, by have := s.isLt; omega⟩))
  invFun q i :=
    if h0 : i.1 = 0 then q.1
    else if h1 : i.1 < 1 + a then q.2.1 ⟨i.1 - 1, by omega⟩
    else q.2.2 ⟨i.1 - (1 + a), by have := i.isLt; omega⟩
  left_inv z := by
    ext i
    · dsimp
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]
        exact congrArg (fun k ↦ (z k).1) (Fin.ext h0.symm)
      · by_cases h1 : i.1 < 1 + a
        · simp only [h0, ↓reduceDIte, h1]
          exact congrArg (fun k ↦ (z k).1) (Fin.ext (by simp; omega))
        · simp only [h0, ↓reduceDIte, h1]
          exact congrArg (fun k ↦ (z k).1) (Fin.ext (by simp; omega))
    · dsimp
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]
        exact congrArg (fun k ↦ (z k).2) (Fin.ext h0.symm)
      · by_cases h1 : i.1 < 1 + a
        · simp only [h0, ↓reduceDIte, h1]
          exact congrArg (fun k ↦ (z k).2) (Fin.ext (by simp; omega))
        · simp only [h0, ↓reduceDIte, h1]
          exact congrArg (fun k ↦ (z k).2) (Fin.ext (by simp; omega))
  right_inv q := by
    rcases q with ⟨p, q₁, q₂⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · funext r
      dsimp
      have h0 : ¬ (1 + r.1 = 0) := by omega
      have h1 : 1 + r.1 < 1 + a := by have := r.isLt; omega
      simp only [h0, ↓reduceDIte, h1]
      exact congrArg q₁ (Fin.ext (by simp))
    · funext s
      dsimp
      have h0 : ¬ (1 + a + s.1 = 0) := by omega
      have h1 : ¬ (1 + a + s.1 < 1 + a) := by omega
      simp only [h0, ↓reduceDIte, h1]
      exact congrArg q₂ (Fin.ext (by simp))
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_apply _) (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    · exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    dsimp
    split_ifs <;> fun_prop

private lemma splitSampleEquiv_symm_apply (a b : ℕ)
    (q : (ℝ × ℝ) × ((Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ))) (i : Fin (1 + a + b)) :
    (splitSampleEquiv a b).symm q i =
      if h0 : i.1 = 0 then q.1
      else if h1 : i.1 < 1 + a then q.2.1 ⟨i.1 - 1, by omega⟩
      else q.2.2 ⟨i.1 - (1 + a), by have := i.isLt; omega⟩ := rfl

private lemma splitSampleEquiv_symm_zero (a b : ℕ)
    (q : (ℝ × ℝ) × ((Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ))) :
    (splitSampleEquiv a b).symm q ⟨0, by omega⟩ = q.1 := by
  simp [splitSampleEquiv_symm_apply]

private lemma splitSampleEquiv_symm_fst (a b : ℕ)
    (q : (ℝ × ℝ) × ((Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ))) (r : Fin a) :
    (splitSampleEquiv a b).symm q ⟨1 + r.1, by have := r.isLt; omega⟩ = q.2.1 r := by
  have h0 : ¬ (1 + r.1 = 0) := by omega
  have h1 : 1 + r.1 < 1 + a := by have := r.isLt; omega
  simp only [splitSampleEquiv_symm_apply, h0, ↓reduceDIte, h1]
  exact congrArg q.2.1 (Fin.ext (by simp))

private lemma splitSampleEquiv_symm_snd (a b : ℕ)
    (q : (ℝ × ℝ) × ((Fin a → ℝ × ℝ) × (Fin b → ℝ × ℝ))) (s : Fin b) :
    (splitSampleEquiv a b).symm q ⟨1 + a + s.1, by have := s.isLt; omega⟩ = q.2.2 s := by
  have h0 : ¬ (1 + a + s.1 = 0) := by omega
  have h1 : ¬ (1 + a + s.1 < 1 + a) := by omega
  simp only [splitSampleEquiv_symm_apply, h0, ↓reduceDIte, h1]
  exact congrArg q.2.2 (Fin.ext (by simp))

private def idxSumEquiv (a b : ℕ) : Fin (1 + a + b) ≃ Unit ⊕ (Fin a ⊕ Fin b) where
  toFun i :=
    if h0 : i.1 = 0 then Sum.inl ()
    else if h1 : i.1 < 1 + a then Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨i.1 - (1 + a), by have := i.isLt; omega⟩)
  invFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl r) => ⟨1 + r.1, by have := r.isLt; omega⟩
    | Sum.inr (Sum.inr s) => ⟨1 + a + s.1, by have := s.isLt; omega⟩
  left_inv i := by
    dsimp; split_ifs with h0 h1
    · exact Fin.ext h0.symm
    · exact Fin.ext (by simp; omega)
    · exact Fin.ext (by simp; omega)
  right_inv x := by
    rcases x with ⟨⟩ | (r | s)
    · simp
    · dsimp
      have hr : r.1 < a := r.isLt
      split_ifs with h0 h1
      · omega
      · simp
      · omega
    · dsimp
      split_ifs with h0 h1
      · omega
      · omega
      · simp

private lemma idxSumEquiv_apply (a b : ℕ) (i : Fin (1 + a + b)) :
    idxSumEquiv a b i =
      if h0 : i.1 = 0 then Sum.inl ()
      else if h1 : i.1 < 1 + a then Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩)
      else Sum.inr (Sum.inr ⟨i.1 - (1 + a), by have := i.isLt; omega⟩) := rfl

private lemma measurePreserving_splitSampleEquiv (μ : Permuton) (a b : ℕ) :
    MeasurePreserving (splitSampleEquiv a b).symm
      (μ.toMeasure.prod ((Measure.pi fun _ : Fin a ↦ μ.toMeasure).prod
        (Measure.pi fun _ : Fin b ↦ μ.toMeasure)))
      (Measure.pi fun _ : Fin (1 + a + b) ↦ μ.toMeasure) := by
  refine ⟨(splitSampleEquiv a b).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (splitSampleEquiv a b).symm.measurable (MeasurableSet.univ_pi hs)]
  let S₀ := s ⟨0, by omega⟩
  let S₁ : Set (Fin a → ℝ × ℝ) := Set.univ.pi fun r ↦ s ⟨1 + r.1, by have := r.isLt; omega⟩
  let S₂ : Set (Fin b → ℝ × ℝ) := Set.univ.pi fun t ↦ s ⟨1 + a + t.1, by have := t.isLt; omega⟩
  have hpre : (splitSampleEquiv a b).symm ⁻¹' Set.univ.pi s = S₀ ×ˢ (S₁ ×ˢ S₂) := by
    ext ⟨p, q₁, q₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      S₀, S₁, S₂]
    constructor
    · intro h
      refine ⟨?_, fun r ↦ ?_, fun t ↦ ?_⟩
      · have hz := h ⟨0, by omega⟩
        rwa [splitSampleEquiv_symm_zero] at hz
      · have hr := h ⟨1 + r.1, by have := r.isLt; omega⟩
        rwa [splitSampleEquiv_symm_fst] at hr
      · have ht := h ⟨1 + a + t.1, by have := t.isLt; omega⟩
        rwa [splitSampleEquiv_symm_snd] at ht
    · rintro ⟨hp, hq₁, hq₂⟩ i
      rw [splitSampleEquiv_symm_apply]
      split_ifs with h0 h1
      · have heq : s i = S₀ := congrArg s (Fin.ext h0)
        rw [heq]
        exact hp
      · have heq : s i = s ⟨1 + (i.1 - 1), by omega⟩ :=
          congrArg s (Fin.ext (by simp; omega))
        rw [heq]
        exact hq₁ ⟨i.1 - 1, by omega⟩
      · have heq : s i = s ⟨1 + a + (i.1 - (1 + a)), by have := i.isLt; omega⟩ :=
          congrArg s (Fin.ext (by simp; omega))
        rw [heq]
        exact hq₂ ⟨i.1 - (1 + a), by have := i.isLt; omega⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let g : Unit ⊕ (Fin a ⊕ Fin b) → ℝ≥0∞
    | Sum.inl () => μ.toMeasure S₀
    | Sum.inr (Sum.inl r) => μ.toMeasure (s ⟨1 + r.1, by have := r.isLt; omega⟩)
    | Sum.inr (Sum.inr t) => μ.toMeasure (s ⟨1 + a + t.1, by have := t.isLt; omega⟩)
  have hprod_idx : ∏ i : Fin (1 + a + b), μ.toMeasure (s i) =
      ∏ i : Fin (1 + a + b), g (idxSumEquiv a b i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [idxSumEquiv_apply]
    split_ifs with h0 h1
    · change μ.toMeasure (s i) = μ.toMeasure S₀
      congr 2; exact Fin.ext h0
    · congr 2; exact Fin.ext (by simp; omega)
    · congr 2; exact Fin.ext (by simp; omega)
  have hprod : ∏ i : Fin (1 + a + b), μ.toMeasure (s i) =
      μ.toMeasure S₀ * ((∏ r : Fin a, μ.toMeasure (s ⟨1 + r.1, by have := r.isLt; omega⟩)) *
        (∏ t : Fin b, μ.toMeasure (s ⟨1 + a + t.1, by have := t.isLt; omega⟩))) := by
    rw [hprod_idx, (idxSumEquiv a b).prod_comp g, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_unique]
  exact hprod.symm

private lemma measurableSet_cornerSampleEvent (a b : ℕ) :
    MeasurableSet (cornerSampleEvent a b) := by
  have heq : cornerSampleEvent a b =
      (⋂ r : Fin a, {z : Fin (1 + a + b) → ℝ × ℝ |
        (z ⟨1 + r.1, by have := r.isLt; omega⟩).1 < (z ⟨0, by omega⟩).1}) ∩
      (⋂ s : Fin b, {z : Fin (1 + a + b) → ℝ × ℝ |
        (z ⟨1 + a + s.1, by have := s.isLt; omega⟩).2 < (z ⟨0, by omega⟩).2}) := by
    ext z
    simp [cornerSampleEvent]
  rw [heq]
  refine (MeasurableSet.iInter fun r : Fin a ↦ ?_).inter
      (MeasurableSet.iInter fun s : Fin b ↦ ?_)
  · exact measurableSet_lt (measurable_fst.comp (measurable_pi_apply _))
      (measurable_fst.comp (measurable_pi_apply _))
  · exact measurableSet_lt (measurable_snd.comp (measurable_pi_apply _))
      (measurable_snd.comp (measurable_pi_apply _))

private lemma unitUniformMeasure_Iio_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitUniformMeasure (Set.Iio x) = ENNReal.ofReal x := by
  rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio x ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) x := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨htx, h0, _⟩ ↦ ⟨h0, htx⟩, fun ⟨h0, htx⟩ ↦ ⟨htx, h0, htx.le.trans hx.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero]

private lemma pi_real_cornerSampleEvent_eq_integral (μ : Permuton) (a b : ℕ) :
    (Measure.pi fun _ : Fin (1 + a + b) ↦ μ.toMeasure).real (cornerSampleEvent a b) =
      ∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂μ.toMeasure := by
  let P_ab := (Measure.pi fun _ : Fin a ↦ μ.toMeasure).prod
    (Measure.pi fun _ : Fin b ↦ μ.toMeasure)
  have hmp := measurePreserving_splitSampleEquiv μ a b
  rw [measureReal_def, ← hmp.map_eq,
    Measure.map_apply (splitSampleEquiv a b).symm.measurable (measurableSet_cornerSampleEvent a b)]
  have hm_pre : MeasurableSet ((splitSampleEquiv a b).symm ⁻¹' cornerSampleEvent a b) :=
    (measurableSet_cornerSampleEvent a b).preimage (splitSampleEquiv a b).symm.measurable
  rw [Measure.prod_apply hm_pre]
  have hslice_ae : (fun p : ℝ × ℝ ↦ P_ab (Prod.mk p ⁻¹'
      ((splitSampleEquiv a b).symm ⁻¹' cornerSampleEvent a b))) =ᵐ[μ.toMeasure]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ a * p.2 ^ b) := by
    filter_upwards [μ.ae_mem_Icc] with p hp
    have hpre : Prod.mk p ⁻¹' ((splitSampleEquiv a b).symm ⁻¹' cornerSampleEvent a b) =
        (Set.univ.pi fun _ : Fin a ↦ {q : ℝ × ℝ | q.1 < p.1}) ×ˢ
          (Set.univ.pi fun _ : Fin b ↦ {q : ℝ × ℝ | q.2 < p.2}) := by
      ext ⟨q₁, q₂⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_ofPred_eq, cornerSampleEvent, splitSampleEquiv_symm_zero,
        splitSampleEquiv_symm_fst, splitSampleEquiv_symm_snd]
    dsimp [P_ab]
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Finset.prod_const,
      Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have h1 : μ.toMeasure {q : ℝ × ℝ | q.1 < p.1} = ENNReal.ofReal p.1 := by
      change μ.toMeasure (Prod.fst ⁻¹' Set.Iio p.1) = _
      rw [← Measure.map_apply measurable_fst measurableSet_Iio, ← Measure.fst, μ.fst_toMeasure]
      exact unitUniformMeasure_Iio_of_mem_Icc hp.1
    have h2 : μ.toMeasure {q : ℝ × ℝ | q.2 < p.2} = ENNReal.ofReal p.2 := by
      change μ.toMeasure (Prod.snd ⁻¹' Set.Iio p.2) = _
      rw [← Measure.map_apply measurable_snd measurableSet_Iio, ← Measure.snd, μ.snd_toMeasure]
      exact unitUniformMeasure_Iio_of_mem_Icc hp.2
    rw [h1, h2, ← ENNReal.ofReal_pow hp.1.1, ← ENNReal.ofReal_pow hp.2.1,
      ← ENNReal.ofReal_mul (pow_nonneg hp.1.1 a)]
  rw [lintegral_congr_ae hslice_ae]
  have hint_nn : 0 ≤ᵐ[μ.toMeasure] fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b := by
    filter_upwards [μ.ae_mem_Icc] with p hp
    exact mul_nonneg (pow_nonneg hp.1.1 a) (pow_nonneg hp.2.1 b)
  have hint_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b) μ.toMeasure := by
    refine Integrable.of_bound (by fun_prop) (1 : ℝ) ?_
    filter_upwards [μ.ae_mem_Icc] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.1.1 a) (pow_nonneg hp.2.1 b))]
    have h1 : p.1 ^ a ≤ 1 := pow_le_one₀ hp.1.1 hp.1.2
    have h2 : p.2 ^ b ≤ 1 := pow_le_one₀ hp.2.1 hp.2.2
    exact (mul_le_mul h1 h2 (pow_nonneg hp.2.1 b) zero_le_one).trans_eq (mul_one 1)
  rw [← integral_eq_lintegral_of_nonneg_ae hint_nn hint_int.aestronglyMeasurable]

private def patternCornerCount (a b : ℕ) (σ : PatternPerm) : ℕ :=
  if hsz : σ.size = 1 + a + b then
    (Finset.univ.filter fun π : Equiv.Perm (Fin (1 + a + b)) ↦
      (∀ r : Fin a, π ⟨1 + r.1, by have := r.isLt; omega⟩ < π ⟨0, by omega⟩) ∧
      (∀ s : Fin b, σ.perm ((π ⟨1 + a + s.1, by have := s.isLt; omega⟩).cast hsz.symm) <
        σ.perm ((π ⟨0, by omega⟩).cast hsz.symm))).card
  else 0

private lemma measurableSet_isDistinctCoords_pc (k : ℕ) :
    MeasurableSet {z : Fin k → ℝ × ℝ | IsDistinctCoords z} := by
  have heq : {z : Fin k → ℝ × ℝ | IsDistinctCoords z} =
      ⋂ i : Fin k, ⋂ j : Fin k,
        if i = j then Set.univ
        else ({z | (z i).1 = (z j).1}ᶜ ∩ {z | (z i).2 = (z j).2}ᶜ) := by
    ext z
    simp only [Set.mem_ofPred_eq, isDistinctCoords_def, Function.Injective, Set.mem_iInter]
    refine ⟨fun ⟨h1, h2⟩ i j ↦ ?_, fun h ↦ ⟨fun i j hij ↦ by_contra fun hne ↦ ?_,
      fun i j hij ↦ by_contra fun hne ↦ ?_⟩⟩
    · split_ifs with hij
      · trivial
      · exact ⟨fun h ↦ hij (h1 h), fun h ↦ hij (h2 h)⟩
    · have := h i j; simp only [hne, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq] at this; exact this.1 hij
    · have := h i j; simp only [hne, ↓reduceIte, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq] at this; exact this.2 hij
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact ((measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
        (measurable_fst.comp (measurable_pi_apply j))).compl).inter
      ((measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply i))
        (measurable_snd.comp (measurable_pi_apply j))).compl)

private lemma factorial_mul_cornerSample_eq_sum (μ : Permuton) (a b : ℕ) :
    ((1 + a + b).factorial : ℝ) *
        (Measure.pi fun _ : Fin (1 + a + b) ↦ μ.toMeasure).real (cornerSampleEvent a b) =
      ∑ σ ∈ PatternPerm.permsOfSize (1 + a + b),
        (patternCornerCount a b σ : ℝ) *
          (μ.sampledPermLaw (1 + a + b) (by omega)).real {σ} := by
  let k := 1 + a + b
  have hk : 0 < k := by omega
  let M := Measure.pi fun _ : Fin k ↦ μ.toMeasure
  let D : Set (Fin k → ℝ × ℝ) := {z | IsDistinctCoords z}
  let S (τ : Equiv.Perm (Fin k)) (σ : PatternPerm) : Set (Fin k → ℝ × ℝ) :=
    {z | IsDistinctCoords z ∧ StrictMono (fun i ↦ (z (τ i)).1) ∧ inducedPatternPerm hk z = σ}
  have hS_meas (τ : Equiv.Perm (Fin k)) (σ : PatternPerm) : MeasurableSet (S τ σ) := by
    have hsm_eq : {z : Fin k → ℝ × ℝ | StrictMono (fun i ↦ (z (τ i)).1)} =
        ⋂ i : Fin k, ⋂ j : Fin k,
          if i < j then {z | (z (τ i)).1 < (z (τ j)).1} else Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, StrictMono, Set.mem_iInter]
      exact ⟨fun h i j ↦ by split_ifs with hij; exacts [h hij, trivial],
        fun h i j hij ↦ by simpa [hij] using h i j⟩
    change MeasurableSet (D ∩ ({z | StrictMono (fun i ↦ (z (τ i)).1)} ∩
      (inducedPatternPerm hk ⁻¹' {σ})))
    refine (measurableSet_isDistinctCoords_pc k).inter (MeasurableSet.inter ?_ ?_)
    · rw [hsm_eq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      split_ifs
      · exact measurableSet_lt (measurable_fst.comp (measurable_pi_apply (τ i)))
          (measurable_fst.comp (measurable_pi_apply (τ j)))
      · exact MeasurableSet.univ
    · exact measurable_inducedPatternPerm hk (MeasurableSet.singleton σ)
  have hS_disj_σ : Pairwise fun σ₁ σ₂ : PatternPerm ↦
      Disjoint (⋃ τ : Equiv.Perm (Fin k), S τ σ₁) (⋃ τ : Equiv.Perm (Fin k), S τ σ₂) := by
    intro σ₁ σ₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    rcases Set.mem_iUnion.mp hz₁ with ⟨_, hz₁'⟩
    rcases Set.mem_iUnion.mp hz₂ with ⟨_, hz₂'⟩
    exact hz₁'.2.2.symm.trans hz₂'.2.2
  have hS_disj_τ (σ : PatternPerm) : Pairwise fun τ₁ τ₂ : Equiv.Perm (Fin k) ↦
      Disjoint (S τ₁ σ) (S τ₂ σ) := by
    intro τ₁ τ₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    have hsm : StrictMono (fun i : Fin k ↦ τ₂.symm (τ₁ i)) := fun i j hij ↦ by
      change τ₂.symm (τ₁ i) < τ₂.symm (τ₁ j)
      rw [← hz₂.2.1.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hz₁.2.1 hij
    refine Equiv.ext fun i ↦ ?_
    have hi := congrFun hsm.eq_id i; dsimp at hi
    exact (τ₂.apply_symm_apply (τ₁ i)).symm.trans (congrArg τ₂ hi)
  have hD_cov : D = ⋃ σ ∈ PatternPerm.permsOfSize k, ⋃ τ : Equiv.Perm (Fin k), S τ σ := by
    ext z
    simp only [Set.mem_iUnion, D, S, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨inducedPatternPerm hk z,
        PatternPerm.mem_permsOfSize.mpr (size_inducedPatternPerm hk z),
        Tuple.sort (fun i ↦ (z i).1), hz,
        (Tuple.monotone_sort _).strictMono_of_injective (hz.fst.comp (Tuple.sort _).injective), rfl⟩
    · rintro ⟨_, _, _, hz, _, _⟩
      exact hz
  have hperm_step (ρ : Equiv.Perm (Fin k)) :
      M.real (cornerSampleEvent a b) =
        M.real (D ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) := by
    have hm_pre : Measurable (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ρ i)
    have hmap_eq : M.map (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) = M := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hm_pre (MeasurableSet.univ_pi hs)]
      have hpre : (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun j ↦ s (ρ.symm j)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
        exact ⟨fun h j ↦ by simpa using h (ρ.symm j), fun h i ↦ by simpa using h (ρ i)⟩
      rw [hpre, Measure.pi_pi]
      exact Equiv.prod_comp ρ.symm (fun i ↦ μ.toMeasure (s i))
    calc M.real (cornerSampleEvent a b)
        = (M.map (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i))).real (cornerSampleEvent a b) := by
            rw [hmap_eq]
      _ = M.real ((fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) :=
            map_measureReal_apply hm_pre (measurableSet_cornerSampleEvent a b)
      _ = M.real (D ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) := by
            refine measureReal_congr ?_
            filter_upwards [ae_isDistinctCoords μ k] with z hz
            exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have hsum_lhs : (k.factorial : ℝ) * M.real (cornerSampleEvent a b) =
      ∑ ρ : Equiv.Perm (Fin k),
        M.real (D ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) := by
    simp_rw [← hperm_step]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [show (1 + a + b).factorial = k.factorial from rfl, hsum_lhs]
  have hdecomp (ρ : Equiv.Perm (Fin k)) :
      M.real (D ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) =
        ∑ σ ∈ PatternPerm.permsOfSize k, ∑ τ : Equiv.Perm (Fin k),
          M.real (S τ σ ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) := by
    let Eρ := (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b
    have hEρ_meas : MeasurableSet Eρ :=
      (measurableSet_cornerSampleEvent a b).preimage
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (ρ i))
    have hset : D ∩ Eρ =
        ⋃ σ ∈ PatternPerm.permsOfSize k, (⋃ τ : Equiv.Perm (Fin k), S τ σ) ∩ Eρ := by
      rw [hD_cov, Set.iUnion₂_inter]
    rw [hset, measureReal_biUnion_finset
      (fun σ₁ _ σ₂ _ hne ↦ (hS_disj_σ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun σ _ ↦ (MeasurableSet.iUnion fun τ ↦ hS_meas τ σ).inter hEρ_meas)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Set.iUnion_inter]
    exact measureReal_iUnion_fintype
      (fun τ₁ τ₂ hne ↦ (hS_disj_τ σ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun τ ↦ (hS_meas τ σ).inter hEρ_meas)
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hsz : σ.size = 1 + a + b := PatternPerm.mem_permsOfSize.mp hσ
  let cond : Equiv.Perm (Fin (1 + a + b)) → Prop := fun π ↦
    (∀ r : Fin a, π ⟨1 + r.1, by have := r.isLt; omega⟩ < π ⟨0, by omega⟩) ∧
    (∀ s : Fin b, σ.perm ((π ⟨1 + a + s.1, by have := s.isLt; omega⟩).cast hsz.symm) <
      σ.perm ((π ⟨0, by omega⟩).cast hsz.symm))
  have hinner (τ : Equiv.Perm (Fin k)) :
      (∑ ρ : Equiv.Perm (Fin k),
        M.real (S τ σ ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b)) =
        (patternCornerCount a b σ : ℝ) * M.real (S τ σ) := by
    have hterm (ρ : Equiv.Perm (Fin k)) :
        M.real (S τ σ ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b) =
          if cond (τ.symm * ρ) then M.real (S τ σ) else 0 := by
      have hchar : ∀ z ∈ S τ σ,
          ((fun i ↦ z (ρ i)) ∈ cornerSampleEvent a b) ↔ cond (τ.symm * ρ) := by
        intro z ⟨hzD, hz_mono, hz_ind⟩
        obtain ⟨τ', hτ'_mono, hiso⟩ :=
          (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hzD hsz).mp hz_ind
        have hτ_eq : τ' = τ := by
          have hsm : StrictMono (fun i : Fin k ↦ τ.symm (τ' i)) := fun i j hij ↦ by
            change τ.symm (τ' i) < τ.symm (τ' j)
            rw [← hz_mono.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hτ'_mono hij
          refine Equiv.ext fun i ↦ ?_
          exact (τ.apply_symm_apply (τ' i)).symm.trans (congrArg τ (congrFun hsm.eq_id i))
        subst hτ_eq
        simp only [cornerSampleEvent, cond]
        refine and_congr (forall_congr' fun r ↦ ?_) (forall_congr' fun s ↦ ?_)
        · have h_rew : (z (ρ ⟨1 + r.1, by have := r.isLt; omega⟩)).1 < (z (ρ ⟨0, by omega⟩)).1 ↔
              (z (τ' ((τ'.symm * ρ) ⟨1 + r.1, by have := r.isLt; omega⟩))).1 <
                (z (τ' ((τ'.symm * ρ) ⟨0, by omega⟩))).1 := by
            simp [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
          exact h_rew.trans (hτ'_mono.lt_iff_lt)
        · have h_rew :
              (z (ρ ⟨1 + a + s.1, by have := s.isLt; omega⟩)).2 < (z (ρ ⟨0, by omega⟩)).2 ↔
              (z (τ' ((τ'.symm * ρ) ⟨1 + a + s.1, by have := s.isLt; omega⟩))).2 <
                (z (τ' ((τ'.symm * ρ) ⟨0, by omega⟩))).2 := by
            simp [Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
          exact h_rew.trans (hiso _ _).symm
      split_ifs with hc
      · congr 1; ext z
        exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, (hchar z hz).mpr hc⟩⟩
      · have hemp : S τ σ ∩ (fun z : Fin k → ℝ × ℝ ↦ fun i ↦ z (ρ i)) ⁻¹' cornerSampleEvent a b =
            ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzS, hzE⟩ ↦ hc ((hchar z hzS).mp hzE)
        rw [hemp, measureReal_empty]
    simp_rw [hterm]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    have hmul_id : ∀ π : Equiv.Perm (Fin k), τ.symm * Equiv.mulLeft τ π = π := fun π ↦ by
      change τ⁻¹ * (τ * π) = π
      simp
    simp_rw [hmul_id]
    have hsum_ite : (∑ π : Equiv.Perm (Fin (1 + a + b)),
        if cond π then M.real (S τ σ) else 0) =
        ((Finset.univ.filter cond).card : ℝ) * M.real (S τ σ) := by
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ite]
    simp only [patternCornerCount, hsz, ↓reduceDIte]
    rfl
  rw [Finset.sum_comm]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  have hae_σ : (inducedPatternPerm hk ⁻¹' {σ}) =ᵐ[M] ⋃ τ : Equiv.Perm (Fin k), S τ σ := by
    filter_upwards [ae_isDistinctCoords μ k] with z hzD
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, S, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨Tuple.sort (fun i ↦ (z i).1), hzD,
      (Tuple.monotone_sort _).strictMono_of_injective (hzD.fst.comp (Tuple.sort _).injective), h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  rw [Permuton.sampledPermLaw_def,
    map_measureReal_apply (measurable_inducedPatternPerm hk) (MeasurableSet.singleton σ),
    measureReal_congr hae_σ,
    measureReal_iUnion_fintype (hS_disj_τ σ) (fun τ ↦ hS_meas τ σ)]

/-- Uniqueness from pattern densities: if two permutons assign the same probability to every
finite pattern permutation under `sampledPermLaw`, then they are equal. -/
theorem eq_of_forall_sampledPermLaw_eq {μ ν : Permuton}
    (h : ∀ (k : ℕ) (hk : 0 < k) (σ : PatternPerm),
      (μ.sampledPermLaw k hk).real {σ} = (ν.sampledPermLaw k hk).real {σ}) :
    μ = ν := by
  have hmom : ∀ a b : ℕ,
      ∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂μ.toMeasure =
        ∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂ν.toMeasure := by
    intro a b
    have hfac : (0 : ℝ) < ((1 + a + b).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (1 + a + b)
    have hμ := factorial_mul_cornerSample_eq_sum μ a b
    have hν := factorial_mul_cornerSample_eq_sum ν a b
    rw [pi_real_cornerSampleEvent_eq_integral] at hμ hν
    have heq_sum : ∑ σ ∈ PatternPerm.permsOfSize (1 + a + b),
        (patternCornerCount a b σ : ℝ) * (μ.sampledPermLaw (1 + a + b) (by omega)).real {σ} =
      ∑ σ ∈ PatternPerm.permsOfSize (1 + a + b),
        (patternCornerCount a b σ : ℝ) * (ν.sampledPermLaw (1 + a + b) (by omega)).real {σ} :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [h (1 + a + b) (by omega) σ]
    exact mul_left_cancel₀ hfac.ne' (hμ.trans (heq_sum.trans hν.symm))
  let μ' : Measure (Fin 2 → ℝ) := μ.toMeasure.map MeasurableEquiv.finTwoArrow.symm
  let ν' : Measure (Fin 2 → ℝ) := ν.toMeasure.map MeasurableEquiv.finTwoArrow.symm
  have _ : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
  have _ : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map _ _
  have hμ'_supp : μ' (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 :=
    NumberTheory.Discrepancy.map_finTwoArrow_symm_compl_Icc
      μ.isPermuton.measure_compl_Icc_prod_Icc
  have hν'_supp : ν' (Set.Icc (0 : Fin 2 → ℝ) 1)ᶜ = 0 :=
    NumberTheory.Discrepancy.map_finTwoArrow_symm_compl_Icc
      ν.isPermuton.measure_compl_Icc_prod_Icc
  have hK : IsCompact (Set.Icc (0 : Fin 2 → ℝ) 1) := isCompact_Icc
  have hmom' : ∀ n : Fin 2 → ℕ,
      ∫ x : Fin 2 → ℝ, ∏ i : Fin 2, x i ^ n i ∂μ' =
        ∫ x : Fin 2 → ℝ, ∏ i : Fin 2, x i ^ n i ∂ν' := fun n ↦ by
    have hmap_eval (ρ : Permuton) :
        ∫ x : Fin 2 → ℝ, ∏ i : Fin 2, x i ^ n i
            ∂(ρ.toMeasure.map MeasurableEquiv.finTwoArrow.symm) =
          ∫ p : ℝ × ℝ, p.1 ^ n 0 * p.2 ^ n 1 ∂ρ.toMeasure := by
      rw [MeasurableEquiv.finTwoArrow.symm.measurableEmbedding.integral_map]
      congr 1; ext p; simp [Fin.prod_univ_two]
    rw [hmap_eval μ, hmap_eval ν]
    exact hmom (n 0) (n 1)
  have hmap_eq : μ' = ν' :=
    TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK hμ'_supp hν'_supp hmom'
  have hid : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) ∘
      MeasurableEquiv.finTwoArrow.symm = _root_.id :=
    funext fun p ↦ MeasurableEquiv.finTwoArrow.apply_symm_apply p
  refine Permuton.ext ?_
  calc μ.toMeasure
      = μ'.map MeasurableEquiv.finTwoArrow := by
          dsimp [μ']
          rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable
            MeasurableEquiv.finTwoArrow.symm.measurable, hid, Measure.map_id]
    _ = ν'.map MeasurableEquiv.finTwoArrow := by rw [hmap_eq]
    _ = ν.toMeasure := by
          dsimp [ν']
          rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable
            MeasurableEquiv.finTwoArrow.symm.measurable, hid, Measure.map_id]

end Papers.arxiv_2605_02298
