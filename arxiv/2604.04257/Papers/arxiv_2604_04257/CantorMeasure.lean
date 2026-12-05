module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Bernoulli cylinder frame
   operators: filtration, Haar structure, and self-similarity", arXiv:2604.04257,
   https://arxiv.org/abs/2604.04257. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2604_04257.CantorCylinders

import PaperLib.MeasureTheory.Constructions.Basic

/-!
# Bernoulli Cantor Measure and Cylinder Integrals (`arxiv-2604.04257`)

Formalization of the Bernoulli Cantor probability measure `bernoulliCantorMeasure p` constructed as
the pushforward of `MeasureTheory.cantorBernoulliMeasure p.toNNReal` along `cantorEmbed`, its
self-similarity identity `\eqref{eq:2-1a}` and uniqueness, topological support equal to
`cantorSet`, identification with `TauCeti.cantorStieltjesFunction.measure` at `p = 1 / 2`,
branch restriction and change-of-variables formulas, descendant squared-weight sums (Section 4
unnumbered lemma), and cylinder-integral density/uniqueness.

## Main declarations

* `Papers.arxiv_2604_04257.cantorEmbed`: canonical homeomorphic embedding of `ℕ → Bool` onto
  `cantorSet ⊆ ℝ`.
* `Papers.arxiv_2604_04257.bernoulliCantorMeasure`, `Papers.arxiv_2604_04257.cantorWordWeight`:
  Bernoulli Cantor probability measure $\mu_p$ and word weights $p^{N_0(w)} (1 - p)^{N_2(w)}$.
* `Papers.arxiv_2604_04257.bernoulliCantorMeasure_half_eq_cantorMeasure`: identification of
  $\mu_{1/2}$ with `TauCeti.cantorStieltjesFunction.measure`.
* `Papers.arxiv_2604_04257.bernoulliCantorMeasure_selfSimilar`,
  `Papers.arxiv_2604_04257.bernoulliCantorMeasure_unique`,
  `Papers.arxiv_2604_04257.support_bernoulliCantorMeasure`: self-similarity `\eqref{eq:2-1a}`,
  uniqueness among self-similar Borel probability measures on `[0, 1]`, and support `cantorSet`.
* `Papers.arxiv_2604_04257.setIntegral_cantorCylinder_false`,
  `Papers.arxiv_2604_04257.setIntegral_cantorCylinder_true`,
  `Papers.arxiv_2604_04257.lintegral_restrict_cantorCylinder_false`,
  `Papers.arxiv_2604_04257.lintegral_restrict_cantorCylinder_true`: branch change-of-variables.
* `Papers.arxiv_2604_04257.sum_cantorWordWeight_sq_descendants`,
  `Papers.arxiv_2604_04257.sum_cantorWordWeight_sq_len`: descendant squared-weight lemma.
* `Papers.arxiv_2604_04257.ae_eq_zero_of_forall_setIntegral_cantorCylinder_eq_zero`:
  cylinder-integral uniqueness in $L^1(\mu_p)$.

## Source correspondence

* Source: `cantor.tex` (`arXiv:2604.04257`), Section 2.1
  (equations `\eqref{eq:2-1a}`, `\eqref{eq:2-2a}`, `\eqref{eq:2-1}`) and Section 4 (unnumbered
  descendant squared-weight lemma).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_04257

section EmbeddingAndMeasure

/-- Canonical embedding of infinite binary sequences `ℕ → Bool` onto `cantorSet ⊆ ℝ`. -/
noncomputable def cantorEmbed (y : ℕ → Bool) : ℝ :=
  (cantorSetHomeomorphNatToBool.symm y : ℝ)

lemma cantorEmbed_def (y : ℕ → Bool) :
    cantorEmbed y = (cantorSetHomeomorphNatToBool.symm y : ℝ) := by rfl

private lemma cantorEmbed_eq_ofDigits (y : ℕ → Bool) :
    cantorEmbed y = Real.ofDigits (fun i ↦ cond (y i) (2 : Fin 3) 0) := by rfl

lemma cantorEmbed_mem_cantorSet (y : ℕ → Bool) : cantorEmbed y ∈ cantorSet :=
  (cantorSetHomeomorphNatToBool.symm y).2

@[fun_prop]
lemma continuous_cantorEmbed : Continuous cantorEmbed :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

@[fun_prop]
lemma measurable_cantorEmbed : Measurable cantorEmbed := continuous_cantorEmbed.measurable

lemma injective_cantorEmbed : Function.Injective cantorEmbed :=
  Subtype.coe_injective.comp cantorSetHomeomorphNatToBool.symm.injective

lemma measurableEmbedding_cantorEmbed : MeasurableEmbedding cantorEmbed :=
  ((isClosed_cantorSet.isClosedEmbedding_subtypeVal).comp
    cantorSetHomeomorphNatToBool.symm.isClosedEmbedding).measurableEmbedding

lemma range_cantorEmbed : Set.range cantorEmbed = cantorSet := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact cantorEmbed_mem_cantorSet y,
    fun hx ↦ ⟨cantorSetHomeomorphNatToBool ⟨x, hx⟩, by simp [cantorEmbed_def]⟩⟩

/-- `cantorEmbed` shifts by one coordinate under `cantorContraction (y 0)`. -/
theorem cantorEmbed_shift (y : ℕ → Bool) :
    cantorEmbed y = cantorContraction (y 0) (cantorEmbed (fun n ↦ y (n + 1))) := by
  rw [cantorEmbed_eq_ofDigits, cantorEmbed_eq_ofDigits, Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, zero_add, pow_one,
    Nat.cast_ofNat]
  cases hy : y 0 <;> simp only [Bool.cond_false, Bool.cond_true, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, CharP.cast_eq_zero, zero_mul, zero_add,
    cantorContraction_false, cantorContraction_true] <;> simp_rw [add_comm _ 1] <;> ring

/-- A binary sequence maps into `cantorCylinder w` iff its first `w.length` bits match `w`. -/
theorem cantorEmbed_mem_cantorCylinder_iff (y : ℕ → Bool) (w : List Bool) :
    cantorEmbed y ∈ cantorCylinder w ↔ ∀ i : Fin w.length, y i.1 = w[i.1] := by
  induction w generalizing y with
  | nil => simp [cantorEmbed_mem_cantorSet]
  | cons b ws ih =>
    rw [cantorEmbed_shift y, cantorCylinder_cons]
    constructor
    · rintro ⟨z, hz, hEq⟩
      by_cases hy0 : y 0 = b
      · rw [hy0] at hEq
        have hz' := (ih (fun n ↦ y (n + 1))).mp ((injective_cantorContraction b hEq).symm ▸ hz)
        intro i
        cases i using Fin.cases with
        | zero => simpa using hy0
        | succ j => simpa using hz' j
      · exact False.elim ((disjoint_cantorContraction_cantorSet_of_ne hy0).le_bot
          ⟨⟨cantorEmbed _, cantorEmbed_mem_cantorSet _, rfl⟩,
            ⟨z, cantorCylinder_subset_cantorSet ws hz, hEq⟩⟩)
    · intro h
      have hy0 : y 0 = b := by simpa using h ⟨0, Nat.succ_pos _⟩
      exact ⟨cantorEmbed (fun n ↦ y (n + 1)), (ih _).mpr (fun i ↦ by simpa using h i.succ),
        by rw [hy0]⟩

/-- Preimage of `cantorCylinder w` under `cantorEmbed` is `PiNat.wordCylinder w`. -/
theorem cantorEmbed_preimage_cantorCylinder (w : List Bool) :
    cantorEmbed ⁻¹' cantorCylinder w = PiNat.wordCylinder w := by
  ext y
  rw [Set.mem_preimage, cantorEmbed_mem_cantorCylinder_iff, PiNat.mem_wordCylinder_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- The Bernoulli Cantor Borel probability measure `μ_p` on `ℝ`, constructed as the pushforward
of `MeasureTheory.cantorBernoulliMeasure p.toNNReal` along `cantorEmbed`. -/
noncomputable def bernoulliCantorMeasure (p : ℝ) : Measure ℝ :=
  (MeasureTheory.cantorBernoulliMeasure p.toNNReal).map cantorEmbed

/-- Definitional formula for `bernoulliCantorMeasure`. -/
lemma bernoulliCantorMeasure_def (p : ℝ) :
    bernoulliCantorMeasure p =
      (MeasureTheory.cantorBernoulliMeasure p.toNNReal).map cantorEmbed := by rfl

/-- `bernoulliCantorMeasure p` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_bernoulliCantorMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliCantorMeasure p) := by
  rw [bernoulliCantorMeasure_def]; infer_instance

/-- `bernoulliCantorMeasure p` assigns measure `1` to `cantorSet`. -/
@[simp]
theorem bernoulliCantorMeasure_cantorSet (p : ℝ) :
    bernoulliCantorMeasure p cantorSet = 1 := by
  rw [bernoulliCantorMeasure_def,
    Measure.map_apply measurable_cantorEmbed isClosed_cantorSet.measurableSet]
  have hpre : cantorEmbed ⁻¹' cantorSet = Set.univ := by ext y; simp [cantorEmbed_mem_cantorSet]
  rw [hpre, measure_univ]

/-- `bernoulliCantorMeasure p` assigns measure `0` to the complement of `cantorSet`. -/
@[simp]
theorem bernoulliCantorMeasure_compl_cantorSet (p : ℝ) :
    bernoulliCantorMeasure p cantorSetᶜ = 0 := by
  rw [prob_compl_eq_zero_iff isClosed_cantorSet.measurableSet, bernoulliCantorMeasure_cantorSet]

/-- The Bernoulli word weight `p^{N₀(w)} (1 - p)^{N₂(w)}`. -/
noncomputable def cantorWordWeight (p : ℝ) (w : List Bool) : ℝ :=
  p ^ (w.count false) * (1 - p) ^ (w.count true)

lemma cantorWordWeight_def (p : ℝ) (w : List Bool) :
    cantorWordWeight p w = p ^ (w.count false) * (1 - p) ^ (w.count true) := by rfl

@[simp] lemma cantorWordWeight_nil (p : ℝ) : cantorWordWeight p [] = 1 := by
  simp [cantorWordWeight_def]

@[simp]
lemma cantorWordWeight_cons (p : ℝ) (b : Bool) (w : List Bool) :
    cantorWordWeight p (b :: w) = (if b then 1 - p else p) * cantorWordWeight p w := by
  cases b <;> simp [cantorWordWeight_def, pow_succ'] <;> ring

lemma cantorWordWeight_append (p : ℝ) (u v : List Bool) :
    cantorWordWeight p (u ++ v) = cantorWordWeight p u * cantorWordWeight p v := by
  simp only [cantorWordWeight_def, List.count_append, pow_add]; ring

lemma cantorWordWeight_append_false (p : ℝ) (w : List Bool) :
    cantorWordWeight p (w ++ [false]) = p * cantorWordWeight p w := by
  rw [cantorWordWeight_append]; simp [mul_comm]

lemma cantorWordWeight_append_true (p : ℝ) (w : List Bool) :
    cantorWordWeight p (w ++ [true]) = (1 - p) * cantorWordWeight p w := by
  rw [cantorWordWeight_append]; simp [mul_comm]

lemma cantorWordWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    0 ≤ cantorWordWeight p w := by
  rw [cantorWordWeight_def]; have hp' : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity

lemma cantorWordWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (w : List Bool) :
    0 < cantorWordWeight p w := by
  rw [cantorWordWeight_def]; have hp' : 0 < 1 - p := sub_pos.mpr hp1; positivity

private lemma count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with | nil => simp | cons b ws ih => cases b <;> simp <;> omega

lemma cantorWordWeight_le_max_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    cantorWordWeight p w ≤ (max p (1 - p)) ^ w.length := by
  rw [cantorWordWeight_def, ← count_false_add_count_true w, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hp0 (le_max_left _ _) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr hp1) (le_max_right _ _) _) (by positivity) (by positivity)

lemma cantorWordWeight_half (w : List Bool) :
    cantorWordWeight (1 / 2) w = (2 : ℝ)⁻¹ ^ w.length := by
  rw [cantorWordWeight_def]
  have hhalf : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [one_div, hhalf, ← pow_add, count_false_add_count_true]

/-- The `bernoulliCantorMeasure p` measure of a Cantor cylinder equals `ENNReal.ofReal` of its
word weight. -/
theorem bernoulliCantorMeasure_cylinder {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    bernoulliCantorMeasure p (cantorCylinder w) = ENNReal.ofReal (cantorWordWeight p w) := by
  rw [bernoulliCantorMeasure_def,
    Measure.map_apply measurable_cantorEmbed (measurableSet_cantorCylinder w),
    cantorEmbed_preimage_cantorCylinder]
  have hpnn : p.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hp1)
  rw [MeasureTheory.cantorBernoulliMeasure_wordCylinder hpnn w]
  induction w with
  | nil => simp
  | cons b ws ih =>
    change (∏ i : Fin (ws.length + 1),
      if (b :: ws)[i.1] then ((1 - p.toNNReal : ℝ≥0) : ℝ≥0∞) else (p.toNNReal : ℝ≥0∞)) = _
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]
    have hpcoe : (p.toNNReal : ℝ≥0∞) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp0]
    have hqcoe : ((1 - p.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hpnn, NNReal.coe_one,
        Real.coe_toNNReal p hp0]
    have hb : 0 ≤ (if b then 1 - p else p) := by
      cases b <;> simp [hp0, sub_nonneg.mpr hp1]
    rw [cantorWordWeight_cons, ENNReal.ofReal_mul hb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hpcoe]
    · simp only [↓reduceIte, hqcoe]

/-- Real-valued measure of a Cantor cylinder under `bernoulliCantorMeasure p`. -/
theorem bernoulliCantorMeasure_real_cylinder {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : List Bool) :
    (bernoulliCantorMeasure p).real (cantorCylinder w) = cantorWordWeight p w := by
  rw [measureReal_def, bernoulliCantorMeasure_cylinder hp0 hp1 w,
    ENNReal.toReal_ofReal (cantorWordWeight_nonneg hp0 hp1 w)]

/-- Left-child scaling law for `bernoulliCantorMeasure p`. -/
theorem bernoulliCantorMeasure_cylinder_append_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : List Bool) :
    bernoulliCantorMeasure p (cantorCylinder (w ++ [false])) =
      ENNReal.ofReal p * bernoulliCantorMeasure p (cantorCylinder w) := by
  rw [bernoulliCantorMeasure_cylinder hp0 hp1, bernoulliCantorMeasure_cylinder hp0 hp1,
    cantorWordWeight_append_false, ENNReal.ofReal_mul hp0]

/-- Right-child scaling law for `bernoulliCantorMeasure p`. -/
theorem bernoulliCantorMeasure_cylinder_append_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : List Bool) :
    bernoulliCantorMeasure p (cantorCylinder (w ++ [true])) =
      ENNReal.ofReal (1 - p) * bernoulliCantorMeasure p (cantorCylinder w) := by
  rw [bernoulliCantorMeasure_cylinder hp0 hp1, bernoulliCantorMeasure_cylinder hp0 hp1,
    cantorWordWeight_append_true, ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]

/-- Symmetric (`p = 1/2`) cylinder measure rule `\mu_{1/2}(C_w) = 2^{-|w|}`. -/
theorem bernoulliCantorMeasure_half_cylinder (w : List Bool) :
    bernoulliCantorMeasure (1 / 2) (cantorCylinder w) = (2 : ℝ≥0∞)⁻¹ ^ w.length := by
  rw [bernoulliCantorMeasure_cylinder (by norm_num) (by norm_num) w, cantorWordWeight_half,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

end EmbeddingAndMeasure

section SelfSimilarityAndUniqueness

private noncomputable def natBoolCons (q : Bool × (ℕ → Bool)) : ℕ → Bool
  | 0 => q.1
  | n + 1 => q.2 n

private lemma measurable_natBoolCons : Measurable natBoolCons := by
  rw [measurable_pi_iff]
  intro n
  cases n with
  | zero => simpa [natBoolCons] using measurable_fst
  | succ k =>
    simpa [natBoolCons, Function.comp_def] using (measurable_pi_apply k).comp measurable_snd

private lemma cantorEmbed_natBoolCons (b : Bool) (y : ℕ → Bool) :
    cantorEmbed (natBoolCons (b, y)) = cantorContraction b (cantorEmbed y) := by
  rw [cantorEmbed_shift]; rfl

private lemma infinitePi_bernoulli_eq_prod_map (p : ℝ≥0) :
    MeasureTheory.cantorBernoulliMeasure p =
      (((MeasureTheory.cantorBernoulliPMF p).toMeasure).prod
        (MeasureTheory.cantorBernoulliMeasure p)).map natBoolCons := by
  refine (MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_).symm
  rw [Measure.map_apply measurable_natBoolCons (PiNat.measurableSet_wordCylinder w)]
  cases w with
  | nil =>
    simp [PiNat.wordCylinder_nil, measure_univ]
  | cons b ws =>
    have hpre : natBoolCons ⁻¹' PiNat.wordCylinder (b :: ws) =
        ({b} : Set Bool) ×ˢ PiNat.wordCylinder ws := by
      ext ⟨c, y⟩
      simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, Set.mem_prod,
        Set.mem_singleton_iff]
      constructor
      · intro h
        refine ⟨by simpa [natBoolCons] using h 0 (Nat.succ_pos _), fun i hi ↦ ?_⟩
        simpa [natBoolCons] using h (i + 1) (Nat.succ_lt_succ hi)
      · rintro ⟨rfl, hy⟩ (_ | i) hi
        · simp [natBoolCons]
        · simpa [natBoolCons] using hy i (Nat.lt_of_succ_lt_succ hi)
    rw [hpre, Measure.prod_prod, MeasureTheory.cantorBernoulliMeasure_def,
      MeasureTheory.infinitePi_wordCylinder, MeasureTheory.infinitePi_wordCylinder]
    let f : Fin (ws.length + 1) → ℝ≥0∞ :=
      fun i ↦ (MeasureTheory.cantorBernoulliPMF p).toMeasure {(b :: ws)[i.1]}
    change _ = ∏ i, f i
    rw [Fin.prod_univ_succ]
    simp [f]

/-- Self-similarity identity `\mu_p = p \, \mu_p \circ S_0^{-1} + (1 - p) \, \mu_p \circ S_2^{-1}`
for `0 ≤ p ≤ 1`. -/
theorem bernoulliCantorMeasure_selfSimilar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliCantorMeasure p =
      ENNReal.ofReal p • (bernoulliCantorMeasure p).map (cantorContraction false) +
        ENNReal.ofReal (1 - p) • (bernoulliCantorMeasure p).map (cantorContraction true) := by
  let π := MeasureTheory.cantorBernoulliMeasure p.toNNReal
  have hpnn : p.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hp1)
  have hfp : (MeasureTheory.cantorBernoulliPMF p.toNNReal) false = ENNReal.ofReal p := by
    rw [MeasureTheory.cantorBernoulliPMF_apply_false hpnn, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal p hp0]
  have htp : (MeasureTheory.cantorBernoulliPMF p.toNNReal) true = ENNReal.ofReal (1 - p) := by
    rw [MeasureTheory.cantorBernoulliPMF_apply_true hpnn, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_sub hpnn, NNReal.coe_one, Real.coe_toNNReal p hp0]
  have hbool : (MeasureTheory.cantorBernoulliPMF p.toNNReal).toMeasure =
      ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal (1 - p) • Measure.dirac true := by
    ext s _
    rw [PMF.toMeasure_apply_fintype, Fintype.sum_bool]
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
      simp [hf, ht, hfp, htp, add_comm]
  ext s hs
  nth_rw 1 [bernoulliCantorMeasure_def, Measure.map_apply measurable_cantorEmbed hs]
  have hset : {q : Bool × (ℕ → Bool) | cantorContraction q.1 (cantorEmbed q.2) ∈ s} =
      natBoolCons ⁻¹' (cantorEmbed ⁻¹' s) := by
    ext ⟨b, y⟩; simp [cantorEmbed_natBoolCons]
  have hmap : π (cantorEmbed ⁻¹' s) =
      (((MeasureTheory.cantorBernoulliPMF p.toNNReal).toMeasure).prod π)
        {q : Bool × (ℕ → Bool) | cantorContraction q.1 (cantorEmbed q.2) ∈ s} := by
    conv_lhs =>
      rw [show π = (((MeasureTheory.cantorBernoulliPMF p.toNNReal).toMeasure).prod π).map
        natBoolCons from infinitePi_bernoulli_eq_prod_map p.toNNReal]
    rw [Measure.map_apply measurable_natBoolCons (hs.preimage measurable_cantorEmbed), ← hset]
  have hmeas_set : MeasurableSet
      {q : Bool × (ℕ → Bool) | cantorContraction q.1 (cantorEmbed q.2) ∈ s} := by
    rw [hset]; exact (hs.preimage measurable_cantorEmbed).preimage measurable_natBoolCons
  rw [hmap, Measure.prod_apply hmeas_set]
  nth_rw 1 [hbool]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
  rw [bernoulliCantorMeasure_def,
    Measure.map_apply (measurable_cantorContraction false) hs,
    Measure.map_apply (measurable_cantorContraction true) hs,
    Measure.map_apply measurable_cantorEmbed (hs.preimage (measurable_cantorContraction false)),
    Measure.map_apply measurable_cantorEmbed (hs.preimage (measurable_cantorContraction true))]
  rfl

private lemma measure_eq_bernoulliCantorMeasure_of_cylinder (p : ℝ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hnull : ν cantorSetᶜ = 0)
    (hcyl : ∀ w : List Bool, ν (cantorCylinder w) = bernoulliCantorMeasure p (cantorCylinder w)) :
    ν = bernoulliCantorMeasure p := by
  let π := MeasureTheory.cantorBernoulliMeasure p.toNNReal
  have hfin_comap : IsFiniteMeasure (ν.comap cantorEmbed) := by
    constructor
    rw [measurableEmbedding_cantorEmbed.comap_apply, Set.image_univ]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top ν _)
  have hcomap : ν.comap cantorEmbed = π := by
    refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
    rw [measurableEmbedding_cantorEmbed.comap_apply, ← cantorEmbed_preimage_cantorCylinder w,
      Set.image_preimage_eq_iff.mpr
        ((cantorCylinder_subset_cantorSet w).trans range_cantorEmbed.symm.subset),
      hcyl w, bernoulliCantorMeasure_def,
      Measure.map_apply measurable_cantorEmbed (measurableSet_cantorCylinder w),
      cantorEmbed_preimage_cantorCylinder w]
  have hmap := congrArg (Measure.map cantorEmbed) hcomap
  rwa [measurableEmbedding_cantorEmbed.map_comap, range_cantorEmbed,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)] at hmap

/-- At `p = 1 / 2`, `bernoulliCantorMeasure (1 / 2)` coincides with TauCeti's canonical
Cantor--Lebesgue measure `TauCeti.cantorStieltjesFunction.measure`. -/
theorem bernoulliCantorMeasure_half_eq_cantorMeasure :
    bernoulliCantorMeasure (1 / 2) = TauCeti.cantorStieltjesFunction.measure := by
  refine (measure_eq_bernoulliCantorMeasure_of_cylinder (1 / 2)
    TauCeti.cantorStieltjesFunction.measure
    TauCeti.cantorStieltjesFunction_measure_compl_cantorSet fun w ↦ ?_).symm
  rw [bernoulliCantorMeasure_half_cylinder, cantorCylinder_eq_inter_horizon_cantorCylinder,
    MeasureTheory.cantorMeasure_inter_cantorSet, MeasureTheory.cantorMeasure_cantorCylinder,
    ENNReal.inv_pow]

/-- Uniqueness of the self-similar Borel probability measure `\mu_p` on `[0, 1]`. -/
theorem bernoulliCantorMeasure_unique {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc 0 1)ᶜ = 0)
    (hss : ν = ENNReal.ofReal p • ν.map (cantorContraction false) +
      ENNReal.ofReal (1 - p) • ν.map (cantorContraction true)) :
    ν = bernoulliCantorMeasure p := by
  have hint : ∀ w : List Bool, ν (cantorInterval w) = ENNReal.ofReal (cantorWordWeight p w) := by
    intro w
    induction w with
    | nil =>
      simpa [cantorInterval_def, cantorWordMap_nil_eq] using
        (prob_compl_eq_zero_iff measurableSet_Icc).mp hsupp
    | cons b ws ih =>
      have hEval := congrArg (fun m ↦ m (cantorInterval (b :: ws))) hss
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_cantorContraction false) (measurableSet_cantorInterval _),
        Measure.map_apply (measurable_cantorContraction true) (measurableSet_cantorInterval _)]
        at hEval
      have hdisj_pre : ∀ ⦃b₁ b₂ : Bool⦄, b₁ ≠ b₂ →
          ν (cantorContraction b₁ ⁻¹' cantorInterval (b₂ :: ws)) = 0 := fun b₁ b₂ hne ↦ by
        refine measure_mono_null ?_ hsupp
        intro x hx hx01
        rw [Set.mem_preimage, cantorInterval_cons] at hx
        exact (disjoint_cantorContraction_unitInterval hne).le_bot
          ⟨⟨x, hx01, rfl⟩, Set.image_mono (cantorInterval_subset_unitInterval ws) hx⟩
      have hself_pre : ∀ b' : Bool,
          cantorContraction b' ⁻¹' cantorInterval (b' :: ws) = cantorInterval ws := fun b' ↦ by
        rw [cantorInterval_cons, Set.preimage_image_eq _ (injective_cantorContraction b')]
      cases b
      · rw [hself_pre false, hdisj_pre Bool.false_ne_true.symm, mul_zero, add_zero, ih,
          ← ENNReal.ofReal_mul hp0.le] at hEval
        simpa using hEval
      · rw [hself_pre true, hdisj_pre Bool.false_ne_true, mul_zero, zero_add, ih,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le)] at hEval
        simpa using hEval
  have hsum : ∀ n : ℕ, ∑ w ∈ cantorWordsOfLen n, cantorWordWeight p w = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_cantorWordsOfLen_succ]
      have hstep : ∀ w ∈ cantorWordsOfLen n,
          cantorWordWeight p (w ++ [false]) + cantorWordWeight p (w ++ [true]) =
            cantorWordWeight p w := fun w _ ↦ by
        rw [cantorWordWeight_append_false, cantorWordWeight_append_true]; ring
      rw [Finset.sum_congr rfl hstep, ih]
  have hpreCantor : ∀ n : ℕ, ν (preCantorSet n) = 1 := fun n ↦ by
    have hdisj : (cantorWordsOfLen n : Set (List Bool)).PairwiseDisjoint cantorInterval :=
      pairwiseDisjoint_cantorInterval_len n
    rw [preCantorSet_eq_biUnion_cantorInterval n,
      measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_cantorInterval w),
      Finset.sum_congr rfl (fun w _ ↦ hint w),
      ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ cantorWordWeight_nonneg hp0.le hp1.le w),
      hsum n, ENNReal.ofReal_one]
  have hnull : ν cantorSetᶜ = 0 := by
    rw [show cantorSetᶜ = ⋃ n, (preCantorSet n)ᶜ by simp [cantorSet, Set.compl_iInter]]
    exact measure_iUnion_null fun n ↦
      (prob_compl_eq_zero_iff (isClosed_preCantorSet n).measurableSet).mpr (hpreCantor n)
  refine measure_eq_bernoulliCantorMeasure_of_cylinder p ν hnull fun w ↦ ?_
  nth_rw 1 [cantorCylinder_eq_inter_interval]
  rw [Set.inter_comm, measure_inter_conull (by simpa using hnull), hint w,
    bernoulliCantorMeasure_cylinder hp0.le hp1.le w]

/-- Any open set meeting `cantorSet` has strictly positive `bernoulliCantorMeasure p` measure
for `0 < p < 1`. -/
theorem bernoulliCantorMeasure_pos_of_isOpen_inter_cantorSet {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {U : Set ℝ} (hU : IsOpen U) (hne : (U ∩ cantorSet).Nonempty) :
    0 < bernoulliCantorMeasure p U := by
  obtain ⟨x, hxU, hxC⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  rw [← biUnion_cantorCylinder_len n, Set.mem_iUnion] at hxC
  obtain ⟨w, hw⟩ := hxC
  simp only [Set.mem_iUnion, exists_prop] at hw
  obtain ⟨hwlen, hxw⟩ := hw
  have hsub : cantorCylinder w ⊆ U := by
    intro y hy
    rcases mem_cantorCylinder_iff.mp hy with ⟨y', hy', rfl⟩
    rcases mem_cantorCylinder_iff.mp hxw with ⟨x', hx', rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_cantorWordMap_sub, mem_cantorWordsOfLen.mp hwlen]
    have hx01 := cantorSet_subset_unitInterval hx'
    have hy01 := cantorSet_subset_unitInterval hy'
    have hdiff : |y' - x'| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hy01.1, hx01.2], by linarith [hy01.2, hx01.1]⟩
    calc (1 / 3 : ℝ) ^ n * |y' - x'| ≤ (1 / 3 : ℝ) ^ n * 1 := by gcongr
      _ = (1 / 3 : ℝ) ^ n := mul_one _
      _ < ε := hn
  have hpos : 0 < bernoulliCantorMeasure p (cantorCylinder w) := by
    rw [bernoulliCantorMeasure_cylinder hp0.le hp1.le w, ENNReal.ofReal_pos]
    exact cantorWordWeight_pos hp0 hp1 w
  exact lt_of_lt_of_le hpos (measure_mono hsub)

/-- For `0 < p < 1`, the topological support of `bernoulliCantorMeasure p` is `cantorSet`. -/
theorem support_bernoulliCantorMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (bernoulliCantorMeasure p).support = cantorSet := by
  apply Set.Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_cantorSet
      (bernoulliCantorMeasure_compl_cantorSet p)
  · rw [Measure.support_eq_forall_isOpen]
    exact fun x hx U hxU hU ↦
      bernoulliCantorMeasure_pos_of_isOpen_inter_cantorSet hp0 hp1 hU ⟨x, hxU, hx⟩

private lemma bernoulliCantorMeasure_restrict_branch {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) :
    (bernoulliCantorMeasure p).restrict (cantorCylinder [b]) =
      ENNReal.ofReal (if b then 1 - p else p) •
        (bernoulliCantorMeasure p).map (cantorContraction b) := by
  have hres := congrArg (fun m ↦ m.restrict (cantorCylinder [b]))
    (bernoulliCantorMeasure_selfSimilar hp0 hp1)
  simp only [Measure.restrict_add, Measure.restrict_smul] at hres
  have hself (b' : Bool) :
      ((bernoulliCantorMeasure p).map (cantorContraction b')).restrict (cantorCylinder [b']) =
        (bernoulliCantorMeasure p).map (cantorContraction b') := by
    ext s hs
    rw [Measure.restrict_apply hs,
      Measure.map_apply (measurable_cantorContraction b')
        (hs.inter (measurableSet_cantorCylinder _)),
      Measure.map_apply (measurable_cantorContraction b') hs, Set.preimage_inter,
      cantorContraction_preimage_cantorCylinder_cons, cantorCylinder_nil]
    exact measure_inter_conull (by simp)
  have hother ⦃b₁ b₂ : Bool⦄ (hne : b₁ ≠ b₂) :
      ((bernoulliCantorMeasure p).map (cantorContraction b₁)).restrict
        (cantorCylinder [b₂]) = 0 := by
    ext s hs
    rw [Measure.restrict_apply hs,
      Measure.map_apply (measurable_cantorContraction b₁)
        (hs.inter (measurableSet_cantorCylinder _)),
      Set.preimage_inter, FunLike.coe_zero, Pi.zero_apply]
    refine measure_mono_null Set.inter_subset_right ?_
    refine measure_mono_null ?_ (bernoulliCantorMeasure_compl_cantorSet p)
    intro x hx hxC
    have hmem := cantorContraction_preimage_cantorCylinder_cons_of_ne hne []
    rw [Set.eq_empty_iff_forall_notMem] at hmem
    exact hmem x ⟨hx, hxC⟩
  cases b
  · rw [hself false, hother Bool.false_ne_true.symm, smul_zero, add_zero] at hres
    simpa using hres
  · rw [hself true, hother Bool.false_ne_true, smul_zero, zero_add] at hres
    simpa using hres

/-- Restriction of `bernoulliCantorMeasure p` to the left branch `cantorCylinder [false]`. -/
theorem bernoulliCantorMeasure_restrict_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliCantorMeasure p).restrict (cantorCylinder [false]) =
      ENNReal.ofReal p • (bernoulliCantorMeasure p).map (cantorContraction false) :=
  bernoulliCantorMeasure_restrict_branch hp0 hp1 false

/-- Restriction of `bernoulliCantorMeasure p` to the right branch `cantorCylinder [true]`. -/
theorem bernoulliCantorMeasure_restrict_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliCantorMeasure p).restrict (cantorCylinder [true]) =
      ENNReal.ofReal (1 - p) • (bernoulliCantorMeasure p).map (cantorContraction true) :=
  bernoulliCantorMeasure_restrict_branch hp0 hp1 true

/-- Bochner set integral on the left branch `cantorCylinder [false]` scales by `p`. -/
theorem setIntegral_cantorCylinder_false {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → E) :
    ∫ x in cantorCylinder [false], f x ∂(bernoulliCantorMeasure p) =
      p • ∫ y, f (cantorContraction false y) ∂(bernoulliCantorMeasure p) := by
  rw [bernoulliCantorMeasure_restrict_false hp0 hp1, integral_smul_measure,
    ENNReal.toReal_ofReal hp0, (measurableEmbedding_cantorContraction false).integral_map]

/-- Bochner set integral on the right branch `cantorCylinder [true]` scales by `1 - p`. -/
theorem setIntegral_cantorCylinder_true {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → E) :
    ∫ x in cantorCylinder [true], f x ∂(bernoulliCantorMeasure p) =
      (1 - p) • ∫ y, f (cantorContraction true y) ∂(bernoulliCantorMeasure p) := by
  rw [bernoulliCantorMeasure_restrict_true hp0 hp1, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    (measurableEmbedding_cantorContraction true).integral_map]

/-- Lebesgue set integral on the left branch `cantorCylinder [false]` scales by
`ENNReal.ofReal p`. -/
theorem lintegral_restrict_cantorCylinder_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in cantorCylinder [false], f x ∂(bernoulliCantorMeasure p) =
      ENNReal.ofReal p * ∫⁻ y, f (cantorContraction false y) ∂(bernoulliCantorMeasure p) := by
  rw [bernoulliCantorMeasure_restrict_false hp0 hp1, lintegral_smul_measure,
    (measurableEmbedding_cantorContraction false).lintegral_map, smul_eq_mul]

/-- Lebesgue set integral on the right branch `cantorCylinder [true]` scales by
`ENNReal.ofReal (1 - p)`. -/
theorem lintegral_restrict_cantorCylinder_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in cantorCylinder [true], f x ∂(bernoulliCantorMeasure p) =
      ENNReal.ofReal (1 - p) * ∫⁻ y, f (cantorContraction true y) ∂(bernoulliCantorMeasure p) := by
  rw [bernoulliCantorMeasure_restrict_true hp0 hp1, lintegral_smul_measure,
    (measurableEmbedding_cantorContraction true).lintegral_map, smul_eq_mul]

end SelfSimilarityAndUniqueness

section SquaredWeightAndDensity

/-- Sum of squared word weights across all level-`n` words. -/
theorem sum_cantorWordWeight_sq_len (p : ℝ) (n : ℕ) :
    ∑ w ∈ cantorWordsOfLen n, (cantorWordWeight p w) ^ 2 = (p ^ 2 + (1 - p) ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_cantorWordsOfLen_succ]
    have hstep : ∀ w ∈ cantorWordsOfLen n,
        (cantorWordWeight p (w ++ [false])) ^ 2 + (cantorWordWeight p (w ++ [true])) ^ 2 =
          (p ^ 2 + (1 - p) ^ 2) * (cantorWordWeight p w) ^ 2 := fun w _ ↦ by
      rw [cantorWordWeight_append_false, cantorWordWeight_append_true]; ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih, ← pow_succ']

/-- Sum of squared word weights over all `n`-step descendants of a word `z`. -/
theorem sum_cantorWordWeight_sq_descendants (p : ℝ) (z : List Bool) (n : ℕ) :
    ∑ u ∈ (cantorWordsOfLen (z.length + n)).filter (fun u ↦ z <+: u),
        (cantorWordWeight p u) ^ 2 =
      (cantorWordWeight p z) ^ 2 * (p ^ 2 + (1 - p) ^ 2) ^ n := by
  rw [cantorWordsOfLen_filter_prefix,
    Finset.sum_image (fun _ _ _ _ hab ↦ List.append_cancel_left hab)]
  have hterm : ∀ t ∈ cantorWordsOfLen n,
      (cantorWordWeight p (z ++ t)) ^ 2 =
        (cantorWordWeight p z) ^ 2 * (cantorWordWeight p t) ^ 2 := fun t _ ↦ by
    rw [cantorWordWeight_append, mul_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_cantorWordWeight_sq_len]

private noncomputable def cylinderFilter (s : Finset ℕ) (t : ℕ → Set Bool) :
    Finset (List Bool) := by
  classical
  exact (cantorWordsOfLen (s.sup Nat.succ)).filter fun w ↦ ∀ i ∈ s, w.getD i false ∈ t i

private lemma mem_cylinderFilter {s : Finset ℕ} {t : ℕ → Set Bool} {w : List Bool} :
    w ∈ cylinderFilter s t ↔ w.length = s.sup Nat.succ ∧ ∀ i ∈ s, w.getD i false ∈ t i := by
  classical
  simp [cylinderFilter, mem_cantorWordsOfLen]

private lemma pi_eq_biUnion_cantorCylinder_preimage (s : Finset ℕ) (t : ℕ → Set Bool) :
    (s : Set ℕ).pi t = ⋃ w ∈ cylinderFilter s t, cantorEmbed ⁻¹' cantorCylinder w := by
  ext y
  simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, mem_cylinderFilter,
    Set.mem_preimage, cantorEmbed_mem_cantorCylinder_iff, exists_prop]
  constructor
  · intro hy
    let w : List Bool := List.ofFn (fun i : Fin (s.sup Nat.succ) ↦ y i.1)
    refine ⟨w, ⟨by simp [w], fun i hi ↦ ?_⟩, fun i ↦ by simp [w]⟩
    have hiN : i < s.sup Nat.succ := Finset.le_sup (f := Nat.succ) hi
    simpa [w, List.getD_eq_getElem?_getD, hiN] using hy i hi
  · rintro ⟨w, ⟨hwlen, hwt⟩, hyw⟩ i hi
    have hiw : i < w.length := hwlen.symm ▸ Finset.le_sup (f := Nat.succ) hi
    have hmem := hwt i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some] at hmem
    rwa [show y i = w[i] from by simpa using hyw ⟨i, hiw⟩]

private lemma pairwiseDisjoint_cylinderFilter (s : Finset ℕ) (t : ℕ → Set Bool) :
    (cylinderFilter s t : Set (List Bool)).PairwiseDisjoint
      (fun w ↦ cantorEmbed ⁻¹' cantorCylinder w) := by
  intro u hu v hv huv
  exact ((pairwiseDisjoint_cantorCylinder_len _)
    (mem_cantorWordsOfLen.mpr (mem_cylinderFilter.mp (Finset.mem_coe.mp hu)).1)
    (mem_cantorWordsOfLen.mpr (mem_cylinderFilter.mp (Finset.mem_coe.mp hv)).1)
    huv).preimage cantorEmbed

/-- If an integrable function against `bernoulliCantorMeasure p` has zero set integral on every
Cantor cylinder, then it vanishes `bernoulliCantorMeasure p`-almost everywhere. -/
theorem ae_eq_zero_of_forall_setIntegral_cantorCylinder_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ} {f : ℝ → E} (hf : Integrable f (bernoulliCantorMeasure p))
    (hzero : ∀ w : List Bool, ∫ x in cantorCylinder w, f x ∂(bernoulliCantorMeasure p) = 0) :
    f =ᵐ[bernoulliCantorMeasure p] 0 := by
  let π := MeasureTheory.cantorBernoulliMeasure p.toNNReal
  let g : (ℕ → Bool) → E := f ∘ cantorEmbed
  have hg : Integrable g π := by rwa [← measurableEmbedding_cantorEmbed.integrable_map_iff]
  have hg_cyl : ∀ w : List Bool, ∫ y in cantorEmbed ⁻¹' cantorCylinder w, g y ∂π = 0 := by
    intro w
    change ∫ y in cantorEmbed ⁻¹' cantorCylinder w, f (cantorEmbed y) ∂π = 0
    rw [← measurableEmbedding_cantorEmbed.setIntegral_map, ← bernoulliCantorMeasure_def]
    exact hzero w
  have hg_all : ∀ S : Set (ℕ → Bool), MeasurableSet S → ∫ y in S, g y ∂π = 0 := by
    intro S hS
    induction S, hS using MeasurableSpace.induction_on_inter
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (fun _ ↦ MeasurableSet.univ)) with
    | empty => simp
    | basic S hS =>
      rcases hS with ⟨s, t, _, rfl⟩
      rw [pi_eq_biUnion_cantorCylinder_preimage s t,
        integral_biUnion_finset (cylinderFilter s t)
          (fun w _ ↦ (measurableSet_cantorCylinder w).preimage measurable_cantorEmbed)
          (pairwiseDisjoint_cylinderFilter s t) (fun _ _ ↦ hg.integrableOn)]
      exact Finset.sum_eq_zero fun w _ ↦ hg_cyl w
    | compl S hS ihS =>
      have huniv : ∫ y, g y ∂π = 0 := by
        have hpre : cantorEmbed ⁻¹' cantorCylinder [] = Set.univ := by
          ext y; simp [cantorEmbed_mem_cantorSet]
        have h0 := hg_cyl []
        rwa [hpre, setIntegral_univ] at h0
      have hadd := integral_add_compl hS hg
      rw [ihS, huniv, zero_add] at hadd
      exact hadd
    | iUnion seq hdisj hmeas ih =>
      rw [integral_iUnion hmeas hdisj hg.integrableOn]; simp [ih]
  have hgae : g =ᵐ[π] 0 :=
    hg.ae_eq_zero_of_forall_setIntegral_eq_zero (fun S hS _ ↦ hg_all S hS)
  change ∀ᵐ x ∂bernoulliCantorMeasure p, f x = 0
  rw [bernoulliCantorMeasure_def, measurableEmbedding_cantorEmbed.ae_map_iff]
  exact hgae

end SquaredWeightAndDensity

end Papers.arxiv_2604_04257
