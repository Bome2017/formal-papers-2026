module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09698.ChannelMarkovNonDegradation

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Countable-Alphabet Counterexample for Infinite Input Identifiability

This module formalizes an explicit countable-alphabet counterexample separating the algebraic
linear-independence definition of input identifiability (`IsInputIdentifiableChannel`, Definition 2,
`arXiv:2606.09698v1`, lines 223–225) from law identifiability (`IsLawIdentifiableChannel`, line 227)
and Lemma 2 (`\label{lm:ch_identif}`, lines 234–236) on infinite input alphabets, under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.09698».exists_countable_inputIdentifiable_not_indepFun`: countable-alphabet
  channel $\kappa : \mathbb{N} \leadsto \mathrm{Fin}\,4 \times \mathbb{N}$ of positive finite
  attained capacity $\log 4$ satisfying `IsInputIdentifiableChannel κ` yet admitting a Markov chain
  $Z - X - Y$ with $f_Y \perp f_Z$ and $\neg (f_X \perp f_Z)$.
* `Papers.«arxiv-2606.09698».exists_countable_inputIdentifiable_not_lawIdentifiable`: sharpens the
  counterexample to prove `¬ IsLawIdentifiableChannel κ` explicitly, refuting line 227 on infinite
  alphabets while `isLawIdentifiableChannel_iff_isInputIdentifiableChannel` holds on finite
  $\mathcal{X}$.

## Source correspondence

* Definition 2, line 227, and Lemma 2 (`\label{lm:ch_identif}`, `arXiv:2606.09698v1`, lines
  223–236): `exists_countable_inputIdentifiable_not_indepFun`,
  `exists_countable_inputIdentifiable_not_lawIdentifiable`.

## Formalization notes

* In Definition 2 and line 227 (`arXiv:2606.09698v1`), input identifiability is defined via
  linear independence of $(P_{Y \mid X = x})_{x \in \mathcal{X}}$ and asserted to imply distinct
  output laws for distinct input laws and Lemma 2. Algebraic `LinearIndependent` tests finite
  linear combinations, which coincides with law identifiability on finite $\mathcal{X}$
  (`isLawIdentifiableChannel_iff_isInputIdentifiableChannel`) but fails on infinite alphabets as
  witnessed here under standard Lean axioms (`0 < C = log 4 < ∞` attained). Strengthening
  infinite-alphabet identifiability to `IsLawIdentifiableChannel` repairs Lemma 2 and Theorem 2.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_09698

section Counterexample

private lemma measure_fintype_eq_sum_ce {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : Measure X) (s : Set X) :
    μ s = ∑ x : X, s.indicator (fun x ↦ μ {x}) x := by
  classical
  have hs : s = ⋃ x : X, if x ∈ s then ({x} : Set X) else ∅ := by ext x; simp
  have hdisj : Pairwise fun x₁ x₂ : X ↦
      Disjoint (if x₁ ∈ s then ({x₁} : Set X) else ∅) (if x₂ ∈ s then {x₂} else ∅) := by
    intro x₁ x₂ hne
    by_cases h₁ : x₁ ∈ s <;> by_cases h₂ : x₂ ∈ s <;> simp [h₁, h₂, hne]
  conv_lhs => rw [hs]
  rw [measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma map_ZY_eq_map_triple_ce {Ω Z X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {fZ : Ω → Z} {fX : Ω → X}
    {fY : Ω → Y} (hfZ : AEMeasurable fZ P) (hfX : AEMeasurable fX P) (hfY : AEMeasurable fY P) :
    P.map (fun ω ↦ (fZ ω, fY ω)) =
      (P.map (fun ω ↦ ((fZ ω, fX ω), fY ω))).map (fun q ↦ (q.1.1, q.2)) := by
  let proj : (Z × X) × Y → Z × Y := fun q ↦ (q.1.1, q.2)
  have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact (AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable ((hfZ.prodMk hfX).prodMk hfY)).symm

private noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1), by
    have hsum : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = 1 := by
      simp_rw [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    exact CompleteLattice.summable.hasSum_iff.2 hsum⟩

private noncomputable def spikePMF (m : ℕ) : PMF ℕ :=
  ⟨fun n ↦ if n = 0 then 1 - (4 : ℝ≥0∞)⁻¹ ^ (m + 1)
      else if n = m + 1 then (4 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0, by
    have hsum : (∑' n : ℕ, if n = 0 then 1 - (4 : ℝ≥0∞)⁻¹ ^ (m + 1)
        else if n = m + 1 then (4 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) = 1 := by
      rw [tsum_eq_sum (s := {0, m + 1}) fun n hn ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2],
        Finset.sum_pair (Nat.zero_ne_add_one m)]
      simp only [↓reduceIte, add_eq_zero, one_ne_zero, and_false]
      exact tsub_add_cancel_of_le (pow_le_one₀ (by norm_num) (by norm_num))
    exact CompleteLattice.summable.hasSum_iff.2 hsum⟩

private noncomputable def mixSpikePMF : PMF ℕ := geomHalfPMF.bind spikePMF

private lemma spikePMF_eq_zero {m n : ℕ} (h0 : n ≠ 0) (hm : n ≠ m + 1) : spikePMF m n = 0 := by
  change (if n = 0 then _ else if n = m + 1 then _ else 0) = 0; simp [h0, hm]

private lemma half_mul_spikePMF_le_geomHalfPMF (m n : ℕ) :
    (2 : ℝ≥0∞)⁻¹ * spikePMF m n ≤ geomHalfPMF n := by
  change (2 : ℝ≥0∞)⁻¹ * (if n = 0 then 1 - (4 : ℝ≥0∞)⁻¹ ^ (m + 1)
      else if n = m + 1 then (4 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte, zero_add, pow_one]
    exact mul_le_of_le_one_right (by norm_num) tsub_le_self
  · by_cases hnm : n = m + 1
    · subst hnm; simp only [hn0, ↓reduceIte]; rw [pow_succ' (2 : ℝ≥0∞)⁻¹ (m + 1)]; gcongr; norm_num
    · simp [hn0, hnm]

private lemma half_smul_pmfMeasure_le {p : PMF ℕ} (hp : ∀ n, (2 : ℝ≥0∞)⁻¹ * p n ≤ geomHalfPMF n) :
    (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • p.toMeasure) ≤ geomHalfPMF.toMeasure := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, p.toMeasure_apply hs, geomHalfPMF.toMeasure_apply hs,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  by_cases hns : n ∈ s <;> simp [hns, hp n]

private lemma half_smul_mixSpikeMeasure_le_geomMeasure :
    (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • mixSpikePMF.toMeasure) ≤ geomHalfPMF.toMeasure :=
  half_smul_pmfMeasure_le fun n ↦ by
    rw [mixSpikePMF, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    calc (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ * (geomHalfPMF m * spikePMF m n))
        = ∑' m : ℕ, geomHalfPMF m * ((2 : ℝ≥0∞)⁻¹ * spikePMF m n) := tsum_congr fun _ ↦ by ring
      _ ≤ ∑' m : ℕ, geomHalfPMF m * geomHalfPMF n :=
          tsum_le_tsum fun m ↦ by gcongr; exact half_mul_spikePMF_le_geomHalfPMF m n
      _ = geomHalfPMF n := by rw [ENNReal.tsum_mul_right, geomHalfPMF.tsum_coe, one_mul]

private noncomputable def counterexampleKernelFun : ℕ → Measure (Fin 4 × ℕ)
  | 0 => (Measure.dirac (0 : Fin 4)).prod geomHalfPMF.toMeasure
  | 1 => (Measure.dirac (1 : Fin 4)).prod geomHalfPMF.toMeasure
  | 2 => (Measure.dirac (2 : Fin 4)).prod geomHalfPMF.toMeasure
  | 3 => (Measure.dirac (3 : Fin 4)).prod geomHalfPMF.toMeasure
  | 4 => (PMF.uniformFintype (Fin 4)).toMeasure.prod mixSpikePMF.toMeasure
  | m + 5 => (PMF.uniformFintype (Fin 4)).toMeasure.prod (spikePMF m).toMeasure

private noncomputable def counterexampleKernel : Kernel ℕ (Fin 4 × ℕ) :=
  ⟨counterexampleKernelFun, measurable_of_countable counterexampleKernelFun⟩

private instance instIsMarkovKernelCounterexample : IsMarkovKernel counterexampleKernel :=
  ⟨fun x ↦ by
    change IsProbabilityMeasure (counterexampleKernelFun x)
    match x with
    | 0 | 1 | 2 | 3 | 4 | _ + 5 => dsimp [counterexampleKernelFun]; infer_instance⟩

private lemma klDiv_dirac_uniformFin4 (a : Fin 4) :
    klDiv (Measure.dirac a) (PMF.uniformFintype (Fin 4)).toMeasure =
      ENNReal.ofReal (Real.log 4) := by
  let u4 : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  have hne (b : Fin 4) : u4 {b} ≠ 0 := by
    rw [(PMF.uniformFintype (Fin 4)).toMeasure_apply_singleton b (measurableSet_singleton b),
      PMF.uniformFintype_apply]; norm_num
  have hu4_real (b : Fin 4) : u4.real {b} = (4 : ℝ)⁻¹ := by
    rw [Measure.real, (PMF.uniformFintype (Fin 4)).toMeasure_apply_singleton b
      (measurableSet_singleton b), PMF.uniformFintype_apply]; norm_num
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]; simp_rw [hu4_real]
  fin_cases a <;> simp [Fin.sum_univ_four, Measure.real]

private lemma counterexampleKernel_small_real (i a : Fin 4) (n : ℕ) :
    (counterexampleKernel i.1).real {(a, n)} =
      (if a = i then 1 else 0) * (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [← Set.singleton_prod_singleton]
  have hdir : counterexampleKernel i.1 = (Measure.dirac i).prod geomHalfPMF.toMeasure := by
    fin_cases i <;> rfl
  rw [hdir, Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
    geomHalfPMF.toMeasure_apply_singleton n (measurableSet_singleton n),
    Measure.dirac_apply' i (measurableSet_singleton a)]
  change (({a} : Set (Fin 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) i).toReal *
    ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)).toReal = _
  rw [ENNReal.toReal_pow]; by_cases ha : a = i <;> simp [ha]

/-- **Countable-alphabet counterexample separating finite linear independence from law
identifiability**: there exists a Markov channel $\kappa : \mathbb{N} \leadsto \mathrm{Fin}\,4
\times \mathbb{N}$ of strictly positive finite capacity $C(\kappa) = \log 4$ (achieved by an input
distribution $\mu_*$) such that $\kappa$ satisfies `IsInputIdentifiableChannel κ`, yet there exists
a channel Markov chain $Z - X - Y$ governed by $\kappa$ with $f_Y \perp f_Z$ and
$\neg (f_X \perp f_Z)$. -/
theorem exists_countable_inputIdentifiable_not_indepFun :
    ∃ (κ : Kernel ℕ (Fin 4 × ℕ)) (_ : IsMarkovKernel κ),
      0 < channelCapacity κ ∧ channelCapacity κ ≠ ∞ ∧
      (∃ μ_star : Measure ℕ, IsCapacityAchieving κ μ_star) ∧
      IsInputIdentifiableChannel κ ∧
      ∃ (P : Measure (Bool × ℕ × (Fin 4 × ℕ))) (_ : IsProbabilityMeasure P),
        let fZ := fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ ω.1
        let fX := fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ ω.2.1
        let fY := fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ ω.2.2
        IsChannelMarkovChain P κ fZ fX fY ∧ (fY ⟂ᵢ[P] fZ) ∧ ¬ (fX ⟂ᵢ[P] fZ) := by
  let κ := counterexampleKernel
  let u4 : Measure (Fin 4) := (PMF.uniformFintype (Fin 4)).toMeasure
  let q_meas : Measure ℕ := geomHalfPMF.toMeasure
  let μ_star : Measure ℕ := ((PMF.uniformFintype (Fin 4)).map Fin.val).toMeasure
  have hcomp_dirac (n : ℕ) : κ ∘ₘ Measure.dirac n = κ n := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' n (Kernel.measurable_coe κ hs)]
  have hμ_star_map : μ_star = u4.map Fin.val :=
    (PMF.toMeasure_map Fin.val (PMF.uniformFintype (Fin 4)) (measurable_of_countable Fin.val)).symm
  have hcomp_star : κ ∘ₘ μ_star = u4.prod q_meas := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.bind_apply (hA.prod hB) κ.aemeasurable, hμ_star_map,
      lintegral_map (Kernel.measurable_coe κ (hA.prod hB)) (measurable_of_countable Fin.val),
      lintegral_fintype, Measure.prod_prod, measure_fintype_eq_sum_ce u4 A, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdir : counterexampleKernel i.1 = (Measure.dirac i).prod q_meas := by fin_cases i <;> rfl
    rw [show κ i.1 = counterexampleKernel i.1 from rfl, hdir, Measure.prod_prod,
      Measure.dirac_apply' i hA]
    by_cases hia : i ∈ A <;> simp [hia, mul_comm]
  have hkl_small (i : Fin 4) : klDiv (κ i.1) (κ ∘ₘ μ_star) = ENNReal.ofReal (Real.log 4) := by
    have hdir : counterexampleKernel i.1 = (Measure.dirac i).prod q_meas := by fin_cases i <;> rfl
    rw [hcomp_star, show κ i.1 = counterexampleKernel i.1 from rfl, hdir,
      TauCeti.klDiv_prod_prod, klDiv_self, add_zero, klDiv_dirac_uniformFin4]
  have hkl_le (x : ℕ) : klDiv (κ x) (κ ∘ₘ μ_star) ≤ ENNReal.ofReal (Real.log 4) := by
    have hdom_bound {m : Measure ℕ} [IsProbabilityMeasure m]
        (hm : (((2⁻¹ : ℝ≥0) : ℝ≥0∞) • m) ≤ q_meas) :
        klDiv (u4.prod m) (u4.prod q_meas) ≤ ENNReal.ofReal (Real.log 4) := by
      rw [TauCeti.klDiv_prod_prod, klDiv_self, zero_add]
      have hdom := klDiv_le_of_smul_le_right (Q := m) (P := m) (R := q_meas) (c := 2⁻¹)
        (by norm_num) hm
      rw [klDiv_self, add_zero, NNReal.coe_inv, NNReal.coe_ofNat, Real.log_inv, neg_neg] at hdom
      exact hdom.trans (ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) (by norm_num)))
    match x with
    | 0 => exact (hkl_small 0).le | 1 => exact (hkl_small 1).le
    | 2 => exact (hkl_small 2).le | 3 => exact (hkl_small 3).le
    | 4 => rw [hcomp_star]; exact hdom_bound half_smul_mixSpikeMeasure_le_geomMeasure
    | m + 5 =>
      rw [hcomp_star]
      exact hdom_bound (half_smul_pmfMeasure_le (half_mul_spikePMF_le_geomHalfPMF m))
  have hae_eq : ∀ᵐ x ∂μ_star, klDiv (κ x) (κ ∘ₘ μ_star) = ENNReal.ofReal (Real.log 4) := by
    rw [ae_iff, ← measure_mono_null (fun x hx ↦ ?_) (show μ_star {x : ℕ | 4 ≤ x} = 0 by
      rw [hμ_star_map, Measure.map_apply (measurable_of_countable Fin.val)
        MeasurableSet.of_discrete, show Fin.val ⁻¹' {x : ℕ | 4 ≤ x} = (∅ : Set (Fin 4))
          by ext i; simp, measure_empty])]
    change 4 ≤ x; by_contra hlt; push Not at hlt; exact hx (hkl_small ⟨x, hlt⟩)
  have hkkt := (achieves_capacity_iff_klDiv_le_and_ae_eq (κ := κ) (μ_star := μ_star)
    (c := ENNReal.ofReal (Real.log 4)) ENNReal.ofReal_ne_top).2 ⟨hkl_le, hae_eq⟩
  have hcap_ach : IsCapacityAchieving κ μ_star :=
    isCapacityAchieving_iff_forall_le.2 ⟨inferInstance, fun ν hν ↦ hkkt.1.symm ▸ hkkt.2 ν hν⟩
  have hcap_val : channelCapacity κ = ENNReal.ofReal (Real.log 4) :=
    (isCapacityAchieving_iff.1 hcap_ach).2.symm.trans hkkt.1
  have hId : IsInputIdentifiableChannel κ := by
    rw [isInputIdentifiableChannel_iff_singleton, linearIndependent_iff']
    intro s g hg x₀ hx₀
    let c : ℕ → ℝ := fun x ↦ if x ∈ s then g x else 0
    let S_all : Finset ℕ := {0, 1, 2, 3, 4} ∪ s
    have hsum_c (a : Fin 4) (n : ℕ) : ∑ x ∈ S_all, c x * (κ x).real {(a, n)} = 0 := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun x _ hxs ↦ by simp [c, hxs])]
      have hgn := congrFun hg (a, n)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgn
      exact (Finset.sum_congr rfl fun x hx ↦ by simp [c, hx]).trans hgn
    let M : ℕ := s.sup id
    have hval_pos_n (a : Fin 4) (k : ℕ) (hk : M + 1 ≤ k) :
        c a.1 * (2⁻¹ : ℝ) ^ (k + 2) + c 4 * ((4⁻¹ : ℝ) * (8⁻¹ : ℝ) ^ (k + 1)) = 0 := by
      let S5 : Finset ℕ := {0, 1, 2, 3, 4}
      have htail : ∀ x ∈ S_all, x ∉ S5 → c x * (κ x).real {(a, k + 1)} = 0 := fun x _ hx5 ↦ by
        simp only [S5, Finset.mem_insert, Finset.mem_singleton, not_or] at hx5
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = m + 5 := ⟨x - 5, by omega⟩
        by_cases hcs : m + 5 ∈ s
        · have hm_le : m + 5 ≤ M := Finset.le_sup (f := id) hcs
          have h0 : κ (m + 5) {(a, k + 1)} = 0 := by
            rw [← Set.singleton_prod_singleton]; change (u4.prod (spikePMF m).toMeasure) _ = 0
            rw [Measure.prod_prod, (spikePMF m).toMeasure_apply_singleton (k + 1)
              (measurableSet_singleton _), spikePMF_eq_zero (by omega) (by omega), mul_zero]
          simp [Measure.real, h0]
        · simp [c, hcs]
      have hred := hsum_c a (k + 1)
      rw [← Finset.sum_subset Finset.subset_union_left htail] at hred
      have hS5 : ∑ x ∈ S5, c x * (κ x).real {(a, k + 1)} =
          c 0 * (κ 0).real {(a, k + 1)} + c 1 * (κ 1).real {(a, k + 1)} +
            c 2 * (κ 2).real {(a, k + 1)} + c 3 * (κ 3).real {(a, k + 1)} +
            c 4 * (κ 4).real {(a, k + 1)} := by
        simp only [S5, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; ring
      rw [hS5] at hred
      have hmix_val : mixSpikePMF (k + 1) = (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        rw [mixSpikePMF, PMF.bind_apply, tsum_eq_single k fun m hmk ↦ by
          rw [spikePMF_eq_zero (Nat.add_one_ne_zero k) (by omega), mul_zero]]
        change (2 : ℝ≥0∞)⁻¹ ^ (k + 1) * (if k + 1 = 0 then 1 - (4 : ℝ≥0∞)⁻¹ ^ (k + 1)
          else if k + 1 = k + 1 then (4 : ℝ≥0∞)⁻¹ ^ (k + 1) else 0) = _
        simp only [Nat.add_one_ne_zero, ↓reduceIte, ← mul_pow]
        rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
      have hκ4 : (κ 4).real {(a, k + 1)} = (4⁻¹ : ℝ) * (8⁻¹ : ℝ) ^ (k + 1) := by
        rw [← Set.singleton_prod_singleton]
        change (u4.prod mixSpikePMF.toMeasure).real ({a} ×ˢ {k + 1}) = _
        rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
          (PMF.uniformFintype (Fin 4)).toMeasure_apply_singleton a (measurableSet_singleton _),
          mixSpikePMF.toMeasure_apply_singleton (k + 1) (measurableSet_singleton _),
          PMF.uniformFintype_apply, hmix_val, ENNReal.toReal_pow]; norm_num
      have hsm (j : Fin 4) : (κ j.1).real {(a, k + 1)} =
          (if a = j then 1 else 0) * (2⁻¹ : ℝ) ^ (k + 1 + 1) :=
        counterexampleKernel_small_real j a (k + 1)
      have hsm0 := hsm 0; have hsm1 := hsm 1; have hsm2 := hsm 2; have hsm3 := hsm 3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at hsm0 hsm1 hsm2 hsm3
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl] at hsm3
      rw [hsm0, hsm1, hsm2, hsm3, hκ4] at hred
      fin_cases a <;> · simp at hred ⊢; linarith
    have hc4 : c 4 = 0 := by
      have heq1 := hval_pos_n 0 (M + 1) le_rfl; have heq2 := hval_pos_n 0 (M + 2) (Nat.le_succ _)
      rw [show (2⁻¹ : ℝ) ^ (M + 2 + 2) = (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ (M + 1 + 2) by ring,
        show (8⁻¹ : ℝ) ^ (M + 2 + 1) = (8⁻¹ : ℝ) * (8⁻¹ : ℝ) ^ (M + 1 + 1) by ring] at heq2
      exact (mul_eq_zero.1 (show c 4 * (8⁻¹ : ℝ) ^ (M + 1 + 1) = 0 by linarith)).resolve_right
        (pow_ne_zero _ (by norm_num))
    have hc_small : ∀ a : Fin 4, c a.1 = 0 := fun a ↦ by
      have heq1 := hval_pos_n a (M + 1) le_rfl; rw [hc4, zero_mul, add_zero] at heq1
      exact (mul_eq_zero.1 heq1).resolve_right (pow_ne_zero _ (by norm_num))
    have hc_all : ∀ x : ℕ, c x = 0 := fun x ↦ by
      match x with
      | 0 => exact hc_small 0 | 1 => exact hc_small 1
      | 2 => exact hc_small 2 | 3 => exact hc_small 3 | 4 => exact hc4
      | m + 5 =>
        by_cases hms : m + 5 ∈ s
        · have hother : ∀ x' ∈ S_all, x' ≠ m + 5 → c x' * (κ x').real {(0, m + 1)} = 0 :=
            fun x' _ hne ↦ by
              match x' with
              | 0 => simp [show c 0 = 0 from hc_small 0]
              | 1 => simp [show c 1 = 0 from hc_small 1]
              | 2 => simp [show c 2 = 0 from hc_small 2]
              | 3 => simp [show c 3 = 0 from hc_small 3]
              | 4 => rw [hc4, zero_mul]
              | m' + 5 =>
                have h0 : κ (m' + 5) {(0, m + 1)} = 0 := by
                  rw [← Set.singleton_prod_singleton]
                  change (u4.prod (spikePMF m').toMeasure) ({0} ×ˢ {m + 1}) = 0
                  rw [Measure.prod_prod, (spikePMF m').toMeasure_apply_singleton (m + 1)
                    (measurableSet_singleton _),
                    spikePMF_eq_zero (Nat.add_one_ne_zero m) (by omega), mul_zero]
                simp [Measure.real, h0]
          have hred := hsum_c 0 (m + 1)
          rw [Finset.sum_eq_single (m + 5) hother (fun h ↦ absurd (by simp [S_all, hms]) h)] at hred
          have hsp : spikePMF m (m + 1) = (4 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
            change (if m + 1 = 0 then 1 - (4 : ℝ≥0∞)⁻¹ ^ (m + 1)
              else if m + 1 = m + 1 then (4 : ℝ≥0∞)⁻¹ ^ (m + 1) else 0) = _; simp
          have hpos : (κ (m + 5)).real {(0, m + 1)} ≠ 0 := by
            rw [← Set.singleton_prod_singleton]
            change (u4.prod (spikePMF m).toMeasure).real ({0} ×ˢ {m + 1}) ≠ 0
            rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul,
              (PMF.uniformFintype (Fin 4)).toMeasure_apply_singleton 0 (measurableSet_singleton _),
              (spikePMF m).toMeasure_apply_singleton (m + 1) (measurableSet_singleton _),
              PMF.uniformFintype_apply, hsp, ENNReal.toReal_pow]
            exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
          exact (mul_eq_zero.1 hred).resolve_right hpos
        · simp [c, hms]
    rw [show g x₀ = c x₀ by simp [c, hx₀], hc_all x₀]
  let πZX_fun : Bool → Measure ℕ
    | false => Measure.dirac 4
    | true => (geomHalfPMF.map (· + 5)).toMeasure
  let πZX : Kernel Bool ℕ := ⟨πZX_fun, measurable_of_countable πZX_fun⟩
  have : IsMarkovKernel πZX := ⟨fun b ↦ by cases b <;> dsimp [πZX, πZX_fun] <;> infer_instance⟩
  let ρZX : Measure (Bool × ℕ) := uniformBoolMeasure ⊗ₘ πZX
  let ρ₃ : Measure ((Bool × ℕ) × (Fin 4 × ℕ)) := ρZX ⊗ₘ κ.comap Prod.snd measurable_snd
  let P : Measure (Bool × ℕ × (Fin 4 × ℕ)) := ρ₃.map MeasurableEquiv.prodAssoc
  have hP_prob : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    MeasurableEquiv.prodAssoc.measurable.aemeasurable).2 inferInstance
  let fZ : Bool × ℕ × (Fin 4 × ℕ) → Bool := fun ω ↦ ω.1
  let fX : Bool × ℕ × (Fin 4 × ℕ) → ℕ := fun ω ↦ ω.2.1
  let fY : Bool × ℕ × (Fin 4 × ℕ) → Fin 4 × ℕ := fun ω ↦ ω.2.2
  have hfZ_meas : Measurable fZ := measurable_fst
  have hfX_meas : Measurable fX := measurable_fst.comp measurable_snd
  have hfY_meas : Measurable fY := measurable_snd.comp measurable_snd
  have htriple_P : P.map (fun ω ↦ ((fZ ω, fX ω), fY ω)) = ρ₃ :=
    MeasurableEquiv.prodAssoc.map_symm_map
  have hZX_P : P.map (fun ω ↦ (fZ ω, fX ω)) = ρZX := by
    rw [show (fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ (fZ ω, fX ω)) =
        Prod.fst ∘ MeasurableEquiv.prodAssoc.symm from rfl,
      ← Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable,
      show P.map ↑MeasurableEquiv.prodAssoc.symm = ρ₃ from htriple_P,
      ← Measure.fst, Measure.fst_compProd]
  have hM : IsChannelMarkovChain P κ fZ fX fY := isChannelMarkovChain_iff.2
    ⟨hfZ_meas.aemeasurable, hfX_meas.aemeasurable, hfY_meas.aemeasurable, by rw [htriple_P, hZX_P]⟩
  have hZ_P : P.map fZ = uniformBoolMeasure := by
    rw [show fZ = Prod.fst ∘ fun ω ↦ (fZ ω, fX ω) from rfl,
      ← Measure.map_map measurable_fst (hfZ_meas.prodMk hfX_meas),
      hZX_P, ← Measure.fst, Measure.fst_compProd]
  have hcomp_true : κ ∘ₘ πZX true = κ 4 := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have hadd5 : Measurable (fun m : ℕ ↦ m + 5) := measurable_id.add_const 5
    rw [Measure.bind_apply (hA.prod hB) κ.aemeasurable,
      show πZX true = geomHalfPMF.toMeasure.map (fun m ↦ m + 5) from
        (PMF.toMeasure_map (fun m ↦ m + 5) geomHalfPMF hadd5).symm,
      lintegral_map (Kernel.measurable_coe κ (hA.prod hB)) hadd5,
      MeasureTheory.lintegral_countable']
    change ∑' m : ℕ, (u4.prod (spikePMF m).toMeasure) (A ×ˢ B) * geomHalfPMF.toMeasure {m} =
      (u4.prod mixSpikePMF.toMeasure) (A ×ˢ B)
    rw [Measure.prod_prod, mixSpikePMF, PMF.toMeasure_bind_apply geomHalfPMF spikePMF B hB,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [geomHalfPMF.toMeasure_apply_singleton m (measurableSet_singleton m), Measure.prod_prod]
    ring
  have hκ_πZX (b : Bool) : (κ ∘ₖ πZX) b = κ 4 := by
    rw [Kernel.comp_apply]; cases b with | false => exact hcomp_dirac 4 | true => exact hcomp_true
  have hind_YZ : fY ⟂ᵢ[P] fZ := by
    have hZY_map : P.map (fun ω ↦ (fZ ω, fY ω)) = (P.map fZ).prod (κ 4) := by
      rw [hZ_P, map_ZY_eq_map_triple_ce hfZ_meas.aemeasurable hfX_meas.aemeasurable
        hfY_meas.aemeasurable, htriple_P]
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      let proj : (Bool × ℕ) × (Fin 4 × ℕ) → Bool × (Fin 4 × ℕ) := fun q ↦ (q.1.1, q.2)
      have hproj : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have hind : Measurable ((A ×ˢ Set.univ).indicator fun p : Bool × ℕ ↦ κ p.2 B) :=
        ((Kernel.measurable_coe κ hB).comp measurable_snd).indicator (hA.prod MeasurableSet.univ)
      rw [Measure.map_apply hproj (hA.prod hB),
        show proj ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ B by ext ⟨⟨_, _⟩, _⟩; simp [proj],
        Measure.compProd_apply_prod (hA.prod MeasurableSet.univ) hB,
        ← lintegral_indicator (hA.prod MeasurableSet.univ), Measure.prod_prod]
      change ∫⁻ p : Bool × ℕ, (A ×ˢ Set.univ).indicator (fun p ↦ κ p.2 B) p ∂ρZX = _
      rw [Measure.lintegral_compProd hind, lintegral_fintype, Fintype.sum_bool]
      have hterm (b : Bool) :
          (∫⁻ x : ℕ, (A ×ˢ Set.univ).indicator (fun p : Bool × ℕ ↦ κ p.2 B) (b, x) ∂πZX b) *
            uniformBoolMeasure {b} =
          (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) b * κ 4 B) * uniformBoolMeasure {b} := by
        by_cases hb : b ∈ A
        · have heq : (fun x : ℕ ↦ (A ×ˢ Set.univ).indicator (fun p : Bool × ℕ ↦ κ p.2 B) (b, x)) =
              fun x ↦ κ x B := by ext x; simp [hb]
          rw [heq, ← Measure.bind_apply hB κ.aemeasurable, ← Kernel.comp_apply, hκ_πZX b]; simp [hb]
        · simp [hb]
      rw [hterm false, hterm true, measure_fintype_eq_sum_ce uniformBoolMeasure A, Fintype.sum_bool]
      by_cases hAt : true ∈ A <;> by_cases hAf : false ∈ A <;>
        simp [hAt, hAf, uniformBoolMeasure_singleton] <;> ring
    have hY_P : P.map fY = κ 4 := by
      have hsnd := congrArg Measure.snd hZY_map
      rwa [Measure.snd_map_prodMk₀ hfZ_meas.aemeasurable hfY_meas.aemeasurable,
        Measure.snd_prod] at hsnd
    exact ((indepFun_iff_map_prod_eq_prod_map_map hfZ_meas.aemeasurable
      hfY_meas.aemeasurable).2 (hY_P ▸ hZY_map)).symm
  have hnot_XZ : ¬ (fX ⟂ᵢ[P] fZ) := fun hind_XZ ↦ by
    have hmul := hind_XZ.measure_inter_preimage_eq_mul (s := {4}) (t := {false})
      (measurableSet_singleton 4) (measurableSet_singleton false)
    have hZX_rect (A : Set Bool) (B : Set ℕ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
        P (fX ⁻¹' B ∩ fZ ⁻¹' A) =
          ∑ b : Bool, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) b * πZX b B * uniformBoolMeasure {b} := by
      rw [show fX ⁻¹' B ∩ fZ ⁻¹' A = (fun ω ↦ (fZ ω, fX ω)) ⁻¹' (A ×ˢ B) by
          ext ω; simp [fZ, fX, and_comm],
        ← Measure.map_apply (hfZ_meas.prodMk hfX_meas) (hA.prod hB), hZX_P,
        Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA, lintegral_fintype]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; by_cases hb : b ∈ A <;> simp [hb]
    have htrue4 : πZX_fun true {4} = 0 := by
      change (geomHalfPMF.map (· + 5)).toMeasure {4} = 0
      rw [(geomHalfPMF.map (· + 5)).toMeasure_apply_singleton 4 (measurableSet_singleton 4),
        PMF.map_apply]; exact tsum_eq_zero_iff.2 fun m ↦ by simp
    have hinter : P (fX ⁻¹' {4} ∩ fZ ⁻¹' {false}) = 2⁻¹ := by
      rw [hZX_rect _ _ (measurableSet_singleton false) (measurableSet_singleton 4),
        Fintype.sum_bool]; simp [uniformBoolMeasure_singleton, πZX, πZX_fun]
    have hZ_false : P (fZ ⁻¹' {false}) = 2⁻¹ := by
      rw [show fZ ⁻¹' {false} = fX ⁻¹' Set.univ ∩ fZ ⁻¹' {false} by ext ω; simp,
        hZX_rect _ _ (measurableSet_singleton false) MeasurableSet.univ,
        Fintype.sum_bool]; simp [uniformBoolMeasure_singleton, πZX, πZX_fun]
    have hX_4 : P (fX ⁻¹' {4}) = 2⁻¹ := by
      rw [show fX ⁻¹' {4} = fX ⁻¹' {4} ∩ fZ ⁻¹' Set.univ by ext ω; simp,
        hZX_rect _ _ MeasurableSet.univ (measurableSet_singleton 4),
        Fintype.sum_bool]; simp [uniformBoolMeasure_singleton, htrue4, πZX, πZX_fun]
    rw [hinter, hX_4, hZ_false] at hmul
    have hmul_real := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul] at hmul_real; norm_num at hmul_real
  refine ⟨κ, inferInstance, ?_, ?_, ⟨μ_star, hcap_ach⟩, hId, P, hP_prob, hM, hind_YZ, hnot_XZ⟩
  · rw [hcap_val, ENNReal.ofReal_pos]; exact Real.log_pos (by norm_num)
  · rw [hcap_val]; exact ENNReal.ofReal_ne_top

/-- **Infinite-alphabet separation between Definition 2 and law identifiability**: the countable
counterexample channel $\kappa$ satisfies linear-algebraic `IsInputIdentifiableChannel κ`
(`arXiv:2606.09698v1`, line 224) yet fails law identifiability (`¬ IsLawIdentifiableChannel κ`),
refuting line 227 and Lemma 2 (`\label{lm:ch_identif}`) for infinite input alphabets. -/
theorem exists_countable_inputIdentifiable_not_lawIdentifiable :
    ∃ (κ : Kernel ℕ (Fin 4 × ℕ)) (_ : IsMarkovKernel κ),
      0 < channelCapacity κ ∧ channelCapacity κ ≠ ∞ ∧
      (∃ μ_star : Measure ℕ, IsCapacityAchieving κ μ_star) ∧
      IsInputIdentifiableChannel κ ∧ ¬ IsLawIdentifiableChannel κ ∧
      ∃ (P : Measure (Bool × ℕ × (Fin 4 × ℕ))) (_ : IsProbabilityMeasure P),
        let fZ := fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ ω.1
        let fX := fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ ω.2.1
        let fY := fun ω : Bool × ℕ × (Fin 4 × ℕ) ↦ ω.2.2
        IsChannelMarkovChain P κ fZ fX fY ∧ (fY ⟂ᵢ[P] fZ) ∧ ¬ (fX ⟂ᵢ[P] fZ) := by
  obtain ⟨κ, hM_κ, hpos, hfin, hach, hId, P, hP, hM, hindYZ, hnotXZ⟩ :=
    exists_countable_inputIdentifiable_not_indepFun
  refine ⟨κ, hM_κ, hpos, hfin, hach, hId, fun hLaw ↦ hnotXZ ?_, P, hP, hM, hindYZ, hnotXZ⟩
  exact indepFun_left_of_indepFun_right_of_isLawIdentifiableChannel hM hLaw hindYZ

end Counterexample

end Papers.arxiv_2606_09698
