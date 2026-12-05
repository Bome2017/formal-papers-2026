module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2610_13142.Example2MixingBase
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Probability.Queueing.LindleyRegeneration
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Tagged-Stream $M+M/GI/1$ Thinning, Strong Markov Shift, and Mixing Helpers

Bernoulli($p$)-thinned product driving space, tagged-stream index and sojourn sequences, centered
empirical averages, product strong-Markov regeneration shift, and tagged cycle identities for
$M(\lambda) + M(\lambda_{\mathrm{bg}})/GI/1$ mixing under standard Lean axioms
(`arXiv:2610.13142v1`, Section IV-B `\label{sec:application_B}`, Appendix C Lemma 12
`\label{lem:D_mixing}`).

## Main declarations

* `mmg1EpochStepSpace`, `unitUniformMeasure`, `mmg1MarkLaw`, `mmg1BaseLaw`: thinned product
  driving space `(ℕ → ℝ × ℝ) × (ℕ → ℝ)` with `Unif[0, 1)` marks.
* `mmg1TagProb`, `mmg1TaggedIdxFromWait`, `mmg1TaggedSojournFromWait`, `mmg1TaggedIdxFromDelay`,
  `mmg1TaggedSojournFromDelay`: tagged indices, sojourn times, and joint measurability.
* `mmg1TaggedCenteredEmpiricalFromWait`, `mmg1TaggedCenteredEmpiricalFromDelay`: centered
  empirical averages of tagged sojourn functionals.
* `markPrefixFiltration`, `taggedPrefixFiltration`, `taggedRegenTop`, `taggedShiftAtRegen`,
  `mmg1CycleTagCount`, `mmg1CycleSum`, `integral_mmg1CycleSum_zero_eq_zero`,
  `ae_infinite_tagged_marks`: product strong-Markov shift, tagged cycle counts/sums, Kac
  zero-mean identity, and a.s. infinite tagged marks.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_13142

/-! ### 1. Thinned Driving Space, Product Law, and Shift Invariance -/

private local instance instIsProbabilityMeasureMg1BaseLaw
    (μH : Measure ℝ) [IsProbabilityMeasure μH] : IsProbabilityMeasure (mg1BaseLaw μH) :=
  isProbabilityMeasure_mg1BaseLaw μH

/-- Product driving space `(ℕ → ℝ × ℝ) × (ℕ → ℝ)` carrying total-stream primitives and marks. -/
abbrev mmg1EpochStepSpace : Type := mg1EpochStepSpace × (ℕ → ℝ)

/-- Uniform probability measure on `[0, 1)`. -/
def unitUniformMeasure : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- `unitUniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_unitUniformMeasure : IsProbabilityMeasure unitUniformMeasure :=
  ⟨by rw [unitUniformMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

private local instance instIsProbabilityMeasureUnitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure := isProbabilityMeasure_unitUniformMeasure

/-- Probability assigned by `unitUniformMeasure` to `(-∞, p)` for `p ∈ [0, 1]`. -/
theorem unitUniformMeasure_Iio {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitUniformMeasure (Set.Iio p) = ENNReal.ofReal p := by
  rw [unitUniformMeasure, Measure.restrict_apply measurableSet_Iio, show Set.Iio p ∩ Set.Ico 0 1 =
    Set.Ico (0 : ℝ) p from Set.ext fun x ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hp1⟩⟩, Real.volume_Ico, sub_zero]

/-- Real-valued probability assigned by `unitUniformMeasure` to `(-∞, p)` for `p ∈ [0, 1]`. -/
theorem unitUniformMeasure_real_Iio {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitUniformMeasure.real (Set.Iio p) = p := by
  rw [Measure.real_def, unitUniformMeasure_Iio hp0 hp1, ENNReal.toReal_ofReal hp0]

/-- Product probability law `⨂_{m ∈ ℕ} Unif[0, 1)` on mark sequences `ℕ → ℝ`. -/
def mmg1MarkLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure

/-- Unapplied characterization of `mmg1MarkLaw`. -/
theorem mmg1MarkLaw_def :
    mmg1MarkLaw = Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure := by rfl

/-- `mmg1MarkLaw` is a probability measure. -/
theorem isProbabilityMeasure_mmg1MarkLaw : IsProbabilityMeasure mmg1MarkLaw := by
  rw [mmg1MarkLaw_def]; infer_instance

private local instance instIsProbabilityMeasureMmg1MarkLaw :
    IsProbabilityMeasure mmg1MarkLaw := isProbabilityMeasure_mmg1MarkLaw

/-- Product driving law `(mg1BaseLaw μH).prod mmg1MarkLaw` on `mmg1EpochStepSpace`. -/
def mmg1BaseLaw (μH : Measure ℝ) : Measure mmg1EpochStepSpace :=
  (mg1BaseLaw μH).prod mmg1MarkLaw

/-- Unapplied characterization of `mmg1BaseLaw`. -/
theorem mmg1BaseLaw_def (μH : Measure ℝ) :
    mmg1BaseLaw μH = (mg1BaseLaw μH).prod mmg1MarkLaw := by rfl

/-- `mmg1BaseLaw μH` is a probability measure whenever `μH` is a probability measure. -/
theorem isProbabilityMeasure_mmg1BaseLaw (μH : Measure ℝ) [IsProbabilityMeasure μH] :
    IsProbabilityMeasure (mmg1BaseLaw μH) := by rw [mmg1BaseLaw_def]; infer_instance

private local instance instIsProbabilityMeasureMmg1BaseLaw
    (μH : Measure ℝ) [IsProbabilityMeasure μH] : IsProbabilityMeasure (mmg1BaseLaw μH) :=
  isProbabilityMeasure_mmg1BaseLaw μH

/-- First projection `Prod.fst` preserves measure from `mmg1BaseLaw μH` to `mg1BaseLaw μH`. -/
theorem measurePreserving_fst_mmg1BaseLaw (μH : Measure ℝ) :
    MeasurePreserving Prod.fst (mmg1BaseLaw μH) (mg1BaseLaw μH) := by
  rw [mmg1BaseLaw_def]; exact measurePreserving_fst

private lemma measurePreserving_snd_mmg1BaseLaw (μH : Measure ℝ) [IsProbabilityMeasure μH] :
    MeasurePreserving Prod.snd (mmg1BaseLaw μH) mmg1MarkLaw := by
  rw [mmg1BaseLaw_def]; exact measurePreserving_snd

private lemma prod_mono_sigma {Ω₁ Ω₂ : Type*}
    {m₁ m₁' : MeasurableSpace Ω₁} {m₂ m₂' : MeasurableSpace Ω₂}
    (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') : m₁.prod m₂ ≤ m₁'.prod m₂' :=
  sup_le ((MeasurableSpace.comap_mono h₁).trans le_sup_left)
    ((MeasurableSpace.comap_mono h₂).trans le_sup_right)

/-- Product of independent sub-$\sigma$-algebras on two probability spaces is independent under
the product measure. -/
theorem indep_prod_sigma {Ω₁ Ω₂ : Type*}
    {m₁ m₁' : MeasurableSpace Ω₁} {m₂ m₂' : MeasurableSpace Ω₂}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    (hm₁ : m₁ ≤ mΩ₁) (hm₁' : m₁' ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂) (hm₂' : m₂' ≤ mΩ₂)
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : Indep m₁ m₁' P₁) (h₂ : Indep m₂ m₂' P₂) :
    Indep (m₁.prod m₂) (m₁'.prod m₂') (P₁.prod P₂) := by
  refine IndepSets.indep (prod_mono_sigma hm₁ hm₂) (prod_mono_sigma hm₁' hm₂')
    (@isPiSystem_prod Ω₁ Ω₂ m₁ m₂) (@isPiSystem_prod Ω₁ Ω₂ m₁' m₂')
    (@generateFrom_prod Ω₁ Ω₂ m₁ m₂).symm (@generateFrom_prod Ω₁ Ω₂ m₁' m₂').symm ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨s₁, hs₁, t₁, ht₁, rfl⟩ ⟨s₂, hs₂, t₂, ht₂, rfl⟩
  rw [Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).mp h₁ s₁ s₂ hs₁ hs₂, (Indep_iff _ _ _).mp h₂ t₁ t₂ ht₁ ht₂,
    mul_mul_mul_comm]

/-- Joint one-step shift `(u, b) ↦ (shift (ℝ × ℝ) u, shift ℝ b)` preserves `mmg1BaseLaw μH`. -/
theorem measurePreserving_shift_mmg1BaseLaw (μH : Measure ℝ) [IsProbabilityMeasure μH] :
    MeasurePreserving (fun v : mmg1EpochStepSpace ↦ (shift (ℝ × ℝ) v.1, shift ℝ v.2))
      (mmg1BaseLaw μH) (mmg1BaseLaw μH) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [mmg1BaseLaw_def]
  exact (show MeasurePreserving (shift (ℝ × ℝ)) (mg1BaseLaw μH) (mg1BaseLaw μH) from by
    rw [mg1BaseLaw_def]
    exact (Measure.ergodic_shift_infinitePi_const
      (μH.prod (expMeasure 1))).toMeasurePreserving).prod (by
    rw [mmg1MarkLaw_def]
    exact (Measure.ergodic_shift_infinitePi_const unitUniformMeasure).toMeasurePreserving)

/-- Under `mmg1BaseLaw μH`, `(v.1 0, v.2 0)` is independent of the shifted path. -/
theorem indepFun_coord0_shift_mmg1BaseLaw (μH : Measure ℝ) [IsProbabilityMeasure μH] :
    IndepFun (fun v : mmg1EpochStepSpace ↦ (v.1 0, v.2 0))
      (fun v : mmg1EpochStepSpace ↦ (shift (ℝ × ℝ) v.1, shift ℝ v.2)) (mmg1BaseLaw μH) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let m₁ := blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) ({0} : Set ℕ)
  let m₁' := blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Set.Ici 1)
  let m₂ := blockSigma (fun j (b : ℕ → ℝ) ↦ b j) ({0} : Set ℕ)
  let m₂' := blockSigma (fun j (b : ℕ → ℝ) ↦ b j) (Set.Ici 1)
  let _ : MeasurableSpace mg1EpochStepSpace := MeasurableSpace.pi
  let _ : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.pi
  have hle {α : Type} [MeasurableSpace α] (S : Set ℕ) :
      blockSigma (fun j (f : ℕ → α) ↦ f j) S ≤ (inferInstance : MeasurableSpace (ℕ → α)) :=
    blockSigma_le _ fun j _ ↦ measurable_pi_apply j
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) :=
    Set.disjoint_singleton_left.mpr (by simp)
  have hind : Indep (m₁.prod m₂) (m₁'.prod m₂') (mmg1BaseLaw μH) := by
    rw [mmg1BaseLaw_def]
    exact indep_prod_sigma (hle _) (hle _) (hle _) (hle _)
      (indep_blockSigma_of_disjoint
        (by rw [mg1BaseLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
        measurable_pi_apply hdisj)
      (indep_blockSigma_of_disjoint
        (by rw [mmg1MarkLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
        measurable_pi_apply hdisj)
  have h0 : Measurable[m₁.prod m₂] (fun v : mmg1EpochStepSpace ↦ (v.1 0, v.2 0)) := by
    have h01 : Measurable[m₁] (fun u : mg1EpochStepSpace ↦ u 0) :=
      measurable_blockSigma_of_mem (Z := fun j (u : mg1EpochStepSpace) ↦ u j)
        (Set.mem_singleton 0)
    have h02 : Measurable[m₂] (fun b : ℕ → ℝ ↦ b 0) :=
      measurable_blockSigma_of_mem (Z := fun j (b : ℕ → ℝ) ↦ b j) (Set.mem_singleton 0)
    exact (h01.comp (@measurable_fst _ _ m₁ m₂)).prodMk (h02.comp (@measurable_snd _ _ m₁ m₂))
  have hs : @Measurable mmg1EpochStepSpace mmg1EpochStepSpace (m₁'.prod m₂')
      (@Prod.instMeasurableSpace mg1EpochStepSpace (ℕ → ℝ) MeasurableSpace.pi
        MeasurableSpace.pi)
      (fun v : mmg1EpochStepSpace ↦ (shift (ℝ × ℝ) v.1, shift ℝ v.2)) := by
    have hs1 : @Measurable mg1EpochStepSpace mg1EpochStepSpace m₁' MeasurableSpace.pi
        (shift (ℝ × ℝ)) :=
      (@measurable_pi_iff mg1EpochStepSpace ℕ (fun _ ↦ ℝ × ℝ) m₁' (fun _ ↦ inferInstance)
        (shift (ℝ × ℝ))).mpr fun j ↦ by
        simpa [shift_apply] using measurable_blockSigma_of_mem
          (Z := fun i (u : mg1EpochStepSpace) ↦ u i) (S := Set.Ici 1)
          (show j + 1 ∈ Set.Ici 1 by simp)
    have hs2 : @Measurable (ℕ → ℝ) (ℕ → ℝ) m₂' MeasurableSpace.pi (shift ℝ) :=
      (@measurable_pi_iff (ℕ → ℝ) ℕ (fun _ ↦ ℝ) m₂' (fun _ ↦ inferInstance)
        (shift ℝ)).mpr fun j ↦ by
        simpa [shift_apply] using measurable_blockSigma_of_mem
          (Z := fun i (b : ℕ → ℝ) ↦ b i) (S := Set.Ici 1)
          (show j + 1 ∈ Set.Ici 1 by simp)
    exact (hs1.comp (@measurable_fst _ _ m₁' m₂')).prodMk
      (hs2.comp (@measurable_snd _ _ m₁' m₂'))
  exact indep_of_indep_of_le hind h0.comap_le hs.comap_le

/-! ### 2. Tagged Thinning Index, Sojourn Sequences, and Joint Measurability -/

/-- Bernoulli thinning probability $p = \lambda / (\lambda + \lambda_{\mathrm{bg}})$. -/
def mmg1TagProb (lam lamBg : ℝ) : ℝ := lam / (lam + lamBg)

/-- Unapplied characterization of `mmg1TagProb`. -/
theorem mmg1TagProb_def (lam lamBg : ℝ) : mmg1TagProb lam lamBg = lam / (lam + lamBg) := by rfl

/-- Pointwise evaluation of `mmg1TagProb`. -/
@[simp] theorem mmg1TagProb_apply (lam lamBg : ℝ) :
    mmg1TagProb lam lamBg = lam / (lam + lamBg) := by rfl

/-- Positivity of `mmg1TagProb lam lamBg` when `0 < lam` and `0 ≤ lamBg`. -/
theorem mmg1TagProb_pos {lam lamBg : ℝ} (hlam : 0 < lam) (hbg : 0 ≤ lamBg) :
    0 < mmg1TagProb lam lamBg := div_pos hlam (add_pos_of_pos_of_nonneg hlam hbg)

/-- Upper bound `mmg1TagProb lam lamBg ≤ 1` when `0 < lam` and `0 ≤ lamBg`. -/
theorem mmg1TagProb_le_one {lam lamBg : ℝ} (hlam : 0 < lam) (hbg : 0 ≤ lamBg) :
    mmg1TagProb lam lamBg ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right hbg) (add_pos_of_pos_of_nonneg hlam hbg).le

/-- Index of the `i`-th tagged packet (`b m < p`) started from initial waiting time `w₁`. -/
def mmg1TaggedIdxFromWait (p : ℝ) (b : ℕ → ℝ) (i : ℕ) : ℕ := Nat.nth (fun m ↦ b m < p) i

/-- Unapplied characterization of `mmg1TaggedIdxFromWait`. -/
theorem mmg1TaggedIdxFromWait_def (p : ℝ) (b : ℕ → ℝ) :
    mmg1TaggedIdxFromWait p b = fun i ↦ Nat.nth (fun m ↦ b m < p) i := by rfl

/-- Pointwise evaluation of `mmg1TaggedIdxFromWait`. -/
theorem mmg1TaggedIdxFromWait_apply (p : ℝ) (b : ℕ → ℝ) (i : ℕ) :
    mmg1TaggedIdxFromWait p b i = Nat.nth (fun m ↦ b m < p) i := by rfl

/-- `i`-th tagged sojourn time in the coupled $M+M/GI/1$ queue started from `w₁`. -/
def mmg1TaggedSojournFromWait (w₁ Λ p : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) : ℝ :=
  mg1SojournFromWait w₁ Λ v.1 (mmg1TaggedIdxFromWait p v.2 i)

/-- Unapplied characterization of `mmg1TaggedSojournFromWait`. -/
theorem mmg1TaggedSojournFromWait_def (w₁ Λ p : ℝ) (v : mmg1EpochStepSpace) :
    mmg1TaggedSojournFromWait w₁ Λ p v =
      fun i ↦ mg1SojournFromWait w₁ Λ v.1 (mmg1TaggedIdxFromWait p v.2 i) := by rfl

/-- Pointwise evaluation of `mmg1TaggedSojournFromWait`. -/
theorem mmg1TaggedSojournFromWait_apply (w₁ Λ p : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) :
    mmg1TaggedSojournFromWait w₁ Λ p v i =
      mg1SojournFromWait w₁ Λ v.1 (mmg1TaggedIdxFromWait p v.2 i) := by rfl

/-- Nonnegativity of `mmg1TaggedSojournFromWait` when `0 ≤ w₁`. -/
theorem mmg1TaggedSojournFromWait_nonneg {w₁ : ℝ} (hw₁ : 0 ≤ w₁) (Λ p : ℝ)
    (v : mmg1EpochStepSpace) (i : ℕ) : 0 ≤ mmg1TaggedSojournFromWait w₁ Λ p v i :=
  mg1SojournFromWait_nonneg hw₁ Λ v.1 _

/-- Index in the post-`0` sequence of the `i`-th tagged packet started from initial delay `d₀`. -/
def mmg1TaggedIdxFromDelay (lam lamBg : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) : ℕ :=
  mmg1TaggedIdxFromWait (mmg1TagProb lam lamBg) (fun j ↦ v.2 (j + 1)) i

/-- Unapplied characterization of `mmg1TaggedIdxFromDelay`. -/
theorem mmg1TaggedIdxFromDelay_def (lam lamBg : ℝ) (v : mmg1EpochStepSpace) :
    mmg1TaggedIdxFromDelay lam lamBg v =
      fun i ↦ mmg1TaggedIdxFromWait (mmg1TagProb lam lamBg) (fun j ↦ v.2 (j + 1)) i := by rfl

/-- Pointwise evaluation of `mmg1TaggedIdxFromDelay`. -/
theorem mmg1TaggedIdxFromDelay_apply (lam lamBg : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) :
    mmg1TaggedIdxFromDelay lam lamBg v i =
      mmg1TaggedIdxFromWait (mmg1TagProb lam lamBg) (fun j ↦ v.2 (j + 1)) i := by rfl

/-- `i`-th tagged sojourn time in the coupled $M+M/GI/1$ queue started from `D₀ = d₀`. -/
def mmg1TaggedSojournFromDelay (d₀ lam lamBg : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) : ℝ :=
  mg1SojournFromDelay d₀ (lam + lamBg) v.1 (mmg1TaggedIdxFromDelay lam lamBg v i)

/-- Unapplied characterization of `mmg1TaggedSojournFromDelay`. -/
theorem mmg1TaggedSojournFromDelay_def (d₀ lam lamBg : ℝ) (v : mmg1EpochStepSpace) :
    mmg1TaggedSojournFromDelay d₀ lam lamBg v = fun i ↦
      mg1SojournFromDelay d₀ (lam + lamBg) v.1 (mmg1TaggedIdxFromDelay lam lamBg v i) := by rfl

/-- Pointwise evaluation of `mmg1TaggedSojournFromDelay`. -/
theorem mmg1TaggedSojournFromDelay_apply (d₀ lam lamBg : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) :
    mmg1TaggedSojournFromDelay d₀ lam lamBg v i =
      mg1SojournFromDelay d₀ (lam + lamBg) v.1 (mmg1TaggedIdxFromDelay lam lamBg v i) := by rfl

/-- Nonnegativity of `mmg1TaggedSojournFromDelay`. -/
theorem mmg1TaggedSojournFromDelay_nonneg (d₀ lam lamBg : ℝ) (v : mmg1EpochStepSpace) (i : ℕ) :
    0 ≤ mmg1TaggedSojournFromDelay d₀ lam lamBg v i :=
  mg1SojournFromDelay_nonneg d₀ (lam + lamBg) v.1 _

/-- Reduction of delay-started tagged sojourn times to wait-started tagged sojourn times. -/
theorem mmg1TaggedSojournFromDelay_eq_fromWait (d₀ lam lamBg : ℝ) (v : mmg1EpochStepSpace)
    (i : ℕ) :
    mmg1TaggedSojournFromDelay d₀ lam lamBg v i =
      mmg1TaggedSojournFromWait (max 0 (d₀ - (v.1 0).2 / (lam + lamBg))) (lam + lamBg)
        (mmg1TagProb lam lamBg) (fun j ↦ v.1 (j + 1), fun j ↦ v.2 (j + 1)) i := by
  rw [mmg1TaggedSojournFromDelay_apply, mg1SojournFromDelay_eq_mg1SojournFromWait]; rfl

private def countTag (q : ℝ × (ℕ → ℝ)) (k : ℕ) : ℕ := Nat.count (fun m ↦ q.2 m < q.1) k

private lemma measurable_countTag (k : ℕ) : Measurable (fun q : ℝ × (ℕ → ℝ) ↦ countTag q k) := by
  classical
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  rw [show (fun q : ℝ × (ℕ → ℝ) ↦ countTag q k) = fun q ↦ ∑ m ∈ Finset.range k,
      if q.2 m < q.1 then (1 : ℕ) else 0 from funext fun q ↦ by
        simp only [countTag, Nat.count_eq_card_filter_range, Finset.card_filter]]
  exact Finset.measurable_sum (Finset.range k) fun m _ ↦ Measurable.ite
    (measurableSet_lt ((measurable_pi_apply m).comp measurable_snd) measurable_fst)
    measurable_const measurable_const

private lemma nth_eq_iff_count (p : ℕ → Prop) [DecidablePred p] (i k : ℕ) :
    Nat.nth p i = k ↔ (p k ∧ Nat.count p k = i) ∨ (k = 0 ∧ ∀ N : ℕ, Nat.count p N ≤ i) := by
  classical
  constructor
  · intro h; by_cases hinf : ∀ hf : (Set.ofPred p).Finite, i < #hf.toFinset
    · exact Or.inl ⟨h ▸ Nat.nth_mem i hinf, h ▸ Nat.count_nth hinf⟩
    · push Not at hinf; obtain ⟨hf, hle⟩ := hinf
      exact Or.inr ⟨h ▸ Nat.nth_of_card_le hf hle, fun N ↦ (Nat.count_le_card hf N).trans hle⟩
  · rintro (⟨hpk, hcnt⟩ | ⟨rfl, hle⟩)
    · rw [← hcnt, Nat.nth_count hpk]
    · by_cases hf : (Set.ofPred p).Finite
      · refine Nat.nth_of_card_le hf ?_; let N := hf.toFinset.sup id + 1
        exact ((Finset.card_le_card fun m hm ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)),
            (Set.Finite.mem_toFinset hf).mp hm⟩).trans_eq
          (Nat.count_eq_card_filter_range p N).symm).trans (hle N)
      · exact absurd (hle (Nat.nth p (i + 1))) (by rw [Nat.count_nth_of_infinite hf (i + 1)]; omega)

/-- Joint measurability of `mmg1TaggedIdxFromWait` in `(p, b)`. -/
theorem measurable_mmg1TaggedIdxFromWait_tuple (i : ℕ) :
    Measurable (fun q : ℝ × (ℕ → ℝ) ↦ mmg1TaggedIdxFromWait q.1 q.2 i) := by
  classical
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  refine measurable_to_countable' fun k ↦ ?_
  rw [show (fun q : ℝ × (ℕ → ℝ) ↦ mmg1TaggedIdxFromWait q.1 q.2 i) ⁻¹' {k} =
      ({q : ℝ × (ℕ → ℝ) | q.2 k < q.1} ∩ {q | countTag q k = i}) ∪
        ({q : ℝ × (ℕ → ℝ) | k = 0} ∩ ⋂ N : ℕ, {q : ℝ × (ℕ → ℝ) | countTag q N ≤ i}) from
    Set.ext fun q ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mmg1TaggedIdxFromWait_apply,
        Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, countTag]
      convert nth_eq_iff_count (fun m ↦ q.2 m < q.1) i k]
  have hk0 : MeasurableSet {q : ℝ × (ℕ → ℝ) | k = 0} := by by_cases hk : k = 0 <;> simp [hk]
  have h1 : MeasurableSet {q : ℝ × (ℕ → ℝ) | countTag q k = i} :=
    (measurable_countTag k) (measurableSet_singleton i)
  have h2 (N : ℕ) : MeasurableSet {q : ℝ × (ℕ → ℝ) | countTag q N ≤ i} :=
    (measurable_countTag N) (measurableSet_Iic (a := i))
  refine MeasurableSet.union (MeasurableSet.inter ?_ h1) (hk0.inter (MeasurableSet.iInter h2))
  exact measurableSet_lt ((measurable_pi_apply k).comp measurable_snd) measurable_fst

/-- Joint measurability of `mmg1TaggedSojournFromWait` in `(w₁, Λ, p, v)`. -/
theorem measurable_mmg1TaggedSojournFromWait_tuple (i : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ × mmg1EpochStepSpace ↦
      mmg1TaggedSojournFromWait p.1 p.2.1 p.2.2.1 p.2.2.2 i) := by
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  exact (measurable_from_prod_countable_right
    (f := fun q : ℕ × ℝ × ℝ × mg1EpochStepSpace ↦ mg1SojournFromWait q.2.1 q.2.2.1 q.2.2.2 q.1)
    fun m ↦ measurable_mg1SojournFromWait_tuple m).comp
    (((measurable_mmg1TaggedIdxFromWait_tuple i).comp
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd)).prodMk
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd.fst)))

/-- Measurability of `v ↦ mmg1TaggedSojournFromWait w₁ Λ p v i`. -/
theorem measurable_mmg1TaggedSojournFromWait (w₁ Λ p : ℝ) (i : ℕ) :
    Measurable (fun v : mmg1EpochStepSpace ↦ mmg1TaggedSojournFromWait w₁ Λ p v i) :=
  (measurable_mmg1TaggedSojournFromWait_tuple i).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- Joint measurability of `mmg1TaggedSojournFromDelay` in `(d₀, lam, lamBg, v)`. -/
theorem measurable_mmg1TaggedSojournFromDelay_prod (i : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ × mmg1EpochStepSpace ↦
      mmg1TaggedSojournFromDelay p.1 p.2.1 p.2.2.1 p.2.2.2 i) := by
  rw [show (fun p : ℝ × ℝ × ℝ × mmg1EpochStepSpace ↦
        mmg1TaggedSojournFromDelay p.1 p.2.1 p.2.2.1 p.2.2.2 i) =
      fun p ↦ mmg1TaggedSojournFromWait (max 0 (p.1 - (p.2.2.2.1 0).2 / (p.2.1 + p.2.2.1)))
        (p.2.1 + p.2.2.1) (mmg1TagProb p.2.1 p.2.2.1)
        (fun j ↦ p.2.2.2.1 (j + 1), fun j ↦ p.2.2.2.2 (j + 1)) i from
    funext fun p ↦ mmg1TaggedSojournFromDelay_eq_fromWait p.1 p.2.1 p.2.2.1 p.2.2.2 i]
  have htot : Measurable (fun p : ℝ × ℝ × ℝ × mmg1EpochStepSpace ↦ p.2.1 + p.2.2.1) :=
    measurable_snd.fst.add measurable_snd.snd.fst
  exact (measurable_mmg1TaggedSojournFromWait_tuple i).comp
    ((measurable_const.max (measurable_fst.sub
      ((((measurable_pi_apply 0).comp measurable_snd.snd.snd.fst).snd).div htot))).prodMk
      (htot.prodMk ((measurable_snd.fst.div htot).prodMk
        ((measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (j + 1)).comp measurable_snd.snd.snd.fst).prodMk
        (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (j + 1)).comp measurable_snd.snd.snd.snd)))))

/-- Joint measurability of `mmg1TaggedSojournFromDelay` in `(d₀, lam, v)` for fixed `lamBg`. -/
theorem measurable_mmg1TaggedSojournFromDelay_tuple (lamBg : ℝ) (i : ℕ) :
    Measurable (fun p : ℝ × ℝ × mmg1EpochStepSpace ↦
      mmg1TaggedSojournFromDelay p.1 p.2.1 lamBg p.2.2 i) :=
  (measurable_mmg1TaggedSojournFromDelay_prod i).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd)))

/-- Measurability of `v ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i`. -/
theorem measurable_mmg1TaggedSojournFromDelay (d₀ lam lamBg : ℝ) (i : ℕ) :
    Measurable (fun v : mmg1EpochStepSpace ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i) :=
  (measurable_mmg1TaggedSojournFromDelay_prod i).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-! ### 3. Centered Empirical Averages of Tagged Sojourn Times -/

/-- Centered empirical average over `n` tagged observations started from `w₁`. -/
def mmg1TaggedCenteredEmpiricalFromWait (μH : Measure ℝ) (w₁ Λ p : ℝ) (g : ℝ → ℝ) (n : ℕ)
    (v : mmg1EpochStepSpace) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
    (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g)

/-- Unapplied characterization of `mmg1TaggedCenteredEmpiricalFromWait`. -/
theorem mmg1TaggedCenteredEmpiricalFromWait_def (μH : Measure ℝ) (w₁ Λ p : ℝ) (g : ℝ → ℝ)
    (n : ℕ) :
    mmg1TaggedCenteredEmpiricalFromWait μH w₁ Λ p g n = fun v ↦ (1 / (n : ℝ)) *
      ∑ i ∈ Finset.range n,
        (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Pointwise evaluation of `mmg1TaggedCenteredEmpiricalFromWait`. -/
theorem mmg1TaggedCenteredEmpiricalFromWait_apply (μH : Measure ℝ) (w₁ Λ p : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (v : mmg1EpochStepSpace) :
    mmg1TaggedCenteredEmpiricalFromWait μH w₁ Λ p g n v = (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g) := by rfl

/-- Centered empirical average over `n` tagged observations started from `D₀ = d₀`. -/
def mmg1TaggedCenteredEmpiricalFromDelay (μH : Measure ℝ) (d₀ lam lamBg : ℝ) (g : ℝ → ℝ)
    (n : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
    (g (mmg1TaggedSojournFromDelay d₀ lam lamBg v i) -
      mg1StationarySojournMean μH (lam + lamBg) g)

/-- Unapplied characterization of `mmg1TaggedCenteredEmpiricalFromDelay`. -/
theorem mmg1TaggedCenteredEmpiricalFromDelay_def (μH : Measure ℝ) (d₀ lam lamBg : ℝ)
    (g : ℝ → ℝ) (n : ℕ) :
    mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg g n = fun v ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (g (mmg1TaggedSojournFromDelay d₀ lam lamBg v i) -
        mg1StationarySojournMean μH (lam + lamBg) g) := by rfl

/-- Pointwise evaluation of `mmg1TaggedCenteredEmpiricalFromDelay`. -/
theorem mmg1TaggedCenteredEmpiricalFromDelay_apply (μH : Measure ℝ) (d₀ lam lamBg : ℝ)
    (g : ℝ → ℝ) (n : ℕ) (v : mmg1EpochStepSpace) :
    mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg g n v =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (g (mmg1TaggedSojournFromDelay d₀ lam lamBg v i) -
        mg1StationarySojournMean μH (lam + lamBg) g) := by rfl

/-- Reduction of delay-started tagged centered empirical average to wait-started average. -/
theorem mmg1TaggedCenteredEmpiricalFromDelay_eq_fromWait (μH : Measure ℝ) (d₀ lam lamBg : ℝ)
    (g : ℝ → ℝ) (n : ℕ) (v : mmg1EpochStepSpace) :
    mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg g n v =
      mmg1TaggedCenteredEmpiricalFromWait μH (max 0 (d₀ - (v.1 0).2 / (lam + lamBg)))
        (lam + lamBg) (mmg1TagProb lam lamBg) g n
        (fun j ↦ v.1 (j + 1), fun j ↦ v.2 (j + 1)) := by
  simp only [mmg1TaggedCenteredEmpiricalFromDelay_apply,
    mmg1TaggedCenteredEmpiricalFromWait_apply, mmg1TaggedSojournFromDelay_eq_fromWait]

/-! ### 4. Product Strong-Markov Filtration, Shift, and Tagged Cycle Structure -/

/-- Natural coordinate filtration on the mark space `ℕ → ℝ` generated by `b j` for `j < m`. -/
def markPrefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq m := blockSigma (fun j (b : ℕ → ℝ) ↦ b j) (Finset.range m : Set ℕ)
  mono' _ _ hle := blockSigma_mono (Finset.coe_subset.mpr (Finset.range_mono hle))
  le' _ := blockSigma_le _ fun j _ ↦ measurable_pi_apply j

/-- Product coordinate filtration on `mmg1EpochStepSpace`. -/
def taggedPrefixFiltration : Filtration ℕ (inferInstance : MeasurableSpace mmg1EpochStepSpace)
    where
  seq m := (prefixFiltration m).prod (markPrefixFiltration m)
  mono' _ _ hle := prod_mono_sigma (prefixFiltration.mono hle) (markPrefixFiltration.mono hle)
  le' m := prod_mono_sigma (prefixFiltration.le m) (markPrefixFiltration.le m)

/-- `WithTop ℕ`-valued $k$-th positive zero-hitting regeneration time on `mmg1EpochStepSpace`. -/
def taggedRegenTop (w₁ Λ : ℝ) (k : ℕ) (v : mmg1EpochStepSpace) : WithTop ℕ :=
  mg1RegenTop w₁ Λ k v.1

/-- Pointwise evaluation of `taggedRegenTop`. -/
theorem taggedRegenTop_apply (w₁ Λ : ℝ) (k : ℕ) (v : mmg1EpochStepSpace) :
    taggedRegenTop w₁ Λ k v = mg1RegenTop w₁ Λ k v.1 := by rfl

/-- Stopping-time property of `taggedRegenTop w₁ Λ k` with respect to `taggedPrefixFiltration`. -/
theorem isStoppingTime_taggedRegenTop (w₁ Λ : ℝ) (k : ℕ) :
    IsStoppingTime taggedPrefixFiltration (taggedRegenTop w₁ Λ k) := fun m ↦
  (@measurable_fst _ _ (prefixFiltration m) (markPrefixFiltration m))
    (isStoppingTime_mg1RegenTop w₁ Λ k m)

/-- Monotonicity of `taggedRegenTop w₁ Λ k` in `k`. -/
theorem taggedRegenTop_mono (w₁ Λ : ℝ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (v : mmg1EpochStepSpace) :
    taggedRegenTop w₁ Λ k₁ v ≤ taggedRegenTop w₁ Λ k₂ v :=
  mg1RegenTop_mono w₁ Λ hle v.1

private lemma measurable_mg1RegenNat_local (w₁ Λ : ℝ) (k : ℕ) : Measurable (mg1RegenNat w₁ Λ k)
    := by
  rw [mg1RegenNat_def]
  exact (measurable_lindleyRegenTime measurable_pi_apply k).comp (measurable_mg1WaitPath w₁ Λ)

private lemma mg1RegenNat_eq_of_top_eq {w₁ Λ : ℝ} {k m : ℕ} {u : mg1EpochStepSpace}
    (hm : mg1RegenTop w₁ Λ k u = (m : WithTop ℕ)) : mg1RegenNat w₁ Λ k u = m := by
  rw [mg1RegenNat_apply, lindleyRegenTime_def, ← mg1RegenTop_apply, hm]; rfl

/-- Almost-sure finiteness of all regeneration epochs `taggedRegenTop w₁ Λ k`. -/
theorem ae_taggedRegenTop_ne_top {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) :
    ∀ᵐ v ∂mmg1BaseLaw μH, ∀ k : ℕ, taggedRegenTop w₁ Λ k v ≠ ⊤ := by
  let S : Set mg1EpochStepSpace := {u | ∀ k : ℕ, mg1RegenTop w₁ Λ k u ≠ ⊤}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ k : ℕ, {u | mg1RegenTop w₁ Λ k u ≠ ⊤} by ext u; simp [S]]
    exact MeasurableSet.iInter fun k ↦ by
      rw [mg1RegenTop_def]
      exact ((measurable_lindleyRegenTimeWithTop measurable_pi_apply k).comp
        (measurable_mg1WaitPath w₁ Λ)) (measurableSet_singleton (⊤ : WithTop ℕ)).compl
  rw [ae_iff]; change (mmg1BaseLaw μH) (Prod.fst ⁻¹' Sᶜ) = 0
  rw [(measurePreserving_fst_mmg1BaseLaw μH).measure_preimage hS.compl.nullMeasurableSet]
  exact ae_iff.mp (ae_mg1RegenTop_ne_top hsupp hH w₁ hΛ hrho)

/-- Pathwise joint shift to the $k$-th regeneration epoch `mg1RegenNat w₁ Λ k v.1`. -/
def taggedShiftAtRegen (w₁ Λ : ℝ) (k : ℕ) (v : mmg1EpochStepSpace) : mmg1EpochStepSpace :=
  (shiftAtRegen w₁ Λ k v.1, fun j ↦ v.2 (mg1RegenNat w₁ Λ k v.1 + j))

/-- Pointwise evaluation of `taggedShiftAtRegen`. -/
@[simp] theorem taggedShiftAtRegen_apply (w₁ Λ : ℝ) (k : ℕ) (v : mmg1EpochStepSpace) :
    taggedShiftAtRegen w₁ Λ k v =
      (shiftAtRegen w₁ Λ k v.1, fun j ↦ v.2 (mg1RegenNat w₁ Λ k v.1 + j)) := by rfl

private lemma measurable_taggedShiftAtRegen (w₁ Λ : ℝ) (k : ℕ) :
    Measurable (taggedShiftAtRegen w₁ Λ k) := by
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  have hreg : Measurable (fun v : mmg1EpochStepSpace ↦ mg1RegenNat w₁ Λ k v.1) :=
    (measurable_mg1RegenNat_local w₁ Λ k).comp measurable_fst
  have h1 : Measurable (fun v : mmg1EpochStepSpace ↦ shiftAtRegen w₁ Λ k v.1) := by
    simp_rw [shiftAtRegen_def]
    exact measurable_pi_iff.mpr fun j ↦
      (measurable_from_prod_countable_right
        (f := fun p : ℕ × mg1EpochStepSpace ↦ p.2 (p.1 + j))
        fun m ↦ measurable_pi_apply (m + j)).comp (hreg.prodMk measurable_fst)
  have h2 : Measurable (fun v : mmg1EpochStepSpace ↦ fun j ↦ v.2 (mg1RegenNat w₁ Λ k v.1 + j)) :=
    measurable_pi_iff.mpr fun j ↦
      (measurable_from_prod_countable_right
        (f := fun p : ℕ × (ℕ → ℝ) ↦ p.2 (p.1 + j))
        fun m ↦ measurable_pi_apply (m + j)).comp (hreg.prodMk measurable_snd)
  exact h1.prodMk h2

/-- Measurability of `{v | taggedRegenTop w₁ Λ k v = (m : WithTop ℕ)}` in
`taggedPrefixFiltration m`. -/
theorem measurableSet_taggedRegenTop_eq (w₁ Λ : ℝ) (k m : ℕ) :
    MeasurableSet[taggedPrefixFiltration m]
      {v : mmg1EpochStepSpace | taggedRegenTop w₁ Λ k v = (m : WithTop ℕ)} := by
  have hst := isStoppingTime_taggedRegenTop w₁ Λ k
  cases m with
  | zero =>
    have hempty : {v : mmg1EpochStepSpace | taggedRegenTop w₁ Λ k v = (0 : WithTop ℕ)} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [taggedRegenTop_apply, mg1RegenTop_apply, lindleyRegenTimeWithTop_def]
      cases successiveVisit (fun n (y : ℕ → ℝ) ↦ y (n + 1)) 0 k (mg1WaitPath w₁ Λ v.1) <;> simp
    exact hempty ▸ @MeasurableSet.empty _ (taggedPrefixFiltration 0)
  | succ m =>
    have hdiff : {v : mmg1EpochStepSpace | taggedRegenTop w₁ Λ k v = ((m + 1 : ℕ) : WithTop ℕ)} =
        {v | taggedRegenTop w₁ Λ k v ≤ ((m + 1 : ℕ) : WithTop ℕ)} \
          {v | taggedRegenTop w₁ Λ k v ≤ (m : WithTop ℕ)} := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      cases taggedRegenTop w₁ Λ k v with
      | top => simp [top_le_iff, eq_comm, WithTop.add_eq_top]
      | coe r => simp only [ENat.some_eq_natCast, Nat.cast_inj, Nat.cast_le]; omega
    exact hdiff ▸ (hst (m + 1)).diff (taggedPrefixFiltration.mono (Nat.le_succ m) _ (hst m))

private lemma measure_inter_preimage_taggedShiftAtRegen {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (k : ℕ) {A : Set mmg1EpochStepSpace}
    (hA : MeasurableSet[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace] A)
    {B : Set mmg1EpochStepSpace} (hB : MeasurableSet B) :
    mmg1BaseLaw μH (A ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B) =
      mmg1BaseLaw μH A * mmg1BaseLaw μH B := by
  let P := mmg1BaseLaw μH; let σ := taggedRegenTop w₁ Λ k
  have hfin := (ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho).mono fun v hv ↦ hv k
  let E (m : ℕ) : Set mmg1EpochStepSpace := A ∩ {v | σ v = (m : WithTop ℕ)}
  have hE_pref (m : ℕ) : MeasurableSet[taggedPrefixFiltration m] (E m) := by
    have hle := (((isStoppingTime_taggedRegenTop w₁ Λ k).measurableSet (s := A)).mp hA).2 m
    rw [show E m = (A ∩ {v | σ v ≤ (m : WithTop ℕ)}) ∩ {v | σ v = (m : WithTop ℕ)} from
      Set.ext fun v ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩]
    exact hle.inter (measurableSet_taggedRegenTop_eq w₁ Λ k m)
  have hE_meas (m : ℕ) : MeasurableSet (E m) := taggedPrefixFiltration.le m _ (hE_pref m)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (WithTop.coe_injective (h1.2.symm.trans h2.2))
  have hterm (m : ℕ) : P (E m ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B) = P (E m) * P B := by
    let θm := (fun v : mmg1EpochStepSpace ↦ (shift (ℝ × ℝ) v.1, shift ℝ v.2))^[m]
    have hθm (v : mmg1EpochStepSpace) : θm v = ((shift (ℝ × ℝ))^[m] v.1, (shift ℝ)^[m] v.2) := by
      induction m generalizing v with
      | zero => rfl
      | succ n ih => simp only [θm, Function.iterate_succ_apply]; exact ih _
    have hset_eq : E m ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B = E m ∩ θm ⁻¹' B := by
      ext v; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      refine and_congr_right fun ⟨_, hvm⟩ ↦ ?_
      have hnat := mg1RegenNat_eq_of_top_eq hvm
      rw [show taggedShiftAtRegen w₁ Λ k v = θm v by
        rw [hθm]; exact Prod.ext
          (funext fun j ↦ by simp [shiftAtRegen_apply, shift_iterate_apply, hnat, add_comm])
          (funext fun j ↦ by simp [shift_iterate_apply, hnat, add_comm])]
    let m₁' := blockSigma (fun j (u : mg1EpochStepSpace) ↦ u j) (Set.Ici m)
    let m₂' := blockSigma (fun j (b : ℕ → ℝ) ↦ b j) (Set.Ici m)
    let _ : MeasurableSpace mg1EpochStepSpace := MeasurableSpace.pi
    let _ : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.pi
    have h1 : @Measurable mg1EpochStepSpace mg1EpochStepSpace m₁' MeasurableSpace.pi
        (shift (ℝ × ℝ))^[m] :=
      (@measurable_pi_iff mg1EpochStepSpace ℕ (fun _ ↦ ℝ × ℝ) m₁' (fun _ ↦ inferInstance)
        (shift (ℝ × ℝ))^[m]).mpr fun j ↦ by
        simpa [shift_iterate_apply] using
          measurable_blockSigma_of_mem (Z := fun i (u : mg1EpochStepSpace) ↦ u i)
            (S := Set.Ici m) (show j + m ∈ Set.Ici m by simp)
    have h2 : @Measurable (ℕ → ℝ) (ℕ → ℝ) m₂' MeasurableSpace.pi (shift ℝ)^[m] :=
      (@measurable_pi_iff (ℕ → ℝ) ℕ (fun _ ↦ ℝ) m₂' (fun _ ↦ inferInstance)
        (shift ℝ)^[m]).mpr fun j ↦ by
        simpa [shift_iterate_apply] using
          measurable_blockSigma_of_mem (Z := fun i (b : ℕ → ℝ) ↦ b i)
            (S := Set.Ici m) (show j + m ∈ Set.Ici m by simp)
    have hθm_suff : @Measurable mmg1EpochStepSpace mmg1EpochStepSpace (m₁'.prod m₂')
        (@Prod.instMeasurableSpace mg1EpochStepSpace (ℕ → ℝ) MeasurableSpace.pi
          MeasurableSpace.pi) θm := by
      rw [show θm = fun v ↦ ((shift (ℝ × ℝ))^[m] v.1, (shift ℝ)^[m] v.2) from funext hθm]
      exact (h1.comp (@measurable_fst _ _ m₁' m₂')).prodMk
        (h2.comp (@measurable_snd _ _ m₁' m₂'))
    have hdisj : Disjoint (Finset.range m : Set ℕ) (Set.Ici m) :=
      Set.disjoint_left.mpr fun j h1 h2 ↦
      by have := Finset.mem_range.mp (Finset.mem_coe.mp h1); have := Set.mem_Ici.mp h2; omega
    have hind : Indep (taggedPrefixFiltration m) (m₁'.prod m₂') P := by
      have hind1 : Indep (prefixFiltration m) m₁' (mg1BaseLaw μH) := by
        have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
        rw [prefixFiltration_apply]
        exact indep_blockSigma_of_disjoint
          (by rw [mg1BaseLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
          measurable_pi_apply hdisj
      have hind2 : Indep (markPrefixFiltration m) m₂' mmg1MarkLaw :=
        indep_blockSigma_of_disjoint
          (by rw [mmg1MarkLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
          measurable_pi_apply hdisj
      dsimp only [P]
      rw [mmg1BaseLaw_def]
      exact indep_prod_sigma (prefixFiltration.le m)
        (blockSigma_le _ fun j _ ↦ measurable_pi_apply j)
        (markPrefixFiltration.le m) (blockSigma_le _ fun j _ ↦ measurable_pi_apply j)
        hind1 hind2
    rw [hset_eq, (hind.indepSet_of_measurableSet (hE_pref m) (hθm_suff hB)).measure_inter_eq_mul,
      ((measurePreserving_shift_mmg1BaseLaw μH).iterate m).measure_preimage hB.nullMeasurableSet]
  have hA_ae : (⋃ m : ℕ, E m : Set mmg1EpochStepSpace) =ᵐ[P] A := by
    filter_upwards [hfin] with v hv
    simp only [E, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ by
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hv
      exact ⟨m, h1, hm.symm⟩⟩
  have hAB_ae : (⋃ m : ℕ, E m ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B) =ᵐ[P]
      (A ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B) := by
    filter_upwards [hA_ae] with v hv; simp only [Set.mem_iUnion, Set.mem_inter_iff] at hv ⊢
    exact ⟨fun ⟨m, hm, hB'⟩ ↦ ⟨hv.mp ⟨m, hm⟩, hB'⟩,
      fun ⟨hA', hB'⟩ ↦ let ⟨m, hm⟩ := hv.mpr hA'; ⟨m, hm, hB'⟩⟩
  change P (A ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B) = P A * P B
  rw [← measure_congr hAB_ae,
    measure_iUnion (fun _ _ hne ↦ (hE_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun m ↦ (hE_meas m).inter ((measurable_taggedShiftAtRegen w₁ Λ k) hB)),
    ← measure_congr hA_ae, measure_iUnion hE_disj hE_meas]
  simp_rw [hterm, ENNReal.tsum_mul_right]

/-- Measure preservation of `taggedShiftAtRegen w₁ Λ k` under `mmg1BaseLaw μH`. -/
theorem measurePreserving_taggedShiftAtRegen {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (k : ℕ) :
    MeasurePreserving (taggedShiftAtRegen w₁ Λ k) (mmg1BaseLaw μH) (mmg1BaseLaw μH) := by
  refine ⟨measurable_taggedShiftAtRegen w₁ Λ k, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply (measurable_taggedShiftAtRegen w₁ Λ k) hB]
  simpa [Set.univ_inter, measure_univ, one_mul] using
    measure_inter_preimage_taggedShiftAtRegen hsupp hH w₁ hΛ hrho k
      (@MeasurableSet.univ _ (isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace) hB

/-- Strong Markov independence between stopped-$\sigma$-algebra functional `Y` and
`ψ ∘ taggedShiftAtRegen w₁ Λ k`. -/
theorem indepFun_stopped_comp_taggedShiftAtRegen {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) (w₁ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (k : ℕ)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {Y : mmg1EpochStepSpace → α}
    (hY : Measurable[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace] Y)
    {ψ : mmg1EpochStepSpace → β} (hψ : Measurable ψ) :
    IndepFun Y (ψ ∘ taggedShiftAtRegen w₁ Λ k) (mmg1BaseLaw μH) := by
  rw [IndepFun_iff]; rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
  have hmp := measurePreserving_taggedShiftAtRegen hsupp hH w₁ hΛ hrho k
  change mmg1BaseLaw μH (Y ⁻¹' s₁ ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' (ψ ⁻¹' s₂)) =
    mmg1BaseLaw μH (Y ⁻¹' s₁) * mmg1BaseLaw μH (taggedShiftAtRegen w₁ Λ k ⁻¹' (ψ ⁻¹' s₂))
  rw [measure_inter_preimage_taggedShiftAtRegen hsupp hH w₁ hΛ hrho k (hY hs₁) (hψ hs₂),
    hmp.measure_preimage (hψ hs₂).nullMeasurableSet]

/-- Number of tagged packets (`v.2 m < p`) in regeneration cycle `r`. -/
def mmg1CycleTagCount (w₁ Λ p : ℝ) : ℕ → mmg1EpochStepSpace → ℕ
  | 0, v => Finset.card ((Finset.range (mg1RegenNat w₁ Λ 0 v.1)).filter fun m ↦ v.2 m < p)
  | k + 1, v => Finset.card ((Finset.Ico (mg1RegenNat w₁ Λ k v.1)
      (mg1RegenNat w₁ Λ (k + 1) v.1)).filter fun m ↦ v.2 m < p)

/-- Evaluation of `mmg1CycleTagCount` at cycle index `0`. -/
@[simp] theorem mmg1CycleTagCount_zero (w₁ Λ p : ℝ) (v : mmg1EpochStepSpace) :
    mmg1CycleTagCount w₁ Λ p 0 v =
      Finset.card ((Finset.range (mg1RegenNat w₁ Λ 0 v.1)).filter fun m ↦ v.2 m < p) := by rfl

/-- Evaluation of `mmg1CycleTagCount` at successor cycle index `k + 1`. -/
@[simp] theorem mmg1CycleTagCount_succ (w₁ Λ p : ℝ) (k : ℕ) (v : mmg1EpochStepSpace) :
    mmg1CycleTagCount w₁ Λ p (k + 1) v = Finset.card ((Finset.Ico (mg1RegenNat w₁ Λ k v.1)
      (mg1RegenNat w₁ Λ (k + 1) v.1)).filter fun m ↦ v.2 m < p) := by rfl

/-- Tagged centered sojourn sum over regeneration cycle `r`. -/
def mmg1CycleSum (μH : Measure ℝ) (w₁ Λ p : ℝ) (g : ℝ → ℝ) : ℕ → mmg1EpochStepSpace → ℝ
  | 0, v => ∑ m ∈ Finset.range (mg1RegenNat w₁ Λ 0 v.1),
      if v.2 m < p then g (mg1SojournFromWait w₁ Λ v.1 m) - mg1StationarySojournMean μH Λ g else 0
  | k + 1, v => ∑ m ∈ Finset.Ico (mg1RegenNat w₁ Λ k v.1) (mg1RegenNat w₁ Λ (k + 1) v.1),
      if v.2 m < p then g (mg1SojournFromWait w₁ Λ v.1 m) - mg1StationarySojournMean μH Λ g else 0

/-- Evaluation of `mmg1CycleSum` at cycle index `0`. -/
@[simp] theorem mmg1CycleSum_zero (μH : Measure ℝ) (w₁ Λ p : ℝ) (g : ℝ → ℝ)
    (v : mmg1EpochStepSpace) :
    mmg1CycleSum μH w₁ Λ p g 0 v = ∑ m ∈ Finset.range (mg1RegenNat w₁ Λ 0 v.1),
      if v.2 m < p then g (mg1SojournFromWait w₁ Λ v.1 m) - mg1StationarySojournMean μH Λ g
      else 0 := by rfl

/-- Evaluation of `mmg1CycleSum` at successor cycle index `k + 1`. -/
@[simp] theorem mmg1CycleSum_succ (μH : Measure ℝ) (w₁ Λ p : ℝ) (g : ℝ → ℝ) (k : ℕ)
    (v : mmg1EpochStepSpace) :
    mmg1CycleSum μH w₁ Λ p g (k + 1) v =
      ∑ m ∈ Finset.Ico (mg1RegenNat w₁ Λ k v.1) (mg1RegenNat w₁ Λ (k + 1) v.1),
        if v.2 m < p then g (mg1SojournFromWait w₁ Λ v.1 m) - mg1StationarySojournMean μH Λ g
        else 0 := by rfl

private lemma measurable_finset_sum_comm {α β : Type*} [AddCommMonoid β]
    (m : MeasurableSpace α) [MeasurableSpace β] (hadd : Measurable (fun p : β × β ↦ p.1 + p.2))
    (s : Finset ℕ) {f : ℕ → α → β} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@measurable_const β α _ m 0]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hadd.comp ((hf a (Finset.mem_insert_self a s)).prodMk
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Measurability of `v ↦ v.1 j` wrt `taggedPrefixFiltration m` when `j < m`. -/
theorem measurable_coord1_tagged {j m : ℕ} (hjm : j < m) :
    Measurable[taggedPrefixFiltration m] (fun v : mmg1EpochStepSpace ↦ v.1 j) := by
  have h1 : Measurable[prefixFiltration m] (fun u : mg1EpochStepSpace ↦ u j) := by
    rw [prefixFiltration_apply]
    exact measurable_blockSigma_of_mem (Z := fun i (u : mg1EpochStepSpace) ↦ u i)
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hjm))
  exact h1.comp (@measurable_fst _ _ (prefixFiltration m) (markPrefixFiltration m))

/-- Measurability of `v ↦ v.2 j` wrt `taggedPrefixFiltration m` when `j < m`. -/
theorem measurable_coord2_tagged {j m : ℕ} (hjm : j < m) :
    Measurable[taggedPrefixFiltration m] (fun v : mmg1EpochStepSpace ↦ v.2 j) :=
  (measurable_blockSigma_of_mem (Z := fun i (b : ℕ → ℝ) ↦ b i)
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hjm))).comp
    (@measurable_snd _ _ (prefixFiltration m) (markPrefixFiltration m))

/-- The supremum of `taggedPrefixFiltration m` is the product σ-algebra on `mmg1EpochStepSpace`. -/
theorem iSup_taggedPrefixFiltration_eq :
    ⨆ m : ℕ, taggedPrefixFiltration m = (inferInstance : MeasurableSpace mmg1EpochStepSpace) :=
  le_antisymm (iSup_le fun m ↦ taggedPrefixFiltration.le m) (sup_le
    ((@measurable_pi_iff _ _ _ (⨆ m : ℕ, taggedPrefixFiltration m) _ _ |>.mpr fun j' ↦
      (measurable_coord1_tagged (Nat.lt_succ_self j')).mono
        (le_iSup taggedPrefixFiltration (j' + 1)) le_rfl).comap_le)
    ((@measurable_pi_iff _ _ _ (⨆ m : ℕ, taggedPrefixFiltration m) _ _ |>.mpr fun j' ↦
      (measurable_coord2_tagged (Nat.lt_succ_self j')).mono
        (le_iSup taggedPrefixFiltration (j' + 1)) le_rfl).comap_le))

/-- Measurability of `{v | v.2 i < p}` wrt `taggedPrefixFiltration m` when `i < m`. -/
theorem measurableSet_lt_coord2_tagged (p : ℝ) {i m : ℕ} (him : i < m) :
    MeasurableSet[taggedPrefixFiltration m] {v : mmg1EpochStepSpace | v.2 i < p} :=
  measurableSet_lt (mδ := taggedPrefixFiltration m)
    (measurable_coord2_tagged him) (measurable_const (mβ := taggedPrefixFiltration m))

private lemma measurable_mg1Sojourn_tagged (w₁ Λ : ℝ) {j m : ℕ} (hjm : j < m) :
    Measurable[taggedPrefixFiltration m]
      (fun v : mmg1EpochStepSpace ↦ mg1SojournFromWait w₁ Λ v.1 j) := by
  have hc0 : Measurable[taggedPrefixFiltration m] (fun _ : mmg1EpochStepSpace ↦ (0 : ℝ)) :=
    measurable_const (mβ := taggedPrefixFiltration m)
  have hWait : ∀ i ≤ j, Measurable[taggedPrefixFiltration m]
      (fun v : mmg1EpochStepSpace ↦ mg1WaitFromWait w₁ Λ v.1 i) := fun i hij ↦ by
    induction i with
    | zero =>
      simp_rw [mg1WaitFromWait_zero]
      exact measurable_const (mβ := taggedPrefixFiltration m)
    | succ i ih =>
      simp_rw [mg1WaitFromWait_succ]
      have hu := measurable_coord1_tagged ((Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hij).trans hjm)
      exact hc0.max (((ih (Nat.le_of_succ_le hij)).add
        (hc0.max (measurable_fst.comp hu))).sub ((hc0.max (measurable_snd.comp hu)).div_const Λ))
  simp_rw [mg1SojournFromWait_apply]
  exact (hWait j le_rfl).add (hc0.max (measurable_fst.comp (measurable_coord1_tagged hjm)))

private lemma measurable_cycleWindowSum_stopped {β : Type*} [AddCommMonoid β]
    [MeasurableSpace β] (hadd : Measurable (fun p : β × β ↦ p.1 + p.2))
    (w₁ Λ : ℝ) {f : ℕ → mmg1EpochStepSpace → β}
    (hf : ∀ {i m : ℕ}, i < m → Measurable[taggedPrefixFiltration m] (f i))
    {j k : ℕ} (hjk : j ≤ k) :
    Measurable[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace]
      (fun v : mmg1EpochStepSpace ↦
        ∑ i ∈ Finset.Ico (if j = 0 then 0 else mg1RegenNat w₁ Λ (j - 1) v.1)
          (mg1RegenNat w₁ Λ j v.1), f i v) := by
  let a0 (v : mmg1EpochStepSpace) : ℕ := if j = 0 then 0 else mg1RegenNat w₁ Λ (j - 1) v.1
  let G (v : mmg1EpochStepSpace) : β :=
    ∑ i ∈ Finset.Ico (a0 v) (mg1RegenNat w₁ Λ j v.1), f i v
  change Measurable[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace] G
  intro E hE; rw [(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSet]
  have hiSup : ⨆ m : ℕ, taggedPrefixFiltration m =
      (inferInstance : MeasurableSpace mmg1EpochStepSpace) :=
    le_antisymm (iSup_le fun m ↦ taggedPrefixFiltration.le m) (sup_le
      ((@measurable_pi_iff _ _ _ (⨆ m : ℕ, taggedPrefixFiltration m) _ _ |>.mpr fun j' ↦
        (measurable_coord1_tagged (Nat.lt_succ_self j')).mono
          (le_iSup taggedPrefixFiltration (j' + 1)) le_rfl).comap_le)
      ((@measurable_pi_iff _ _ _ (⨆ m : ℕ, taggedPrefixFiltration m) _ _ |>.mpr fun j' ↦
        (measurable_coord2_tagged (Nat.lt_succ_self j')).mono
          (le_iSup taggedPrefixFiltration (j' + 1)) le_rfl).comap_le))
  have ha0_meas : Measurable a0 := by
    cases j with
    | zero => simp [a0]
    | succ j' =>
      simp only [a0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (measurable_mg1RegenNat_local w₁ Λ j').comp measurable_fst
  have hG_amb : Measurable G := by
    let _ : DiscreteMeasurableSpace (ℕ × ℕ) := inferInstance
    have hst : Measurable (fun p : (ℕ × ℕ) × mmg1EpochStepSpace ↦
        ∑ i ∈ Finset.Ico p.1.1 p.1.2, f i p.2) :=
      measurable_from_prod_countable_right
        (f := fun p : (ℕ × ℕ) × mmg1EpochStepSpace ↦ ∑ i ∈ Finset.Ico p.1.1 p.1.2, f i p.2)
        fun ab ↦ measurable_finset_sum_comm inferInstance hadd (Finset.Ico ab.1 ab.2) fun i _ ↦
          (hf (Nat.lt_succ_self i)).mono (taggedPrefixFiltration.le (i + 1)) le_rfl
    exact hst.comp ((ha0_meas.prodMk
      ((measurable_mg1RegenNat_local w₁ Λ j).comp measurable_fst)).prodMk measurable_id)
  refine ⟨by rw [hiSup]; exact hG_amb hE, fun m ↦ ?_⟩
  suffices heq : G ⁻¹' E ∩ {v | taggedRegenTop w₁ Λ k v ≤ WithTop.some m} =
      ⋃ a ≤ m, ⋃ b ≤ m, ({v | (if j = 0 then (0 : WithTop ℕ)
          else taggedRegenTop w₁ Λ (j - 1) v) = (a : WithTop ℕ) ∧
          taggedRegenTop w₁ Λ j v = (b : WithTop ℕ) ∧
          taggedRegenTop w₁ Λ k v ≤ WithTop.some m} ∩
        {v | (∑ i ∈ Finset.Ico a b, f i v) ∈ E}) by
    change MeasurableSet[taggedPrefixFiltration m] _; rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun a ha ↦
      MeasurableSet.biUnion (Set.to_countable _) fun b hb ↦ ?_
    have hm1 : MeasurableSet[taggedPrefixFiltration m] {v | (if j = 0 then (0 : WithTop ℕ)
        else taggedRegenTop w₁ Λ (j - 1) v) = (a : WithTop ℕ)} := by
      cases j with
      | zero => by_cases ha0 : a = 0 <;> simp [ha0]
      | succ j' =>
        simpa using taggedPrefixFiltration.mono ha _ (measurableSet_taggedRegenTop_eq w₁ Λ j' a)
    exact (hm1.inter ((taggedPrefixFiltration.mono hb _
      (measurableSet_taggedRegenTop_eq w₁ Λ j b)).inter
      (isStoppingTime_taggedRegenTop w₁ Λ k m))).inter
      ((measurable_finset_sum_comm (taggedPrefixFiltration m) hadd (Finset.Ico a b) fun i hi ↦
        hf ((Finset.mem_Ico.mp hi).2.trans_le hb)) hE)
  ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
    exists_prop]
  constructor
  · rintro ⟨hvE, hSk⟩
    have hSk' : taggedRegenTop w₁ Λ k v ≤ (m : WithTop ℕ) := by
      simpa only [ENat.some_eq_natCast] using hSk
    have hSj := (taggedRegenTop_mono w₁ Λ hjk v).trans hSk'
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hSj)
    have hSb := mg1RegenNat_eq_of_top_eq hb.symm
    cases j with
    | zero => refine ⟨0, Nat.zero_le m, b, WithTop.coe_le_coe.mp (hb ▸ hSj), ⟨rfl, hb.symm, hSk⟩,
        by simpa [G, a0, hSb] using hvE⟩
    | succ j' =>
      have hSj' := (taggedRegenTop_mono w₁ Λ (Nat.le_succ j') v).trans hSj
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hSj')
      refine ⟨a, WithTop.coe_le_coe.mp (ha ▸ hSj'), b, WithTop.coe_le_coe.mp (hb ▸ hSj),
        ⟨by simpa using ha.symm, hb.symm, hSk⟩,
        by simpa [G, a0, mg1RegenNat_eq_of_top_eq ha.symm, hSb] using hvE⟩
  · rintro ⟨a, _, b, _, ⟨ha, hb, hSk⟩, hsum⟩
    refine ⟨?_, hSk⟩; have hSb := mg1RegenNat_eq_of_top_eq hb
    cases j with
    | zero =>
      obtain rfl : a = 0 := WithTop.coe_injective (by simpa using ha.symm)
      simpa [G, a0, hSb] using hsum
    | succ j' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ha
      simpa [G, a0, mg1RegenNat_eq_of_top_eq ha, hSb] using hsum

/-- Measurability of `mmg1CycleTagCount w₁ Λ p j` wrt the stopped $\sigma$-algebra of
`taggedRegenTop w₁ Λ k` whenever `j ≤ k`. -/
theorem measurable_mmg1CycleTagCount_stopped (w₁ Λ p : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace]
      (mmg1CycleTagCount w₁ Λ p j) := by
  classical
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  let f (i : ℕ) (v : mmg1EpochStepSpace) : ℕ := if v.2 i < p then 1 else 0
  have hf {i m : ℕ} (him : i < m) : Measurable[taggedPrefixFiltration m] (f i) :=
    Measurable.ite (m := taggedPrefixFiltration m)
      (measurableSet_lt_coord2_tagged p him)
      (measurable_const (mβ := taggedPrefixFiltration m))
      (measurable_const (mβ := taggedPrefixFiltration m))
  rw [show mmg1CycleTagCount w₁ Λ p j = fun v ↦
      ∑ i ∈ Finset.Ico (if j = 0 then 0 else mg1RegenNat w₁ Λ (j - 1) v.1)
        (mg1RegenNat w₁ Λ j v.1), f i v from
    funext fun v ↦ by
      cases j <;> simp only [mmg1CycleTagCount_zero, mmg1CycleTagCount_succ,
        ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        Nat.Ico_zero_eq_range, Finset.card_filter, f]]
  exact measurable_cycleWindowSum_stopped Measurable.of_discrete w₁ Λ hf hjk

/-- Measurability of `mmg1CycleTagCount w₁ Λ p r`. -/
theorem measurable_mmg1CycleTagCount (w₁ Λ p : ℝ) (r : ℕ) :
    Measurable (mmg1CycleTagCount w₁ Λ p r) :=
  (measurable_mmg1CycleTagCount_stopped w₁ Λ p le_rfl).mono
    (isStoppingTime_taggedRegenTop w₁ Λ r).measurableSpace_le le_rfl

/-- Measurability of `mmg1CycleSum μH w₁ Λ p g j` wrt the stopped $\sigma$-algebra of
`taggedRegenTop w₁ Λ k` whenever `j ≤ k`. -/
theorem measurable_mmg1CycleSum_stopped (μH : Measure ℝ) (w₁ Λ p : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace]
      (mmg1CycleSum μH w₁ Λ p g j) := by
  classical
  let f (i : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
    if v.2 i < p then g (mg1SojournFromWait w₁ Λ v.1 i) - mg1StationarySojournMean μH Λ g else 0
  have hf {i m : ℕ} (him : i < m) : Measurable[taggedPrefixFiltration m] (f i) :=
    Measurable.ite (m := taggedPrefixFiltration m)
      (measurableSet_lt_coord2_tagged p him)
      ((hg.comp (measurable_mg1Sojourn_tagged w₁ Λ him)).sub
        (measurable_const (mβ := taggedPrefixFiltration m)))
      (measurable_const (mβ := taggedPrefixFiltration m))
  rw [show mmg1CycleSum μH w₁ Λ p g j = fun v ↦
      ∑ i ∈ Finset.Ico (if j = 0 then 0 else mg1RegenNat w₁ Λ (j - 1) v.1)
        (mg1RegenNat w₁ Λ j v.1), f i v from
    funext fun v ↦ by
      cases j <;> simp only [mmg1CycleSum_zero, mmg1CycleSum_succ, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        Nat.Ico_zero_eq_range, f]]
  exact measurable_cycleWindowSum_stopped measurable_add w₁ Λ hf hjk

/-- Measurability of `mmg1CycleSum μH w₁ Λ p g r` for measurable `g`. -/
theorem measurable_mmg1CycleSum (μH : Measure ℝ) (w₁ Λ p : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (r : ℕ) : Measurable (mmg1CycleSum μH w₁ Λ p g r) :=
  (measurable_mmg1CycleSum_stopped μH w₁ Λ p hg le_rfl).mono
    (isStoppingTime_taggedRegenTop w₁ Λ r).measurableSpace_le le_rfl

/-- Tagged cycle-sum envelope bound `|mmg1CycleSum μH w₁ Λ p g r v| ≤ mg1CycleLen w₁ Λ r v.1`. -/
theorem abs_mmg1CycleSum_le_len {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {w₁ : ℝ} (hw₁ : 0 ≤ w₁) {Λ : ℝ} (hΛ : 0 < Λ) (p : ℝ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1)
    (r : ℕ) (v : mmg1EpochStepSpace) :
    |mmg1CycleSum μH w₁ Λ p g r v| ≤ (mg1CycleLen w₁ Λ r v.1 : ℝ) := by
  have hmean := (mg1StationarySojournMean_mem_Icc hsupp hΛ hg_meas hg_mem).2
  have hterm (m : ℕ) : |if v.2 m < p then
      g (mg1SojournFromWait w₁ Λ v.1 m) - mg1StationarySojournMean μH Λ g else 0| ≤ 1 := by
    split_ifs
    · have hgm := hg_mem _ (mg1SojournFromWait_nonneg hw₁ Λ v.1 m)
      exact abs_le.mpr ⟨by linarith [hgm.1, hmean.2], by linarith [hgm.2, hmean.1]⟩
    · simp
  cases r with
  | zero => exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ hterm m)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        mg1CycleLen_apply, lindleyCycleLen_zero, mg1RegenNat_apply])
  | succ k => exact ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ hterm m)).trans_eq (by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        mg1CycleLen_apply, lindleyCycleLen_succ, mg1RegenNat_apply])

private lemma mg1Sojourn_shiftAtRegen_local {w₁ Λ : ℝ} {k : ℕ} {u : mg1EpochStepSpace}
    (hfin : mg1RegenTop w₁ Λ k u ≠ ⊤) (i : ℕ) :
    mg1SojournFromWait w₁ Λ u (mg1RegenNat w₁ Λ k u + i) =
      mg1SojournFromWait 0 Λ (shiftAtRegen w₁ Λ k u) i := by
  have hw : mg1WaitFromWait w₁ Λ u (mg1RegenNat w₁ Λ k u + i) =
      mg1WaitFromWait 0 Λ (shiftAtRegen w₁ Λ k u) i := by
    induction i with
    | zero => simpa using mg1WaitFromWait_at_regen_eq_zero hfin
    | succ i ih =>
      rw [Nat.add_succ, mg1WaitFromWait_succ, ih, mg1WaitFromWait_succ, shiftAtRegen_apply]
  simp only [mg1SojournFromWait_apply, hw, shiftAtRegen_apply]

/-- Shifted tagged cycle-count and cycle-sum identities: cycle `k + 1` of path `v` coincides with
zero-started cycle `0` of `taggedShiftAtRegen w₁ Λ k v`. -/
theorem mmg1Cycle_succ_eq_taggedShiftAtRegen (μH : Measure ℝ) {w₁ Λ : ℝ} (p : ℝ)
    (g : ℝ → ℝ) (k : ℕ) {v : mmg1EpochStepSpace}
    (hfin : ∀ r : ℕ, taggedRegenTop w₁ Λ r v ≠ ⊤) :
    mmg1CycleTagCount w₁ Λ p (k + 1) v =
        mmg1CycleTagCount 0 Λ p 0 (taggedShiftAtRegen w₁ Λ k v) ∧
      mmg1CycleSum μH w₁ Λ p g (k + 1) v =
        mmg1CycleSum μH 0 Λ p g 0 (taggedShiftAtRegen w₁ Λ k v) := by
  have hS0 : mg1RegenNat 0 Λ 0 (shiftAtRegen w₁ Λ k v.1) =
      mg1RegenNat w₁ Λ (k + 1) v.1 - mg1RegenNat w₁ Λ k v.1 := by
    have h1 := (mg1Cycle_succ_eq_shiftAtRegen μH g k hfin).1
    simpa only [mg1CycleLen_apply, lindleyCycleLen_succ, lindleyCycleLen_zero,
      mg1RegenNat_apply] using h1.symm
  refine ⟨?_, ?_⟩
  · simp only [mmg1CycleTagCount_succ, mmg1CycleTagCount_zero, taggedShiftAtRegen_apply, hS0,
      Finset.card_filter]
    rw [Finset.sum_Ico_eq_sum_range]
  · simp only [mmg1CycleSum_succ, mmg1CycleSum_zero, taggedShiftAtRegen_apply, hS0]
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mg1Sojourn_shiftAtRegen_local (hfin k) i]

/-- Zero mean of an ordinary zero-started tagged centered regeneration cycle. -/
theorem integral_mmg1CycleSum_zero_eq_zero {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) (p : ℝ) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1) :
    ∫ v, mmg1CycleSum μH 0 Λ p g 0 v ∂(mmg1BaseLaw μH) = 0 := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) := isProbabilityMeasure_mg1IncrementLaw hΛ
  have hH : Integrable id μH := hH2.integrable one_le_two
  have hcyc_meas : Measurable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ)) :=
    continuous_of_discreteTopology.measurable.comp
      (measurable_lindleyCycleLen measurable_pi_apply 0)
  have hN_int : Integrable (fun u : mg1EpochStepSpace ↦ (mg1CycleLen 0 Λ 0 u : ℝ))
      (mg1BaseLaw μH) := by
    have h1 := integrable_lindleyCycleLen_dirac_zero
      (integrable_id_mg1IncrementLaw hΛ hH) (integral_id_mg1IncrementLaw_neg hΛ hH hrho)
    rw [← (hasLaw_mg1WaitFromWait_markovChainLaw hsupp 0 hΛ).map_eq,
      integrable_map_measure hcyc_meas.aestronglyMeasurable
        (measurable_mg1WaitPath 0 Λ).aemeasurable] at h1
    simpa only [Function.comp_def, ← mg1CycleLen_apply] using h1
  have hN_meas : Measurable (fun u : mg1EpochStepSpace ↦ (mg1CycleLen 0 Λ 0 u : ℝ)) :=
    continuous_of_discreteTopology.measurable.comp (measurable_mg1CycleLen 0 Λ 0)
  have hN_prod_int : Integrable (fun v : mmg1EpochStepSpace ↦ (mg1CycleLen 0 Λ 0 v.1 : ℝ))
      (mmg1BaseLaw μH) := by
    rw [← (measurePreserving_fst_mmg1BaseLaw μH).map_eq,
      integrable_map_measure hN_meas.aestronglyMeasurable measurable_fst.aemeasurable] at hN_int
    exact hN_int
  have hC_int : Integrable (mmg1CycleSum μH 0 Λ p g 0) (mmg1BaseLaw μH) :=
    hN_prod_int.mono' (measurable_mmg1CycleSum μH 0 Λ p hg_meas 0).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs]; exact abs_mmg1CycleSum_le_len hsupp le_rfl hΛ p hg_meas hg_mem 0 v)
  have hmean := (mg1StationarySojournMean_mem_Icc hsupp hΛ hg_meas hg_mem).2
  let q : ℝ := unitUniformMeasure.real (Set.Iio p)
  have hinner (u : mg1EpochStepSpace) :
      ∫ b : ℕ → ℝ, mmg1CycleSum μH 0 Λ p g 0 (u, b) ∂mmg1MarkLaw =
        q * mg1CycleSum μH 0 Λ g 0 u := by
    simp only [mmg1CycleSum_zero, mg1CycleSum_zero]
    rw [integral_finsetSum _ fun m _ ↦ (integrable_const (1 : ℝ)).mono' (Measurable.ite
      (measurableSet_lt (measurable_pi_apply m) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable (Eventually.of_forall fun b ↦ by
        rw [Real.norm_eq_abs]; split_ifs
        · have hgm := hg_mem _ (mg1SojournFromWait_nonneg le_rfl Λ u m)
          exact abs_le.mpr ⟨by linarith [hgm.1, hmean.2], by linarith [hgm.2, hmean.1]⟩
        · simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let c := g (mg1SojournFromWait 0 Λ u m) - mg1StationarySojournMean μH Λ g
    have hev : mmg1MarkLaw.map (fun b : ℕ → ℝ ↦ b m) = unitUniformMeasure := by
      rw [mmg1MarkLaw_def]; exact (measurePreserving_eval_infinitePi _ m).map_eq
    have hmap_eq : ∫ b : ℕ → ℝ, (if b m < p then c else 0) ∂mmg1MarkLaw =
        ∫ x : ℝ, (Set.Iio p).indicator (fun _ ↦ c) x ∂unitUniformMeasure := by
      rw [← hev, integral_map (measurable_pi_apply m).aemeasurable
        (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
      simp [Set.indicator, Set.mem_Iio]
    rw [hmap_eq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
  rw [mmg1BaseLaw_def, integral_prod _ hC_int]; simp_rw [hinner]
  rw [integral_const_mul, integral_mg1CycleSum_zero_eq_zero hsupp hH2 hΛ hrho hg_meas hg_mem,
    mul_zero]

private lemma mmg1MarkLaw_prod_ge_not_lt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m k : ℕ) :
    mmg1MarkLaw (⋂ j ∈ Finset.Ico m (m + k), {b : ℕ → ℝ | b j ∈ (Set.Iio q)ᶜ}) =
      (ENNReal.ofReal (1 - q)) ^ k := by
  have hind : iIndepFun (fun i (b : ℕ → ℝ) ↦ b i) mmg1MarkLaw := by
    rw [mmg1MarkLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hcompl : unitUniformMeasure (Set.Iio q)ᶜ = ENNReal.ofReal (1 - q) := by
    rw [prob_compl_eq_one_sub measurableSet_Iio, unitUniformMeasure_Iio hq0 hq1,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq0]
  rw [hind.meas_biInter (S := Finset.Ico m (m + k))
    (s := fun j ↦ {b : ℕ → ℝ | b j ∈ (Set.Iio q)ᶜ})
    fun j _ ↦ ⟨(Set.Iio q)ᶜ, measurableSet_Iio.compl, rfl⟩]
  have hfac (j : ℕ) :
      mmg1MarkLaw {b : ℕ → ℝ | b j ∈ (Set.Iio q)ᶜ} = ENNReal.ofReal (1 - q) := by
    have hev : mmg1MarkLaw.map (fun b : ℕ → ℝ ↦ b j) = unitUniformMeasure := by
      rw [mmg1MarkLaw_def]; exact (measurePreserving_eval_infinitePi _ j).map_eq
    change mmg1MarkLaw ((fun b : ℕ → ℝ ↦ b j) ⁻¹' (Set.Iio q)ᶜ) = _
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Iio.compl, hev, hcompl]
  simp only [hfac, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma mmg1BaseLaw_forall_ge_not_lt_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m k : ℕ) :
    mmg1BaseLaw μH {v : mmg1EpochStepSpace | ∀ m' ≥ m, ¬ (v.2 m' < q)} ≤
      (ENNReal.ofReal (1 - q)) ^ k := by
  let B : Set (ℕ → ℝ) := ⋂ j ∈ Finset.Ico m (m + k), {b : ℕ → ℝ | b j ∈ (Set.Iio q)ᶜ}
  have hB_meas : MeasurableSet B := Finset.measurableSet_biInter _ fun j _ ↦
    (measurable_pi_apply j) measurableSet_Iio.compl
  calc mmg1BaseLaw μH {v : mmg1EpochStepSpace | ∀ m' ≥ m, ¬ (v.2 m' < q)}
      ≤ mmg1BaseLaw μH (Prod.snd ⁻¹' B) := measure_mono fun v hv ↦ by
        simp only [B, Set.mem_preimage, Set.mem_iInter, Finset.mem_Ico, Set.mem_compl_iff,
          Set.mem_Iio, Set.mem_ofPred_eq]
        exact fun j hj ↦ hv j hj.1
    _ = mmg1MarkLaw B := (measurePreserving_snd_mmg1BaseLaw μH).measure_preimage
        hB_meas.nullMeasurableSet
    _ = (ENNReal.ofReal (1 - q)) ^ k := mmg1MarkLaw_prod_ge_not_lt hq0 hq1 m k

/-- Almost surely under `mmg1BaseLaw μH`, infinitely many arrival indices have `v.2 m < p`
whenever `0 < p`. -/
theorem ae_infinite_tagged_marks {μH : Measure ℝ} [IsProbabilityMeasure μH]
    {p : ℝ} (hp : 0 < p) :
    ∀ᵐ v ∂mmg1BaseLaw μH, Set.Infinite {m : ℕ | v.2 m < p} := by
  let q : ℝ := min p 1
  have hq0 : 0 < q := lt_min hp zero_lt_one
  suffices hae_all : ∀ m : ℕ, ∀ᵐ v ∂mmg1BaseLaw μH, ∃ m' ≥ m, v.2 m' < q by
    filter_upwards [ae_all_iff.mpr hae_all] with v hv
    refine Set.Infinite.mono (s := {m : ℕ | v.2 m < q})
      (fun m (hm : v.2 m < q) ↦ hm.trans_le (min_le_left p 1)) fun hfin ↦ ?_
    obtain ⟨m, hm⟩ := Set.Finite.bddAbove hfin; obtain ⟨m', hm'ge, hm'lt⟩ := hv (m + 1)
    have := hm hm'lt; omega
  intro m
  suffices hA0 : mmg1BaseLaw μH {v : mmg1EpochStepSpace | ∀ m' ≥ m, ¬ (v.2 m' < q)} = 0 by
    rw [ae_iff]
    convert hA0 using 2
    ext v
    simp
  have hlt1 : ENNReal.ofReal (1 - q) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  exact le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1)
    (mmg1BaseLaw_forall_ge_not_lt_le hq0.le (min_le_right p 1) m))

end Papers.arxiv_2610_13142
