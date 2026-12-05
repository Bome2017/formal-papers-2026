module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Farnia, Mohammad Jalali, Azim
   Ospanov, "Exposing Diversity Bias in Deep Generative Models: Statistical Origins and
   Correction of Diversity Error", arXiv:2602.14682 (v1), https://arxiv.org/abs/2602.14682v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2602_14682.Preliminaries
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Downward Bias of Plug-In Shannon Entropy and Monotonicity of Expected Log-Vendi

Formalizes Section 5 and Appendix A.1 of Farnia, Jalali, and Ospanov (`arXiv:2602.14682v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. The plug-in empirical distribution $\widehat{P}_n$ of $n$ i.i.d.\ samples from a finite
   distribution $P$, unbiasedness $\mathbb{E}[\widehat{P}_n(a)] = P(a)$, the downward bias
   inequality $\mathbb{E}[H(\widehat{P}_n)] \le H(P)$ via concavity of Shannon entropy, and
   the uniform entropy identity $H(\mathrm{Unif}(\{1,\ldots,r\})) = \log r$.
2. Measurability and integrability of the sample log-Vendi score $H(n^{-1} K)$, together with
   Proposition 1: monotone non-decrease of expected log-Vendi
   $m \le n \implies \mathbb{E}[H(\widehat{C}_m)] \le \mathbb{E}[H(\widehat{C}_n)]$
   via leave-one-out subset averaging and concavity of von Neumann entropy.
-/

namespace Papers.arxiv_2602_14682

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix

/-! ### Classical Downward Bias of Plug-In Shannon Entropy -/

section PluginShannonBias

/-- Empirical relative frequency `n⁻¹ * #{i : x i = a}` of symbol `a` in sample `x`. -/
@[expose] def empiricalFreq {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℝ :=
  ((Finset.univ.filter fun i => x i = a).card : ℝ) / n

/-- Defining formula for `empiricalFreq`. -/
theorem empiricalFreq_def {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    empiricalFreq x a = ((Finset.univ.filter fun i => x i = a).card : ℝ) / n := rfl

/-- Pointwise evaluation of `empiricalFreq`. -/
@[simp] theorem empiricalFreq_apply {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α)
    (a : α) : empiricalFreq x a = ((Finset.univ.filter fun i => x i = a).card : ℝ) / n := rfl

/-- Empirical relative frequencies are always nonnegative. -/
theorem empiricalFreq_nonneg {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) :
    0 ≤ empiricalFreq x a := by
  rw [empiricalFreq_apply]; positivity

private theorem sum_empiricalFreq_image_eq_one {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (x : Fin n → α) :
    ∑ a ∈ Finset.univ.image x, empiricalFreq x a = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [empiricalFreq_apply, ← Finset.sum_div]
  have hcard :
      ∑ a ∈ Finset.univ.image x, (Finset.univ.filter fun i : Fin n => x i = a).card = n := by
    rw [← Finset.card_biUnion (fun a _ b _ hab =>
      Finset.disjoint_filter.2 fun i _ hia hib => hab (hia.symm.trans hib))]
    have huniv : (Finset.univ.image x).biUnion
        (fun a => Finset.univ.filter fun i : Fin n => x i = a) = Finset.univ := by
      ext i; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hcast : ((∑ a ∈ Finset.univ.image x,
      (Finset.univ.filter fun i : Fin n => x i = a).card : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hcard
  rw [Nat.cast_sum] at hcast
  rw [hcast, div_self hn0]

private theorem empiricalFreq_eq_zero_of_not_mem_image {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) {a : α} (ha : a ∉ Finset.univ.image x) : empiricalFreq x a = 0 := by
  have hemp : (Finset.univ.filter fun i : Fin n => x i = a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hia
    exact ha (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hia⟩)
  simp [empiricalFreq_apply, hemp]

/-- The plug-in empirical probability mass function `P̂_n` formed by `n` samples `x : Fin n → α`. -/
@[expose] def empiricalPMF {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) :
    PMF α :=
  PMF.ofFinset (fun a => ENNReal.ofReal (empiricalFreq x a)) (Finset.univ.image x)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => empiricalFreq_nonneg x a),
        sum_empiricalFreq_image_eq_one hn x, ENNReal.ofReal_one])
    (fun a ha => by rw [empiricalFreq_eq_zero_of_not_mem_image x ha, ENNReal.ofReal_zero])

/-- Defining formula for `empiricalPMF`. -/
theorem empiricalPMF_def {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) :
    empiricalPMF hn x =
      PMF.ofFinset (fun a => ENNReal.ofReal (empiricalFreq x a)) (Finset.univ.image x)
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => empiricalFreq_nonneg x a),
            sum_empiricalFreq_image_eq_one hn x, ENNReal.ofReal_one])
        (fun a ha => by rw [empiricalFreq_eq_zero_of_not_mem_image x ha, ENNReal.ofReal_zero]) :=
  rfl

/-- Pointwise evaluation of `empiricalPMF`. -/
@[simp] theorem empiricalPMF_apply {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → α) (a : α) : empiricalPMF hn x a = ENNReal.ofReal (empiricalFreq x a) :=
  PMF.ofFinset_apply _ _ a

/-- Real-valued pointwise mass `(empiricalPMF hn x a).toReal` equals `empiricalFreq x a`. -/
theorem toReal_empiricalPMF_apply {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → α) (a : α) : (empiricalPMF hn x a).toReal = empiricalFreq x a := by
  rw [empiricalPMF_apply, ENNReal.toReal_ofReal (empiricalFreq_nonneg x a)]

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h : (∑' a : α, p a).toReal = 1 := by rw [p.tsum_coe]; simp
  rwa [tsum_fintype, ENNReal.toReal_sum fun a _ => p.apply_ne_top a] at h

private theorem sum_prod_toReal_eq_one {α : Type*} [Fintype α] (n : ℕ) (p : PMF α) :
    ∑ x : Fin n → α, ∏ i : Fin n, (p (x i)).toReal = 1 := by
  rw [← Fintype.prod_sum (f := fun _ y => (p y).toReal)]
  simp [pmf_sum_toReal_eq_one]

private theorem sum_prod_mul_empiricalFreq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (p : PMF α) (a : α) :
    ∑ x : Fin n → α, (∏ i : Fin n, (p (x i)).toReal) * empiricalFreq x a = (p a).toReal := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcard_sum : ∀ x : Fin n → α,
      ((Finset.univ.filter fun i : Fin n => x i = a).card : ℝ) =
        ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := fun x => by
    simp [Finset.sum_boole]
  simp_rw [empiricalFreq_apply, div_eq_inv_mul, hcard_sum, mul_left_comm _ (n : ℝ)⁻¹,
    ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ x : Fin n → α, (∏ j : Fin n, (p (x j)).toReal) * if x i = a then (1 : ℝ) else 0) =
        (p a).toReal := fun i => by
    let g : Fin n → α → ℝ := fun j y =>
      if j = i then (if y = a then (p a).toReal else 0) else (p y).toReal
    have hterm : ∀ x : Fin n → α,
        (∏ j : Fin n, (p (x j)).toReal) * (if x i = a then (1 : ℝ) else 0) =
          ∏ j : Fin n, g j (x j) := fun x => by
      by_cases hxi : x i = a
      · simp only [hxi, ↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [g, hxi]
        · simp [g, hji]
      · simp only [hxi, ↓reduceIte, mul_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hxi])
    simp_rw [hterm]
    rw [← Fintype.prod_sum (f := g)]
    have hprod : ∏ j : Fin n, ∑ y : α, g j y = ∑ y : α, g i y := by
      refine Finset.prod_eq_single i (fun j _ hji => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
      simp only [g, hji, ↓reduceIte]
      exact pmf_sum_toReal_eq_one p
    rw [hprod]
    simp only [g, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  simp_rw [← Finset.mul_sum, hcoord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

private theorem pi_pmf_toMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (p : PMF α) (x : Fin n → α) :
    (MeasureTheory.Measure.pi fun _ : Fin n => p.toMeasure).real {x} =
      ∏ i : Fin n, (p (x i)).toReal := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton]
  simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact ENNReal.toReal_prod Finset.univ (fun i => p (x i))

/-- **Unbiasedness of empirical frequencies**: under `n` i.i.d. draws from `p`, the expected
empirical frequency of `a` equals `p(a)`. -/
theorem expected_empiricalFreq {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (hn : 1 ≤ n) (p : PMF α) (a : α) :
    ∫ x, empiricalFreq x a ∂(MeasureTheory.Measure.pi fun _ : Fin n => p.toMeasure) =
      (p a).toReal := by
  have _ : Fintype α := Fintype.ofFinite α
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp_rw [pi_pmf_toMeasure_real_singleton, smul_eq_mul]
  exact sum_prod_mul_empiricalFreq hn p a

private theorem pmf_eq_of_toReal_eq {α : Type*} {p q : PMF α}
    (h : ∀ a : α, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top a), ← ENNReal.ofReal_toReal (q.apply_ne_top a), h a]

private theorem sum_mul_pmfShannonEntropyReal_le {ι α : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℝ≥0) (q : ι → PMF α) (m : PMF α)
    (hw : ∑ i ∈ s, w i = 1)
    (hm : ∀ a : α, (m a).toReal = ∑ i ∈ s, (w i : ℝ) * (q i a).toReal) :
    ∑ i ∈ s, (w i : ℝ) * InformationTheory.pmfShannonEntropyReal (q i) ≤
      InformationTheory.pmfShannonEntropyReal m := by
  classical
  induction s using Finset.induction_on generalizing w m with
  | empty => simp at hw
  | @insert i₀ s' hi₀ ih =>
    rw [Finset.sum_insert hi₀] at hw
    by_cases hW0 : ∑ i ∈ s', w i = 0
    · have hw_zero : ∀ i ∈ s', w i = 0 := (Finset.sum_eq_zero_iff).1 hW0
      have hwi₀ : w i₀ = 1 := by simpa [hW0] using hw
      have hmeq : m = q i₀ := pmf_eq_of_toReal_eq fun a => by
        rw [hm a, Finset.sum_insert hi₀, hwi₀, NNReal.coe_one, one_mul]
        have hs0 : ∑ i ∈ s', (w i : ℝ) * (q i a).toReal = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [hw_zero i hi]
        linarith
      rw [Finset.sum_insert hi₀, hwi₀, NNReal.coe_one, one_mul, hmeq]
      have hs0 : ∑ i ∈ s', (w i : ℝ) * InformationTheory.pmfShannonEntropyReal (q i) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hw_zero i hi]
      linarith
    · set W : ℝ≥0 := ∑ i ∈ s', w i
      have hW_pos : 0 < W := pos_iff_ne_zero.2 hW0
      have hW_real_pos : (0 : ℝ) < (W : ℝ) := hW_pos
      let w' : ι → ℝ≥0 := fun i => w i / W
      have hw'_sum : ∑ i ∈ s', w' i = 1 := by
        simp only [w', div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hW0
      have hm'_sum : ∑ a : α, ENNReal.ofReal (∑ i ∈ s', (w' i : ℝ) * (q i a).toReal) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun i _ => mul_nonneg (w' i).coe_nonneg ENNReal.toReal_nonneg)]
        have hswap : ∑ a : α, ∑ i ∈ s', (w' i : ℝ) * (q i a).toReal = 1 := by
          rw [Finset.sum_comm]
          have hq1 : ∀ i : ι, ∑ a : α, (w' i : ℝ) * (q i a).toReal = (w' i : ℝ) := fun i => by
            rw [← Finset.mul_sum, pmf_sum_toReal_eq_one (q i), mul_one]
          simp_rw [hq1]
          exact_mod_cast hw'_sum
        rw [hswap, ENNReal.ofReal_one]
      let m' : PMF α := PMF.ofFintype
        (fun a => ENNReal.ofReal (∑ i ∈ s', (w' i : ℝ) * (q i a).toReal)) hm'_sum
      have hm'_toReal : ∀ a : α, (m' a).toReal = ∑ i ∈ s', (w' i : ℝ) * (q i a).toReal :=
        fun a => by
          rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
            (Finset.sum_nonneg fun i _ => mul_nonneg (w' i).coe_nonneg ENNReal.toReal_nonneg)]
      have hih := ih w' m' hw'_sum hm'_toReal
      have hmix : (q i₀).mix hw m' = m := pmf_eq_of_toReal_eq fun a => by
        rw [PMF.mix_apply,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((q i₀).apply_ne_top a))
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (m'.apply_ne_top a)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
          hm'_toReal a, hm a, Finset.sum_insert hi₀, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w', NNReal.coe_div, ← mul_assoc, mul_div_cancel₀ _ hW_real_pos.ne']
      have hconc := InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hw (q i₀) m'
      rw [hmix] at hconc
      have hscaled : ∑ i ∈ s', (w i : ℝ) * InformationTheory.pmfShannonEntropyReal (q i) ≤
          (W : ℝ) * InformationTheory.pmfShannonEntropyReal m' := by
        have hmul := mul_le_mul_of_nonneg_left hih hW_real_pos.le
        rw [Finset.mul_sum] at hmul
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) hmul
        simp only [w', NNReal.coe_div, ← mul_assoc, mul_div_cancel₀ _ hW_real_pos.ne', le_rfl]
      rw [Finset.sum_insert hi₀]
      linarith

/-- **Downward bias of plug-in Shannon entropy (`eq:plugin_entropy_bias`)**: for `n ≥ 1` i.i.d.
samples from a discrete distribution `p` on a finite alphabet `α`, the expected plug-in Shannon
entropy satisfies `𝔼[H(P̂_n)] ≤ H(p)`. -/
theorem plugin_shannon_entropy_downward_bias {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (hn : 1 ≤ n) (p : PMF α) :
    ∫ x, InformationTheory.pmfShannonEntropyReal (empiricalPMF hn x)
        ∂(MeasureTheory.Measure.pi fun _ : Fin n => p.toMeasure) ≤
      InformationTheory.pmfShannonEntropyReal p := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp_rw [pi_pmf_toMeasure_real_singleton, smul_eq_mul]
  let w : (Fin n → α) → ℝ≥0 := fun x =>
    ⟨∏ i : Fin n, (p (x i)).toReal, Finset.prod_nonneg fun i _ => ENNReal.toReal_nonneg⟩
  have hw : ∑ x : Fin n → α, w x = 1 := by
    ext
    push_cast
    exact sum_prod_toReal_eq_one n p
  have hm : ∀ a : α, (p a).toReal =
      ∑ x : Fin n → α, (w x : ℝ) * (empiricalPMF hn x a).toReal := fun a => by
    simp only [w, toReal_empiricalPMF_apply]
    exact (sum_prod_mul_empiricalFreq hn p a).symm
  exact sum_mul_pmfShannonEntropyReal_le Finset.univ w (empiricalPMF hn) p hw hm

/-- **Uniform discrete entropy formula (Experiment 1)**: the Shannon entropy of the uniform
distribution on `{1, ..., r}` (`r ≥ 1`) equals `log r`. -/
theorem uniform_fin_shannonEntropyReal {r : ℕ} (hr : 1 ≤ r) :
    @InformationTheory.pmfShannonEntropyReal (Fin r) _
      (@PMF.uniformFintype (Fin r) _ ⟨⟨0, by omega⟩⟩) = Real.log r := by
  have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  simpa [Fintype.card_fin] using
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin r))).2 rfl

end PluginShannonBias

/-! ### Proposition 1: Monotone Increase of Expected Log-Vendi -/

section MonotoneLogVendi

/-- Expected logarithmic Vendi score `𝔼_{X_{1:n} ∼ μ^{⊗ n}}[H(n⁻¹ K)]`. -/
@[expose] def expectedSampleLogVendi {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (k : X → X → ℝ) (n : ℕ) : ℝ :=
  ∫ x, sampleLogVendi k x ∂(MeasureTheory.Measure.pi fun _ : Fin n => μ)

/-- Defining formula for `expectedSampleLogVendi`. -/
theorem expectedSampleLogVendi_def {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (k : X → X → ℝ) (n : ℕ) :
    expectedSampleLogVendi μ k n =
      ∫ x, sampleLogVendi k x ∂(MeasureTheory.Measure.pi fun _ : Fin n => μ) := rfl

private theorem measurable_normalizedKernelMatrix {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k)) (n : ℕ) :
    Measurable (normalizedKernelMatrix k : (Fin n → X) → Matrix (Fin n) (Fin n) ℝ) := by
  change Measurable fun (x : Fin n → X) (i j : Fin n) => normalizedKernelMatrix k x i j
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  have hpair : Measurable fun x : Fin n → X => (x i, x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hkij : Measurable fun x : Fin n → X => k (x i) (x j) := hmeas.comp hpair
  simpa [normalizedKernelMatrix_apply] using hkij.const_mul (n : ℝ)⁻¹

private theorem measurable_matrix_re_trace (n : ℕ) :
    Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => RCLike.re A.trace) := by
  change Measurable fun A : Matrix (Fin n) (Fin n) ℝ => ∑ i : Fin n, A i i
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_pi_apply i).comp (measurable_pi_apply i)

/-- Measurability of the sample log-Vendi score `x ↦ H(n⁻¹ K(x))` for a jointly measurable
kernel `k`. -/
theorem measurable_sampleLogVendi {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) (n : ℕ) :
    Measurable (sampleLogVendi k : (Fin n → X) → ℝ) := by
  have hcfc : Measurable
      (cfc Real.negMulLog : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    TauCeti.measurable_matrix_cfc Real.continuous_negMulLog
  have hcomp : Measurable fun x : Fin n → X =>
      RCLike.re (cfc Real.negMulLog (normalizedKernelMatrix k x)).trace :=
    (measurable_matrix_re_trace n).comp (hcfc.comp (measurable_normalizedKernelMatrix hmeas n))
  have heq : (sampleLogVendi k : (Fin n → X) → ℝ) = fun x : Fin n → X =>
      RCLike.re (cfc Real.negMulLog (normalizedKernelMatrix k x)).trace := by
    ext x
    rw [sampleLogVendi_def, Matrix.vonNeumannEntropy_def]
  rw [heq]
  exact hcomp

private theorem sampleLogVendi_zero_dim {X : Type*} (k : X → X → ℝ) (x : Fin 0 → X) :
    sampleLogVendi k x = 0 := by
  have h0 : normalizedKernelMatrix k x = 0 := by ext i; exact Fin.elim0 i
  rw [sampleLogVendi_def, h0, Matrix.vonNeumannEntropy_zero]

/-- Bochner integrability of `sampleLogVendi k` under `μ^{⊗ n}` for a normalized jointly
measurable kernel `k` and probability measure `μ`. -/
theorem integrable_sampleLogVendi {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] {k : X → X → ℝ} (hk : IsNormalizedPDKernel k)
    (hmeas : Measurable (Function.uncurry k)) (n : ℕ) :
    MeasureTheory.Integrable (sampleLogVendi k)
      (MeasureTheory.Measure.pi fun _ : Fin n => μ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine MeasureTheory.Integrable.of_bound
      (measurable_sampleLogVendi hmeas 0).aestronglyMeasurable
      0 (Filter.Eventually.of_forall fun x => ?_)
    simp [sampleLogVendi_zero_dim]
  · refine MeasureTheory.Integrable.of_bound
      (measurable_sampleLogVendi hmeas n).aestronglyMeasurable
      (Real.log n) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sampleLogVendi_nonneg hk x)]
    exact sampleLogVendi_le_log hk hn x

/-- Subset empirical kernel covariance `n⁻¹ • ∑ i ∈ s, φ(x_i) φ(x_i)ᵀ` for `s ⊆ Fin (n + 1)`. -/
@[expose] def subsetKernelCovariance {X : Type*} {d n : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin (n + 1) → X) (s : Finset (Fin (n + 1))) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i ∈ s, Matrix.vecMulVec (φ (x i)) (φ (x i))

/-- Defining formula for `subsetKernelCovariance`. -/
theorem subsetKernelCovariance_def {X : Type*} {d n : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin (n + 1) → X) (s : Finset (Fin (n + 1))) :
    subsetKernelCovariance φ x s =
      ((n : ℝ)⁻¹) • ∑ i ∈ s, Matrix.vecMulVec (φ (x i)) (φ (x i)) := rfl

/-- Entrywise evaluation of `subsetKernelCovariance`. -/
@[simp] theorem subsetKernelCovariance_apply {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin (n + 1) → X) (s : Finset (Fin (n + 1)))
    (r c : Fin d) :
    subsetKernelCovariance φ x s r c = (n : ℝ)⁻¹ * ∑ i ∈ s, φ (x i) r * φ (x i) c := by
  simp [subsetKernelCovariance_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

private theorem subsetKernelCovariance_posSemidef {X : Type*} {d n : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin (n + 1) → X) (s : Finset (Fin (n + 1))) :
    (subsetKernelCovariance φ x s).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext r c
    simp only [Matrix.conjTranspose_apply, star_trivial, subsetKernelCovariance_apply, mul_comm]
  · have hquad : star v ⬝ᵥ (subsetKernelCovariance φ x s).mulVec v =
        (n : ℝ)⁻¹ * ∑ i ∈ s, (∑ r : Fin d, v r * φ (x i) r) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, subsetKernelCovariance_apply]
      have h1 : ∀ r : Fin d,
          v r * ∑ c : Fin d, ((n : ℝ)⁻¹ * ∑ i ∈ s, φ (x i) r * φ (x i) c) * v c =
            (n : ℝ)⁻¹ * ∑ i ∈ s, ∑ c : Fin d, (v r * φ (x i) r) * (v c * φ (x i) c) :=
        fun r => by
          rw [Finset.mul_sum]
          have hring : ∀ c : Fin d,
              v r * (((n : ℝ)⁻¹ * ∑ i ∈ s, φ (x i) r * φ (x i) c) * v c) =
                (n : ℝ)⁻¹ * (v r * ((∑ i ∈ s, φ (x i) r * φ (x i) c) * v c)) := fun _ => by ring
          simp_rw [hring]
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, Finset.sum_mul]
    rw [hquad]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem card_powersetCard_filter_mem {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    (((Finset.univ : Finset (Fin (n + 1))).powersetCard n).filter fun s => i ∈ s).card = n := by
  let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard n
  let Q := (Finset.univ.erase i).powersetCard (n - 1)
  have hbij : (P.filter fun s => i ∈ s).card = Q.card := by
    refine Finset.card_bij (fun s _ => s.erase i) (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h => ?_)
      (fun t ht => ?_)
    · rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      refine ⟨fun j hj => ?_, ?_⟩
      · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1, Finset.mem_univ j⟩
      · rw [Finset.card_erase_of_mem hs.2, hs.1.2]
    · rw [Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, h]
    · rw [Finset.mem_powersetCard] at ht
      have hit : i ∉ t := fun hi => (Finset.mem_erase.1 (ht.1 hi)).1 rfl
      refine ⟨insert i t, ?_, Finset.erase_insert hit⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i t⟩
      rw [Finset.card_insert_of_notMem hit, ht.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hsub : n - (n - 1) = 1 := by omega
  rw [← Nat.choose_symm (by omega : n - 1 ≤ n), hsub, Nat.choose_one_right]

private theorem empiricalKernelCovariance_eq_avg_subset {X : Type*} {d n : ℕ} (hn : 1 ≤ n)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin (n + 1) → X) :
    empiricalKernelCovariance φ x =
      (((Nat.choose (n + 1) n : ℕ) : ℝ)⁻¹) •
        ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard n,
          subsetKernelCovariance φ x s := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsub1 : n + 1 - n = 1 := by omega
  have hchoose : Nat.choose (n + 1) n = n + 1 := by
    rw [← Nat.choose_symm (Nat.le_succ n), hsub1, Nat.choose_one_right]
  let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard n
  let Z : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun i => Matrix.vecMulVec (φ (x i)) (φ (x i))
  have hsum : ∑ s ∈ P, ∑ i ∈ s, Z i = (n : ℝ) • ∑ i : Fin (n + 1), Z i := by
    have hrewrite : ∀ s ∈ P, ∑ i ∈ s, Z i = ∑ i : Fin (n + 1), if i ∈ s then Z i else 0 :=
      fun s _ => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ i : Fin (n + 1),
        (∑ s ∈ P, if i ∈ s then Z i else 0) = (n : ℝ) • Z i := fun i => by
      rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_filter_mem hn i,
        ← Nat.cast_smul_eq_nsmul ℝ]
    simp_rw [hinner, ← Finset.smul_sum]
  rw [hchoose, Nat.cast_add, Nat.cast_one, empiricalKernelCovariance_eq_avg_vecMulVec]
  simp only [subsetKernelCovariance_def, ← Finset.smul_sum]
  rw [hsum, smul_smul, smul_smul, mul_assoc ((n + 1 : ℝ)⁻¹), inv_mul_cancel₀ hn0, mul_one]
  simp [Z]

private theorem subsetKernelCovariance_vonNeumannEntropy_eq {X : Type*} {d n : ℕ}
    {k : X → X → ℝ} {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ)
    (x : Fin (n + 1) → X) {s : Finset (Fin (n + 1))} (hs : s.card = n) :
    (subsetKernelCovariance φ x s).vonNeumannEntropy =
      sampleLogVendi k (fun j : Fin n => x ((s.orderEmbOfFin hs) j)) := by
  have heq : subsetKernelCovariance φ x s =
      empiricalKernelCovariance φ (fun j : Fin n => x ((s.orderEmbOfFin hs) j)) := by
    rw [subsetKernelCovariance_def, empiricalKernelCovariance_eq_avg_vecMulVec]
    congr 1
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs]
    rw [Finset.sum_map]
    rfl
  rw [heq, ← sampleLogVendi_eq_empiricalKernelCovariance hφ]

private theorem integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **One-step monotonicity of expected log-Vendi (`text/Z-proofs.tex` §A.1)**: for any
normalized jointly measurable PSD kernel `k` (including infinite-dimensional RKHS kernels) and
`n ≥ 1`, `𝔼[H(Ĉ_n)] ≤ 𝔼[H(Ĉ_{n+1})]`. -/
theorem expected_sampleLogVendi_le_succ {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hmeas : Measurable (Function.uncurry k)) {n : ℕ} (hn : 1 ≤ n) :
    expectedSampleLogVendi μ k n ≤ expectedSampleLogVendi μ k (n + 1) := by
  let P := (Finset.univ : Finset (Fin (n + 1))).powersetCard n
  have hsub1 : n + 1 - n = 1 := by omega
  have hPcard : P.card = n + 1 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← Nat.choose_symm (Nat.le_succ n), hsub1, Nat.choose_one_right]
  have hPpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let subEnt : Finset (Fin (n + 1)) → (Fin (n + 1) → X) → ℝ := fun s x =>
    if hs : s.card = n then sampleLogVendi k (fun j : Fin n => x ((s.orderEmbOfFin hs) j)) else 0
  have hpoint : ∀ x : Fin (n + 1) → X,
      ((n + 1 : ℝ)⁻¹) * ∑ s ∈ P, subEnt s x ≤ sampleLogVendi k x := fun x => by
    let kx : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => k (x i) (x j)
    let φx : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      gramSqrtFeature (sampleGramMatrix k x)
    have hφx : HasFeatureMap kx φx :=
      hasFeatureMap_gramSqrtFeature (sampleGramMatrix_posSemidef hk x)
    have hconc := Matrix.sum_mul_vonNeumannEntropy_le P
      (p := fun _ => ((P.card : ℝ)⁻¹))
      (ρ := fun s => subsetKernelCovariance φx id s)
      (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      (by
        rw [Finset.sum_const, nsmul_eq_mul, hPcard, Nat.cast_add, Nat.cast_one]
        exact mul_inv_cancel₀ hPpos.ne')
      (fun s _ => subsetKernelCovariance_posSemidef φx id s)
    have hcomb : ∑ s ∈ P, ((P.card : ℝ)⁻¹) • subsetKernelCovariance φx id s =
        empiricalKernelCovariance φx id := by
      rw [← Finset.smul_sum, empiricalKernelCovariance_eq_avg_subset hn φx id,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hkx_id : sampleLogVendi kx id = sampleLogVendi k x := rfl
    rw [hcomb, ← sampleLogVendi_eq_empiricalKernelCovariance hφx id, hkx_id] at hconc
    rw [hPcard, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum] at hconc
    have hsum_eq : ∑ s ∈ P, subEnt s x =
        ∑ s ∈ P, (subsetKernelCovariance φx id s).vonNeumannEntropy := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hscard : s.card = n := (Finset.mem_powersetCard.1 hs).2
      dsimp [subEnt]
      rw [dite_eq_left hscard, subsetKernelCovariance_vonNeumannEntropy_eq hφx id hscard]
      rfl
    rwa [← hsum_eq] at hconc
  let μn1 := MeasureTheory.Measure.pi fun _ : Fin (n + 1) => μ
  have hint_term : ∀ s ∈ P, MeasureTheory.Integrable (subEnt s) μn1 := fun s hs => by
    have hscard : s.card = n := (Finset.mem_powersetCard.1 hs).2
    have hrew : subEnt s =
        sampleLogVendi k ∘ fun x : Fin (n + 1) → X => fun j : Fin n =>
          x ((s.orderEmbOfFin hscard) j) := by
      ext x; simp [subEnt, hscard]
    rw [hrew]
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) => μ)
      (s.orderEmbOfFin hscard).toEmbedding
    exact hmp.integrable_comp_of_integrable (integrable_sampleLogVendi hk hmeas n)
  have hint_sum : MeasureTheory.Integrable
      (fun x : Fin (n + 1) → X => ((n + 1 : ℝ)⁻¹) * ∑ s ∈ P, subEnt s x) μn1 :=
    (integrable_sum_finset μn1 P _ hint_term).const_mul ((n + 1 : ℝ)⁻¹)
  have hint_rhs : MeasureTheory.Integrable (sampleLogVendi k) μn1 :=
    integrable_sampleLogVendi hk hmeas (n + 1)
  have hint_le := MeasureTheory.integral_mono hint_sum hint_rhs hpoint
  rw [MeasureTheory.integral_const_mul, integral_sum_finset μn1 P _ hint_term] at hint_le
  have heach : ∀ s ∈ P,
      (∫ x : Fin (n + 1) → X, subEnt s x ∂μn1) = expectedSampleLogVendi μ k n := fun s hs => by
    have hscard : s.card = n := (Finset.mem_powersetCard.1 hs).2
    have hrew : (fun x : Fin (n + 1) → X => subEnt s x) =
        fun x : Fin (n + 1) → X =>
          sampleLogVendi k (fun j : Fin n => x ((s.orderEmbOfFin hscard) j)) := by
      ext x; simp [subEnt, hscard]
    rw [hrew]
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (n + 1) => μ)
      (s.orderEmbOfFin hscard).toEmbedding
    rw [expectedSampleLogVendi_def, ← hmp.map_eq,
      MeasureTheory.integral_map hmp.measurable.aemeasurable
        (measurable_sampleLogVendi hmeas n).aestronglyMeasurable]
    rfl
  rw [Finset.sum_congr rfl heach, Finset.sum_const, hPcard, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hPpos.ne', one_mul] at hint_le
  exact hint_le

/-- For `n = 0`, `expectedSampleLogVendi μ k 0 = 0`. -/
theorem expectedSampleLogVendi_zero {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (k : X → X → ℝ) : expectedSampleLogVendi μ k 0 = 0 := by
  rw [expectedSampleLogVendi_def]
  simp [sampleLogVendi_zero_dim]

/-- Expected log-Vendi is always nonnegative for a normalized PSD kernel. -/
theorem expectedSampleLogVendi_nonneg {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (n : ℕ) :
    0 ≤ expectedSampleLogVendi μ k n := by
  rw [expectedSampleLogVendi_def]
  exact MeasureTheory.integral_nonneg fun x => sampleLogVendi_nonneg hk x

/-- **Proposition 1 (`prop:monotone_logvendi`)**: for i.i.d. samples from `μ` and any normalized
jointly measurable positive semidefinite kernel `k` (including infinite-dimensional RKHS kernels
such as the Gaussian RBF kernel), the expected log-Vendi score increases monotonically with sample
size: `m ≤ n → 𝔼[H(Ĉ_m)] ≤ 𝔼[H(Ĉ_n)]`. -/
theorem expected_sampleLogVendi_mono {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) (hmeas : Measurable (Function.uncurry k)) {m n : ℕ}
    (hmn : m ≤ n) :
    expectedSampleLogVendi μ k m ≤ expectedSampleLogVendi μ k n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [expectedSampleLogVendi_zero]
    exact expectedSampleLogVendi_nonneg hk n
  · induction hmn with
    | refl => exact le_rfl
    | @step j hmj ih =>
      have hj : 1 ≤ j := le_trans hm hmj
      exact ih.trans (expected_sampleLogVendi_le_succ hk hmeas hj)

/-- Specialization of Proposition 1 (`expected_sampleLogVendi_mono`) to the infinite-dimensional
Gaussian RBF kernel `gaussianRBFKernel σ` (`0 < σ`). -/
theorem expected_sampleLogVendi_gaussianRBFKernel_mono {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : MeasureTheory.Measure E} [MeasureTheory.IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0 < σ)
    {m n : ℕ} (hmn : m ≤ n) :
    expectedSampleLogVendi μ (gaussianRBFKernel σ) m ≤
      expectedSampleLogVendi μ (gaussianRBFKernel σ) n :=
  expected_sampleLogVendi_mono (isNormalizedPDKernel_gaussianRBFKernel hσ)
    (measurable_uncurry_gaussianRBFKernel σ) hmn

end MonotoneLogVendi

end

end

end Papers.arxiv_2602_14682
