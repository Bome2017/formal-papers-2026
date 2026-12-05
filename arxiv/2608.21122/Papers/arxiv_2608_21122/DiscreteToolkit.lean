module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteGram
public import Papers.arxiv_2608_21122.DiscreteSignal
public import TauCeti.Probability.Moments.SubGaussian.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Contrast Toolkit and Uniform Noise Bounds for LABS

This module formalizes the uniform sub-Gaussian noise concentration bounds of Supplement
Section S2.4 of Fryzlewicz (2026) and re-exports the window representation, two-sided
signal-strength law, exact discrete and continuum Gram identities, and two-sided separation
inequalities from `DiscreteSignal` and `DiscreteGram`.

## Main declarations

- `noiseGoodEvent`, `noiseGoodEvent_def`: simultaneous uniform event $E_n$ controlling all
  single-vector noise inner products $|\langle \varepsilon, \phi^b_{(s,e]} \rangle|$ and all
  normalized contrast-difference projections
  $|\langle \varepsilon, \phi^b_{(s,e]} - \phi^{b'}_{(s,e]} \rangle| /
    \|\phi^b_{(s,e]} - \phi^{b'}_{(s,e]}\|$
  over $0 \le s < e \le n$ and $b, b' \in B_{s,e}$.
- `measureReal_compl_noiseGoodEvent_le`: non-asymptotic union bound $\mathbb{P}(E_n^c) \le 4 / n$.
- `tendsto_prob_noiseGoodEvent`: asymptotic certainty $\mathbb{P}(E_n) \to 1$ as $n \to \infty$.

## Source correspondence

Formalizes Supplement Section S2.4 (`\ref{sup:toolkit}`, Lemma `\ref{lem:noise}`) and exports
Supplement Sections S2.1--S2.7 of Piotr Fryzlewicz,
*"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section UniformNoiseBounds

open MeasureTheory NNReal

/-- Good uniform noise event $E_n$: simultaneously bounds all single-vector noise projections
$|\langle \varepsilon, \phi^b_{(s,e]} \rangle| \le \sigma \sqrt{8 \log n}$ and all normalized
contrast-difference projections
$|\langle \varepsilon, \phi^b_{(s,e]} - \phi^{b'}_{(s,e]} \rangle| /
  \|\phi^b_{(s,e]} - \phi^{b'}_{(s,e]}\| \le \sigma \sqrt{10 \log n}$
across all windows $0 \le s < e \le n$ and distinct candidates $b, b' \in B_{s,e}$. -/
def noiseGoodEvent {Ω : Type*} (n : ℕ) (σ : ℝ≥0) (ε : ℕ → Ω → ℝ) : Set Ω :=
  (⋂ s ∈ Finset.range (n + 1), ⋂ e ∈ Finset.Icc (s + 1) n, ⋂ b ∈ plCandidateSet s e,
    {ω | |∑ t ∈ windowSet s e, contrastVec s e b t * ε t ω| ≤
      (σ : ℝ) * Real.sqrt (8 * Real.log n)}) ∩
  (⋂ s ∈ Finset.range (n + 1), ⋂ e ∈ Finset.Icc (s + 1) n,
    ⋂ b ∈ plCandidateSet s e, ⋂ b' ∈ (plCandidateSet s e).erase b,
    {ω | |∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) * ε t ω| /
      Real.sqrt (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2) ≤
      (σ : ℝ) * Real.sqrt (10 * Real.log n)})

/-- Definitional unfolding lemma for `noiseGoodEvent`. -/
theorem noiseGoodEvent_def {Ω : Type*} (n : ℕ) (σ : ℝ≥0) (ε : ℕ → Ω → ℝ) :
    noiseGoodEvent n σ ε =
      (⋂ s ∈ Finset.range (n + 1), ⋂ e ∈ Finset.Icc (s + 1) n, ⋂ b ∈ plCandidateSet s e,
        {ω | |∑ t ∈ windowSet s e, contrastVec s e b t * ε t ω| ≤
          (σ : ℝ) * Real.sqrt (8 * Real.log n)}) ∩
      (⋂ s ∈ Finset.range (n + 1), ⋂ e ∈ Finset.Icc (s + 1) n,
        ⋂ b ∈ plCandidateSet s e, ⋂ b' ∈ (plCandidateSet s e).erase b,
        {ω | |∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) * ε t ω| /
          Real.sqrt (∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) ^ 2) ≤
          (σ : ℝ) * Real.sqrt (10 * Real.log n)}) :=
  rfl

private lemma measureReal_abs_sum_mul_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σ : ℝ≥0}
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∑ t ∈ S, w t ^ 2 ≤ 1) {u : ℝ} (hu : 0 < u) :
    μ.real {ω | u < |∑ t ∈ S, w t * ε t ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * (σ : ℝ) ^ 2)) := by
  have hindep_w : ProbabilityTheory.iIndepFun (fun t ω ↦ w t * ε t ω) μ := by
    rw [ProbabilityTheory.iIndepFun_iff]
    intro s f' hf'
    refine hindep.meas_biInter fun t ht ↦ ?_
    rcases hf' t ht with ⟨A, hA, hAeq⟩
    exact ⟨(fun x ↦ w t * x) ⁻¹' A, (measurable_const.mul measurable_id) hA, hAeq⟩
  have h1 := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep_w
    (c := fun t ↦ NNReal.mk (w t ^ 2) (sq_nonneg (w t)) * σ ^ 2) (s := S)
    (fun t _ ↦ (hsubG t).const_mul (w t))
  have hvar : (∑ t ∈ S, NNReal.mk (w t ^ 2) (sq_nonneg (w t)) * σ ^ 2) ≤ σ ^ 2 := by
    rw [← Finset.sum_mul]
    refine mul_le_of_le_one_left (sq_nonneg σ) ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    simpa using hw
  have hsum := h1.mono hvar
  rcases eq_zero_or_pos σ with rfl | hσ
  · have hsum0 :
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ∑ i ∈ S, w i * ε i ω) 0 μ := by
      simpa using hsum
    have hnull : μ {ω | u < |∑ t ∈ S, w t * ε t ω|} = 0 :=
      measure_mono_null (fun _ hω ↦ hu.trans hω) hsum0.measure_abs_pos_eq_zero_of_zero
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
    have hsub : {ω | u < |∑ t ∈ S, w t * ε t ω|} ⊆ {ω | u ≤ |∑ t ∈ S, w t * ε t ω|} :=
      fun ω (hω : u < |∑ t ∈ S, w t * ε t ω|) ↦ le_of_lt hω
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hsum.measure_abs_ge_le hσ2 hu.le)

/-- Finite-sample uniform sub-Gaussian union bound: for independent $\sigma$-sub-Gaussian
errors $\varepsilon_t$ and every $n \in \mathbb{N}$, the complement of the good event $E_n$
satisfies $\mathbb{P}(E_n^c) \le 4 / n$. -/
theorem measureReal_compl_noiseGoodEvent_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σ : ℝ≥0}
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) (n : ℕ) :
    μ.real (noiseGoodEvent n σ ε)ᶜ ≤ 4 / (n : ℝ) := by
  by_cases hn2 : n < 2
  · have hempty : (noiseGoodEvent n σ ε)ᶜ = ∅ := by
      rw [Set.compl_empty_iff]
      ext ω
      simp only [noiseGoodEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_range, Finset.mem_Icc, mem_plCandidateSet, Finset.mem_erase]
      exact iff_true_intro ⟨fun s hs e he b hb ↦ False.elim (by omega),
        fun s hs e he b hb b' hb' ↦ False.elim (by omega)⟩
    rw [hempty, measureReal_empty]
    positivity
  · have hn_ge2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rcases eq_zero_or_pos σ with rfl | hσ
    · have hae : ∀ᵐ ω ∂μ, ∀ t : ℕ, ε t ω = 0 := by
        rw [ae_all_iff]
        intro t
        have h0 : ProbabilityTheory.HasSubgaussianMGF (ε t) 0 μ := by simpa using hsubG t
        exact h0.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hnull : μ (noiseGoodEvent n 0 ε)ᶜ = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae] with ω hω
        rw [Set.notMem_compl_iff]
        simp only [noiseGoodEvent, NNReal.coe_zero, zero_mul, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_ofPred_eq, Finset.mem_range, Finset.mem_Icc, mem_plCandidateSet, Finset.mem_erase]
        refine ⟨fun s hs e he b hb ↦ ?_, fun s hs e he b hb b' hb' ↦ ?_⟩
        · have hzero : ∑ t ∈ windowSet s e, contrastVec s e b t * ε t ω = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [mem_windowSet] at ht
            rw [hω t, mul_zero]
          simp [hzero]
        · have hzero :
              ∑ t ∈ windowSet s e, (contrastVec s e b t - contrastVec s e b' t) * ε t ω = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [mem_windowSet] at ht
            rw [hω t, mul_zero]
          simp [hzero]
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      positivity
    · set u₁ : ℝ := (σ : ℝ) * Real.sqrt (8 * Real.log n)
      set u₂ : ℝ := (σ : ℝ) * Real.sqrt (10 * Real.log n)
      have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
      have hu1_pos : 0 < u₁ := mul_pos hσ_pos (Real.sqrt_pos.mpr (by positivity))
      have hu2_pos : 0 < u₂ := mul_pos hσ_pos (Real.sqrt_pos.mpr (by positivity))
      let triples :=
        (Finset.range n).sigma fun s ↦ (Finset.Icc (s + 1) n).sigma fun e ↦ plCandidateSet s e
      let quads :=
        (Finset.range n).sigma fun s ↦ (Finset.Icc (s + 1) n).sigma fun e ↦
          (plCandidateSet s e).sigma fun b ↦ (plCandidateSet s e).erase b
      let A₁ : (Σ s : ℕ, Σ _e : ℕ, ℕ) → Set Ω := fun x ↦
        {ω | u₁ < |∑ t ∈ windowSet x.1 x.2.1, contrastVec x.1 x.2.1 x.2.2 t * ε t ω|}
      let A₂ : (Σ s : ℕ, Σ _e : ℕ, Σ _b : ℕ, ℕ) → Set Ω := fun y ↦
        {ω | u₂ < |∑ t ∈ windowSet y.1 y.2.1,
          (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) * ε t ω| /
          Real.sqrt (∑ t ∈ windowSet y.1 y.2.1,
            (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) ^ 2)}
      have hcompl_sub :
          (noiseGoodEvent n σ ε)ᶜ ⊆ (⋃ x ∈ triples, A₁ x) ∪ (⋃ y ∈ quads, A₂ y) := by
        intro ω hω
        rw [Set.mem_compl_iff, noiseGoodEvent, Set.mem_inter_iff, not_and_or] at hω
        rcases hω with h1 | h2
        · left
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at h1
          rcases h1 with ⟨s, hs, e, he, b, hb, hlt⟩
          have hs_lt : s < n := by
            rw [Finset.mem_Icc] at he
            omega
          refine Set.mem_iUnion₂.mpr ⟨⟨s, e, b⟩, ?_, hlt⟩
          simp only [triples, Finset.mem_sigma, Finset.mem_range]
          exact ⟨hs_lt, he, hb⟩
        · right
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at h2
          rcases h2 with ⟨s, hs, e, he, b, hb, b', hb', hlt⟩
          have hs_lt : s < n := by
            rw [Finset.mem_Icc] at he
            omega
          refine Set.mem_iUnion₂.mpr ⟨⟨s, e, b, b'⟩, ?_, hlt⟩
          simp only [quads, Finset.mem_sigma, Finset.mem_range]
          exact ⟨hs_lt, he, hb, hb'⟩
      have htriples_card : triples.card ≤ n ^ 3 := by
        simp only [triples, Finset.card_sigma]
        calc
          ∑ s ∈ Finset.range n, ∑ e ∈ Finset.Icc (s + 1) n, (plCandidateSet s e).card
            ≤ ∑ _s ∈ Finset.range n, n * n := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                calc
                  ∑ e ∈ Finset.Icc (s + 1) n, (plCandidateSet s e).card
                    ≤ ∑ _e ∈ Finset.Icc (s + 1) n, n := by
                        refine Finset.sum_le_sum fun e he ↦ ?_
                        rw [Finset.mem_Icc] at he
                        rw [plCandidateSet_def, Nat.card_Icc]
                        omega
                  _ = (Finset.Icc (s + 1) n).card * n := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ n * n := by
                        gcongr
                        rw [Nat.card_Icc]
                        omega
          _ = n ^ 3 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hquads_card : quads.card ≤ n ^ 4 := by
        simp only [quads, Finset.card_sigma]
        calc
          ∑ s ∈ Finset.range n, ∑ e ∈ Finset.Icc (s + 1) n,
              ∑ b ∈ plCandidateSet s e, ((plCandidateSet s e).erase b).card
            ≤ ∑ _s ∈ Finset.range n, n * (n * n) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                calc
                  ∑ e ∈ Finset.Icc (s + 1) n,
                      ∑ b ∈ plCandidateSet s e, ((plCandidateSet s e).erase b).card
                    ≤ ∑ _e ∈ Finset.Icc (s + 1) n, n * n := by
                        refine Finset.sum_le_sum fun e he ↦ ?_
                        rw [Finset.mem_Icc] at he
                        have hpl : (plCandidateSet s e).card ≤ n := by
                          rw [plCandidateSet_def, Nat.card_Icc]
                          omega
                        calc
                          ∑ b ∈ plCandidateSet s e, ((plCandidateSet s e).erase b).card
                            ≤ ∑ _b ∈ plCandidateSet s e, n := by
                                refine Finset.sum_le_sum fun b _ ↦ ?_
                                exact (Finset.card_erase_le).trans hpl
                          _ = (plCandidateSet s e).card * n := by
                                rw [Finset.sum_const, smul_eq_mul]
                          _ ≤ n * n := by gcongr
                  _ = (Finset.Icc (s + 1) n).card * (n * n) := by
                        rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ n * (n * n) := by
                        gcongr
                        rw [Nat.card_Icc]
                        omega
          _ = n ^ 4 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hexp1 : Real.exp (-u₁ ^ 2 / (2 * (σ : ℝ) ^ 2)) = (n : ℝ) ^ (-4 : ℤ) := by
        have hu1_sq : u₁ ^ 2 = (σ : ℝ) ^ 2 * (8 * Real.log n) := by
          dsimp [u₁]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hu1_sq]
        have hdiv : -((σ : ℝ) ^ 2 * (8 * Real.log n)) / (2 * (σ : ℝ) ^ 2) =
            -((4 : ℕ) * Real.log n) := by
          field_simp [hσ_pos.ne']
          norm_num
        rw [hdiv, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, ← zpow_natCast,
          ← zpow_neg]
        norm_num
      have hexp2 : Real.exp (-u₂ ^ 2 / (2 * (σ : ℝ) ^ 2)) = (n : ℝ) ^ (-5 : ℤ) := by
        have hu2_sq : u₂ ^ 2 = (σ : ℝ) ^ 2 * (10 * Real.log n) := by
          dsimp [u₂]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hu2_sq]
        have hdiv : -((σ : ℝ) ^ 2 * (10 * Real.log n)) / (2 * (σ : ℝ) ^ 2) =
            -((5 : ℕ) * Real.log n) := by
          field_simp [hσ_pos.ne']
          norm_num
        rw [hdiv, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, ← zpow_natCast,
          ← zpow_neg]
        norm_num
      have hterm1 : ∀ x ∈ triples, μ.real (A₁ x) ≤ 2 * (n : ℝ) ^ (-4 : ℤ) := by
        intro x hx
        simp only [triples, Finset.mem_sigma] at hx
        have hsq : ∑ t ∈ windowSet x.1 x.2.1, contrastVec x.1 x.2.1 x.2.2 t ^ 2 ≤ 1 :=
          (sum_sq_contrastVec_eq_one hx.2.2).le
        exact (measureReal_abs_sum_mul_gt_le hindep hsubG (windowSet x.1 x.2.1)
          (contrastVec x.1 x.2.1 x.2.2) hsq hu1_pos).trans_eq (by rw [hexp1])
      have hterm2 : ∀ y ∈ quads, μ.real (A₂ y) ≤ 2 * (n : ℝ) ^ (-5 : ℤ) := by
        intro y hy
        set D : ℝ :=
          ∑ t ∈ windowSet y.1 y.2.1,
            (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) ^ 2
        let w : ℕ → ℝ := fun t ↦
          (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) / Real.sqrt D
        have hD_nn : 0 ≤ D := Finset.sum_nonneg fun t _ ↦ sq_nonneg _
        have hsq : ∑ t ∈ windowSet y.1 y.2.1, w t ^ 2 ≤ 1 := by
          have hterm_sq : ∀ t ∈ windowSet y.1 y.2.1,
              w t ^ 2 =
                (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) ^ 2 / D := by
            intro t _
            dsimp [w]
            rw [div_pow, Real.sq_sqrt hD_nn]
          rw [Finset.sum_congr rfl hterm_sq, ← Finset.sum_div]
          exact div_self_le_one D
        have hset_eq : A₂ y = {ω | u₂ < |∑ t ∈ windowSet y.1 y.2.1, w t * ε t ω|} := by
          ext ω
          simp only [A₂, Set.mem_ofPred_eq, w]
          have hdiv_sum :
              (∑ t ∈ windowSet y.1 y.2.1,
                  (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) /
                    Real.sqrt D * ε t ω) =
                (∑ t ∈ windowSet y.1 y.2.1,
                  (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) * ε t ω) /
                  Real.sqrt D := by
            have hterm_div : ∀ t ∈ windowSet y.1 y.2.1,
                (contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) /
                    Real.sqrt D * ε t ω =
                  ((contrastVec y.1 y.2.1 y.2.2.1 t - contrastVec y.1 y.2.1 y.2.2.2 t) * ε t ω) /
                    Real.sqrt D :=
              fun t _ ↦ by ring
            rw [Finset.sum_congr rfl hterm_div, ← Finset.sum_div]
          rw [hdiv_sum, abs_div, abs_of_nonneg (Real.sqrt_nonneg D)]
        rw [hset_eq]
        exact (measureReal_abs_sum_mul_gt_le hindep hsubG (windowSet y.1 y.2.1) w hsq
          hu2_pos).trans_eq (by rw [hexp2])
      have hb1 : μ.real (⋃ x ∈ triples, A₁ x) ≤ 2 / (n : ℝ) := by
        calc
          μ.real (⋃ x ∈ triples, A₁ x)
            ≤ ∑ x ∈ triples, μ.real (A₁ x) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _x ∈ triples, 2 * (n : ℝ) ^ (-4 : ℤ) := Finset.sum_le_sum hterm1
          _ = (triples.card : ℝ) * (2 * (n : ℝ) ^ (-4 : ℤ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 3 * (2 * (n : ℝ) ^ (-4 : ℤ)) := by
                have : (triples.card : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast htriples_card
                gcongr
          _ = 2 / (n : ℝ) := by
                rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℤ) by norm_num, mul_left_comm,
                  ← zpow_add₀ hn_pos.ne']
                norm_num
                rw [← div_eq_mul_inv]
      have hb2 : μ.real (⋃ y ∈ quads, A₂ y) ≤ 2 / (n : ℝ) := by
        calc
          μ.real (⋃ y ∈ quads, A₂ y)
            ≤ ∑ y ∈ quads, μ.real (A₂ y) := measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _y ∈ quads, 2 * (n : ℝ) ^ (-5 : ℤ) := Finset.sum_le_sum hterm2
          _ = (quads.card : ℝ) * (2 * (n : ℝ) ^ (-5 : ℤ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 4 * (2 * (n : ℝ) ^ (-5 : ℤ)) := by
                have : (quads.card : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hquads_card
                gcongr
          _ = 2 / (n : ℝ) := by
                rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ (4 : ℤ) by norm_num, mul_left_comm,
                  ← zpow_add₀ hn_pos.ne']
                norm_num
                rw [← div_eq_mul_inv]
      calc
        μ.real (noiseGoodEvent n σ ε)ᶜ
          ≤ μ.real ((⋃ x ∈ triples, A₁ x) ∪ (⋃ y ∈ quads, A₂ y)) :=
              measureReal_mono hcompl_sub (measure_ne_top μ _)
        _ ≤ μ.real (⋃ x ∈ triples, A₁ x) + μ.real (⋃ y ∈ quads, A₂ y) :=
              measureReal_union_le _ _
        _ ≤ 2 / (n : ℝ) + 2 / (n : ℝ) := add_le_add hb1 hb2
        _ = 4 / (n : ℝ) := by ring

private lemma aemeasurable_sum_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} (hae : ∀ t : ℕ, AEMeasurable (ε t) μ) (S : Finset ℕ) (w : ℕ → ℝ) :
    AEMeasurable (fun ω ↦ ∑ t ∈ S, w t * ε t ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | insert t S ht ih =>
      simp_rw [Finset.sum_insert ht]
      exact ((hae t).const_mul (w t)).add ih

private lemma nullMeasurableSet_noiseGoodEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℕ → Ω → ℝ} {σ : ℝ≥0}
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) (n : ℕ) :
    NullMeasurableSet (noiseGoodEvent n σ ε) μ := by
  have hae : ∀ t : ℕ, AEMeasurable (ε t) μ := fun t ↦ (hsubG t).aemeasurable
  rw [noiseGoodEvent]
  refine NullMeasurableSet.inter ?_ ?_
  · refine (Finset.range (n + 1)).nullMeasurableSet_biInter fun s _ ↦
      (Finset.Icc (s + 1) n).nullMeasurableSet_biInter fun e _ ↦
      (plCandidateSet s e).nullMeasurableSet_biInter fun b _ ↦ ?_
    exact (Measurable.comp_aemeasurable continuous_abs.measurable
      (aemeasurable_sum_mul hae (windowSet s e) (contrastVec s e b))).nullMeasurableSet_preimage
      measurableSet_Iic
  · refine (Finset.range (n + 1)).nullMeasurableSet_biInter fun s _ ↦
      (Finset.Icc (s + 1) n).nullMeasurableSet_biInter fun e _ ↦
      (plCandidateSet s e).nullMeasurableSet_biInter fun b _ ↦
      ((plCandidateSet s e).erase b).nullMeasurableSet_biInter fun b' _ ↦ ?_
    exact (Measurable.comp_aemeasurable (continuous_abs.div_const _).measurable
      (aemeasurable_sum_mul hae (windowSet s e)
        (fun t ↦ contrastVec s e b t - contrastVec s e b' t))).nullMeasurableSet_preimage
      measurableSet_Iic

/-- Asymptotic certainty $\mathbb{P}(E_n) \to 1$ as $n \to \infty$ for the uniform
sub-Gaussian noise event $E_n$. -/
theorem tendsto_prob_noiseGoodEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℕ → Ω → ℝ} {σ : ℝ≥0}
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) :
    Filter.Tendsto (fun n : ℕ ↦ μ.real (noiseGoodEvent n σ ε)) Filter.atTop (nhds 1) := by
  have hcompl_zero :
      Filter.Tendsto (fun n : ℕ ↦ μ.real (noiseGoodEvent n σ ε)ᶜ) Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_compl_noiseGoodEvent_le hindep hsubG n)
  have hprob_eq : ∀ n : ℕ, μ.real (noiseGoodEvent n σ ε) = 1 - μ.real (noiseGoodEvent n σ ε)ᶜ := by
    intro n
    rw [measureReal_compl₀ (nullMeasurableSet_noiseGoodEvent hsubG n), probReal_univ]
    ring
  simp_rw [hprob_eq]
  simpa using tendsto_const_nhds.sub hcompl_zero

end UniformNoiseBounds

end Papers.arxiv_2608_21122

end

end
