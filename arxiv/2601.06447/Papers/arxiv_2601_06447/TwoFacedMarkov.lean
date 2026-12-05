module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Error correction methods
   based on two-faced processes", arXiv:2601.06447 (v1), https://arxiv.org/abs/2601.06447.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06447.TwoFacedTransform
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Two-Faced Markov Chains: Canonical Measures, Stationarity, and Entropy Rate

This module connects the finite-word two-faced distribution `twoFacedWordProb`
(`Papers.arxiv_2601_06447.TwoFacedProcess` and `TwoFacedTransform`) to canonical `PMF`,
`InformationTheory.DiscreteChannel`, `TauCeti.Probability.markovChainLaw`, and
`InformationTheory.IsDiscreteMarkovChain` / `InformationTheory.pmfEntropyBase` /
`InformationTheory.binEntropy2` structures, establishing:

1. **Nonnegativity, normalization, and `PMF` packaging** (`sum_twoFacedWordProb`,
   `bernoulliWordPMF`, `bernoulliWordPMF_eq_map_pi_bernoulliMeasure`, `twoFacedWordPMF`,
   `twoFacedWordPMF_toReal_eq`).
2. **Sliding-window Markov kernel and path-measure correspondence** (`twoFacedStateChannel`,
   `twoFacedMarkovChainLaw`, `twoFacedMarkovChainLaw_map_output`,
   `twoFacedMarkovChainLaw_isDiscreteMarkovChain`).
3. **Order-$l$ Markov factorization, shift invariance, and arbitrary-offset $r$-block uniformity**
   (`twoFacedWordProb_eq_prefix_mul_prod`, `twoFacedWordProb_shift_marginal`,
   `twoFacedWordProb_subword_eq_uniform_of_le`, `twoFacedWordProb_not_uniform_gt`).
4. **Exact Shannon entropy and entropy rate** (`pmfEntropyBase_twoFacedWordPMF_of_le`,
   `pmfEntropyBase_twoFacedWordPMF_of_ge`, `shannonEntropyRVReal_twoFacedWordPMF`,
   `twoFacedEntropyRate_tendsto`).
-/

public section

namespace Papers.arxiv_2601_06447

open Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology ENNReal

/-! ### Nonnegativity and Normalization of Two-Faced Probabilities -/

lemma twoFacedStepProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ)
    (u : Fin k → Bool) (b : Bool) : 0 ≤ twoFacedStepProb p k u b := by
  rw [twoFacedStepProb_eq_bernoulliBitProb]
  split_ifs
  · exact bernoulliBitProb_nonneg hp0 hp1 b
  · exact bernoulliBitProb_nonneg hp0 hp1 (!b)

lemma twoFacedStepProb_add_not (p : ℝ) (k : ℕ) (u : Fin k → Bool) (b : Bool) :
    twoFacedStepProb p k u b + twoFacedStepProb p k u (!b) = 1 := by
  rw [twoFacedStepProb_eq_bernoulliBitProb, twoFacedStepProb_eq_bernoulliBitProb]
  split_ifs
  · exact bernoulliBitProb_add_not p b
  · rw [Bool.not_not, add_comm]
    exact bernoulliBitProb_add_not p b

lemma twoFacedCondWordProb_nonneg {l n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : Fin l → Bool) (v : Fin n → Bool) : 0 ≤ twoFacedCondWordProb p w v := by
  rw [twoFacedCondWordProb_def]
  exact Finset.prod_nonneg fun i _ ↦ twoFacedStepProb_nonneg hp0 hp1 l _ _

theorem sum_twoFacedCondWordProb {l n : ℕ} (p : ℝ) (w : Fin l → Bool) :
    ∑ v : Fin n → Bool, twoFacedCondWordProb p w v = 1 := by
  have hterm : ∀ v : Fin n → Bool,
      twoFacedCondWordProb p w v = bernoulliWordProb p (psi w v) := fun v ↦ by
    have h1 := thm1_phi_twoFaced_cond_prob p w v
    have hiff : ∀ x : Fin n → Bool, phi w x = v ↔ x = psi w v := fun x ↦
      ⟨fun hx ↦ by rw [← hx, psi_phi], fun hx ↦ by rw [hx, phi_psi]⟩
    simp_rw [hiff] at h1
    rw [Finset.sum_ite_eq' Finset.univ (psi w v) (bernoulliWordProb p)] at h1
    simpa using h1.symm
  simp_rw [hterm]
  have hbij : Function.Bijective (psi w : (Fin n → Bool) → Fin n → Bool) :=
    Function.bijective_iff_has_inverse.mpr ⟨phi w, phi_psi w, psi_phi w⟩
  calc
    (∑ v : Fin n → Bool, bernoulliWordProb p (psi w v)) =
        ∑ x : Fin n → Bool, bernoulliWordProb p x :=
      Fintype.sum_bijective _ hbij _ _ (fun _ ↦ rfl)
    _ = 1 := sum_bernoulliWordProb n p

lemma twoFacedWordProb_nonneg (l : ℕ) {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n → Bool) : 0 ≤ twoFacedWordProb l p v := by
  rw [twoFacedWordProb_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun w _ ↦ twoFacedCondWordProb_nonneg hp0 hp1 w v)

theorem sum_twoFacedWordProb (l n : ℕ) (p : ℝ) :
    ∑ v : Fin n → Bool, twoFacedWordProb l p v = 1 := by
  simp_rw [twoFacedWordProb_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_twoFacedCondWordProb p, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp

/-! ### Canonical `PMF` and Bernoulli Measure Packaging -/

/-- Single-bit Bernoulli distribution `B(p)` on `Bool` (`false` with probability `p`, `true`
with probability `1 - p`), matching Section 1. -/
@[expose] noncomputable def bernoulliBitPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (bernoulliBitProb p b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (bernoulliBitProb_nonneg hp0 hp1 true)
      (bernoulliBitProb_nonneg hp0 hp1 false)]
    simp [bernoulliBitProb_true, bernoulliBitProb_false])

lemma bernoulliBitPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBitPMF p hp0 hp1 = PMF.ofFintype
      (fun b : Bool ↦ ENNReal.ofReal (bernoulliBitProb p b)) (by
        rw [Fintype.sum_bool, ← ENNReal.ofReal_add (bernoulliBitProb_nonneg hp0 hp1 true)
          (bernoulliBitProb_nonneg hp0 hp1 false)]
        simp [bernoulliBitProb_true, bernoulliBitProb_false]) := rfl

@[simp]
lemma bernoulliBitPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliBitPMF p hp0 hp1 b = ENNReal.ofReal (bernoulliBitProb p b) := rfl

lemma toReal_bernoulliBitPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliBitPMF p hp0 hp1 b).toReal = bernoulliBitProb p b := by
  rw [bernoulliBitPMF_apply, ENNReal.toReal_ofReal (bernoulliBitProb_nonneg hp0 hp1 b)]

/-- Bridge from Mathlib's `ProbabilityTheory.bernoulliMeasure` (`Ber((1 : ℕ), 0, 1 - p)` via
`TauCeti.Probability.Distributions.Bernoulli.Basic`) to `bernoulliBitPMF p hp0 hp1`. -/
theorem bernoulliBitPMF_eq_map_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBitPMF p hp0 hp1).toMeasure =
      (Ber((1 : ℕ), 0, (⟨1 - p, sub_nonneg.mpr hp1, sub_le_self 1 hp0⟩ : I))).map
        (fun k : ℕ ↦ decide (k = 1)) := by
  let q : I := ⟨1 - p, sub_nonneg.mpr hp1, sub_le_self 1 hp0⟩
  have hmeas : Measurable (fun k : ℕ ↦ decide (k = 1)) := Measurable.of_discrete
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    Measure.map_apply hmeas (measurableSet_singleton b)]
  cases b
  · have hpre : (fun k : ℕ ↦ decide (k = 1)) ⁻¹' {false} = ({1}ᶜ : Set ℕ) := by
      ext k; simp
    rw [bernoulliBitPMF_apply, bernoulliBitProb_false, hpre,
      measure_compl (measurableSet_singleton 1) (measure_ne_top _ _), measure_univ]
    have h1 : Ber((1 : ℕ), 0, q) {1} = ENNReal.ofReal (1 - p) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl
        (by simp : (0 : ℕ) ∉ ({1} : Set ℕ)),
        ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
      rfl
    rw [h1]
    have hp' : 1 - (1 - p) = p := by ring
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hp1), hp']
  · have hpre : (fun k : ℕ ↦ decide (k = 1)) ⁻¹' {true} = {1} := by
      ext k; simp
    rw [bernoulliBitPMF_apply, bernoulliBitProb_true, hpre,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl
        (by simp : (0 : ℕ) ∉ ({1} : Set ℕ)),
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
    rfl

/-- Canonical `PMF.pi` product measure for an $n$-bit Bernoulli source $B(p)^n$. -/
@[expose] noncomputable def bernoulliWordPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → Bool) :=
  PMF.pi fun _ : Fin n ↦ bernoulliBitPMF p hp0 hp1

lemma bernoulliWordPMF_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliWordPMF n p hp0 hp1 = PMF.pi fun _ : Fin n ↦ bernoulliBitPMF p hp0 hp1 := rfl

lemma toReal_bernoulliWordPMF_apply (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) :
    (bernoulliWordPMF n p hp0 hp1 x).toReal = bernoulliWordProb p x := by
  rw [bernoulliWordPMF_def, PMF.pi_apply, ENNReal.toReal_prod, bernoulliWordProb_def]
  exact Finset.prod_congr rfl fun i _ ↦ toReal_bernoulliBitPMF_apply p hp0 hp1 (x i)

/-- Product-measure bridge from `Measure.pi` of Mathlib's `ProbabilityTheory.bernoulliMeasure`
(`Ber((1 : ℕ), 0, 1 - p)` via `TauCeti.Probability.Distributions.Bernoulli.Basic`) to
`(bernoulliWordPMF n p hp0 hp1).toMeasure`. -/
theorem bernoulliWordPMF_eq_map_pi_bernoulliMeasure (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliWordPMF n p hp0 hp1).toMeasure =
      (Measure.pi fun _ : Fin n ↦
        Ber((1 : ℕ), 0, (⟨1 - p, sub_nonneg.mpr hp1, sub_le_self 1 hp0⟩ : I))).map
          (fun f (i : Fin n) ↦ decide (f i = 1)) := by
  have hmeas : Measurable (fun (f : Fin n → ℕ) (i : Fin n) ↦ decide (f i = 1)) := by fun_prop
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    Measure.map_apply hmeas (measurableSet_singleton x)]
  have hpre :
      (fun (f : Fin n → ℕ) (i : Fin n) ↦ decide (f i = 1)) ⁻¹' {x} =
        Set.pi Set.univ fun i : Fin n ↦ (fun k : ℕ ↦ decide (k = 1)) ⁻¹' {x i} := by
    ext f
    simp [funext_iff]
  rw [hpre, Measure.pi_pi, bernoulliWordPMF_def, PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsing := congrArg (fun μ : Measure Bool ↦ μ {x i})
    (bernoulliBitPMF_eq_map_bernoulliMeasure hp0 hp1)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x i)),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x i))] at hsing
  exact hsing

/-- Canonical `PMF` distribution of a two-faced process word of length $n$ and memory $l$,
defined as the pushforward of `bernoulliWordPMF n p` under $\phi_{l,w}$ with uniform $w$. -/
@[expose] noncomputable def twoFacedWordPMF (l n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → Bool) :=
  (PMF.uniformFintype (Fin l → Bool)).bind fun w ↦
    (bernoulliWordPMF n p hp0 hp1).map (phi w)

lemma twoFacedWordPMF_def (l n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoFacedWordPMF l n p hp0 hp1 =
      (PMF.uniformFintype (Fin l → Bool)).bind fun w ↦
        (bernoulliWordPMF n p hp0 hp1).map (phi w) := rfl

/-- **Theorem 1 (`PMF` equality)**: the real-valued weights of `twoFacedWordPMF l n p` coincide
pointwise with `twoFacedWordProb l p`. -/
theorem twoFacedWordPMF_toReal_eq (l n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n → Bool) :
    (twoFacedWordPMF l n p hp0 hp1 v).toReal = twoFacedWordProb l p v := by
  rw [twoFacedWordPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ w) (PMF.apply_ne_top _ v))]
  simp only [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have hcard : (((2 ^ l : ℕ) : ENNReal)⁻¹).toReal = (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ← zpow_natCast, ← zpow_neg]
  simp_rw [hcard, ← Finset.mul_sum]
  rw [← thm1_phi_twoFaced_prob p v]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ x; exact ENNReal.zero_ne_top])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h1 h2 h3
  · exact toReal_bernoulliWordPMF_apply n hp0 hp1 x
  · exact (h2 h1.symm).elim
  · exact (h1 h3.symm).elim
  · exact ENNReal.toReal_zero

lemma twoFacedWordPMF_apply (l n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n → Bool) :
    twoFacedWordPMF l n p hp0 hp1 v = ENNReal.ofReal (twoFacedWordProb l p v) := by
  rw [← twoFacedWordPMF_toReal_eq l n hp0 hp1 v,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ v)]

/-! ### Sliding-Window Kernel, `TauCeti.Probability.markovChainLaw`, and `IsDiscreteMarkovChain` -/

/-- Sliding-window shift step appending a new output bit `b` onto the right end of an $l$-bit
state window `u : Fin l → Bool`. -/
@[expose] def shiftAppend {l : ℕ} (u : Fin l → Bool) (b : Bool) : Fin l → Bool :=
  fun j ↦ if hj : j.1 + 1 < l then u ⟨j.1 + 1, hj⟩ else b

lemma shiftAppend_def {l : ℕ} (u : Fin l → Bool) (b : Bool) (j : Fin l) :
    shiftAppend u b j = if hj : j.1 + 1 < l then u ⟨j.1 + 1, hj⟩ else b := rfl

lemma shiftAppend_last {l : ℕ} (hl : 1 ≤ l) (u : Fin l → Bool) (b : Bool) :
    shiftAppend u b ⟨l - 1, by omega⟩ = b := by
  have hnot : ¬((l - 1) + 1 < l) := by omega
  simp [shiftAppend_def, hnot]

/-- Single-step conditional `PMF` on `Bool` given history state `u : Fin l → Bool` in $T_l(p)$. -/
@[expose] noncomputable def twoFacedStepPMF (l : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin l → Bool) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (twoFacedStepProb p l u b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (twoFacedStepProb_nonneg hp0 hp1 l u true)
      (twoFacedStepProb_nonneg hp0 hp1 l u false)]
    have h1 := twoFacedStepProb_add_not p l u false
    rw [Bool.not_false, add_comm] at h1
    simp [h1])

lemma twoFacedStepPMF_apply (l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin l → Bool) (b : Bool) :
    twoFacedStepPMF l p hp0 hp1 u b = ENNReal.ofReal (twoFacedStepProb p l u b) := rfl

/-- `InformationTheory.DiscreteChannel` implementing one sliding-window step of the
two-faced Markov process $T_l(p)$ on `Fin l → Bool`. -/
@[expose] noncomputable def twoFacedStateChannel (l : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.DiscreteChannel (Fin l → Bool) (Fin l → Bool) :=
  fun u ↦ (twoFacedStepPMF l p hp0 hp1 u).map (shiftAppend u)

lemma twoFacedStateChannel_def (l : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoFacedStateChannel l p hp0 hp1 =
      fun u ↦ (twoFacedStepPMF l p hp0 hp1 u).map (shiftAppend u) := rfl

lemma twoFacedStateChannel_apply_shiftAppend {l : ℕ} (hl : 1 ≤ l) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (u : Fin l → Bool) (b : Bool) :
    twoFacedStateChannel l p hp0 hp1 u (shiftAppend u b) =
      ENNReal.ofReal (twoFacedStepProb p l u b) := by
  rw [twoFacedStateChannel_def, PMF.map_apply, tsum_eq_single b]
  · simp [twoFacedStepPMF_apply]
  · intro b' hb'
    have hne : b ≠ b' := hb'.symm
    have hinj : shiftAppend u b ≠ shiftAppend u b' := fun heq ↦
      hne (by
        have hlast := congrArg (fun f : Fin l → Bool ↦ f ⟨l - 1, by omega⟩) heq
        simpa [shiftAppend_last hl] using hlast)
    simp [hinj]

lemma twoFacedStateChannel_apply_eq_zero_of_ne {l : ℕ} (hl : 1 ≤ l) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (u u' : Fin l → Bool) (hne : u' ≠ shiftAppend u (u' ⟨l - 1, by omega⟩)) :
    twoFacedStateChannel l p hp0 hp1 u u' = 0 := by
  rw [twoFacedStateChannel_def, PMF.map_apply, tsum_eq_zero_iff.mpr]
  intro b
  by_cases hb : u' = shiftAppend u b
  · exfalso
    apply hne
    have hlast := congrArg (fun f : Fin l → Bool ↦ f ⟨l - 1, by omega⟩) hb
    rw [shiftAppend_last hl] at hlast
    have h' : u' = shiftAppend u (u' ⟨l - 1, by omega⟩) := by
      rw [hlast]
      exact hb
    exact h'
  · simp [hb]

/-- Infinite-horizon Markov chain law on `ℕ → (Fin l → Bool)` generated by
`TauCeti.Probability.markovChainLaw` starting from the uniform distribution on `Fin l → Bool`
and transitioning via `twoFacedStateChannel`. -/
@[expose] noncomputable def twoFacedMarkovChainLaw (l : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (ℕ → Fin l → Bool) :=
  TauCeti.Probability.markovChainLaw
    (PMF.uniformFintype (Fin l → Bool)).toMeasure
    (InformationTheory.discreteChannelToKernel (twoFacedStateChannel l p hp0 hp1))

instance instIsProbabilityMeasureTwoFacedMarkovChainLaw (l : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoFacedMarkovChainLaw l p hp0 hp1) := by
  change IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _)
  infer_instance

private def slidingWindowPath {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool)
    (k : Fin (n + 1)) (j : Fin l) : Bool :=
  extendWithPrefix w v (k.1 + j.1)

private lemma slidingWindowPath_zero {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool) :
    slidingWindowPath w v 0 = w := by
  ext j
  simp [slidingWindowPath]

private lemma slidingWindowPath_castSucc {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool)
    (k : Fin n) :
    slidingWindowPath w v k.castSucc = historyWindow w v k := rfl

private lemma slidingWindowPath_succ {l n : ℕ} (w : Fin l → Bool) (v : Fin n → Bool)
    (k : Fin n) :
    slidingWindowPath w v k.succ = shiftAppend (slidingWindowPath w v k.castSucc) (v k) := by
  ext j
  rw [shiftAppend_def]
  change extendWithPrefix w v (k.1 + 1 + j.1) = _
  by_cases hj : j.1 + 1 < l
  · simp only [hj, ↓reduceDIte]
    change _ = extendWithPrefix w v (k.1 + (j.1 + 1))
    congr 1; omega
  · have hj_eq : j.1 + 1 = l := by omega
    have hsum : k.1 + 1 + j.1 = l + k.1 := by omega
    simp only [hj, ↓reduceDIte, hsum, extendWithPrefix_add]

/-- Pushing forward the infinite-horizon `TauCeti` sliding-window Markov chain law
`twoFacedMarkovChainLaw` to the first $n$ emitted output bits recovers
`twoFacedWordPMF l n p` (and hence `twoFacedWordProb l p`). -/
theorem twoFacedMarkovChainLaw_map_output (l n : ℕ) (hl : 1 ≤ l) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoFacedMarkovChainLaw l p hp0 hp1).map
        (fun s (i : Fin n) ↦ s (i.1 + 1) ⟨l - 1, by omega⟩) =
      (twoFacedWordPMF l n p hp0 hp1).toMeasure := by
  have hmeas_out :
      Measurable (fun (s : ℕ → Fin l → Bool) (i : Fin n) ↦ s (i.1 + 1) ⟨l - 1, by omega⟩) :=
    by fun_prop
  refine Measure.ext_of_singleton fun v ↦ ?_
  rw [Measure.map_apply hmeas_out (measurableSet_singleton v),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    twoFacedWordPMF_apply l n hp0 hp1 v]
  let prefProj : (ℕ → Fin l → Bool) → (Fin (n + 1) → Fin l → Bool) := fun s k ↦ s k.1
  let outProj : (Fin (n + 1) → Fin l → Bool) → (Fin n → Bool) :=
    fun t i ↦ t i.succ ⟨l - 1, by omega⟩
  have hpre :
      (fun (s : ℕ → Fin l → Bool) (i : Fin n) ↦ s (i.1 + 1) ⟨l - 1, by omega⟩) ⁻¹' {v} =
        prefProj ⁻¹' {t : Fin (n + 1) → Fin l → Bool | outProj t = v} := by
    ext s; simp [prefProj, outProj, funext_iff]
  let S : Finset (Fin (n + 1) → Fin l → Bool) := Finset.univ.filter fun t ↦ outProj t = v
  have hS : ({t : Fin (n + 1) → Fin l → Bool | outProj t = v} : Set _) = (S : Set _) := by
    ext t; simp [S]
  have hmeas_pref : Measurable prefProj := by fun_prop
  rw [hpre, hS, ← Measure.map_apply hmeas_pref (Finset.measurableSet S)]
  have hmap_sum :
      ((twoFacedMarkovChainLaw l p hp0 hp1).map prefProj) (S : Set _) =
        ∑ t ∈ S, ((twoFacedMarkovChainLaw l p hp0 hp1).map prefProj) {t} := by
    have hU : (S : Set (Fin (n + 1) → Fin l → Bool)) = ⋃ t ∈ S, ({t} : Set _) := by
      ext t; simp
    rw [hU, measure_biUnion_finset]
    · intro a _ b _ h; exact Set.disjoint_singleton.mpr h
    · intro a _; exact measurableSet_singleton a
  rw [hmap_sum]
  have hsing_t : ∀ t : Fin (n + 1) → Fin l → Bool,
      ((twoFacedMarkovChainLaw l p hp0 hp1).map prefProj) {t} =
        (PMF.uniformFintype (Fin l → Bool) (t 0)) *
          ∏ k : Fin n, twoFacedStateChannel l p hp0 hp1 (t k.castSucc) (t k.succ) := fun t ↦ by
    change ((TauCeti.Probability.markovChainLaw _ _).map fun x (i : Fin (n + 1)) ↦ x i.1) {t} = _
    rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (t 0))]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [InformationTheory.discreteChannelToKernel_apply_singleton]
  simp_rw [hsing_t]
  have hzero_off : ∀ t ∈ S, t ≠ slidingWindowPath (t 0) v →
      (PMF.uniformFintype (Fin l → Bool) (t 0)) *
        ∏ k : Fin n, twoFacedStateChannel l p hp0 hp1 (t k.castSucc) (t k.succ) = 0 := by
    intro t htS hne
    have hout : outProj t = v := (Finset.mem_filter.mp htS).2
    have hex : ∃ k : Fin n,
        t k.succ ≠ shiftAppend (t k.castSucc) (t k.succ ⟨l - 1, by omega⟩) := by
      by_contra! hall
      apply hne
      suffices h : ∀ k : Fin (n + 1), t k = slidingWindowPath (t 0) v k by
        ext k j; exact congrFun (h k) j
      intro k
      induction k using Fin.induction with
      | zero => exact (slidingWindowPath_zero (t 0) v).symm
      | succ k ih =>
        have hk_out : t k.succ ⟨l - 1, by omega⟩ = v k := congrFun hout k
        rw [slidingWindowPath_succ, hall k, ih, hk_out]
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀_zero : twoFacedStateChannel l p hp0 hp1 (t k₀.castSucc) (t k₀.succ) = 0 :=
      twoFacedStateChannel_apply_eq_zero_of_ne hl hp0 hp1 _ _ hk₀
    have hprod_zero :
        ∏ k : Fin n, twoFacedStateChannel l p hp0 hp1 (t k.castSucc) (t k.succ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) hk₀_zero
    rw [hprod_zero, mul_zero]
  let Wimg : Finset (Fin (n + 1) → Fin l → Bool) :=
    Finset.univ.image fun w : Fin l → Bool ↦ slidingWindowPath w v
  have hinj_w : Function.Injective (fun w : Fin l → Bool ↦ slidingWindowPath w v) := by
    intro w₁ w₂ heq
    have h0 := congrArg (fun f ↦ f 0) heq
    simpa [slidingWindowPath_zero] using h0
  have hsub_w : Wimg ⊆ S := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨w, _, rfl⟩ := ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext k
    change slidingWindowPath w v k.succ ⟨l - 1, by omega⟩ = v k
    rw [slidingWindowPath_succ, shiftAppend_last hl]
  have hsum_sub :
      (∑ t ∈ S, (PMF.uniformFintype (Fin l → Bool) (t 0)) *
        ∏ k : Fin n, twoFacedStateChannel l p hp0 hp1 (t k.castSucc) (t k.succ)) =
      ∑ t ∈ Wimg, (PMF.uniformFintype (Fin l → Bool) (t 0)) *
        ∏ k : Fin n, twoFacedStateChannel l p hp0 hp1 (t k.castSucc) (t k.succ) := by
    symm
    refine Finset.sum_subset hsub_w fun t htS htW ↦ hzero_off t htS ?_
    intro heq
    apply htW
    rw [Finset.mem_image]
    exact ⟨t 0, Finset.mem_univ _, heq.symm⟩
  rw [hsum_sub, Finset.sum_image (fun w₁ _ w₂ _ h ↦ hinj_w h)]
  have hstep_w : ∀ w : Fin l → Bool,
      (PMF.uniformFintype (Fin l → Bool) (slidingWindowPath w v 0)) *
          ∏ k : Fin n,
            twoFacedStateChannel l p hp0 hp1 (slidingWindowPath w v k.castSucc)
              (slidingWindowPath w v k.succ) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℤ)) * twoFacedCondWordProb p w v) := fun w ↦ by
    rw [slidingWindowPath_zero, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have hpref : (((2 ^ l : ℕ) : ENNReal)⁻¹) = ENNReal.ofReal ((2 : ℝ) ^ (-(l : ℤ))) := by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by positivity)),
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, ← zpow_natCast, ← zpow_neg]
    have hprod :
        (∏ k : Fin n,
          twoFacedStateChannel l p hp0 hp1 (slidingWindowPath w v k.castSucc)
            (slidingWindowPath w v k.succ)) =
        ENNReal.ofReal (twoFacedCondWordProb p w v) := by
      have hfac : ∀ k : Fin n,
          twoFacedStateChannel l p hp0 hp1 (slidingWindowPath w v k.castSucc)
              (slidingWindowPath w v k.succ) =
            ENNReal.ofReal (twoFacedStepProb p l (historyWindow w v k) (v k)) := fun k ↦ by
        rw [slidingWindowPath_succ, twoFacedStateChannel_apply_shiftAppend hl,
          slidingWindowPath_castSucc]
      simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg
        (fun k _ ↦ twoFacedStepProb_nonneg hp0 hp1 l (historyWindow w v k) (v k)),
        twoFacedCondWordProb_def]
    rw [hpref, hprod, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hstep_w]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun w ↦ (2 : ℝ) ^ (-(l : ℤ)) * twoFacedCondWordProb p w v)
    (fun w _ ↦ mul_nonneg (by positivity) (twoFacedCondWordProb_nonneg hp0 hp1 w v)),
    twoFacedWordProb_def, ← Finset.mul_sum]

/-- Every finite-horizon coordinate projection of `TauCeti.Probability.markovChainLaw` on a
finite state space satisfies `InformationTheory.IsDiscreteMarkovChain`. -/
theorem markovChainLaw_isDiscreteMarkovChain {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel α α) [IsMarkovKernel κ] (n : ℕ) :
    InformationTheory.IsDiscreteMarkovChain (fun (i : Fin n) (s : ℕ → α) ↦ s i.1)
      (TauCeti.Probability.markovChainLaw ν κ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let P := TauCeti.Probability.markovChainLaw ν κ
  let X : ∀ (_ : Fin n), (ℕ → α) → α := fun i s ↦ s i.1
  have hX : ∀ i : Fin n, Measurable (X i) := fun i ↦ measurable_pi_apply i.1
  rw [InformationTheory.isDiscreteMarkovChain_iff]
  intro k hk
  let S_past : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  let i_next : Fin n := ⟨k + 1, hk⟩
  let i_curr : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  have hsing : ∀ i : Fin n,
      TauCeti.Probability.blockSigma X {i} = MeasurableSpace.comap (X i) inferInstance := by
    intro i; simp [TauCeti.Probability.blockSigma_def]
  have hcb : (fun ω ↦ S_past.restrict fun i ↦ X i ω) = InformationTheory.coordBlock X S_past := by
    rw [InformationTheory.coordBlock_def]
    rfl
  rw [ProbabilityTheory.blockCondIndep_iff,
    hsing i_next,
    TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict (Z := X) S_past,
    hcb,
    hsing i_curr,
    InformationTheory.subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero
      (hX i_next) (InformationTheory.measurable_coordBlock hX S_past) (hX i_curr),
    InformationTheory.condMutualInfoRVReal_eq_zero_iff
      (hX i_next).aemeasurable (InformationTheory.measurable_coordBlock hX S_past).aemeasurable
      (hX i_curr).aemeasurable]
  intro a past w
  let pastToFin : (∀ j : S_past, α) → Fin k → α := fun g t ↦
    g ⟨⟨t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩
  let u₀ : Fin k → α := pastToFin past
  let mk1 : (Fin k → α) → α → Fin (k + 1) → α := fun u z ↦ Fin.snoc u z
  let mk2 : (Fin k → α) → α → α → Fin (k + 2) → α := fun u z b ↦ Fin.snoc (Fin.snoc u z) b
  let pref1 : (ℕ → α) → Fin (k + 1) → α := fun s i ↦ s i.1
  let pref2 : (ℕ → α) → Fin (k + 2) → α := fun s i ↦ s i.1
  have hm1 : Measurable pref1 := by fun_prop
  have hm2 : Measurable pref2 := by fun_prop
  have hp1_sing : ∀ (u : Fin k → α) (z : α),
      P (pref1 ⁻¹' {mk1 u z}) = (P.map pref1) {mk1 u z} := fun u z ↦
    (Measure.map_apply hm1 (measurableSet_singleton _)).symm
  have hp2_sing : ∀ (u : Fin k → α) (z b : α),
      P (pref2 ⁻¹' {mk2 u z b}) = (P.map pref2) {mk2 u z b} := fun u z b ↦
    (Measure.map_apply hm2 (measurableSet_singleton _)).symm
  have hfactor : ∀ (u : Fin k → α) (z b : α),
      P (pref2 ⁻¹' {mk2 u z b}) = P (pref1 ⁻¹' {mk1 u z}) * κ z {b} := fun u z b ↦ by
    rw [hp2_sing, hp1_sing]
    change ((TauCeti.Probability.markovChainLaw ν κ).map fun x (i : Fin (k + 2)) ↦ x i.1)
        {mk2 u z b} =
      ((TauCeti.Probability.markovChainLaw ν κ).map fun x (i : Fin (k + 1)) ↦ x i.1)
        {mk1 u z} * κ z {b}
    rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      Fin.prod_univ_castSucc, mul_assoc]
    have h0 : mk2 u z b 0 = mk1 u z 0 := by simp [mk2, mk1, Fin.snoc]
    have hleft :
        (∏ i : Fin k, κ (mk2 u z b i.castSucc.castSucc) {mk2 u z b i.castSucc.succ}) =
          ∏ i : Fin k, κ (mk1 u z i.castSucc) {mk1 u z i.succ} := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : mk2 u z b i.castSucc.castSucc = mk1 u z i.castSucc := by
        simp [mk2, mk1, Fin.snoc_castSucc]
      have h2 : mk2 u z b i.castSucc.succ = mk1 u z i.succ := by
        have heq : (i.castSucc.succ : Fin (k + 2)) = i.succ.castSucc := by ext; rfl
        dsimp [mk2, mk1]
        rw [heq, Fin.snoc_castSucc]
      rw [h1, h2]
    have hlast : mk2 u z b (Fin.last k).castSucc = z ∧ mk2 u z b (Fin.last k).succ = b := by
      constructor
      · simp [mk2, Fin.snoc_castSucc, Fin.snoc_last]
      · simp [mk2, Fin.snoc_last]
    rw [h0, hleft, hlast.1, hlast.2]
  have hset123 :
      X i_next ⁻¹' {a} ∩ (InformationTheory.coordBlock X S_past ⁻¹' {past} ∩ X i_curr ⁻¹' {w}) =
        pref2 ⁻¹' {mk2 u₀ w a} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      InformationTheory.coordBlock_apply, X, i_next, i_curr, pref2, mk2, u₀, pastToFin]
    constructor
    · rintro ⟨ha, hp, hw⟩ i
      rcases Fin.lastCases (motive := fun t ↦ t = Fin.last (k + 1) ∨ ∃ j, t = j.castSucc)
          (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i with rfl | ⟨j, rfl⟩
      · simpa [Fin.snoc_last] using ha
      · rw [Fin.snoc_castSucc]
        rcases Fin.lastCases (motive := fun t ↦ t = Fin.last k ∨ ∃ r, t = r.castSucc)
            (Or.inl rfl) (fun r ↦ Or.inr ⟨r, rfl⟩) j with rfl | ⟨r, rfl⟩
        · simpa [Fin.snoc_last] using hw
        · rw [Fin.snoc_castSucc]
          simpa using hp ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
    · intro hs
      refine ⟨?_, ?_, ?_⟩
      · have := hs (Fin.last (k + 1)); simpa [Fin.snoc_last] using this
      · intro ⟨⟨j, hj⟩, hjS⟩
        have hjlt : j < k := (Finset.mem_filter.mp hjS).2
        have hidx := hs (Fin.castSucc (Fin.castSucc ⟨j, hjlt⟩))
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hidx
        exact hidx
      · have hidx := hs (Fin.castSucc (Fin.last k))
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hidx
        exact hidx
  have hset23 :
      InformationTheory.coordBlock X S_past ⁻¹' {past} ∩ X i_curr ⁻¹' {w} =
        pref1 ⁻¹' {mk1 u₀ w} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      InformationTheory.coordBlock_apply, X, i_curr, pref1, mk1, u₀, pastToFin]
    constructor
    · rintro ⟨hp, hw⟩ i
      rcases Fin.lastCases (motive := fun t ↦ t = Fin.last k ∨ ∃ r, t = r.castSucc)
          (Or.inl rfl) (fun r ↦ Or.inr ⟨r, rfl⟩) i with rfl | ⟨r, rfl⟩
      · simpa [Fin.snoc_last] using hw
      · rw [Fin.snoc_castSucc]
        simpa using hp ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
    · intro hs
      refine ⟨?_, ?_⟩
      · intro ⟨⟨j, hj⟩, hjS⟩
        have hjlt : j < k := (Finset.mem_filter.mp hjS).2
        have hidx := hs (Fin.castSucc ⟨j, hjlt⟩)
        rw [Fin.snoc_castSucc] at hidx
        exact hidx
      · have := hs (Fin.last k); simpa [Fin.snoc_last] using this
  have hset13 :
      X i_next ⁻¹' {a} ∩ X i_curr ⁻¹' {w} =
        ⋃ u : Fin k → α, pref2 ⁻¹' {mk2 u w a} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      funext_iff, X, i_next, i_curr, pref2, mk2]
    constructor
    · rintro ⟨ha, hw⟩
      refine ⟨fun r ↦ s r.1, fun i ↦ ?_⟩
      rcases Fin.lastCases (motive := fun t ↦ t = Fin.last (k + 1) ∨ ∃ j, t = j.castSucc)
          (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i with rfl | ⟨j, rfl⟩
      · simpa [Fin.snoc_last] using ha
      · rw [Fin.snoc_castSucc]
        rcases Fin.lastCases (motive := fun t ↦ t = Fin.last k ∨ ∃ r, t = r.castSucc)
            (Or.inl rfl) (fun r ↦ Or.inr ⟨r, rfl⟩) j with rfl | ⟨r, rfl⟩
        · simpa [Fin.snoc_last] using hw
        · rw [Fin.snoc_castSucc]; rfl
    · rintro ⟨u, hu⟩
      refine ⟨?_, ?_⟩
      · have := hu (Fin.last (k + 1)); simpa [Fin.snoc_last] using this
      · have hidx := hu (Fin.castSucc (Fin.last k))
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hidx
        exact hidx
  have hset3 :
      X i_curr ⁻¹' {w} = ⋃ u : Fin k → α, pref1 ⁻¹' {mk1 u w} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, funext_iff,
      X, i_curr, pref1, mk1]
    constructor
    · intro hw
      refine ⟨fun r ↦ s r.1, fun i ↦ ?_⟩
      rcases Fin.lastCases (motive := fun t ↦ t = Fin.last k ∨ ∃ r, t = r.castSucc)
          (Or.inl rfl) (fun r ↦ Or.inr ⟨r, rfl⟩) i with rfl | ⟨r, rfl⟩
      · simpa [Fin.snoc_last] using hw
      · rw [Fin.snoc_castSucc]; rfl
    · rintro ⟨u, hu⟩
      have := hu (Fin.last k); simpa [Fin.snoc_last] using this
  have hdisj1 :
      Pairwise (fun u₁ u₂ : Fin k → α ↦
        Disjoint (pref1 ⁻¹' {mk1 u₁ w}) (pref1 ⁻¹' {mk1 u₂ w})) := by
    intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    apply hne; ext r
    have h1 := congrFun (Set.mem_preimage.mp hs₁) (Fin.castSucc r)
    have h2 := congrFun (Set.mem_preimage.mp hs₂) (Fin.castSucc r)
    simpa [pref1, mk1, Fin.snoc_castSucc] using h1.symm.trans h2
  have hdisj2 :
      Pairwise (fun u₁ u₂ : Fin k → α ↦
        Disjoint (pref2 ⁻¹' {mk2 u₁ w a}) (pref2 ⁻¹' {mk2 u₂ w a})) := by
    intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    apply hne; ext r
    have h1 := congrFun (Set.mem_preimage.mp hs₁) (Fin.castSucc (Fin.castSucc r))
    have h2 := congrFun (Set.mem_preimage.mp hs₂) (Fin.castSucc (Fin.castSucc r))
    simpa [pref2, mk2, Fin.snoc_castSucc] using h1.symm.trans h2
  have hm_pre1 : ∀ u, MeasurableSet (pref1 ⁻¹' {mk1 u w}) := fun u ↦
    hm1 (measurableSet_singleton _)
  have hm_pre2 : ∀ u, MeasurableSet (pref2 ⁻¹' {mk2 u w a}) := fun u ↦
    hm2 (measurableSet_singleton _)
  have hp13 : P (X i_next ⁻¹' {a} ∩ X i_curr ⁻¹' {w}) =
      (∑ u : Fin k → α, P (pref1 ⁻¹' {mk1 u w})) * κ w {a} := by
    rw [hset13, measure_iUnion hdisj2 hm_pre2, tsum_fintype]
    simp_rw [hfactor, ← Finset.sum_mul]
  have hp3 : P (X i_curr ⁻¹' {w}) = ∑ u : Fin k → α, P (pref1 ⁻¹' {mk1 u w}) := by
    rw [hset3, measure_iUnion hdisj1 hm_pre1, tsum_fintype]
  rw [Measure.real, Measure.real, Measure.real, Measure.real,
    hset123, hset23, hfactor, hp13, hp3]
  simp only [ENNReal.toReal_mul]
  ring

/-- The finite-horizon sliding-window state coordinate process of `twoFacedMarkovChainLaw`
is a discrete Markov chain in the sense of `InformationTheory.IsDiscreteMarkovChain`. -/
theorem twoFacedMarkovChainLaw_isDiscreteMarkovChain (l n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.IsDiscreteMarkovChain
      (fun (i : Fin n) (s : ℕ → Fin l → Bool) ↦ s i.1)
      (twoFacedMarkovChainLaw l p hp0 hp1) :=
  markovChainLaw_isDiscreteMarkovChain _ _ n

/-! ### Order-$l$ Factorization, Shift Invariance, and Arbitrary-Offset Uniformity -/

/-- **Order-$l$ Markov factorization** for words of length $n \ge l$: the first $l$ symbols are
uniform ($2^{-l}$) and every subsequent symbol $v_{l+k}$ is governed by the two-faced transition
matrix $T_l$ conditioned on the immediately preceding $l$ bits $(v_k, \dots, v_{k+l-1})$. -/
theorem twoFacedWordProb_eq_prefix_mul_prod {l n : ℕ} (hl : l ≤ n) (p : ℝ) (v : Fin n → Bool) :
    twoFacedWordProb l p v =
      (2 : ℝ) ^ (-(l : ℤ)) *
        ∏ k : Fin (n - l),
          twoFacedStepProb p l (fun j : Fin l ↦ v ⟨k.1 + j.1, by omega⟩)
            (v ⟨l + k.1, by omega⟩) := by
  let vPref : Fin l → Bool := fun j ↦ v ⟨j.1, by omega⟩
  have hcond : ∀ w : Fin l → Bool,
      twoFacedCondWordProb p w v =
        twoFacedCondWordProb p w vPref *
          ∏ k : Fin (n - l),
            twoFacedStepProb p l (fun j : Fin l ↦ v ⟨k.1 + j.1, by omega⟩)
              (v ⟨l + k.1, by omega⟩) := fun w ↦ by
    rw [twoFacedCondWordProb_def, twoFacedCondWordProb_def]
    let eFin : Fin (l + (n - l)) ≃ Fin n := finCongr (Nat.add_sub_of_le hl)
    rw [← Equiv.prod_comp eFin, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcast : eFin (Fin.castAdd (n - l) j) = ⟨j.1, by omega⟩ := by ext; rfl
      rw [hcast]
      congr 1
      ext m
      rw [historyWindow_def, historyWindow_def, extendWithPrefix_def, extendWithPrefix_def]
      by_cases h1 : j.1 + m.1 < l
      · simp [h1]
      · have hsub : j.1 + m.1 - l < l := by omega
        have hsub' : (⟨j.1, by omega⟩ : Fin n).1 + m.1 - l < n := by omega
        simp [h1, hsub, hsub', vPref]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hnat : eFin (Fin.natAdd l k) = ⟨l + k.1, by omega⟩ := by ext; rfl
      rw [hnat]
      congr 1
      ext m
      rw [historyWindow_def, extendWithPrefix_def]
      have hge : ¬(l + k.1 + m.1 < l) := by omega
      have hlt : l + k.1 + m.1 - l < n := by omega
      simp only [hge, ↓reduceDIte, hlt]
      congr 1; ext; dsimp; omega
  rw [twoFacedWordProb_def]
  simp_rw [hcond, ← Finset.sum_mul]
  rw [← mul_assoc, ← twoFacedWordProb_def, twoFacedWordProb_eq_uniform_of_le le_rfl p vPref]

/-- **Shift-invariance / stationarity**: marginalizing out the leading symbol of a length-$(n + 1)$
two-faced word preserves the exact two-faced word distribution on the trailing $n$ symbols. -/
theorem twoFacedWordProb_shift_marginal {l n : ℕ} (hl : 1 ≤ l) (p : ℝ) (v : Fin n → Bool) :
    ∑ b : Bool, twoFacedWordProb l p (Fin.cons b v) = twoFacedWordProb l p v := by
  have : NeZero l := ⟨by omega⟩
  let invEquiv : Bool × (Fin l → Bool) ≃ Bool × (Fin l → Bool) :=
    { toFun := fun ⟨b, w⟩ ↦ (w ⟨0, hl⟩, shiftAppend w b)
      invFun := fun ⟨w0, w'⟩ ↦
        (w' ⟨l - 1, by omega⟩, fun j : Fin l ↦
          if hj : j.1 = 0 then w0 else w' ⟨j.1 - 1, by omega⟩)
      left_inv := fun ⟨b, w⟩ ↦ by
        ext1
        · exact shiftAppend_last hl w b
        · ext j
          rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
          · have hj' : j = ⟨0, hl⟩ := Fin.ext hj0
            simp [hj']
          · have hne : j.1 ≠ 0 := by omega
            have hj1 : j.1 - 1 + 1 < l := by omega
            simp only [hne, ↓reduceDIte, shiftAppend_def, hj1]
            congr 1; ext; dsimp; omega
      right_inv := fun ⟨w0, w'⟩ ↦ by
        dsimp only
        ext1
        · simp
        · ext j
          dsimp only
          rw [shiftAppend_def]
          by_cases hj : j.1 + 1 < l
          · simp only [hj, ↓reduceDIte]
            by_cases h0 : j.1 + 1 = 0
            · exfalso; omega
            · simp only [h0, ↓reduceDIte]
              have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin l) = j := Fin.ext rfl
              rw [hfin]
          · simp only [hj, ↓reduceDIte]
            have hfin : (⟨l - 1, by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
            rw [hfin] }
  have hcond_step : ∀ (b : Bool) (w : Fin l → Bool),
      twoFacedCondWordProb p w (Fin.cons b v) =
        twoFacedStepProb p l w b * twoFacedCondWordProb p (shiftAppend w b) v := fun b w ↦ by
    rw [twoFacedCondWordProb_def, Fin.prod_univ_succ]
    congr 1
    · have hhist0 : historyWindow w (Fin.cons b v) 0 = w := by
        ext j
        rw [historyWindow_def, Fin.val_zero, Nat.zero_add]
        exact extendWithPrefix_lt w (Fin.cons b v) j.2
      rw [hhist0, Fin.cons_zero]
    · rw [twoFacedCondWordProb_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.cons_succ]
      congr 1
      ext j
      rw [historyWindow_def, historyWindow_def, extendWithPrefix_def, extendWithPrefix_def]
      by_cases hlt : i.1 + 1 + j.1 < l
      · have hlt' : i.1 + j.1 < l := by omega
        simp only [hlt, hlt', ↓reduceDIte, Fin.val_succ]
        rw [shiftAppend_def]
        have h0 : i.1 + j.1 + 1 < l := by omega
        simp only [h0, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · by_cases hlt' : i.1 + j.1 < l
        · have heq : i.1 + 1 + j.1 = l := by omega
          simp only [Fin.val_succ, heq, lt_self_iff_false, ↓reduceDIte, Nat.sub_self,
            Nat.zero_lt_succ, Fin.zero_eta, Fin.cons_zero, hlt']
          rw [shiftAppend_def]
          have hnot : ¬(i.1 + j.1 + 1 < l) := by omega
          simp [hnot]
        · have h1 : i.1 + 1 + j.1 - l = (i.1 + j.1 - l) + 1 := by omega
          have h2 : ¬(i.1 + 1 + j.1 < l) := by omega
          simp only [Fin.val_succ, hlt', ↓reduceDIte, h2, h1]
          split_ifs with ha hb
          · have heq : (⟨(i.1 + j.1 - l) + 1, ha⟩ : Fin (n + 1)) =
                Fin.succ ⟨i.1 + j.1 - l, hb⟩ := by ext; rfl
            rw [heq, Fin.cons_succ]
          · omega
          · omega
          · rfl
  simp_rw [twoFacedWordProb_def, ← Finset.mul_sum]
  congr 1
  calc
    (∑ b : Bool, ∑ w : Fin l → Bool, twoFacedCondWordProb p w (Fin.cons b v)) =
        ∑ p' : Bool × (Fin l → Bool),
          twoFacedStepProb p l p'.2 p'.1 * twoFacedCondWordProb p (shiftAppend p'.2 p'.1) v := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun w _ ↦ hcond_step b w
    _ = ∑ q' : Bool × (Fin l → Bool),
          twoFacedStepProb p l (invEquiv.symm q').2 (invEquiv.symm q').1 *
            twoFacedCondWordProb p q'.2 v := by
      rw [← Equiv.sum_comp invEquiv.symm]
      refine Finset.sum_congr rfl fun ⟨w0, w'⟩ _ ↦ ?_
      have hsh : shiftAppend (invEquiv.symm (w0, w')).2 (invEquiv.symm (w0, w')).1 = w' := by
        have hinv := invEquiv.apply_symm_apply (w0, w')
        exact congrArg Prod.snd hinv
      rw [hsh]
    _ = ∑ w' : Fin l → Bool,
          (∑ w0 : Bool,
            twoFacedStepProb p l (invEquiv.symm (w0, w')).2 (invEquiv.symm (w0, w')).1) *
            twoFacedCondWordProb p w' v := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.sum_mul]
    _ = ∑ w' : Fin l → Bool, twoFacedCondWordProb p w' v := by
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      have hflip :
          (invEquiv.symm (true, w')).2 =
            fun j : Fin l ↦ if j.1 = 0 then !((invEquiv.symm (false, w')).2 j)
              else (invEquiv.symm (false, w')).2 j := by
        ext j
        change (if hj : j.1 = 0 then true else w' ⟨j.1 - 1, by omega⟩) =
          if j.1 = 0 then !(if hj : j.1 = 0 then false else w' ⟨j.1 - 1, by omega⟩)
          else (if hj : j.1 = 0 then false else w' ⟨j.1 - 1, by omega⟩)
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte, ↓reduceIte, Bool.not_false]
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hsum1 :
          twoFacedStepProb p l (invEquiv.symm (false, w')).2 (w' ⟨l - 1, by omega⟩) +
            twoFacedStepProb p l (invEquiv.symm (true, w')).2 (w' ⟨l - 1, by omega⟩) = 1 := by
        rw [twoFacedStepProb_eq_bernoulliBitProb, twoFacedStepProb_eq_bernoulliBitProb]
        have hones :
            onesSum (invEquiv.symm (true, w')).2 =
              onesSum (invEquiv.symm (false, w')).2 + 1 := by
          rw [onesSum_def, onesSum_def]
          let j₀ : Fin l := ⟨0, hl⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have hrest :
              (∑ j ∈ Finset.univ.erase j₀,
                if (invEquiv.symm (true, w')).2 j then 1 else 0) =
              ∑ j ∈ Finset.univ.erase j₀,
                if (invEquiv.symm (false, w')).2 j then 1 else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j.1 ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hj (Fin.ext h0)
            rw [hflip]; simp [hne]
          rw [hrest]
          have h0f : (invEquiv.symm (false, w')).2 j₀ = false := by simp [invEquiv, j₀]
          have h0t : (invEquiv.symm (true, w')).2 j₀ = true := by simp [invEquiv, j₀]
          rw [h0f, h0t]
          simp [add_comm]
        simp only [hones, Nat.even_add_one]
        by_cases he : Even (onesSum (invEquiv.symm (false, w')).2)
        · simp [he, bernoulliBitProb_add_not]
        · simp only [he, ↓reduceIte]
          rw [add_comm]
          exact bernoulliBitProb_add_not _ _
      rw [Fintype.sum_bool]
      have hadd :
          twoFacedStepProb p l (invEquiv.symm (false, w')).2 (invEquiv.symm (false, w')).1 +
            twoFacedStepProb p l (invEquiv.symm (true, w')).2
              (invEquiv.symm (true, w')).1 = 1 := hsum1
      rw [add_comm (twoFacedStepProb p l _ _), hadd, one_mul]

/-- Trailing-symbol marginalization (`Fin.snoc`): summing `twoFacedWordProb l p (Fin.snoc v b)`
over `b : Bool` equals `twoFacedWordProb l p v`. -/
theorem twoFacedWordProb_snoc_marginal (l : ℕ) {n : ℕ} (p : ℝ) (v : Fin n → Bool) :
    ∑ b : Bool, twoFacedWordProb l p (Fin.snoc v b) = twoFacedWordProb l p v := by
  have hcond : ∀ w : Fin l → Bool,
      ∑ b : Bool, twoFacedCondWordProb p w (Fin.snoc v b) = twoFacedCondWordProb p w v := fun w ↦ by
    have hterm : ∀ b : Bool,
        twoFacedCondWordProb p w (Fin.snoc v b) =
          twoFacedCondWordProb p w v *
            twoFacedStepProb p l (fun j : Fin l ↦ extendWithPrefix w v (n + j.1)) b := fun b ↦ by
      rw [twoFacedCondWordProb_def, Fin.prod_univ_castSucc, twoFacedCondWordProb_def]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.snoc_castSucc]
        congr 1
        ext j
        rw [historyWindow_def, historyWindow_def, extendWithPrefix_def, extendWithPrefix_def]
        by_cases h1 : i.1 + j.1 < l
        · simp [h1]
        · have h1' : ¬((i.castSucc : Fin (n + 1)).1 + j.1 < l) := h1
          have hsub : i.1 + j.1 - l < n := by omega
          have hsub' : (i.castSucc : Fin (n + 1)).1 + j.1 - l < n + 1 := by omega
          simp only [h1, h1', ↓reduceDIte, hsub, hsub']
          have heq : (⟨(i.castSucc : Fin (n + 1)).1 + j.1 - l, hsub'⟩ : Fin (n + 1)) =
              (⟨i.1 + j.1 - l, hsub⟩ : Fin n).castSucc := by ext; rfl
          rw [heq, Fin.snoc_castSucc]
      · rw [Fin.snoc_last]
        congr 1
        ext j
        rw [historyWindow_def, extendWithPrefix_def, extendWithPrefix_def]
        by_cases h1 : n + j.1 < l
        · simp [h1]
        · have h1' : ¬((Fin.last n : Fin (n + 1)).1 + j.1 < l) := h1
          have hsub : n + j.1 - l < n := by omega
          have hsub' : (Fin.last n : Fin (n + 1)).1 + j.1 - l < n + 1 := by omega
          simp only [h1, h1', ↓reduceDIte, hsub, hsub']
          have heq : (⟨(Fin.last n : Fin (n + 1)).1 + j.1 - l, hsub'⟩ : Fin (n + 1)) =
              (⟨n + j.1 - l, hsub⟩ : Fin n).castSucc := by ext; rfl
          rw [heq, Fin.snoc_castSucc]
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool]
    have h1 := twoFacedStepProb_add_not p l (fun j : Fin l ↦ extendWithPrefix w v (n + j.1)) true
    rw [Bool.not_true] at h1
    rw [h1, mul_one]
  simp_rw [twoFacedWordProb_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcond]

/-- Extract the contiguous $r$-bit subword $(v_k, \dots, v_{k+r-1})$ starting at offset $k$. -/
@[expose] def extractSubword {n : ℕ} (k r : ℕ) (hkr : k + r ≤ n) (v : Fin n → Bool) :
    Fin r → Bool :=
  fun j ↦ v ⟨k + j.1, by omega⟩

lemma extractSubword_def {n : ℕ} (k r : ℕ) (hkr : k + r ≤ n) (v : Fin n → Bool) (j : Fin r) :
    extractSubword k r hkr v j = v ⟨k + j.1, by omega⟩ := rfl

private lemma twoFacedWordProb_takePrefix {l n m : ℕ} (hm : m ≤ n) (p : ℝ)
    (u : Fin m → Bool) :
    (∑ v : Fin n → Bool,
      if (fun j : Fin m ↦ v ⟨j.1, by omega⟩) = u then twoFacedWordProb l p v else 0) =
      twoFacedWordProb l p u := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    have hu : ∀ v : Fin 0 → Bool, (fun j : Fin 0 ↦ v ⟨j.1, by omega⟩) = u := fun v ↦ by
      ext j; exact Fin.elim0 j
    simp_rw [hu]
    simp only [↓reduceIte]
    rw [sum_twoFacedWordProb l 0 p, twoFacedWordProb_eq_uniform_of_le (Nat.zero_le l) p u]
    simp
  | succ n ih =>
    rcases hm.eq_or_lt with rfl | hlt
    · have hiff : ∀ v : Fin (n + 1) → Bool,
          ((fun j : Fin (n + 1) ↦ v ⟨j.1, by omega⟩) = u) ↔ v = u := fun v ↦ by
        simp [funext_iff]
      simp_rw [hiff]
      simp [Finset.sum_ite_eq']
    · have hmn : m ≤ n := by omega
      let snocEquiv : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
        { toFun := fun ⟨v, b⟩ ↦ Fin.snoc (α := fun _ ↦ Bool) v b
          invFun := fun v' ↦ (fun i : Fin n ↦ v' i.castSucc, v' (Fin.last n))
          left_inv := fun ⟨v, b⟩ ↦ by
            ext1
            · ext i; simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun v' ↦ by
            ext i
            rcases Fin.lastCases (motive := fun t ↦ t = Fin.last n ∨ ∃ j, t = j.castSucc)
                (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i with rfl | ⟨j, rfl⟩ <;>
              simp [Fin.snoc_last, Fin.snoc_castSucc] }
      rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
      have hcond_eq : ∀ (v : Fin n → Bool) (b : Bool),
          ((fun j : Fin m ↦ Fin.snoc (α := fun _ ↦ Bool) v b ⟨j.1, by omega⟩) = u) ↔
            (fun j : Fin m ↦ v ⟨j.1, by omega⟩) = u := fun v b ↦ by
        simp only [funext_iff]
        refine forall_congr' fun j ↦ ?_
        have hj : (⟨j.1, by omega⟩ : Fin (n + 1)) = (⟨j.1, by omega⟩ : Fin n).castSucc := rfl
        rw [hj, Fin.snoc_castSucc]
      simp_rw [show ∀ x : Fin n → Bool, ∀ y : Bool,
          (if (fun j : Fin m ↦ snocEquiv (x, y) ⟨j.1, by omega⟩) = u then
            twoFacedWordProb l p (snocEquiv (x, y))
          else 0) =
          if (fun j : Fin m ↦ x ⟨j.1, by omega⟩) = u then
            twoFacedWordProb l p (Fin.snoc (α := fun _ ↦ Bool) x y)
          else 0 from fun x y ↦ by
            change (if (fun j : Fin m ↦ Fin.snoc (α := fun _ ↦ Bool) x y ⟨j.1, by omega⟩) = u
              then twoFacedWordProb l p (Fin.snoc (α := fun _ ↦ Bool) x y) else 0) = _
            simp only [hcond_eq x y]]
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans (ih hmn)
      by_cases hc : (fun j : Fin m ↦ v ⟨j.1, by omega⟩) = u
      · simp only [hc, ↓reduceIte]
        exact twoFacedWordProb_snoc_marginal l p v
      · simp only [hc, ↓reduceIte, Finset.sum_const_zero]

/-- **Arbitrary-offset uniform $r$-block property** (Section 2.A, line 203): for any two-faced
process $T_l(p)$ ($l \ge 1$), any block length $r \le l$, any starting offset $k$ with
$k + r \le n$, and every target word $g \in \{0, 1\}^r$, the marginal probability of observing
$g$ at positions $k, \dots, k + r - 1$ equals $2^{-r}$. -/
theorem twoFacedWordProb_subword_eq_uniform_of_le {l n k r : ℕ} (hl : 1 ≤ l) (hr : r ≤ l)
    (hkr : k + r ≤ n) (p : ℝ) (g : Fin r → Bool) :
    (∑ v : Fin n → Bool,
      if extractSubword k r hkr v = g then twoFacedWordProb l p v else 0) =
      (2 : ℝ) ^ (-(r : ℤ)) := by
  have hprefix :
      (∑ v : Fin n → Bool, if extractSubword k r hkr v = g then twoFacedWordProb l p v else 0) =
      ∑ u : Fin (k + r) → Bool,
        if (fun j : Fin r ↦ u ⟨k + j.1, by omega⟩) = g then twoFacedWordProb l p u else 0 := by
    have hsuff : ∀ u : Fin (k + r) → Bool,
        (∑ v : Fin n → Bool,
          if (fun j : Fin (k + r) ↦ v ⟨j.1, by omega⟩) = u then
            twoFacedWordProb l p v
          else 0) = twoFacedWordProb l p u := fun u ↦ twoFacedWordProb_takePrefix hkr p u
    have hsplit : ∀ v : Fin n → Bool,
        (if extractSubword k r hkr v = g then twoFacedWordProb l p v else 0) =
        ∑ u : Fin (k + r) → Bool,
          (if (fun j : Fin r ↦ u ⟨k + j.1, by omega⟩) = g then
            if (fun j : Fin (k + r) ↦ v ⟨j.1, by omega⟩) = u then twoFacedWordProb l p v else 0
          else 0) := fun v ↦ by
      let u_v : Fin (k + r) → Bool := fun j ↦ v ⟨j.1, by omega⟩
      rw [Finset.sum_eq_single u_v]
      · simp only [u_v, ↓reduceIte]
        have hext : (fun j : Fin r ↦ v ⟨(k + j.1 : ℕ), by omega⟩) = extractSubword k r hkr v := rfl
        rw [hext]
      · intro u _ hne
        have hfalse : ¬((fun j : Fin (k + r) ↦ v ⟨j.1, by omega⟩) = u) := fun h ↦ hne h.symm
        simp [hfalse]
      · simp
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hg
    · exact hsuff u
    · simp
  rw [hprefix]
  clear hprefix
  induction k with
  | zero =>
    let g0 : Fin (0 + r) → Bool := fun j ↦ g ⟨j.1, by omega⟩
    have heq : ∀ u : Fin (0 + r) → Bool,
        ((fun j : Fin r ↦ u ⟨0 + j.1, by omega⟩) = g) ↔ u = g0 := fun u ↦ by
      simp only [funext_iff, g0]
      constructor
      · intro h j; simpa using h ⟨j.1, by omega⟩
      · intro h j; simpa [Nat.zero_add] using h ⟨0 + j.1, by omega⟩
    simp_rw [heq]
    simp [Finset.sum_ite_eq',
      twoFacedWordProb_eq_uniform_of_le (show 0 + r ≤ l by omega) p g0]
  | succ k ih =>
    have hstep :
        (∑ u' : Fin (k + 1 + r) → Bool,
          if (fun j : Fin r ↦ u' ⟨k + 1 + j.1, by omega⟩) = g then
            twoFacedWordProb l p u'
          else 0) =
        ∑ u : Fin (k + r) → Bool,
          if (fun j : Fin r ↦ u ⟨k + j.1, by omega⟩) = g then
            twoFacedWordProb l p u
          else 0 := by
      let eCons : Bool × (Fin (k + r) → Bool) ≃ (Fin (k + 1 + r) → Bool) :=
        { toFun := fun ⟨b, u⟩ ↦ (@Fin.cons (k + r) (fun _ ↦ Bool) b u) ∘ finCongr (by omega)
          invFun := fun u' ↦
            (u' ⟨0, by omega⟩, fun j : Fin (k + r) ↦ u' ⟨j.1 + 1, by omega⟩)
          left_inv := fun ⟨b, u⟩ ↦ by
            ext1
            · simp
            · ext j
              change @Fin.cons (k + r) (fun _ ↦ Bool) b u
                (finCongr (by omega : k + 1 + r = (k + r) + 1) ⟨j.1 + 1, by omega⟩) = u j
              have hfc : finCongr (by omega : k + 1 + r = (k + r) + 1) ⟨j.1 + 1, by omega⟩ =
                  Fin.succ j := by ext; rfl
              rw [hfc, Fin.cons_succ]
          right_inv := fun u' ↦ by
            ext i
            dsimp
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
            · have hi' : (finCongr (by omega : k + 1 + r = (k + r) + 1) i) = 0 := by
                ext; exact hi0
              rw [hi', Fin.cons_zero]
              congr 1; ext; exact hi0.symm
            · have hsucc : finCongr (by omega : k + 1 + r = (k + r) + 1) i =
                  Fin.succ ⟨i.1 - 1, by omega⟩ := by
                ext; dsimp; omega
              rw [hsucc, Fin.cons_succ]
              congr 1; ext; dsimp; omega }
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsub : ∀ b : Bool,
          ((fun j : Fin r ↦ eCons (b, u) ⟨k + 1 + j.1, by omega⟩) = g) ↔
            (fun j : Fin r ↦ u ⟨k + j.1, by omega⟩) = g := fun b ↦ by
        simp only [funext_iff, eCons, Equiv.coe_fn_mk, Function.comp_apply]
        refine forall_congr' fun j ↦ ?_
        have hfc : finCongr (by omega : k + 1 + r = (k + r) + 1) ⟨k + 1 + j.1, by omega⟩ =
            Fin.succ ⟨k + j.1, by omega⟩ := by ext; dsimp; omega
        rw [hfc, Fin.cons_succ]
      simp_rw [hsub]
      split_ifs
      · have hprob : ∀ b : Bool,
            twoFacedWordProb l p (eCons (b, u)) = twoFacedWordProb l p (Fin.cons b u) := by
          intro b
          rw [twoFacedWordProb_def, twoFacedWordProb_def]
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [twoFacedCondWordProb_def, twoFacedCondWordProb_def]
          let fc := finCongr (by omega : (k + r) + 1 = k + 1 + r)
          rw [← Equiv.prod_comp fc]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hbit' : ∀ t : Fin ((k + r) + 1),
              eCons (b, u) (fc t) = @Fin.cons (k + r) (fun _ ↦ Bool) b u t := fun t ↦ by
            change @Fin.cons (k + r) (fun _ ↦ Bool) b u
              (finCongr (by omega : k + 1 + r = (k + r) + 1) (fc t)) =
              @Fin.cons (k + r) (fun _ ↦ Bool) b u t
            have ht : finCongr (by omega : k + 1 + r = (k + r) + 1) (fc t) = t := by ext; rfl
            rw [ht]
          rw [hbit' i]
          congr 1
          ext m
          have hval : (fc i).1 = i.1 := rfl
          rw [historyWindow_def, historyWindow_def, extendWithPrefix_def, extendWithPrefix_def,
            hval]
          by_cases h1 : i.1 + m.1 < l
          · simp only [h1, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : i.1 + m.1 - l < k + 1 + r
            · have h3 : i.1 + m.1 - l < (k + r) + 1 := by omega
              simp only [h2, h3, ↓reduceDIte]
              have heq : (⟨i.1 + m.1 - l, h2⟩ : Fin (k + 1 + r)) =
                  fc ⟨i.1 + m.1 - l, h3⟩ := by ext; rfl
              rw [heq, hbit']
            · have h3 : ¬(i.1 + m.1 - l < (k + r) + 1) := by omega
              simp only [h2, h3, ↓reduceDIte]
        simp_rw [hprob]
        exact twoFacedWordProb_shift_marginal hl p u
      · simp
    rw [hstep]
    exact ih (by omega)

/-- **Non-uniformity for blocks longer than memory $l$** (Section 2.A, line 203): for $l = 1$ and
$p \ne 1/2$, words of length $r = 2 > l$ do not have uniform probability $2^{-2} = 1/4$. -/
theorem twoFacedWordProb_not_uniform_gt {p : ℝ} (hp : p ≠ 1 / 2) :
    twoFacedWordProb 1 p ![false, false] ≠ (2 : ℝ) ^ (-(2 : ℤ)) := by
  have hval : twoFacedWordProb 1 p ![false, false] = p / 2 := by
    rw [twoFacedWordProb_def]
    have hsum : (∑ w : Fin 1 → Bool, twoFacedCondWordProb p w ![false, false]) =
        ∑ b : Bool, twoFacedCondWordProb p (fun _ : Fin 1 ↦ b) ![false, false] :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun w ↦ by
        congr 1; ext i; rw [Fin.eq_zero i]; rfl)
    rw [hsum, Fintype.sum_bool]
    simp [twoFacedCondWordProb_def, historyWindow_def, extendWithPrefix_def,
      twoFacedStepProb_eq_bernoulliBitProb, onesSum_def, bernoulliBitProb_false]
    norm_num; ring
  rw [hval]
  norm_num
  intro heq
  apply hp
  linarith

/-! ### Exact Shannon Entropy and Asymptotic Entropy Rate -/

private def twoFacedConcatEquiv (l n : ℕ) (hl : l ≤ n) :
    ((Fin l ⊕ Fin (n - l)) → Bool) ≃ (Fin n → Bool) where
  toFun f i :=
    if hi : i.1 < l then f (Sum.inl ⟨i.1, hi⟩)
    else phi (fun j ↦ f (Sum.inl j)) (fun k ↦ f (Sum.inr k)) ⟨i.1 - l, by omega⟩
  invFun v i := match i with
    | Sum.inl j => v ⟨j.1, by omega⟩
    | Sum.inr k =>
        psi (fun j : Fin l ↦ v ⟨j.1, by omega⟩) (fun t : Fin (n - l) ↦ v ⟨l + t.1, by omega⟩) k
  left_inv f := by
    ext s
    cases s with
    | inl j => simp [j.2]
    | inr k =>
      have hu : (fun j : Fin l ↦
          if hj : (⟨j.1, by omega⟩ : Fin n).1 < l then f (Sum.inl ⟨j.1, hj⟩)
          else phi (fun j ↦ f (Sum.inl j)) (fun k ↦ f (Sum.inr k))
            ⟨(⟨j.1, by omega⟩ : Fin n).1 - l, by omega⟩) = fun j ↦ f (Sum.inl j) := by
        ext j; simp [j.2]
      have ht : (fun t : Fin (n - l) ↦
          if hlt : (⟨l + t.1, by omega⟩ : Fin n).1 < l then f (Sum.inl ⟨l + t.1, hlt⟩)
          else phi (fun j ↦ f (Sum.inl j)) (fun k ↦ f (Sum.inr k))
            ⟨l + t.1 - l, by omega⟩) =
          phi (fun j ↦ f (Sum.inl j)) (fun k ↦ f (Sum.inr k)) := by
        ext t
        have hnot : ¬(l + t.1 < l) := by omega
        have hsub : l + t.1 - l = t.1 := by omega
        simp [hnot, hsub]
      dsimp
      rw [hu, ht, psi_phi]
  right_inv v := by
    ext i
    dsimp
    by_cases hi : i.1 < l
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      rw [phi_psi]
      congr 1; ext; dsimp; omega

private lemma pmfEntropyBase_bernoulliBitPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (bernoulliBitPMF p hp0 hp1) =
      InformationTheory.binEntropy2 p := by
  rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_bool,
    toReal_bernoulliBitPMF_apply, toReal_bernoulliBitPMF_apply,
    bernoulliBitProb_false, bernoulliBitProb_true, InformationTheory.binEntropy2_def,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num
  ring

private lemma pmfEntropyBase_uniform_bool :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_bool,
    Nat.cast_ofNat, div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]

/-- **Exact finite-block Shannon entropy ($n \le l$)**: because short subwords of length $n \le l$
are uniformly distributed on $\{0, 1\}^n$, `pmfEntropyBase 2 (twoFacedWordPMF l n p) = n`. -/
theorem pmfEntropyBase_twoFacedWordPMF_of_le {l n : ℕ} (hn : n ≤ l) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (twoFacedWordPMF l n p hp0 hp1) = (n : ℝ) := by
  have hunif : twoFacedWordPMF l n p hp0 hp1 = PMF.uniformFintype (Fin n → Bool) := by
    ext v
    rw [twoFacedWordPMF_apply l n hp0 hp1 v, twoFacedWordProb_eq_uniform_of_le hn p v,
      PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have heq : ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) = ((2 ^ n : ℕ) : ENNReal)⁻¹ := by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by positivity)),
        ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, ← zpow_natCast, ← zpow_neg]
    exact heq
  rw [hunif, InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_right₀ _
      (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]

/-- **Exact finite-block Shannon entropy ($l \le n$)** (Section 2.A, line 203):
$$H_2(v_1, \dots, v_n) = l + (n - l) \, h(p).$$ -/
theorem pmfEntropyBase_twoFacedWordPMF_of_ge {l n : ℕ} (hl : l ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (twoFacedWordPMF l n p hp0 hp1) =
      (l : ℝ) + ((n - l : ℕ) : ℝ) * InformationTheory.binEntropy2 p := by
  let compPMF : Fin l ⊕ Fin (n - l) → PMF Bool := fun s ↦ match s with
    | Sum.inl _ => PMF.uniformFintype Bool
    | Sum.inr _ => bernoulliBitPMF p hp0 hp1
  let basePMF : PMF ((Fin l ⊕ Fin (n - l)) → Bool) := PMF.pi compPMF
  let e := twoFacedConcatEquiv l n hl
  have hmap : twoFacedWordPMF l n p hp0 hp1 = basePMF.map e := by
    ext v
    have hmap_apply : (basePMF.map e) v = basePMF (e.symm v) := by
      rw [PMF.map_apply, tsum_eq_single (e.symm v)]
      · simp
      · intro f hf
        have hne : v ≠ e f := fun h ↦ hf (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
    rw [hmap_apply, twoFacedWordPMF_apply l n hp0 hp1 v]
    have hbase : basePMF (e.symm v) =
        ((2 ^ l : ℕ) : ENNReal)⁻¹ *
          ∏ k : Fin (n - l), ENNReal.ofReal (bernoulliBitProb p (e.symm v (Sum.inr k))) := by
      rw [PMF.pi_apply, Fintype.prod_sum_type]
      have hleft : (∏ i : Fin l, compPMF (Sum.inl i) (e.symm v (Sum.inl i))) =
          ((2 ^ l : ℕ) : ENNReal)⁻¹ := by
        simp [compPMF, PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.inv_pow]
      have hright : (∏ k : Fin (n - l), compPMF (Sum.inr k) (e.symm v (Sum.inr k))) =
          ∏ k : Fin (n - l), ENNReal.ofReal (bernoulliBitProb p (e.symm v (Sum.inr k))) :=
        Finset.prod_congr rfl fun k _ ↦ by simp [compPMF, bernoulliBitPMF_apply]
      rw [hleft, hright]
    have hprob :
        twoFacedWordProb l p v =
          (2 : ℝ) ^ (-(l : ℤ)) *
            ∏ k : Fin (n - l), bernoulliBitProb p (e.symm v (Sum.inr k)) := by
      let u : Fin l → Bool := fun j ↦ v ⟨j.1, by omega⟩
      let xTail : Fin (n - l) → Bool := fun k ↦ e.symm v (Sum.inr k)
      have hv_tail : (fun k : Fin (n - l) ↦ v ⟨l + k.1, by omega⟩) = phi u xTail := by
        simp [xTail, e, twoFacedConcatEquiv, u]
      have hfactor :
          twoFacedWordProb l p v =
            (2 : ℝ) ^ (-(l : ℤ)) * twoFacedCondWordProb p u (phi u xTail) := by
        rw [twoFacedWordProb_eq_prefix_mul_prod hl p v, twoFacedCondWordProb_def]
        congr 1
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hbit : v ⟨l + k.1, by omega⟩ = phi u xTail k := congrFun hv_tail k
        rw [hbit]
        congr 1
        ext j
        rw [historyWindow_def, extendWithPrefix_def]
        by_cases hlt : k.1 + j.1 < l
        · simp only [hlt, ↓reduceDIte]
          rfl
        · have hsub : k.1 + j.1 - l < n - l := by omega
          simp only [hlt, ↓reduceDIte, hsub]
          have hbit2 := congrFun hv_tail ⟨k.1 + j.1 - l, hsub⟩
          rw [← hbit2]
          congr 1; ext; dsimp; omega
      have hbern : twoFacedCondWordProb p u (phi u xTail) = bernoulliWordProb p xTail := by
        have h1 := thm1_phi_twoFaced_cond_prob p u (phi u xTail)
        have hiff : ∀ y : Fin (n - l) → Bool, phi u y = phi u xTail ↔ y = xTail := fun y ↦
          ⟨fun hy ↦ by have := congrArg (psi u) hy; simpa [psi_phi] using this,
            fun hy ↦ by rw [hy]⟩
        simp_rw [hiff, Finset.sum_ite_eq' Finset.univ xTail (bernoulliWordProb p)] at h1
        simpa using h1.symm
      rw [hfactor, hbern, bernoulliWordProb_def]
    rw [hbase, hprob, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ bernoulliBitProb_nonneg hp0 hp1 _)]
    congr 1
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (by positivity)),
      ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ← zpow_natCast, ← zpow_neg]
  rw [hmap, InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.injective,
    InformationTheory.pmfShannonEntropyReal_def, ← InformationTheory.pmfEntropyBase_def,
    InformationTheory.pmfEntropyBase_pi, Fintype.sum_sum_type]
  simp only [compPMF, pmfEntropyBase_uniform_bool, pmfEntropyBase_bernoulliBitPMF,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Bridge connecting `pmfEntropyBase 2 (twoFacedWordPMF l n p)` to
`InformationTheory.shannonEntropyRVReal` on `(twoFacedWordPMF l n p).toMeasure`. -/
theorem shannonEntropyRVReal_twoFacedWordPMF (l n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.shannonEntropyRVReal (id : (Fin n → Bool) → Fin n → Bool)
        (twoFacedWordPMF l n p hp0 hp1).toMeasure / Real.log 2 =
      InformationTheory.pmfEntropyBase 2 (twoFacedWordPMF l n p hp0 hp1) := by
  rw [InformationTheory.shannonEntropyRVReal_def, Measure.map_id,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfEntropyBase_def]
  norm_num

/-- **Asymptotic Shannon entropy rate of $T_l(p)$** (Section 2.A, line 203):
$$\lim_{n \to \infty} \frac{1}{n} H_2(v_1, \dots, v_n) = h(p)
  = -p \log_2 p - (1 - p) \log_2(1 - p).$$ -/
theorem twoFacedEntropyRate_tendsto (l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ InformationTheory.pmfEntropyBase 2 (twoFacedWordPMF l n p hp0 hp1) / (n : ℝ))
      Filter.atTop (nhds (InformationTheory.binEntropy2 p)) := by
  let h : ℝ := InformationTheory.binEntropy2 p
  have h_eq : ∀ᶠ n : ℕ in Filter.atTop,
      InformationTheory.pmfEntropyBase 2 (twoFacedWordPMF l n p hp0 hp1) / (n : ℝ) =
        (l : ℝ) * (1 - h) / (n : ℝ) + h := by
    filter_upwards [Filter.eventually_ge_atTop (max l 1)] with n hn
    have hl : l ≤ n := le_of_max_le_left hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pmfEntropyBase_twoFacedWordPMF_of_ge hl hp0 hp1, Nat.cast_sub hl]
    change ((l : ℝ) + ((n : ℝ) - (l : ℝ)) * h) / (n : ℝ) = (l : ℝ) * (1 - h) / (n : ℝ) + h
    field_simp [hn_ne]
    ring
  rw [Filter.tendsto_congr' h_eq]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (l : ℝ) * (1 - h) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using hlim.add tendsto_const_nhds

end Papers.arxiv_2601_06447
