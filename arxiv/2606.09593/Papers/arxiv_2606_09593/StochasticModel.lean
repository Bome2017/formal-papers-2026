module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian C. Moore, Fernando Paredes Garcia,
   "Parent-Hash DAG: A Cost Analysis of Constant-Time Append for On-Chain Registries",
   arXiv:2606.09593, https://arxiv.org/abs/2606.09593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_09593.EvmModel
public import Papers.arxiv_2606_09593.ImtModel

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Stochastic Model of IMT Per-Insert Cost, Asymptotics, Degenerate PHDAG, and Crossover Depth

This module formalizes Sections 4.2–4.5 of Moore and Paredes Garcia (`arXiv:2606.09593`,
`main.tex`), establishing:

* The uniform finite probability space $(\Omega, 2^{\Omega}, \mathbb{P})$ on
  $\Omega = \mathrm{Fin}(2^d)$ (`uniformLeafMeasure`) and bit-level decomposition
  $B_k(i) = \lfloor i / 2^k \rfloor \bmod 2$ (`leafBit`) as i.i.d. $\mathrm{Bernoulli}(1/2)$
  random variables (`leafBit_hasLaw_bernoulli`, `leafBit_iIndepFun`).
* Exact $\mathrm{Binomial}(d, 1/2)$ law of the Hamming weight $\mathrm{pop}(I)$ via
  `TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli` (`popcount_hasLaw_binomial`), plus
  **Remark 1** (`rem:uniform`, `main.tex:925-954`): exact binomial law over any contiguous epoch
  of $2^d$ sequential leaf indices (`shifted_epoch_popcount_hasLaw_binomial`).
* **Theorem 2** (`thm:moments`, `main.tex:956-1036`): exact moments
  $\mathbb{E}[W] = d/2$, $\mathrm{Var}[W] = d/4$, $\mathbb{E}[S] = d/2 + 2$, and
  $\mathrm{Var}[S] = d/4$ using `ProbabilityTheory.integral_of_hasLaw_binomial` and
  `TauCeti.Probability.variance_of_hasLaw_binomial`.
* **Theorem 3** (`thm:cost`, `eq:meang`, `eq:varg`, `main.tex:1043-1083`):
  $\mathbb{E}[g] = c_0 + \frac{d}{2}(c_L + c_R)$, $\mathrm{Var}[g] = (c_L - c_R)^2 \frac{d}{4}$,
  and $\sqrt{\mathrm{Var}[g]} = |c_L - c_R| \sqrt{d} / 2$.
* **Remark 2** (`rem:sstore-vs-levels`, `main.tex:1102-1113`): the SSTORE-only cost model
  strictly undercounts the depth slope and overstates the crossover depth whenever $c_R > 0$.
* **Section 4.3** (`main.tex:1115-1140`): deterministic collapse when $c_L = c_R$,
  $\mathbb{E}[g] = \Theta(d)$, $\sigma(g) = \Theta(\sqrt{d})$, coefficient of variation
  $\mathrm{CV}(g) \sim |c_L - c_R| / (\sqrt{d}(c_L + c_R)) = \Theta(1/\sqrt{d}) \to 0$.
* **Section 4.4** (`main.tex:1141-1174`): PHDAG as the degenerate zero-variance case
  ($\mathbb{E}[S_{\mathrm{PHDAG}}] = 4$, $\mathrm{Var}[S_{\mathrm{PHDAG}}] = 0$,
  $\mathrm{Var}[g_{\mathrm{PHDAG}}] = 0$).
* **Section 4.5** (`section:crossover`, `eq:crossover`, `main.tex:1175-1221`): closed-form
  crossover depth $d^* = (g_{\mathrm{PHDAG}} - c_0) / ((c_L + c_R) / 2)$, exact regime
  characterization, and calibrated evaluation $7.19 < d^* < 7.20$ showing PHDAG is strictly
  cheaper in mean for all $d \ge 8$ (and hence all production depths $d \ge 20$).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2606_09593

/-! ### Uniform Leaf-Index Space and i.i.d. Bernoulli(1/2) Bit Decomposition -/

/-- The fair coin parameter $1/2 \in [0, 1]$ (`unitInterval`). -/
noncomputable def halfParam : unitInterval :=
  ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

/-- Value of `halfParam` as a real number. -/
theorem halfParam_val : (halfParam : ℝ) = 1 / 2 := by rfl

/-- Uniform probability measure $\mathbb{P}$ on the IMT capacity index space
$\Omega = \{0, 1, \dots, 2^d - 1\} \cong \mathrm{Fin}(2^d)$ (`main.tex:975-981`). -/
noncomputable def uniformLeafMeasure (d : ℕ) : Measure (Fin (2 ^ d)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d))).toMeasure

/-- `uniformLeafMeasure d` is a probability measure for every depth $d \in \mathbb{N}$. -/
instance instIsProbabilityMeasureUniformLeaf (d : ℕ) :
    IsProbabilityMeasure (uniformLeafMeasure d) := by
  unfold uniformLeafMeasure
  infer_instance

/-- Every leaf index $i \in \mathrm{Fin}(2^d)$ has exact probability mass $1 / 2^d$
(`main.tex:980`). -/
theorem uniformLeafMeasure_singleton (d : ℕ) (i : Fin (2 ^ d)) :
    uniformLeafMeasure d {i} = ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold uniformLeafMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- Real-valued probability mass of each leaf index: $\mathbb{P}(I = i) = 1 / 2^d$. -/
theorem uniformLeafMeasure_real_singleton (d : ℕ) (i : Fin (2 ^ d)) :
    (uniformLeafMeasure d).real {i} = 1 / (2 ^ d : ℝ) := by
  rw [Measure.real, uniformLeafMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- The $k$-th binary digit random variable $B_k(i) = \lfloor i / 2^k \rfloor \bmod 2$ on
$\Omega = \mathrm{Fin}(2^d)$ (`main.tex:989-993`). -/
def leafBit (d : ℕ) (k : Fin d) (i : Fin (2 ^ d)) : ℕ :=
  (i.val / 2 ^ (k : ℕ)) % 2

/-- Base-2 expansion of a leaf index $i = \sum_{k=0}^{d-1} B_k(i) \cdot 2^k$ (`main.tex:992`). -/
theorem leafBit_base2_expansion (d : ℕ) (i : Fin (2 ^ d)) :
    (i : ℕ) = ∑ k : Fin d, leafBit d k i * 2 ^ (k : ℕ) := by
  let x : Cslib.BitString d := (Cslib.BitString.equivFin d).symm i
  have hx : Cslib.BitString.equivFin d x = i := (Cslib.BitString.equivFin d).apply_symm_apply i
  calc
    (i : ℕ) = (Cslib.BitString.equivFin d x : ℕ) := by rw [hx]
    _ = ∑ k : Fin d, (x k).toNat * 2 ^ (k : ℕ) := Cslib.BitString.val_equivFin_eq_sum x
    _ = ∑ k : Fin d, leafBit d k i * 2 ^ (k : ℕ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hbit := equivFin_div_pow_mod_two x k
        rw [hx] at hbit
        rw [leafBit, hbit]

/-- `popcount i.val` equals the sum of the $d$ binary digits $\sum_{k=0}^{d-1} B_k(i)$
(`main.tex:1011`). -/
theorem popcount_eq_sum_leafBit (d : ℕ) (i : Fin (2 ^ d)) :
    popcount i.val = ∑ k : Fin d, leafBit d k i := by
  have hmod : i.val % 2 ^ d = i.val := Nat.mod_eq_of_lt i.isLt
  rw [← hmod, popcount_mod_pow_eq_sum_bits, ← Fin.sum_univ_eq_sum_range]
  rfl

private noncomputable def fairBitPMF : PMF Bool :=
  Cslib.Probability.PMF.uniformOfFintype Bool

private noncomputable def bitStringUniformPMF (d : ℕ) : PMF (Cslib.BitString d) :=
  Cslib.Probability.PMF.pi (fun _ : Fin d => fairBitPMF)

private theorem bitStringUniformPMF_eq_uniform (d : ℕ) :
    bitStringUniformPMF d = Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString d) := by
  ext x
  simp only [bitStringUniformPMF, Cslib.Probability.PMF.pi_apply, fairBitPMF,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.inv_pow]

private theorem map_equivFin_bitStringUniform (d : ℕ) :
    (bitStringUniformPMF d).toMeasure.map (Cslib.BitString.equivFin d) = uniformLeafMeasure d := by
  rw [bitStringUniformPMF_eq_uniform, PMF.toMeasure_map _ _ Measurable.of_discrete,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  rfl

private theorem fairBitPMF_map_toNat :
    fairBitPMF.toMeasure.map Bool.toNat = Ber((1 : ℕ), 0, halfParam) := by
  refine Measure.ext_of_singleton fun n => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton n),
    ProbabilityTheory.bernoulliMeasure_apply halfParam (measurableSet_singleton n)]
  have hp : (unitInterval.toNNReal halfParam : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    have hval : ((unitInterval.toNNReal halfParam : ℝ≥0) : ℝ) = 2⁻¹ := by
      simp only [halfParam, unitInterval.toNNReal, one_div]
      rfl
    rw [hval, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hsp : (unitInterval.toNNReal (unitInterval.symm halfParam) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    have hval : ((unitInterval.toNNReal (unitInterval.symm halfParam) : ℝ≥0) : ℝ) = 2⁻¹ := by
      change (1 : ℝ) - 1 / 2 = 2⁻¹
      norm_num
    rw [hval, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  match n with
  | 0 =>
      have hpre : Bool.toNat ⁻¹' {(0 : ℕ)} = {false} := by
        ext b; cases b <;> simp
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false)]
      simp [fairBitPMF, hsp]
  | 1 =>
      have hpre : Bool.toNat ⁻¹' {(1 : ℕ)} = {true} := by
        ext b; cases b <;> simp
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
      simp [fairBitPMF, hp]
  | n + 2 =>
      have hpre : Bool.toNat ⁻¹' {(n + 2 : ℕ)} = ∅ := by
        ext b; cases b <;> simp
      rw [hpre, measure_empty]
      simp

/-- **Theorem 2, step (ii) — marginal Bernoulli(1/2) law (`main.tex:994-999`)**:
each bit $B_k$ of a uniform leaf index in $\mathrm{Fin}(2^d)$ follows $\mathrm{Bernoulli}(1/2)$. -/
theorem leafBit_hasLaw_bernoulli (d : ℕ) (k : Fin d) :
    HasLaw (leafBit d k) Ber((1 : ℕ), 0, halfParam) (uniformLeafMeasure d) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [← map_equivFin_bitStringUniform d,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomp : leafBit d k ∘ Cslib.BitString.equivFin d =
      fun x : Cslib.BitString d => (x k).toNat := by
    funext x
    exact equivFin_div_pow_mod_two x k
  rw [hcomp]
  have hcomp2 : (fun x : Cslib.BitString d => (x k).toNat) =
      Bool.toNat ∘ fun x : Cslib.BitString d => x k := rfl
  rw [hcomp2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have heval : (bitStringUniformPMF d).toMeasure.map (fun x : Cslib.BitString d => x k) =
      fairBitPMF.toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    unfold bitStringUniformPMF
    rw [Cslib.Probability.PMF.pi_map_eval]
  rw [heval, fairBitPMF_map_toNat]

/-- **Theorem 2, step (ii) — mutual independence (`main.tex:999-1006`)**:
the binary digits $\{B_k\}_{k=0}^{d-1}$ of a uniform leaf index in $\mathrm{Fin}(2^d)$ are
mutually independent. -/
theorem leafBit_iIndepFun (d : ℕ) :
    iIndepFun (leafBit d) (uniformLeafMeasure d) := by
  have hindepBool : iIndepFun (fun (k : Fin d) (x : Cslib.BitString d) => x k)
      (bitStringUniformPMF d).toMeasure :=
    Cslib.Probability.PMF.iIndepFun_pi (fun _ : Fin d => fairBitPMF)
  have hindepNat : iIndepFun (fun (k : Fin d) (x : Cslib.BitString d) => (x k).toNat)
      (bitStringUniformPMF d).toMeasure :=
    hindepBool.comp (fun _ => Bool.toNat) (fun _ => Measurable.of_discrete)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindepNat ⊢
  intro S sets hsets
  rw [← map_equivFin_bitStringUniform d,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (Cslib.BitString.equivFin d) ⁻¹' (⋂ k ∈ S, leafBit d k ⁻¹' sets k) =
      ⋂ k ∈ S, (fun x : Cslib.BitString d => (x k).toNat) ⁻¹' sets k := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter, leafBit, equivFin_div_pow_mod_two]
  rw [hpre, hindepNat S (sets := sets) hsets]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1
  ext x
  simp only [Set.mem_preimage, leafBit, equivFin_div_pow_mod_two]

/-- **Theorem 2, step (iii) — Binomial distribution of popcount (`main.tex:1008-1017`)**:
under uniform sampling of $I \in \mathrm{Fin}(2^d)$, the Hamming weight $P = \mathrm{pop}(I)$
follows $\mathrm{Binomial}(d, 1/2)$. -/
theorem popcount_hasLaw_binomial (d : ℕ) :
    HasLaw (fun i : Fin (2 ^ d) => popcount i.val) Bin(d, halfParam) (uniformLeafMeasure d) := by
  have hsum : HasLaw (fun i : Fin (2 ^ d) => ∑ k : Fin d, leafBit d k i)
      Bin(Fintype.card (Fin d), halfParam) (uniformLeafMeasure d) :=
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (leafBit_iIndepFun d) (leafBit_hasLaw_bernoulli d)
  rw [Fintype.card_fin] at hsum
  have hfun : (fun i : Fin (2 ^ d) => popcount i.val) =
      (fun i : Fin (2 ^ d) => ∑ k : Fin d, leafBit d k i) :=
    funext (popcount_eq_sum_leafBit d)
  rwa [hfun]

/-- Real-valued cast of $\mathrm{pop}(I)$ has law $\mathrm{Bin}(\mathbb{R}, d, 1/2)$. -/
theorem popcount_real_hasLaw_binomial (d : ℕ) :
    HasLaw (fun i : Fin (2 ^ d) => (popcount i.val : ℝ))
      Bin(ℝ, d, halfParam) (uniformLeafMeasure d) := by
  have hnat := popcount_hasLaw_binomial d
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  have hcomp : (fun i : Fin (2 ^ d) => (popcount i.val : ℝ)) =
      (Nat.cast : ℕ → ℝ) ∘ fun i : Fin (2 ^ d) => popcount i.val := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hnat.map_eq]

/-! ### Remark 1 (`rem:uniform`, `main.tex:925-954`): Contiguous Epoch Equivalence -/

/-- **Remark 1 (`rem:uniform`, `main.tex:930-936`)**: across any contiguous span of $2^d$
sequential indices $\{a, a+1, \dots, a + 2^d - 1\}$, the empirical distribution of the low-$d$-bit
popcount $\mathrm{pop}((a + j) \bmod 2^d)$ coincides identically with
$\mathrm{Binomial}(d, 1/2)$. -/
theorem shifted_epoch_popcount_hasLaw_binomial (d a : ℕ) :
    HasLaw (fun j : Fin (2 ^ d) => popcount ((a + j.val) % 2 ^ d))
      Bin(d, halfParam) (uniformLeafMeasure d) := by
  have : NeZero (2 ^ d) := ⟨by positivity⟩
  let shift : Fin (2 ^ d) ≃ Fin (2 ^ d) := Equiv.addLeft (Fin.ofNat (2 ^ d) a)
  have hshift_val : ∀ j : Fin (2 ^ d), (shift j).val = (a + j.val) % 2 ^ d := by
    intro j
    simp [shift, Fin.val_add, Nat.add_mod]
  have hmap : (uniformLeafMeasure d).map shift = uniformLeafMeasure d := by
    unfold uniformLeafMeasure
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  have hcomp : (fun j : Fin (2 ^ d) => popcount ((a + j.val) % 2 ^ d)) =
      (fun i : Fin (2 ^ d) => popcount i.val) ∘ shift := by
    funext j
    simp [hshift_val]
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap]
  exact (popcount_hasLaw_binomial d).map_eq

/-! ### Theorem 2 (Moments of Warm-SSTORE Count, `thm:moments`, `main.tex:956-1036`) -/

/-- Mean of $\mathrm{pop}(I)$ under uniform leaf-index sampling: $\mathbb{E}[P] = d / 2$
(`main.tex:1020`). -/
theorem expectation_popcount (d : ℕ) :
    ∫ i : Fin (2 ^ d), (popcount i.val : ℝ) ∂(uniformLeafMeasure d) = (d : ℝ) / 2 := by
  have h := ProbabilityTheory.integral_of_hasLaw_binomial (popcount_real_hasLaw_binomial d)
  rw [halfParam_val] at h
  linarith

/-- Variance of $\mathrm{pop}(I)$ under uniform leaf-index sampling: $\mathrm{Var}[P] = d / 4$
(`main.tex:1021`). -/
theorem variance_popcount (d : ℕ) :
    Var[fun i : Fin (2 ^ d) => (popcount i.val : ℝ); uniformLeafMeasure d] = (d : ℝ) / 4 := by
  have h := TauCeti.Probability.variance_of_hasLaw_binomial (popcount_real_hasLaw_binomial d)
  rw [halfParam_val] at h
  linarith

/-- Real-valued identity $W(i, d) = d - \mathrm{pop}(i)$ for $i \in \mathrm{Fin}(2^d)$. -/
theorem imtWriteCount_real_eq (d : ℕ) (i : Fin (2 ^ d)) :
    (imtWriteCount d i.val : ℝ) = (d : ℝ) - (popcount i.val : ℝ) := by
  have h := imtWriteCount_add_popcount d i.val
  rw [Nat.mod_eq_of_lt i.isLt] at h
  have hR : (imtWriteCount d i.val : ℝ) + (popcount i.val : ℝ) = (d : ℝ) := by exact_mod_cast h
  linarith

/-- Mean of frontier write count $W(I, d)$ under uniform leaf-index sampling:
$\mathbb{E}[W] = d / 2$ (`main.tex:1058`). -/
theorem expectation_writeCount (d : ℕ) :
    ∫ i : Fin (2 ^ d), (imtWriteCount d i.val : ℝ) ∂(uniformLeafMeasure d) = (d : ℝ) / 2 := by
  have heq : (fun i : Fin (2 ^ d) => (imtWriteCount d i.val : ℝ)) =
      fun i : Fin (2 ^ d) => (d : ℝ) - (popcount i.val : ℝ) :=
    funext (imtWriteCount_real_eq d)
  rw [heq, integral_sub (integrable_const _) (Integrable.of_finite), integral_const,
    expectation_popcount]
  simp only [probReal_univ, one_smul]
  ring

/-- Variance of frontier write count $W(I, d)$ under uniform leaf-index sampling:
$\mathrm{Var}[W] = d / 4$ (`main.tex:1059`). -/
theorem variance_writeCount (d : ℕ) :
    Var[fun i : Fin (2 ^ d) => (imtWriteCount d i.val : ℝ); uniformLeafMeasure d] =
      (d : ℝ) / 4 := by
  have heq : (fun i : Fin (2 ^ d) => (imtWriteCount d i.val : ℝ)) =
      fun i : Fin (2 ^ d) => (d : ℝ) - (popcount i.val : ℝ) :=
    funext (imtWriteCount_real_eq d)
  rw [heq, variance_const_sub Measurable.of_discrete.aestronglyMeasurable, variance_popcount]

/-- **Theorem 2 (Moments of Warm-SSTORE Count — expectation, `thm:moments`, `main.tex:963`,
`1025-1028`)**: $\mathbb{E}[S] = d / 2 + 2$. -/
theorem expectation_sstoreCount (d : ℕ) :
    ∫ i : Fin (2 ^ d), (imtSstoreCount d i.val : ℝ) ∂(uniformLeafMeasure d) = (d : ℝ) / 2 + 2 := by
  have heq : (fun i : Fin (2 ^ d) => (imtSstoreCount d i.val : ℝ)) =
      fun i : Fin (2 ^ d) => (imtWriteCount d i.val : ℝ) + 2 := by
    funext i
    rw [(imt_total_warm_sstore_count d i.val).1]
    push_cast
    rfl
  rw [heq, integral_add (Integrable.of_finite) (integrable_const _), expectation_writeCount,
    integral_const]
  simp only [probReal_univ, one_smul]

/-- **Theorem 2 (Moments of Warm-SSTORE Count — variance, `thm:moments`, `main.tex:964`,
`1029-1035`)**: $\mathrm{Var}[S] = d / 4$. -/
theorem variance_sstoreCount (d : ℕ) :
    Var[fun i : Fin (2 ^ d) => (imtSstoreCount d i.val : ℝ); uniformLeafMeasure d] =
      (d : ℝ) / 4 := by
  have heq : (fun i : Fin (2 ^ d) => (imtSstoreCount d i.val : ℝ)) =
      fun i : Fin (2 ^ d) => (imtWriteCount d i.val : ℝ) + 2 := by
    funext i
    rw [(imt_total_warm_sstore_count d i.val).1]
    push_cast
    rfl
  rw [heq, variance_add_const Measurable.of_discrete.aestronglyMeasurable, variance_writeCount]

/-! ### Theorem 3 (Moments of Per-Insert Gas Cost, `thm:cost`, `eq:meang`, `eq:varg`) -/

/-- Real-valued IMT per-insert gas cost decomposed by level type (`main.tex:1052`):
$g(i, d) = c_0 + c_L \cdot W(i, d) + c_R \cdot (d - W(i, d))$. -/
def imtGasReal (c₀ cL cR : ℝ) (d : ℕ) (i : Fin (2 ^ d)) : ℝ :=
  c₀ + cL * (imtWriteCount d i.val : ℝ) + cR * ((d : ℝ) - (imtWriteCount d i.val : ℝ))

/-- Exact bridge between the real-valued cost model `imtGasReal` and the executable integer model
`imtGas` of `ImtModel.lean`. -/
theorem imtGasReal_eq_imtGas (cfg : ImtCostParams) (d : ℕ) (i : Fin (2 ^ d)) :
    imtGasReal (cfg.c₀ : ℝ) (cfg.cL : ℝ) (cfg.cR : ℝ) d i = (imtGas cfg d i.val : ℝ) := by
  unfold imtGasReal
  rw [imt_gas_level_decomp]
  have hw : imtWriteCount d i.val ≤ d := imtWriteCount_le d i.val
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw]

/-- Affine representation of IMT per-insert gas in the single random variable $W$
(`main.tex:1078`): $g(i, d) = (c_0 + c_R d) + (c_L - c_R) W(i, d)$. -/
theorem imtGasReal_affine (c₀ cL cR : ℝ) (d : ℕ) (i : Fin (2 ^ d)) :
    imtGasReal c₀ cL cR d i =
      (c₀ + cR * (d : ℝ)) + (cL - cR) * (imtWriteCount d i.val : ℝ) := by
  unfold imtGasReal
  ring

/-- **Theorem 3 — Equation (`eq:meang`, `main.tex:1062`)**:
under uniform leaf-index sampling, $\mathbb{E}[g] = c_0 + \frac{d}{2}(c_L + c_R)$. -/
theorem expectation_imtGas (c₀ cL cR : ℝ) (d : ℕ) :
    ∫ i : Fin (2 ^ d), imtGasReal c₀ cL cR d i ∂(uniformLeafMeasure d) =
      c₀ + (d : ℝ) / 2 * (cL + cR) := by
  have heq : imtGasReal c₀ cL cR d =
      fun i : Fin (2 ^ d) => (c₀ + cR * (d : ℝ)) + (cL - cR) * (imtWriteCount d i.val : ℝ) :=
    funext (imtGasReal_affine c₀ cL cR d)
  rw [heq, integral_add (integrable_const _) (Integrable.of_finite), integral_const,
    integral_const_mul, expectation_writeCount]
  simp only [probReal_univ, one_smul]
  ring

/-- **Theorem 3 — Equation (`eq:varg`, `main.tex:1063`)**:
under uniform leaf-index sampling, $\mathrm{Var}[g] = (c_L - c_R)^2 \cdot \frac{d}{4}$. -/
theorem variance_imtGas (c₀ cL cR : ℝ) (d : ℕ) :
    Var[imtGasReal c₀ cL cR d; uniformLeafMeasure d] = (cL - cR) ^ 2 * ((d : ℝ) / 4) := by
  have heq : imtGasReal c₀ cL cR d =
      fun i : Fin (2 ^ d) => (c₀ + cR * (d : ℝ)) + (cL - cR) * (imtWriteCount d i.val : ℝ) :=
    funext (imtGasReal_affine c₀ cL cR d)
  rw [heq, variance_const_add Measurable.of_discrete.aestronglyMeasurable, variance_const_mul,
    variance_writeCount]

/-- **Theorem 3 — Standard deviation (`main.tex:1065`)**:
$\sqrt{\mathrm{Var}[g]} = |c_L - c_R| \cdot \sqrt{d} / 2$. -/
theorem stdDev_imtGas (c₀ cL cR : ℝ) (d : ℕ) :
    Real.sqrt (Var[imtGasReal c₀ cL cR d; uniformLeafMeasure d]) =
      |cL - cR| * Real.sqrt (d : ℝ) / 2 := by
  rw [variance_imtGas]
  have hd : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
  rw [Real.sqrt_mul (sq_nonneg (cL - cR)), Real.sqrt_sq_eq_abs,
    Real.sqrt_div (Nat.cast_nonneg d)]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, mul_div_assoc]

/-! ### Remark 2 (`rem:sstore-vs-levels`, `main.tex:1102-1113`) -/

/-- Naive SSTORE-only cost model $g_{\mathrm{naive}} = \alpha + \beta \cdot S(i, d)$ discussed in
Remark 2 (`main.tex:1104-1112`). -/
def naiveSstoreGas (α β : ℝ) (d : ℕ) (i : Fin (2 ^ d)) : ℝ :=
  α + β * (imtSstoreCount d i.val : ℝ)

/-- Mean cost under the naive SSTORE-only model: $\alpha + 2\beta + \frac{d}{2}\beta$. -/
theorem expectation_naiveSstoreGas (α β : ℝ) (d : ℕ) :
    ∫ i : Fin (2 ^ d), naiveSstoreGas α β d i ∂(uniformLeafMeasure d) =
      (α + 2 * β) + (d : ℝ) / 2 * β := by
  have heq : naiveSstoreGas α β d =
      fun i : Fin (2 ^ d) => α + β * (imtSstoreCount d i.val : ℝ) := rfl
  rw [heq, integral_add (integrable_const _) (Integrable.of_finite), integral_const,
    integral_const_mul, expectation_sstoreCount]
  simp only [probReal_univ, one_smul]
  ring

/-- **Remark 2 (`rem:sstore-vs-levels`, `main.tex:1105-1112`)**:
when $c_L - c_R = \beta$ and $c_R > 0$, the naive SSTORE-only model strictly undercounts the
per-depth slope ($\beta / 2 < (c_L + c_R) / 2$) and strictly overstates the crossover depth
whenever $c_0 < g_{\mathrm{PHDAG}}$ and $\beta > 0$. -/
theorem naive_sstore_model_bias {c₀ cL cR β gPHDAG : ℝ}
    (hdiff : cL - cR = β) (hcR : 0 < cR) (hβ : 0 < β) (hg : c₀ < gPHDAG) :
    β / 2 < (cL + cR) / 2 ∧
    (gPHDAG - c₀) / ((cL + cR) / 2) < (gPHDAG - c₀) / (β / 2) := by
  have hslope : β / 2 < (cL + cR) / 2 := by linarith
  refine ⟨hslope, ?_⟩
  exact div_lt_div_of_pos_left (by linarith) (by positivity) hslope

/-! ### Section 4.3: Asymptotic Behavior (`main.tex:1115-1140`) -/

/-- When write levels and read levels have equal cost ($c_L = c_R$), IMT per-insert cost is
deterministic at $c_0 + d \cdot c_L$ with zero variance (`main.tex:1126-1129`). -/
theorem imtGas_deterministic_of_eq_level_costs (c₀ c : ℝ) (d : ℕ) :
    (∀ i : Fin (2 ^ d), imtGasReal c₀ c c d i = c₀ + (d : ℝ) * c) ∧
    Var[imtGasReal c₀ c c d; uniformLeafMeasure d] = 0 := by
  constructor
  · intro i
    rw [imtGasReal_affine]
    ring
  · rw [variance_imtGas]
    ring

/-- Mean IMT gas scales as $\Theta(d)$ when $c_L + c_R > 0$ (`main.tex:1117-1118`). -/
theorem expectation_imtGas_isTheta_depth {c₀ cL cR : ℝ} (hpos : 0 < cL + cR) :
    (fun d : ℕ => ∫ i : Fin (2 ^ d), imtGasReal c₀ cL cR d i ∂(uniformLeafMeasure d))
      =Θ[Filter.atTop] (fun d : ℕ => (d : ℝ)) := by
  have heq : (fun d : ℕ => ∫ i : Fin (2 ^ d), imtGasReal c₀ cL cR d i ∂(uniformLeafMeasure d)) =
      fun d : ℕ => c₀ + (d : ℝ) / 2 * (cL + cR) :=
    funext (expectation_imtGas c₀ cL cR)
  rw [heq]
  have hsl : (cL + cR) / 2 ≠ 0 := by positivity
  have hlim : Tendsto (fun d : ℕ => (c₀ + (d : ℝ) / 2 * (cL + cR)) / (d : ℝ))
      atTop (nhds ((cL + cR) / 2)) := by
    have h1 : Tendsto (fun d : ℕ => c₀ / (d : ℝ) + (cL + cR) / 2)
        atTop (nhds (0 + (cL + cR) / 2)) :=
      (tendsto_const_div_atTop_nhds_zero_nat c₀).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun d hd => ?_⟩)
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd0]
  have hequiv : (fun d : ℕ => c₀ + (d : ℝ) / 2 * (cL + cR))
      ~[atTop] (fun d : ℕ => (cL + cR) / 2 * (d : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_atTop.mpr ⟨1, fun d hd => ne_of_gt (by positivity)⟩)]
    have h2 := hlim.div_const ((cL + cR) / 2)
    rw [div_self hsl] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun d hd => ?_⟩)
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    field_simp [hd0, hsl]
  exact hequiv.isTheta.trans
    ((Asymptotics.isTheta_const_mul_left hsl).mpr (Asymptotics.isTheta_refl _ _))

/-- Standard deviation of IMT gas scales as $\Theta(\sqrt{d})$ when $c_L \neq c_R$
(`main.tex:1118-1120`, `1137`). -/
theorem stdDev_imtGas_isTheta_sqrt {c₀ cL cR : ℝ} (hne : cL ≠ cR) :
    (fun d : ℕ => Real.sqrt (Var[imtGasReal c₀ cL cR d; uniformLeafMeasure d]))
      =Θ[Filter.atTop] (fun d : ℕ => Real.sqrt (d : ℝ)) := by
  have heq : (fun d : ℕ => Real.sqrt (Var[imtGasReal c₀ cL cR d; uniformLeafMeasure d])) =
      fun d : ℕ => (|cL - cR| / 2) * Real.sqrt (d : ℝ) := by
    funext d
    rw [stdDev_imtGas]
    ring
  rw [heq]
  have hc : |cL - cR| / 2 ≠ 0 := by
    have : 0 < |cL - cR| := abs_pos.mpr (sub_ne_zero.mpr hne)
    positivity
  exact (Asymptotics.isTheta_const_mul_left hc).mpr (Asymptotics.isTheta_refl _ _)

/-- Standard deviation of IMT gas is strictly increasing in depth $d$ whenever $c_L \neq c_R$
(`main.tex:1382-1384`). -/
theorem stdDev_imtGas_strictMono {c₀ cL cR : ℝ} (hne : cL ≠ cR) :
    StrictMono (fun d : ℕ => Real.sqrt (Var[imtGasReal c₀ cL cR d; uniformLeafMeasure d])) := by
  intro d₁ d₂ hlt
  dsimp only
  rw [stdDev_imtGas, stdDev_imtGas]
  have hpos : 0 < |cL - cR| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsq : Real.sqrt (d₁ : ℝ) < Real.sqrt (d₂ : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg d₁) (Nat.cast_lt.mpr hlt)
  nlinarith

/-- Coefficient of variation $\mathrm{CV}(g)(d) = \sqrt{\mathrm{Var}[g]} / \mathbb{E}[g]$
(`main.tex:1131-1135`). -/
noncomputable def imtGasCV (c₀ cL cR : ℝ) (d : ℕ) : ℝ :=
  Real.sqrt (Var[imtGasReal c₀ cL cR d; uniformLeafMeasure d]) /
    (∫ i : Fin (2 ^ d), imtGasReal c₀ cL cR d i ∂(uniformLeafMeasure d))

/-- Closed-form formula for the coefficient of variation (`main.tex:1133`):
$\mathrm{CV}(g)(d) = \frac{|c_L - c_R| \sqrt{d} / 2}{c_0 + d(c_L + c_R) / 2}$. -/
theorem imtGasCV_eq (c₀ cL cR : ℝ) (d : ℕ) :
    imtGasCV c₀ cL cR d =
      (|cL - cR| * Real.sqrt (d : ℝ) / 2) / (c₀ + (d : ℝ) / 2 * (cL + cR)) := by
  rw [imtGasCV, stdDev_imtGas, expectation_imtGas]

/-- **Section 4.3 — Asymptotic equivalence of $\mathrm{CV}(g)$ (`main.tex:1135-1137`)**:
for $c_L + c_R > 0$ and $c_L \neq c_R$,
$\mathrm{CV}(g)(d) \sim |c_L - c_R| / (\sqrt{d} (c_L + c_R))$ as $d \to \infty$. -/
theorem imtGasCV_isEquivalent {c₀ cL cR : ℝ} (hpos : 0 < cL + cR) (hne : cL ≠ cR) :
    imtGasCV c₀ cL cR ~[Filter.atTop]
      (fun d : ℕ => |cL - cR| / (Real.sqrt (d : ℝ) * (cL + cR))) := by
  have habs : |cL - cR| ≠ 0 := ne_of_gt (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hsum : cL + cR ≠ 0 := ne_of_gt hpos
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_atTop.mpr ⟨1, fun d hd => by
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      have hsqpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
      exact div_ne_zero habs (mul_ne_zero (ne_of_gt hsqpos) hsum)⟩)]
  have hden : Tendsto (fun d : ℕ => c₀ / ((d : ℝ) * (cL + cR) / 2) + 1)
      atTop (nhds (0 + 1)) := by
    have hconst : Tendsto (fun d : ℕ => (c₀ / ((cL + cR) / 2)) / (d : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hrew : ∀ d : ℕ, c₀ / ((d : ℝ) * (cL + cR) / 2) = (c₀ / ((cL + cR) / 2)) / (d : ℝ) := by
      intro d
      rw [div_div, mul_comm ((cL + cR) / 2) (d : ℝ), ← mul_div_assoc]
    simp_rw [hrew]
    exact hconst.add tendsto_const_nhds
  rw [zero_add] at hden
  have hinv : Tendsto (fun d : ℕ => (c₀ / ((d : ℝ) * (cL + cR) / 2) + 1)⁻¹)
      atTop (nhds 1) := by
    simpa using hden.inv₀ one_ne_zero
  refine hinv.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (|c₀| / ((cL + cR) / 2))
  refine eventually_atTop.mpr ⟨max N 1, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  have hdN : N ≤ d := le_trans (le_max_left _ _) hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsq : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdpos)
  have hsq2 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hdpos)
  have hmean_pos : 0 < c₀ + (d : ℝ) / 2 * (cL + cR) := by
    have h1 : |c₀| / ((cL + cR) / 2) < (d : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr hdN)
    have h2 : |c₀| < (d : ℝ) * ((cL + cR) / 2) := (div_lt_iff₀ (by positivity)).mp h1
    have h3 : -c₀ ≤ |c₀| := neg_le_abs c₀
    linarith
  have hmean_ne : c₀ + (d : ℝ) / 2 * (cL + cR) ≠ 0 := ne_of_gt hmean_pos
  have hden_ne : c₀ / ((d : ℝ) * (cL + cR) / 2) + 1 ≠ 0 := by
    have hpos_den : 0 < (d : ℝ) * (cL + cR) / 2 := by positivity
    have hmul_pos : 0 < (c₀ / ((d : ℝ) * (cL + cR) / 2) + 1) * ((d : ℝ) * (cL + cR) / 2) := by
      have : (c₀ / ((d : ℝ) * (cL + cR) / 2) + 1) * ((d : ℝ) * (cL + cR) / 2) =
          c₀ + (d : ℝ) / 2 * (cL + cR) := by
        field_simp [ne_of_gt hpos_den]
      linarith
    exact ne_of_gt (pos_of_mul_pos_left hmul_pos (le_of_lt hpos_den))
  dsimp only [Pi.div_apply]
  rw [imtGasCV_eq]
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  calc
    (c₀ / ((d : ℝ) * (cL + cR) / 2) + 1)⁻¹
        = ((d : ℝ) * (cL + cR) / 2) / (c₀ + (d : ℝ) / 2 * (cL + cR)) := by
            field_simp [hsum, hdne, hmean_ne, hden_ne]
    _ = ((Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (cL + cR) / 2) /
          (c₀ + (d : ℝ) / 2 * (cL + cR)) := by rw [hsq2]
    _ = (|cL - cR| * Real.sqrt (d : ℝ) / 2 / (c₀ + (d : ℝ) / 2 * (cL + cR))) /
          (|cL - cR| / (Real.sqrt (d : ℝ) * (cL + cR))) := by
            field_simp [habs, hsum, hsq, hmean_ne]

/-- **Section 4.3 — $\mathrm{CV}(g) = \Theta(1 / \sqrt{d})$ (`main.tex:1136`)**. -/
theorem imtGasCV_isTheta_inv_sqrt {c₀ cL cR : ℝ} (hpos : 0 < cL + cR) (hne : cL ≠ cR) :
    imtGasCV c₀ cL cR =Θ[Filter.atTop] (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) := by
  have heq : (fun d : ℕ => |cL - cR| / (Real.sqrt (d : ℝ) * (cL + cR))) =
      fun d : ℕ => (|cL - cR| / (cL + cR)) * (Real.sqrt (d : ℝ))⁻¹ := by
    funext d
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hc : |cL - cR| / (cL + cR) ≠ 0 := by
    have : 0 < |cL - cR| := abs_pos.mpr (sub_ne_zero.mpr hne)
    positivity
  refine (imtGasCV_isEquivalent hpos hne).isTheta.trans ?_
  rw [heq]
  exact (Asymptotics.isTheta_const_mul_left hc).mpr (Asymptotics.isTheta_refl _ _)

/-- **Section 4.3 — $\mathrm{CV}(g)(d) \to 0$ as $d \to \infty$ (`main.tex:1136-1139`)**. -/
theorem imtGasCV_tendsto_zero {c₀ cL cR : ℝ} (hpos : 0 < cL + cR) :
    Tendsto (imtGasCV c₀ cL cR) Filter.atTop (nhds 0) := by
  by_cases hne : cL = cR
  · subst hne
    have hzero : imtGasCV c₀ cL cL = fun _ => 0 := by
      funext d
      rw [imtGasCV_eq]
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · have hsqrt_top : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => by
        obtain ⟨N, hN⟩ := exists_nat_gt (max b 0 ^ 2)
        refine ⟨N, fun d hd => ?_⟩
        have h1 : max b 0 ^ 2 ≤ (d : ℝ) := le_trans (le_of_lt hN) (Nat.cast_le.mpr hd)
        have h2 : max b 0 ≤ Real.sqrt (d : ℝ) := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt h1
        exact le_trans (le_max_left b 0) h2
    have hinv_zero : Tendsto (fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    have hrhs : Tendsto (fun d : ℕ => |cL - cR| / (Real.sqrt (d : ℝ) * (cL + cR)))
        atTop (nhds 0) := by
      have hmul : Tendsto (fun d : ℕ => (|cL - cR| / (cL + cR)) * (Real.sqrt (d : ℝ))⁻¹)
          atTop (nhds ((|cL - cR| / (cL + cR)) * 0)) :=
        hinv_zero.const_mul _
      rw [mul_zero] at hmul
      refine hmul.congr fun d => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    exact (imtGasCV_isEquivalent hpos hne).isBigO.trans_tendsto hrhs

/-! ### Section 4.4: PHDAG as a Degenerate Case (`main.tex:1141-1174`) -/

/-- **Section 4.4 (`main.tex:1155-1161`)**: for any probability space, the deterministic PHDAG
SSTORE count $S_{\mathrm{PHDAG}} = 4$ (from Lemma 1, `phdag_bounded_ops`) has expectation $4$ and
variance $0$. -/
theorem phdag_degenerate_sstore_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K V : Type*} [DecidableEq K] [Zero K]
    (L : PhdagLayout K) (inp : PhdagAppendInput K V) :
    (∫ _ω : Ω, (sstoreCount (phdagAppendTrace L inp) : ℝ) ∂μ = 4) ∧
    Var[fun _ω : Ω => (sstoreCount (phdagAppendTrace L inp) : ℝ); μ] = 0 := by
  have h4 : sstoreCount (phdagAppendTrace L inp) = 4 := (phdag_bounded_ops L inp).2.2.1
  rw [h4]
  constructor
  · rw [integral_const]
    simp only [probReal_univ, one_smul, Nat.cast_ofNat]
  · simp [variance, evariance, integral_const]

/-- **Section 4.4 (`main.tex:1155-1165`)**: any constant structural PHDAG gas cost
$g_{\mathrm{PHDAG}}$ is a degenerate random variable with mean $g_{\mathrm{PHDAG}}$ and
variance $0$. -/
theorem phdag_degenerate_gas_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (gPHDAG : ℝ) :
    (∫ _ω : Ω, gPHDAG ∂μ = gPHDAG) ∧ Var[fun _ω : Ω => gPHDAG; μ] = 0 := by
  constructor
  · rw [integral_const]
    simp only [probReal_univ, one_smul]
  · simp [variance, evariance, integral_const]

/-! ### Section 4.5: The Crossover Depth (`section:crossover`, `eq:crossover`,
`main.tex:1175-1221`) -/

/-- **Equation (`eq:crossover`, `main.tex:1181-1184`)**:
the depth $d^* = \frac{g_{\mathrm{PHDAG}} - c_0}{(c_L + c_R) / 2}$ at which the uniform-index mean
IMT gas equals the constant PHDAG gas. -/
noncomputable def crossoverDepth (gPHDAG c₀ cL cR : ℝ) : ℝ :=
  (gPHDAG - c₀) / ((cL + cR) / 2)

/-- $d^*$ is the unique real depth where the affine mean IMT cost equals $g_{\mathrm{PHDAG}}$. -/
theorem crossoverDepth_spec {gPHDAG c₀ cL cR : ℝ} (hsum : cL + cR ≠ 0) (d : ℝ) :
    c₀ + d / 2 * (cL + cR) = gPHDAG ↔ d = crossoverDepth gPHDAG c₀ cL cR := by
  unfold crossoverDepth
  have hhalf : (cL + cR) / 2 ≠ 0 := div_ne_zero hsum two_ne_zero
  constructor
  · intro h
    have h1 : d * ((cL + cR) / 2) = gPHDAG - c₀ := by linarith
    exact (eq_div_iff hhalf).mpr h1
  · intro h
    rw [h]
    field_simp [hsum]
    ring

/-- **Deep-regime characterization (`main.tex:1178-1184`, `1487-1495`)**:
for $c_L + c_R > 0$, PHDAG is strictly cheaper than the uniform-index mean IMT cost at depth $d$
if and only if $d > d^*$. -/
theorem phdag_cheaper_iff_gt_crossover {gPHDAG c₀ cL cR : ℝ} (hpos : 0 < cL + cR) (d : ℕ) :
    gPHDAG < ∫ i : Fin (2 ^ d), imtGasReal c₀ cL cR d i ∂(uniformLeafMeasure d) ↔
      crossoverDepth gPHDAG c₀ cL cR < (d : ℝ) := by
  rw [expectation_imtGas, crossoverDepth, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Shallow-regime characterization (`main.tex:1476-1486`)**:
for $c_L + c_R > 0$, the uniform-index mean IMT cost is strictly cheaper than PHDAG at depth $d$
if and only if $d < d^*$. -/
theorem imt_cheaper_iff_lt_crossover {gPHDAG c₀ cL cR : ℝ} (hpos : 0 < cL + cR) (d : ℕ) :
    (∫ i : Fin (2 ^ d), imtGasReal c₀ cL cR d i ∂(uniformLeafMeasure d)) < gPHDAG ↔
      (d : ℝ) < crossoverDepth gPHDAG c₀ cL cR := by
  rw [expectation_imtGas, crossoverDepth, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Calibrated crossover evaluation (`main.tex:1185-1193`, `1215-1220`)**:
at the calibrated constants $c_0 = 37{,}800$, $c_L = 7{,}950$, $c_R = 2{,}750$, and
$g_{\mathrm{PHDAG}} = 76{,}276$, we have $d^* = 38{,}476 / 5{,}350 \in (7.19, 7.20)$, so PHDAG is
strictly cheaper than uniform-index mean IMT for every depth $d \ge 8$ (including all production
depths $d \ge 20$). -/
theorem calibrated_crossover_bounds :
    crossoverDepth 76276 37800 7950 2750 = 38476 / 5350 ∧
    7.19 < crossoverDepth 76276 37800 7950 2750 ∧
    crossoverDepth 76276 37800 7950 2750 < 7.20 ∧
    ∀ d : ℕ, 8 ≤ d →
      76276 < ∫ i : Fin (2 ^ d), imtGasReal 37800 7950 2750 d i ∂(uniformLeafMeasure d) := by
  have heq : crossoverDepth 76276 37800 7950 2750 = 38476 / 5350 := by
    unfold crossoverDepth
    norm_num
  refine ⟨heq, by rw [heq]; norm_num, by rw [heq]; norm_num, fun d hd => ?_⟩
  rw [phdag_cheaper_iff_gt_crossover (by norm_num), heq]
  have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end Papers.arxiv_2606_09593
