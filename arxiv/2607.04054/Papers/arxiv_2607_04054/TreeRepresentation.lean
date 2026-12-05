module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangchul Oh, "Frozen-Tree Sampling Refutes
   Quantum Advantage of Random Circuit Sampling", arXiv:2607.04054,
   https://arxiv.org/abs/2607.04054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import PaperLib.Probability.Distributions.DirichletBipartition
public import Papers.arxiv_2607_04054.BinaryTree
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Uniform

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Beta
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Tree Representation of Haar-Random Quantum State Probabilities

This module formalizes the probabilistic core of Sangchul Oh, *"Frozen-Tree Sampling Refutes
Quantum Advantage of Random Circuit Sampling"* (`arXiv:2607.04054`), proving Theorem 1
(`Frozen_Tree.tex:135-151`) and all accompanying distributional laws:

1. **Born-probability Dirichlet law (`Frozen_Tree.tex:99-120`, Eqs. 1–2)**:
   For an $n$-qubit pure quantum state $\ket{\psi} \in \mathbb{C}^{2^n}$ drawn uniformly on the
   unit sphere (`uniformSphereMeasure (Cslib.Quantum.Qubits n)`), or via normalized i.i.d. complex
   standard normal amplitudes $c_x \sim \mathcal{CN}(0, 1)$, the Born probability vector
   $p(x) = |\braket{x}{\psi}|^2$ follows the flat Dirichlet distribution `flatDirichlet n`
   ($\mathrm{Dir}(1, \dots, 1)_{2^n}$), with Porter–Thomas marginal $\mathrm{Beta}(1, 2^n - 1)$
   and exponential tail limit $\lim_{n \to \infty} \Pr(2^n p(x) > t) = e^{-t}$.
2. **Tree Representation Theorem (`Frozen_Tree.tex:135-212`, Theorem 1 `\label{Frozen_tree}`)**:
   Pushing `flatDirichlet n` forward along `empiricalBranchRatios` yields the product measure
   `frozenTreeBetaLaw n` of mutually independent $\mathrm{Beta}(K_u, K_u)$ branch ratios with
   $K_u = 2^{n - |u| - 1}$; conversely, `treeProbVec` maps `frozenTreeBetaLaw n` (and more
   generally any positive Dirichlet tree law) onto `flatDirichlet n`, reconstructing $p(x)$ almost
   surely via Eq. (4).
3. **Conditional Scale Invariance, Subtree Masses, and Branch Spread (`Frozen_Tree.tex:183-238`)**:
   Every prefix $u$ satisfies $(p(z \mid u))_z \sim \mathrm{Dir}(1, \dots, 1)_{2^{n - |u|}}$
   independently of $P_u \sim \mathrm{Beta}(S_d, 2^n - S_d)$, with child split
   $(P_{u0}/P_u, P_{u1}/P_u) \sim \mathrm{Dir}(K_u, K_u)$ (plus the documented discrepancy on
   unnormalized $(P_{u0}, P_{u1})$ for depth $d \ge 1$), mean $\mathbb{E}[R_u] = 1/2$, standard
   deviation $\sigma_d = 1 / (2 \sqrt{2 K_u + 1})$, FP64 threshold bound
   $\sigma_K < 2^{-52}$ for $K > 2^{102}$, and leaf-level uniformity $\mathrm{Beta}(1, 1) =
   \mathrm{Unif}(0, 1)$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib Filter Set Metric
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2607_04054

/-! ### 1. Haar-Random Quantum States and the Flat Dirichlet Born Law -/

/-- Flat Dirichlet distribution $\mathrm{Dir}(1, \dots, 1)_{2^n}$ on `Bitstring n`
(`Frozen_Tree.tex:111`). -/
def flatDirichlet (n : ℕ) : Measure (EuclideanSpace ℝ (Bitstring n)) :=
  dirichletMeasure (fun _ : Bitstring n ↦ (1 : ℝ))

instance isProbabilityMeasure_flatDirichlet (n : ℕ) :
    IsProbabilityMeasure (flatDirichlet n) :=
  isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)

/-- Coordinates of a `flatDirichlet n` random vector are almost surely strictly positive. -/
theorem ae_pos_flatDirichlet (n : ℕ) :
    ∀ᵐ p ∂flatDirichlet n, ∀ x : Bitstring n, 0 < p x :=
  ae_pos_dirichletMeasure (a := fun _ : Bitstring n ↦ (1 : ℝ))

/-- Coordinates of a `flatDirichlet n` random vector almost surely sum to `1`. -/
theorem ae_sum_eq_one_flatDirichlet (n : ℕ) :
    ∀ᵐ p ∂flatDirichlet n, ∑ x : Bitstring n, p x = 1 :=
  ae_sum_eq_one_dirichletMeasure (a := fun _ : Bitstring n ↦ (1 : ℝ))

/-- Coordinate evaluation on `flatDirichlet n` belongs to $L^q$ for every $q \in [0, \infty]$. -/
theorem memLp_eval_flatDirichlet (n : ℕ) (x : Bitstring n) (q : ℝ≥0∞) :
    MemLp (fun p : EuclideanSpace ℝ (Bitstring n) ↦ p x) q (flatDirichlet n) :=
  memLp_eval_dirichletMeasure x q

/-- First moment $\mathbb{E}[p(x)] = 1 / 2^n$ under `flatDirichlet n`. -/
theorem integral_eval_flatDirichlet (n : ℕ) (x : Bitstring n) :
    ∫ p, p x ∂flatDirichlet n = 1 / (2 ^ n : ℝ) := by
  rw [flatDirichlet, integral_eval_dirichletMeasure (fun _ ↦ one_pos) x]
  simp

/-- Second moment $\mathbb{E}[p(x)^2] = \frac{2}{2^n (2^n + 1)}$ under `flatDirichlet n`. -/
theorem integral_sq_eval_flatDirichlet (n : ℕ) (x : Bitstring n) :
    ∫ p, p x * p x ∂flatDirichlet n = 2 / ((2 ^ n : ℝ) * ((2 ^ n : ℝ) + 1)) := by
  have hmul := integral_mul_eval_dirichletMeasure
    (a := fun _ : Bitstring n ↦ (1 : ℝ)) (fun _ ↦ one_pos) x x
  have hcov : cov[fun p : EuclideanSpace ℝ (Bitstring n) ↦ p x,
      fun p ↦ p x; flatDirichlet n] =
      ((2 ^ n : ℝ) - 1) / ((2 ^ n : ℝ) ^ 2 * ((2 ^ n : ℝ) + 1)) := by
    rw [covariance_self (by fun_prop), flatDirichlet,
      variance_eval_dirichletMeasure (fun _ ↦ one_pos) x]
    simp
  simp only [flatDirichlet] at hcov ⊢
  rw [hmul, hcov]
  simp only [Finset.sum_const, Finset.card_univ, card_bitstring, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  field_simp [hN.ne', (by positivity : (0 : ℝ) < (2 ^ n : ℝ) + 1).ne']
  ring

/-- Pull back an almost-everywhere property along a `HasLaw` witness. -/
theorem hasLaw_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} {X : Ω → α} (hX : HasLaw X ν P)
    {q : α → Prop} (hq : MeasurableSet {x | q x}) (hae : ∀ᵐ x ∂ν, q x) :
    ∀ᵐ ω ∂P, q (X ω) := by
  rw [← hX.map_eq] at hae
  exact (ae_map_iff hX.aemeasurable hq).mp hae

/-- Computational-basis Born probability vector $p(x) = |\braket{x}{\psi}|^2 = \|\psi_x\|^2$ of an
$n$-qubit state vector $\psi \in \mathrm{Qubits}\ n$ (`Frozen_Tree.tex:107-108`). -/
def bornProbVec {n : ℕ} (ψ : Cslib.Quantum.Qubits n) : EuclideanSpace ℝ (Bitstring n) :=
  WithLp.toLp 2 (fun x ↦ ‖ψ.ofLp x‖ ^ 2)

/-- Coordinate evaluation of `bornProbVec` is `‖ψ.ofLp x‖ ^ 2`. -/
@[simp]
theorem bornProbVec_apply {n : ℕ} (ψ : Cslib.Quantum.Qubits n) (x : Bitstring n) :
    bornProbVec ψ x = ‖ψ.ofLp x‖ ^ 2 := by
  simp [bornProbVec]

/-- `bornProbVec` is measurable on `Cslib.Quantum.Qubits n`. -/
@[fun_prop]
theorem measurable_bornProbVec {n : ℕ} :
    Measurable (bornProbVec (n := n)) := by
  unfold bornProbVec
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun x ↦ ?_)
  fun_prop

/-- Born probabilities of a normalized $n$-qubit state sum to `1`. -/
theorem sum_bornProbVec {n : ℕ} {ψ : Cslib.Quantum.Qubits n} (hψ : ‖ψ‖ = 1) :
    ∑ x : Bitstring n, bornProbVec ψ x = 1 := by
  have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  exact hsq

/-- Output Born probability vector $p_C(x) = |\bra{x} C \ket{0^n}|^2$ of an $n$-qubit quantum
circuit `C : Cslib.Quantum.Circuit n` acting on the all-zero state (`Frozen_Tree.tex:118, 328`). -/
def circuitBornProbVec {n : ℕ} (C : Cslib.Quantum.Circuit n) :
    EuclideanSpace ℝ (Bitstring n) :=
  bornProbVec (C.run (fun _ ↦ false))

/-- `circuitBornProbVec` agrees pointwise with `Cslib.Quantum.Circuit.measure` on $\ket{0^n}$. -/
theorem circuitBornProbVec_eq_measure_toReal {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (x : Bitstring n) :
    (C.measure (fun _ ↦ false) x).toReal = circuitBornProbVec C x := by
  rw [Cslib.Quantum.Circuit.measure_apply, circuitBornProbVec, bornProbVec_apply,
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Normalized Born probability vector $p(x) = |c_x|^2 / \sum_y |c_y|^2$ associated with complex
amplitudes $c_x$ (`Frozen_Tree.tex:108`). -/
def gaussianBornProbVec {n : ℕ} (c : Bitstring n → ℂ) : EuclideanSpace ℝ (Bitstring n) :=
  dirichletNormalize (fun x ↦ ‖c x‖ ^ 2)

/-- `gaussianBornProbVec` is measurable on `Bitstring n → ℂ`. -/
@[fun_prop]
theorem measurable_gaussianBornProbVec {n : ℕ} :
    Measurable (gaussianBornProbVec (n := n)) := by
  unfold gaussianBornProbVec
  exact measurable_dirichletNormalize.comp (by fun_prop)

/-- **Haar-Random Pure State Born Law (`Frozen_Tree.tex:109-112`, Eq. 2).**
For a uniform pure state on the unit sphere of `Cslib.Quantum.Qubits n`, the Born probability
vector `bornProbVec` follows `flatDirichlet n`. -/
theorem map_bornProbVec_haarState (n : ℕ) :
    (uniformSphereMeasure (Cslib.Quantum.Qubits n)).map (fun ψ ↦ bornProbVec ψ.val) =
      flatDirichlet n :=
  Probability.map_sq_norm_uniformSphereMeasure_complex (ι := Bitstring n)

/-- Random-variable form of `map_bornProbVec_haarState`: if $\psi$ is Haar-uniform on the unit
sphere of `Cslib.Quantum.Qubits n`, then `bornProbVec ∘ Subtype.val ∘ ψ` has law
`flatDirichlet n`. -/
theorem hasLaw_bornProbVec_of_haarState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {ψ : Ω → sphere (0 : Cslib.Quantum.Qubits n) 1}
    (hψ : HasLaw ψ (uniformSphereMeasure (Cslib.Quantum.Qubits n)) P) :
    HasLaw (fun ω ↦ bornProbVec (ψ ω).val) (flatDirichlet n) P :=
  (HasLaw.mk (by fun_prop) (map_bornProbVec_haarState n)).comp hψ

/-- **Complex Gaussian Amplitude Born Law (`Frozen_Tree.tex:106-112`, Eqs. 1–2).**
For independent standard proper complex Gaussian amplitudes $c_x \sim \mathcal{CN}(0, 1)$,
`gaussianBornProbVec` follows `flatDirichlet n`. -/
theorem map_gaussianBornProbVec (n : ℕ) :
    (Measure.pi fun _ : Bitstring n ↦ properComplexGaussianScalar).map gaussianBornProbVec =
      flatDirichlet n :=
  Probability.map_dirichletNormalize_norm_sq_properComplexGaussianScalar (ι := Bitstring n)

private lemma nontrivial_bitstring_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (Bitstring n) := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ ?_⟩
  have h0 := congrFun h ⟨0, hn⟩
  exact Bool.false_ne_true h0

/-- **Marginal Leaf Law (`Frozen_Tree.tex:113, 217`).**
For $n \ge 1$ qubits and any bitstring $x \in \{0, 1\}^n$, the single-bitstring Born probability
$p(x)$ under `flatDirichlet n` follows $\mathrm{Beta}(1, 2^n - 1)$. -/
theorem map_eval_flatDirichlet {n : ℕ} (hn : 1 ≤ n) (x : Bitstring n) :
    (flatDirichlet n).map (fun p ↦ p x) = betaMeasure 1 ((2 ^ n : ℝ) - 1) := by
  let _ : Nontrivial (Bitstring n) := nontrivial_bitstring_of_one_le hn
  have h := map_eval_dirichletMeasure (a := fun _ : Bitstring n ↦ (1 : ℝ)) (fun _ ↦ one_pos) x
  have hsum : (∑ y : Bitstring n with y ≠ x, (1 : ℝ)) = (2 ^ n : ℝ) - 1 := by
    have hcard : (Finset.univ.filter (fun y : Bitstring n ↦ y ≠ x)).card = 2 ^ n - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        card_bitstring]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp [hcard, Nat.cast_sub hpos]
  simpa [flatDirichlet, hsum] using h

/-- Expected rescaled leaf probability $\mathbb{E}[2^n p(x)] = 1$ (`Frozen_Tree.tex:492`). -/
theorem integral_rescaled_leafProb (n : ℕ) (x : Bitstring n) :
    ∫ p, (2 ^ n : ℝ) * p x ∂flatDirichlet n = 1 := by
  rw [integral_const_mul, flatDirichlet,
    integral_eval_dirichletMeasure (fun _ ↦ one_pos) x]
  simp

private lemma betaMeasure_one_left_real_Ioi {b u : ℝ} (hb : 0 < b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (betaMeasure 1 b).real (Ioi u) = (1 - u) ^ b := by
  let _ := isProbabilityMeasureBeta one_pos hb
  let _ := isProbabilityMeasureBeta hb one_pos
  have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsing : (betaMeasure 1 b) {u} = 0 := by
    rw [betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton u)]
    exact setLIntegral_measure_zero {u} _ (measure_singleton (μ := volume) u)
  have hIci : (betaMeasure 1 b).real (Ici u) = (betaMeasure 1 b).real (Ioi u) := by
    rw [← Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton u)]
    simp [Measure.real, hsing]
  rw [← hIci]
  have hrefl : (betaMeasure 1 b).map (fun y ↦ 1 - y) = betaMeasure b 1 :=
    betaMeasure_map_one_sub 1 b
  have hpre : (fun y : ℝ ↦ 1 - y) ⁻¹' Iic (1 - u) = Ici u := by
    ext y
    simp
  have hcdf : (betaMeasure b 1).real (Iic (1 - u)) = (1 - u) ^ b := by
    rw [← cdf_eq_real, cdf_betaMeasure_one_right hb h1u]
  rw [← hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hrefl, hcdf]

/-- Exact finite-$n$ rescaled Porter–Thomas tail $\Pr(2^n p(x) > t) = (1 - t / 2^n)^{2^n - 1}$
for $n \ge 1$ and $0 \le t \le 2^n$. -/
theorem measureReal_rescaled_leafProb_gt {n : ℕ} (hn : 1 ≤ n) (x : Bitstring n)
    {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ 2 ^ n) :
    (flatDirichlet n).real {p | t < (2 ^ n : ℝ) * p x} =
      (1 - t / (2 ^ n : ℝ)) ^ (2 ^ n - 1) := by
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hb : (0 : ℝ) < (2 ^ n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ 2 ^ n := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
    linarith
  have hset : {p : EuclideanSpace ℝ (Bitstring n) | t < (2 ^ n : ℝ) * p x} =
      (fun p : EuclideanSpace ℝ (Bitstring n) ↦ p x) ⁻¹' Ioi (t / (2 ^ n : ℝ)) := by
    ext p
    simp [div_lt_iff₀ hNpos, mul_comm]
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    map_eval_flatDirichlet hn x,
    betaMeasure_one_left_real_Ioi hb (div_nonneg ht0 hNpos.le) ((div_le_one hNpos).mpr htN)]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hexp_eq : ((2 ^ n : ℝ) - 1) = ((2 ^ n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1]
    simp
  rw [hexp_eq, Real.rpow_natCast]

/-- **Porter–Thomas Exponential Law Limit (`Frozen_Tree.tex:113-115, 477-495`).**
For every $t \ge 0$, $\lim_{n \to \infty} \Pr(2^n p(0^n) > t) = e^{-t}$. -/
theorem tendsto_measureReal_rescaled_leafProb_gt {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦
        (flatDirichlet n).real {p | t < (2 ^ n : ℝ) * p (fun _ ↦ false)})
      atTop (𝓝 (Real.exp (-t))) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 ^ n : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.lt_two_pow_self (n := n)).le) tendsto_id
  have hexp : Tendsto (fun n : ℕ ↦ (1 - t / (2 ^ n : ℝ)) ^ (2 ^ n))
      atTop (𝓝 (Real.exp (-t))) := by
    simpa [Function.comp_def, sub_eq_add_neg, neg_div] using
      (Real.tendsto_one_add_div_pow_exp (-t)).comp hpow
  have hcast : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ)) atTop atTop := by
    simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.comp hpow
  have hfac : Tendsto (fun n : ℕ ↦ 1 - t / (2 ^ n : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ t / (2 ^ n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcast
    simpa using tendsto_const_nhds.sub hdiv
  have hquot : Tendsto (fun n : ℕ ↦
      ((1 - t / (2 ^ n : ℝ)) ^ (2 ^ n)) / (1 - t / (2 ^ n : ℝ)))
      atTop (𝓝 (Real.exp (-t))) := by
    have hq := hexp.div hfac one_ne_zero
    rw [div_one] at hq
    exact hq
  refine hquot.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ t + 1 ≤ (2 ^ n : ℝ) :=
    (eventually_ge_atTop 1).and (hcast.eventually_ge_atTop (t + 1))
  filter_upwards [hev] with n ⟨hn1, htN⟩
  rw [measureReal_rescaled_leafProb_gt hn1 _ ht (by linarith)]
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hlt1 : t / (2 ^ n : ℝ) < 1 := (div_lt_one hNpos).mpr (by linarith)
  have hne : 1 - t / (2 ^ n : ℝ) ≠ 0 := by linarith
  have hsub : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  conv_lhs => rw [← hsub, pow_succ, mul_div_cancel_right₀ _ hne]

/-! ### 2. Binary-Tree Beta Laws and Theorem 1 (`Frozen_tree`) -/

/-- General binary-tree product Beta measure associated with positive leaf weights `a`,
assigning `betaMeasure (subtreeMass a (leftExtension u)) (subtreeMass a (rightExtension u))` to
each internal node `u`. -/
def dirichletTreeBetaLaw {n : ℕ} (a : Bitstring n → ℝ) : Measure (InternalNode n → ℝ) :=
  Measure.pi fun u ↦
    betaMeasure (subtreeMass a (leftExtension u)) (subtreeMass a (rightExtension u))

/-- Symmetric frozen-tree branch-ratio law $\bigotimes_u \mathrm{Beta}(K_u, K_u)$ with
$K_u = 2^{n - |u| - 1}$ (`Frozen_Tree.tex:146`, Eq. 5). -/
def frozenTreeBetaLaw (n : ℕ) : Measure (InternalNode n → ℝ) :=
  Measure.pi fun u : InternalNode n ↦ betaMeasure (branchParam u) (branchParam u)

/-- On constant-`1` leaf weights, `dirichletTreeBetaLaw` equals `frozenTreeBetaLaw n`. -/
@[simp]
theorem dirichletTreeBetaLaw_const_one (n : ℕ) :
    dirichletTreeBetaLaw (fun _ : Bitstring n ↦ (1 : ℝ)) = frozenTreeBetaLaw n := by
  simp only [dirichletTreeBetaLaw, frozenTreeBetaLaw, subtreeMass_leftExtension_const_one,
    subtreeMass_rightExtension_const_one]

/-- `dirichletTreeBetaLaw a` is a probability measure whenever all leaf weights `a x` are strictly
positive. -/
theorem isProbabilityMeasure_dirichletTreeBetaLaw {n : ℕ} {a : Bitstring n → ℝ}
    (ha : ∀ x, 0 < a x) :
    IsProbabilityMeasure (dirichletTreeBetaLaw a) := by
  unfold dirichletTreeBetaLaw
  have _ (u : InternalNode n) : IsProbabilityMeasure
      (betaMeasure (subtreeMass a (leftExtension u)) (subtreeMass a (rightExtension u))) :=
    isProbabilityMeasureBeta (subtreeMass_pos ha _) (subtreeMass_pos ha _)
  infer_instance

instance isProbabilityMeasure_frozenTreeBetaLaw (n : ℕ) :
    IsProbabilityMeasure (frozenTreeBetaLaw n) := by
  rw [← dirichletTreeBetaLaw_const_one]
  exact isProbabilityMeasure_dirichletTreeBetaLaw (fun _ ↦ one_pos)

private def joinBranchRatios {n : ℕ}
    (z : ℝ × (InternalNode n → ℝ) × (InternalNode n → ℝ)) : InternalNode (n + 1) → ℝ :=
  (MeasurableEquiv.piCongrLeft (fun _ : InternalNode (n + 1) ↦ ℝ)
    (internalNodeSuccEquiv n).symm)
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Unit ⊕ (InternalNode n ⊕ InternalNode n) ↦ ℝ)).symm
      (fun _ : Unit ↦ z.1,
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : InternalNode n ⊕ InternalNode n ↦ ℝ)).symm z.2))

private lemma measurable_joinBranchRatios {n : ℕ} :
    Measurable (joinBranchRatios (n := n)) := by
  unfold joinBranchRatios
  fun_prop

private lemma joinBranchRatios_rootNode {n : ℕ}
    (z : ℝ × (InternalNode n → ℝ) × (InternalNode n → ℝ)) :
    joinBranchRatios z (rootNode n) = z.1 := by
  rw [← internalNodeSuccEquiv_symm_inl]
  unfold joinBranchRatios
  change (Equiv.piCongrLeft (fun _ : InternalNode (n + 1) ↦ ℝ)
    (internalNodeSuccEquiv n).symm) _ ((internalNodeSuccEquiv n).symm (Sum.inl ())) = z.1
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma joinBranchRatios_leftChildNode {n : ℕ}
    (z : ℝ × (InternalNode n → ℝ) × (InternalNode n → ℝ)) (u : InternalNode n) :
    joinBranchRatios z (leftChildNode u) = z.2.1 u := by
  rw [← internalNodeSuccEquiv_symm_inr_inl]
  unfold joinBranchRatios
  change (Equiv.piCongrLeft (fun _ : InternalNode (n + 1) ↦ ℝ)
    (internalNodeSuccEquiv n).symm) _
    ((internalNodeSuccEquiv n).symm (Sum.inr (Sum.inl u))) = z.2.1 u
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma joinBranchRatios_rightChildNode {n : ℕ}
    (z : ℝ × (InternalNode n → ℝ) × (InternalNode n → ℝ)) (u : InternalNode n) :
    joinBranchRatios z (rightChildNode u) = z.2.2 u := by
  rw [← internalNodeSuccEquiv_symm_inr_inr]
  unfold joinBranchRatios
  change (Equiv.piCongrLeft (fun _ : InternalNode (n + 1) ↦ ℝ)
    (internalNodeSuccEquiv n).symm) _
    ((internalNodeSuccEquiv n).symm (Sum.inr (Sum.inr u))) = z.2.2 u
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

private lemma map_joinBranchRatios_dirichletTreeBetaLaw {n : ℕ} {a : Bitstring (n + 1) → ℝ}
    (ha : ∀ x, 0 < a x) :
    ((betaMeasure (∑ w : Bitstring n, a (Fin.cons false w))
        (∑ w : Bitstring n, a (Fin.cons true w))).prod
      ((dirichletTreeBetaLaw (fun w ↦ a (Fin.cons false w))).prod
        (dirichletTreeBetaLaw (fun w ↦ a (Fin.cons true w))))).map joinBranchRatios =
      dirichletTreeBetaLaw a := by
  let aL : Bitstring n → ℝ := fun w ↦ a (Fin.cons false w)
  let aR : Bitstring n → ℝ := fun w ↦ a (Fin.cons true w)
  let μ : InternalNode (n + 1) → Measure ℝ := fun v ↦
    betaMeasure (subtreeMass a (leftExtension v)) (subtreeMass a (rightExtension v))
  let _ (v : InternalNode (n + 1)) : IsProbabilityMeasure (μ v) :=
    isProbabilityMeasureBeta (subtreeMass_pos ha _) (subtreeMass_pos ha _)
  have hμ_root : μ (rootNode n) = betaMeasure (∑ w, aL w) (∑ w, aR w) := by
    simp [μ, aL, aR]
  have hμ_left : (Measure.pi fun u : InternalNode n ↦ μ (leftChildNode u)) =
      dirichletTreeBetaLaw aL := by
    unfold dirichletTreeBetaLaw
    congr 1
    funext u
    simp [μ, aL, subtreeMass_leftExtension_leftChildNode, subtreeMass_rightExtension_leftChildNode]
  have hμ_right : (Measure.pi fun u : InternalNode n ↦ μ (rightChildNode u)) =
      dirichletTreeBetaLaw aR := by
    unfold dirichletTreeBetaLaw
    congr 1
    funext u
    simp [μ, aR, subtreeMass_leftExtension_rightChildNode,
      subtreeMass_rightExtension_rightChildNode]
  have hunit : (μ (rootNode n)).map (fun x : ℝ ↦ fun _ : Unit ↦ x) =
      Measure.pi (fun _ : Unit ↦ μ (rootNode n)) := by
    have hev := (measurePreserving_eval (fun _ : Unit ↦ μ (rootNode n)) ()).map_eq
    conv_lhs => rw [← hev]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : ℝ ↦ fun _ : Unit ↦ x) ∘ Function.eval ()) =
        (id : (Unit → ℝ) → (Unit → ℝ)) := by
      funext f
      funext u
      cases u
      rfl
    rw [hid, Measure.map_id]
  let ν : Unit ⊕ (InternalNode n ⊕ InternalNode n) → Measure ℝ :=
    fun s ↦ μ ((internalNodeSuccEquiv n).symm s)
  let _ (s : Unit ⊕ (InternalNode n ⊕ InternalNode n)) : IsProbabilityMeasure (ν s) := by
    dsimp [ν]; infer_instance
  have hsub : ((Measure.pi fun u ↦ μ (leftChildNode u)).prod
      (Measure.pi fun u ↦ μ (rightChildNode u))).map
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : InternalNode n ⊕ InternalNode n ↦ ℝ)).symm =
      Measure.pi (fun s : InternalNode n ⊕ InternalNode n ↦ ν (Sum.inr s)) := by
    simpa [ν] using (measurePreserving_sumPiEquivProdPi
      (fun s : InternalNode n ⊕ InternalNode n ↦ ν (Sum.inr s))).symm.map_eq
  have htop : ((Measure.pi fun _ : Unit ↦ μ (rootNode n)).prod
      (Measure.pi fun s : InternalNode n ⊕ InternalNode n ↦ ν (Sum.inr s))).map
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Unit ⊕ (InternalNode n ⊕ InternalNode n) ↦ ℝ)).symm =
      Measure.pi ν := by
    have hmp := (measurePreserving_sumPiEquivProdPi ν).symm.map_eq
    have hinl : (fun i : Unit ↦ ν (Sum.inl i)) = fun _ : Unit ↦ μ (rootNode n) := by
      funext u; cases u; simp [ν]
    simpa only [hinl] using hmp
  have hcongr : (Measure.pi ν).map
      (MeasurableEquiv.piCongrLeft (fun _ : InternalNode (n + 1) ↦ ℝ)
        (internalNodeSuccEquiv n).symm) = Measure.pi μ :=
    Measure.pi_map_piCongrLeft (internalNodeSuccEquiv n).symm μ
  rw [← hμ_root, ← hμ_left, ← hμ_right]
  change _ = Measure.pi μ
  rw [← hcongr, ← htop, ← hsub, ← hunit]
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Generative Dirichlet Binary-Tree Theorem.**
For any positive leaf-weight vector `a : Bitstring n → ℝ`, pushing `dirichletTreeBetaLaw a`
forward along `treeProbVec` produces `dirichletMeasure a`. -/
theorem map_treeProbVec_dirichletTreeBetaLaw {n : ℕ} {a : Bitstring n → ℝ}
    (ha : ∀ x, 0 < a x) :
    (dirichletTreeBetaLaw a).map treeProbVec = dirichletMeasure a := by
  induction n with
  | zero =>
    let _ := isProbabilityMeasure_dirichletTreeBetaLaw ha
    rw [dirichletMeasure_eq_dirac_of_card_eq_one ha (by simp)]
    have hconst : (treeProbVec (n := 0)) =
        fun _ ↦ (EuclideanSpace.equiv (Bitstring 0) ℝ).symm (fun _ ↦ 1) := by
      funext R
      ext x
      simp
    rw [hconst, Measure.map_const]
    simp
  | succ n ih =>
    let aL : Bitstring n → ℝ := fun w ↦ a (Fin.cons false w)
    let aR : Bitstring n → ℝ := fun w ↦ a (Fin.cons true w)
    have haL : ∀ w, 0 < aL w := fun w ↦ ha _
    have haR : ∀ w, 0 < aR w := fun w ↦ ha _
    let _ := isProbabilityMeasure_dirichletTreeBetaLaw haL
    let _ := isProbabilityMeasure_dirichletTreeBetaLaw haR
    let _ := isProbabilityMeasureBeta
      (Finset.sum_pos (fun w _ ↦ haL w) Finset.univ_nonempty)
      (Finset.sum_pos (fun w _ ↦ haR w) Finset.univ_nonempty)
    rw [← map_joinBranchRatios_dirichletTreeBetaLaw ha,
      Measure.map_map measurable_treeProbVec measurable_joinBranchRatios]
    have htree (z : ℝ × (InternalNode n → ℝ) × (InternalNode n → ℝ)) :
        treeProbVec (joinBranchRatios z) =
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bitstringSumEquiv n).symm)
            (Probability.dirichletBipartitionJoin
              (z.1, treeProbVec z.2.1, treeProbVec z.2.2)) := by
      ext x
      have hx : x = Fin.cons (x 0) (fun k ↦ x k.succ) := by
        funext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> rfl
      rw [hx]
      cases hb : x 0
      · simp [treeProb_cons_false, joinBranchRatios_rootNode, joinBranchRatios_leftChildNode,
          LinearIsometryEquiv.piLpCongrLeft_apply]
      · simp [treeProb_cons_true, joinBranchRatios_rootNode, joinBranchRatios_rightChildNode,
          LinearIsometryEquiv.piLpCongrLeft_apply]
    have hfn : (treeProbVec ∘ joinBranchRatios) =
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (bitstringSumEquiv n).symm) ∘
          Probability.dirichletBipartitionJoin ∘
          Prod.map id (Prod.map treeProbVec treeProbVec) := by
      funext z
      exact htree z
    rw [hfn, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop)]
    have hprod_sub : ((dirichletTreeBetaLaw aL).prod (dirichletTreeBetaLaw aR)).map
        (Prod.map treeProbVec treeProbVec) =
        (dirichletMeasure aL).prod (dirichletMeasure aR) := by
      rw [← Measure.map_prod_map _ _ measurable_treeProbVec measurable_treeProbVec,
        ih haL, ih haR]
    have hprod_top : ((betaMeasure (∑ w, aL w) (∑ w, aR w)).prod
        ((dirichletTreeBetaLaw aL).prod (dirichletTreeBetaLaw aR))).map
        (Prod.map id (Prod.map treeProbVec treeProbVec)) =
        (betaMeasure (∑ w, aL w) (∑ w, aR w)).prod
          ((dirichletMeasure aL).prod (dirichletMeasure aR)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hprod_sub]
    rw [hprod_top]
    let aSum : Bitstring n ⊕ Bitstring n → ℝ := a ∘ (bitstringSumEquiv n).symm
    have haSum : ∀ k, 0 < aSum k := fun k ↦ ha _
    have hjoin := Probability.map_dirichletBipartitionJoin_prod haSum
    have haSum_inl : (fun w ↦ aSum (Sum.inl w)) = aL := by
      funext w; simp [aSum, aL]
    have haSum_inr : (fun w ↦ aSum (Sum.inr w)) = aR := by
      funext w; simp [aSum, aR]
    rw [haSum_inl, haSum_inr] at hjoin
    rw [hjoin]
    simpa [aSum, Function.comp_def] using
      map_reindex_dirichletMeasure (e := (bitstringSumEquiv n).symm) (a := aSum)

/-- **Frozen-Tree Generative Law (`Frozen_Tree.tex:263-265, 330-332`).**
Independent branch ratios $R_u \sim \mathrm{Beta}(K_u, K_u)$ mapped through `treeProbVec` follow
the flat Dirichlet distribution `flatDirichlet n`. -/
theorem map_treeProbVec_frozenTreeBetaLaw (n : ℕ) :
    (frozenTreeBetaLaw n).map treeProbVec = flatDirichlet n := by
  rw [← dirichletTreeBetaLaw_const_one, flatDirichlet]
  exact map_treeProbVec_dirichletTreeBetaLaw (fun _ ↦ one_pos)

/-- **Inverse Empirical Branch-Ratio Law (`Frozen_Tree.tex:143-150, 208-211`).**
For any positive leaf-weight vector `a`, the empirical branch ratios of `dirichletMeasure a`
follow the product Beta measure `dirichletTreeBetaLaw a`. -/
theorem map_empiricalBranchRatios_dirichletMeasure {n : ℕ} {a : Bitstring n → ℝ}
    (ha : ∀ x, 0 < a x) :
    (dirichletMeasure a).map empiricalBranchRatios = dirichletTreeBetaLaw a := by
  let μ : InternalNode n → Measure ℝ := fun u ↦
    betaMeasure (subtreeMass a (leftExtension u)) (subtreeMass a (rightExtension u))
  let _ (u : InternalNode n) : IsProbabilityMeasure (μ u) :=
    isProbabilityMeasureBeta (subtreeMass_pos ha _) (subtreeMass_pos ha _)
  rw [← map_treeProbVec_dirichletTreeBetaLaw ha,
    Measure.map_map measurable_empiricalBranchRatios measurable_treeProbVec]
  calc
    _ = (dirichletTreeBetaLaw a).map id := by
      refine Measure.map_congr ?_
      have hae : ∀ᵐ R ∂dirichletTreeBetaLaw a, ∀ u, R u ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ae_all_iff.mpr fun u ↦ ?_
        filter_upwards [(measurePreserving_eval μ u).quasiMeasurePreserving.ae
          (ae_mem_Ioo_betaMeasure _ _)] with R hR
        exact hR
      filter_upwards [hae] with R hR
      exact empiricalBranchRatios_treeProbVec hR
    _ = _ := Measure.map_id

/-- **Flat-Dirichlet Branch-Ratio Law.**
Under `flatDirichlet n`, `empiricalBranchRatios` has joint product law `frozenTreeBetaLaw n`. -/
theorem map_empiricalBranchRatios_flatDirichlet (n : ℕ) :
    (flatDirichlet n).map empiricalBranchRatios = frozenTreeBetaLaw n := by
  rw [flatDirichlet, ← dirichletTreeBetaLaw_const_one]
  exact map_empiricalBranchRatios_dirichletMeasure (fun _ ↦ one_pos)

/-- **Theorem 1: Binary-Tree Representation of a Haar-Random Quantum State
(`Frozen_Tree.tex:135-151`).**
Let $\psi$ be a Haar-random $n$-qubit pure quantum state (`uniformSphereMeasure`), with Born
probability vector $p(\omega, x) = |\braket{x}{\psi(\omega)}|^2$ and empirical branch ratios
$R_u(\omega) = \mathrm{empiricalBranchRatios}(p(\omega), u)$. Then:
1. *(Eq. 4)* Almost surely, every $R_u(\omega) \in [0, 1]$ and for every
   bitstring $x \in \{0, 1\}^n$,
   $p(\omega, x) = \prod_{k=1}^n R_{x_{<k}}(\omega)^{1 - x_k} (1 - R_{x_{<k}}(\omega))^{x_k}$;
2. *(Mutual Independence)* The branch ratios $\{R_u\}_{u \in \mathrm{InternalNode}\ n}$ are
   mutually independent (`iIndepFun`);
3. *(Eq. 5)* Each branch ratio $R_u$ follows $\mathrm{Beta}(K_u, K_u)$
   with $K_u = 2^{n - |u| - 1}$. -/
theorem tree_representation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {ψ : Ω → sphere (0 : Cslib.Quantum.Qubits n) 1}
    (hψ : HasLaw ψ (uniformSphereMeasure (Cslib.Quantum.Qubits n)) P) :
    let p : Ω → EuclideanSpace ℝ (Bitstring n) := fun ω ↦ bornProbVec (ψ ω).val
    let R : InternalNode n → Ω → ℝ := fun u ω ↦ empiricalBranchRatios (p ω) u
    (∀ᵐ ω ∂P, (∀ u, R u ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x : Bitstring n,
        p ω x = ∏ k : Fin n,
          R (prefixAt x k) ω ^ (1 - bitVal (x k)) *
            (1 - R (prefixAt x k) ω) ^ bitVal (x k)) ∧
    iIndepFun R P ∧
    (∀ u : InternalNode n, HasLaw (R u) (betaMeasure (branchParam u) (branchParam u)) P) := by
  intro p R
  have hp : HasLaw p (flatDirichlet n) P := hasLaw_bornProbVec_of_haarState hψ
  let _ : IsProbabilityMeasure P := hp.isProbabilityMeasure
  let μ : InternalNode n → Measure ℝ := fun u ↦ betaMeasure (branchParam u) (branchParam u)
  let _ (u : InternalNode n) : IsProbabilityMeasure (μ u) :=
    isProbabilityMeasureBeta (branchParam_pos u) (branchParam_pos u)
  have hjoint : HasLaw (fun ω u ↦ R u ω) (Measure.pi μ) P :=
    (HasLaw.mk measurable_empiricalBranchRatios.aemeasurable
      (map_empiricalBranchRatios_flatDirichlet n)).comp hp
  have hmarginals (u : InternalNode n) : HasLaw (R u) (μ u) P :=
    (measurePreserving_eval μ u).hasLaw.comp hjoint
  have hindep : iIndepFun R P :=
    (iIndepFun_iff_hasLaw_pi_pi hmarginals).mpr hjoint
  have hmpos : MeasurableSet {q : EuclideanSpace ℝ (Bitstring n) | ∀ x, 0 < q x} := by
    have hset : {q : EuclideanSpace ℝ (Bitstring n) | ∀ x, 0 < q x} =
        ⋂ x : Bitstring n, {q | 0 < q x} := by ext q; simp
    rw [hset]
    exact MeasurableSet.iInter fun x ↦ measurableSet_lt measurable_const (by fun_prop)
  have hae_pos : ∀ᵐ ω ∂P, ∀ x, 0 < p ω x :=
    hasLaw_ae hp hmpos (ae_pos_flatDirichlet n)
  have hae_sum : ∀ᵐ ω ∂P, ∑ x, p ω x = 1 :=
    hasLaw_ae hp
      (measurableSet_eq_fun (by fun_prop) measurable_const)
      (ae_sum_eq_one_flatDirichlet n)
  refine ⟨?_, hindep, hmarginals⟩
  filter_upwards [hae_pos, hae_sum] with ω hpos hsum
  refine ⟨fun u ↦ Ioo_subset_Icc_self (empiricalBranchRatios_mem_Ioo hpos u), fun x ↦ ?_⟩
  rw [← treeProb_empiricalBranchRatios hpos hsum x, treeProb_eq_prod_pow]

/-! ### 3. Conditional Scale Invariance, Subtree Masses, and Branch Fluctuations -/

/-- Conditional subtree probability vector $(p(z \mid u))_{z \in \{0, 1\}^{n - |u|}}$ obtained by
normalizing the leaf probabilities inside prefix $u$ (`Frozen_Tree.tex:184-187`). -/
def condSubtreeVec {n : ℕ} (u : TreeNode n) (p : EuclideanSpace ℝ (Bitstring n)) :
    EuclideanSpace ℝ (Bitstring (n - u.1.val)) :=
  dirichletNormalize (fun w ↦ p (appendPrefix u w))

/-- `condSubtreeVec u` is measurable on `EuclideanSpace ℝ (Bitstring n)`. -/
@[fun_prop]
theorem measurable_condSubtreeVec {n : ℕ} (u : TreeNode n) :
    Measurable (condSubtreeVec u) := by
  unfold condSubtreeVec
  exact measurable_dirichletNormalize.comp (by fun_prop)

private def prefixSplitEquiv {n : ℕ} (u : TreeNode n) :
    Bitstring (n - u.1.val) ⊕ {x : Bitstring n // x ∉ Set.range (appendPrefix u)} ≃
      Bitstring n := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (appendPrefix u) (appendPrefix_injective u))
    (Equiv.refl _)).trans (Equiv.sumCompl _)

private lemma nonempty_compl_appendPrefix {n : ℕ} {u : TreeNode n} (hd : 1 ≤ u.1.val) :
    Nonempty {x : Bitstring n // x ∉ Set.range (appendPrefix u)} := by
  have hn : 1 ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hd u.1.isLt)
  let x' : Bitstring n := fun k ↦
    if k.val = 0 then !(u.2 ⟨0, hd⟩) else false
  refine ⟨⟨x', ?_⟩⟩
  rintro ⟨w, hw⟩
  have h0 := congrFun hw ⟨0, hn⟩
  have hlt0 : (⟨0, hn⟩ : Fin n).val < u.1.val := hd
  rw [appendPrefix_lt u w hlt0] at h0
  cases hbit : u.2 ⟨0, hlt0⟩ <;> simp [x', hbit] at h0

/-- **Subtree Mass Beta Law (`Frozen_Tree.tex:218-220`).**
For any proper prefix $u$ of depth $1 \le d \le n$, the subtree mass $P_u = \sum_w p(uw)$ under
`flatDirichlet n` follows $\mathrm{Beta}(S_d, 2^n - S_d)$ with $S_d = 2^{n - d}$. -/
theorem map_subtreeMass_flatDirichlet {n : ℕ} {u : TreeNode n} (hd : 1 ≤ u.1.val) :
    (flatDirichlet n).map (fun p ↦ subtreeMass (fun x ↦ p x) u) =
      betaMeasure (subtreeSize n u.1.val) ((2 ^ n : ℝ) - subtreeSize n u.1.val) := by
  classical
  let s : Finset (Bitstring n) := Finset.univ.image (appendPrefix u)
  have hs : s.Nonempty := ⟨appendPrefix u (fun _ ↦ false), Finset.mem_image_of_mem _ (by simp)⟩
  obtain ⟨⟨y, hy⟩⟩ := nonempty_compl_appendPrefix hd
  have hsc : sᶜ.Nonempty := ⟨y, by simpa [s] using hy⟩
  have hcard : s.card = subtreeSize n u.1.val := by
    rw [Finset.card_image_of_injective _ (appendPrefix_injective u), Finset.card_univ,
      card_bitstring_sub_eq_subtreeSize]
  have hcard_c : (sᶜ.card : ℝ) = (2 ^ n : ℝ) - subtreeSize n u.1.val := by
    rw [Finset.card_compl, card_bitstring, hcard]
    have hsub := Nat.cast_sub (R := ℝ) (subtreeSize_le_two_pow n u.1.val)
    simpa using hsub
  have hsum_fn : (fun p : EuclideanSpace ℝ (Bitstring n) ↦ subtreeMass (fun x ↦ p x) u) =
      fun p ↦ ∑ x ∈ s, p x := by
    funext p
    exact subtreeMass_eq_sum_image (fun x ↦ p x) u
  rw [hsum_fn, flatDirichlet, map_sum_dirichletMeasure (fun _ ↦ one_pos) hs hsc]
  simp [hcard, hcard_c]

/-- **Exact Conditional Scale Invariance (`Frozen_Tree.tex:183-188`, Eq. 6).**
For every prefix $u \in \mathrm{TreeNode}\ n$ (all depths $0 \le d \le n$), the conditional
subtree vector $(p(z \mid u))_z$ under `flatDirichlet n` again follows the flat Dirichlet
distribution `flatDirichlet (n - u.1.val)`, and is independent of the subtree mass $P_u$. -/
theorem conditional_scale_invariance {n : ℕ} (u : TreeNode n) :
    (flatDirichlet n).map (condSubtreeVec u) = flatDirichlet (n - u.1.val) ∧
    IndepFun (fun p : EuclideanSpace ℝ (Bitstring n) ↦ subtreeMass (fun x ↦ p x) u)
      (condSubtreeVec u) (flatDirichlet n) := by
  classical
  by_cases hd : u.1.val = 0
  · rcases u with ⟨⟨d, hdlt⟩, ubits⟩
    simp only at hd
    subst hd
    let u₀ : TreeNode n := ⟨⟨0, hdlt⟩, ubits⟩
    have hap : ∀ w : Bitstring n, appendPrefix u₀ w = w :=
      fun w ↦ appendPrefix_zero_depth hdlt ubits w
    have hae_sum := ae_sum_eq_one_flatDirichlet n
    have hcond_ae : condSubtreeVec u₀ =ᵐ[flatDirichlet n] id := by
      filter_upwards [hae_sum] with p hp
      ext x
      rw [condSubtreeVec, dirichletNormalize_apply]
      change p (appendPrefix u₀ x) / (∑ w : Bitstring n, p (appendPrefix u₀ w)) = p x
      simp only [hap, hp, div_one]
    have hmass_ae : (fun p : EuclideanSpace ℝ (Bitstring n) ↦
        subtreeMass (fun x ↦ p x) u₀) =ᵐ[flatDirichlet n] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_sum] with p hp
      rw [← sum_appendPrefix_eq_subtreeMass]
      change (∑ w : Bitstring n, p (appendPrefix u₀ w)) = 1
      simp only [hap, hp]
    have hcond_law : (flatDirichlet n).map (condSubtreeVec u₀) = flatDirichlet n := by
      rw [Measure.map_congr hcond_ae, Measure.map_id]
    have hmass_law : HasLaw (fun p ↦ subtreeMass (fun x ↦ p x) u₀)
        (Measure.dirac (1 : ℝ)) (flatDirichlet n) := by
      refine ⟨(measurable_subtreeMass u₀).aemeasurable, ?_⟩
      rw [Measure.map_congr hmass_ae, Measure.map_const, measure_univ, one_smul]
    have hc_law : HasLaw (condSubtreeVec u₀) (flatDirichlet n) (flatDirichlet n) :=
      ⟨(measurable_condSubtreeVec u₀).aemeasurable, hcond_law⟩
    have hprod_law : (flatDirichlet n).map
        (fun p ↦ (subtreeMass (fun x ↦ p x) u₀, condSubtreeVec u₀ p)) =
        (Measure.dirac (1 : ℝ)).prod (flatDirichlet n) := by
      have hpair_ae : (fun p : EuclideanSpace ℝ (Bitstring n) ↦
          (subtreeMass (fun x ↦ p x) u₀, condSubtreeVec u₀ p)) =ᵐ[flatDirichlet n]
          fun p ↦ ((1 : ℝ), p) := by
        filter_upwards [hmass_ae, hcond_ae] with p hm hc
        exact Prod.ext hm hc
      rw [Measure.map_congr hpair_ae, Measure.dirac_prod]
    exact ⟨hcond_law, (indepFun_iff_hasLaw_prodMk_prod hmass_law hc_law).mpr
      ⟨(measurable_subtreeMass u₀).prodMk (measurable_condSubtreeVec u₀) |>.aemeasurable,
        hprod_law⟩⟩
  · have hd1 : 1 ≤ u.1.val := Nat.one_le_iff_ne_zero.mpr hd
    have _ : Nonempty {x : Bitstring n // x ∉ Set.range (appendPrefix u)} :=
      nonempty_compl_appendPrefix hd1
    let e := prefixSplitEquiv u
    have hreindex : (flatDirichlet n).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm) =
        dirichletMeasure (fun _ : Bitstring (n - u.1.val) ⊕
          {x : Bitstring n // x ∉ Set.range (appendPrefix u)} ↦ (1 : ℝ)) := by
      simpa [flatDirichlet, Function.comp_def] using
        map_reindex_dirichletMeasure (e := e.symm) (a := fun _ : Bitstring n ↦ (1 : ℝ))
    have hbipart := Probability.map_dirichletBipartitionSplit_dirichletMeasure
      (ι := Bitstring (n - u.1.val))
      (κ := {x : Bitstring n // x ∉ Set.range (appendPrefix u)})
      (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    let splitPair : EuclideanSpace ℝ (Bitstring n) →
        ℝ × EuclideanSpace ℝ (Bitstring (n - u.1.val)) :=
      fun p ↦ (subtreeMass (fun x ↦ p x) u, condSubtreeVec u p)
    have hpair_eq : splitPair =
        (fun z ↦ (z.1, z.2.1)) ∘ Probability.dirichletBipartitionSplit ∘
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm) := by
      funext p
      have he_inl (w : Bitstring (n - u.1.val)) :
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm p) (Sum.inl w) =
            p (appendPrefix u w) := by
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, e, prefixSplitEquiv]
      ext <;> simp [splitPair, condSubtreeVec, he_inl]
    let μB := betaMeasure (∑ _ : Bitstring (n - u.1.val), (1 : ℝ))
      (∑ _ : {x : Bitstring n // x ∉ Set.range (appendPrefix u)}, (1 : ℝ))
    let μL := flatDirichlet (n - u.1.val)
    let μR := dirichletMeasure
      (fun _ : {x : Bitstring n // x ∉ Set.range (appendPrefix u)} ↦ (1 : ℝ))
    let _ : IsProbabilityMeasure μB :=
      isProbabilityMeasureBeta
        (Finset.sum_pos (fun _ _ ↦ one_pos) Finset.univ_nonempty)
        (Finset.sum_pos (fun _ _ ↦ one_pos) Finset.univ_nonempty)
    let _ : IsProbabilityMeasure μR :=
      isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)
    have hjoint3 : (flatDirichlet n).map
        (Probability.dirichletBipartitionSplit ∘
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm)) =
        μB.prod (μL.prod μR) := by
      rw [← Measure.map_map Probability.measurable_dirichletBipartitionSplit (by fun_prop),
        hreindex]
      exact hbipart
    have hjoint2 : (flatDirichlet n).map splitPair = μB.prod μL := by
      rw [hpair_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hjoint3]
      have hproj : (μL.prod μR).map Prod.fst = μL := measurePreserving_fst.map_eq
      change (μB.prod (μL.prod μR)).map (Prod.map id Prod.fst) = μB.prod μL
      rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, hproj]
    have hlaw_cond : (flatDirichlet n).map (condSubtreeVec u) = μL := by
      have hsnd : condSubtreeVec u = Prod.snd ∘ splitPair := rfl
      rw [hsnd, ← Measure.map_map measurable_snd (by fun_prop), hjoint2]
      exact measurePreserving_snd.map_eq
    have hlaw_mass : HasLaw (fun p ↦ subtreeMass (fun x ↦ p x) u) μB (flatDirichlet n) := by
      refine ⟨(measurable_subtreeMass u).aemeasurable, ?_⟩
      have hfst : (fun p ↦ subtreeMass (fun x ↦ p x) u) = Prod.fst ∘ splitPair := rfl
      rw [hfst, ← Measure.map_map measurable_fst (by fun_prop), hjoint2]
      exact measurePreserving_fst.map_eq
    have hlaw_c : HasLaw (condSubtreeVec u) μL (flatDirichlet n) := ⟨by fun_prop, hlaw_cond⟩
    exact ⟨hlaw_cond,
      (indepFun_iff_hasLaw_prodMk_prod hlaw_mass hlaw_c).mpr ⟨by fun_prop, hjoint2⟩⟩

/-- **Normalized Child-Subtree Split Law (`Frozen_Tree.tex:202, 221-224`).**
For every internal node $u$, the normalized child masses $(P_{u0}/P_u, P_{u1}/P_u) =
(R_u, 1 - R_u)$ under `flatDirichlet n` follow $\mathrm{Dir}(K_u, K_u)$. -/
theorem map_normalizedChildPair_flatDirichlet {n : ℕ} (u : InternalNode n) :
    (flatDirichlet n).map (fun p ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![empiricalBranchRatios p u, 1 - empiricalBranchRatios p u]) =
      dirichletMeasure ![branchParam u, branchParam u] := by
  have hRu : HasLaw (fun p ↦ empiricalBranchRatios p u)
      (betaMeasure (branchParam u) (branchParam u)) (flatDirichlet n) := by
    let μ : InternalNode n → Measure ℝ := fun v ↦ betaMeasure (branchParam v) (branchParam v)
    let _ (v : InternalNode n) : IsProbabilityMeasure (μ v) :=
      isProbabilityMeasureBeta (branchParam_pos v) (branchParam_pos v)
    have hjoint : HasLaw empiricalBranchRatios (Measure.pi μ) (flatDirichlet n) :=
      ⟨measurable_empiricalBranchRatios.aemeasurable, map_empiricalBranchRatios_flatDirichlet n⟩
    exact (measurePreserving_eval μ u).hasLaw.comp hjoint
  exact (hRu.pair_one_sub_betaMeasure (branchParam_pos u) (branchParam_pos u)).map_eq

/-- At the root node $u = \varnothing$ ($d = 0$), the unnormalized child masses $(P_0, P_1)$
follow $\mathrm{Dir}(2^n, 2^n)$ (`Frozen_Tree.tex:221-222` at $d = 0$). -/
theorem map_rootChildPair_flatDirichlet (n : ℕ) :
    (flatDirichlet (n + 1)).map (fun p ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![subtreeMass (fun x ↦ p x) (leftExtension (rootNode n)),
            subtreeMass (fun x ↦ p x) (rightExtension (rootNode n))]) =
      dirichletMeasure ![branchParam (rootNode n), branchParam (rootNode n)] := by
  rw [← map_normalizedChildPair_flatDirichlet (rootNode n)]
  refine Measure.map_congr ?_
  filter_upwards [ae_sum_eq_one_flatDirichlet (n + 1)] with p hsum
  have htot : subtreeMass (fun x ↦ p x) (asTreeNode (rootNode n)) = 1 := by
    rw [subtreeMass_asTreeNode_rootNode]
    exact hsum
  have hsplit := subtreeMass_left_add_right (fun x ↦ p x) (rootNode n)
  rw [htot] at hsplit
  have hrat := empiricalBranchRatios_of_subtreeMass_eq_one htot
  ext i
  fin_cases i
  · change subtreeMass (fun x ↦ p x) (leftExtension (rootNode n)) =
    empiricalBranchRatios p (rootNode n)
    exact hrat.symm
  · change subtreeMass (fun x ↦ p x) (rightExtension (rootNode n)) =
      1 - empiricalBranchRatios p (rootNode n)
    rw [hrat]
    linarith

/-- **Formalization Note Counterexample (`Frozen_Tree.tex:221-222`).**
For any $n \ge 2$ and any internal node $u$ at depth $d \ge 1$, the *unnormalized* child-mass
pair $(P_{u0}, P_{u1})$ under `flatDirichlet n` does **not** have law
$\mathrm{Dir}(K_u, K_u)$ (since $P_{u0} + P_{u1} = P_u < 1$ almost surely, whereas
`map_normalizedChildPair_flatDirichlet` holds for $(P_{u0}/P_u, P_{u1}/P_u)$). -/
theorem map_unnormalizedChildPair_ne_dirichlet_of_pos_depth {n : ℕ} {u : InternalNode n}
    (hd : 1 ≤ u.1.val) :
    (flatDirichlet n).map (fun p ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![subtreeMass (fun x ↦ p x) (leftExtension u),
            subtreeMass (fun x ↦ p x) (rightExtension u)]) ≠
      dirichletMeasure ![branchParam u, branchParam u] := by
  intro heq
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 + y 1 = 1}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hrhs : (dirichletMeasure ![branchParam u, branchParam u]) S = 1 := by
    have ha : ∀ i : Fin 2, 0 < (![branchParam u, branchParam u]) i := by
      intro i; fin_cases i <;> exact branchParam_pos u
    let _ := isProbabilityMeasure_dirichletMeasure ha
    have hcompl : (dirichletMeasure ![branchParam u, branchParam u]) Sᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_sum_eq_one_dirichletMeasure
        (a := ![branchParam u, branchParam u])] with y hy
      simp only [Set.mem_compl_iff, not_not, S]
      simpa [Fin.sum_univ_two] using hy
    have htot := measure_add_measure_compl (μ :=
      dirichletMeasure ![branchParam u, branchParam u]) hS
    rw [hcompl, add_zero, measure_univ] at htot
    exact htot
  have hlhs : ((flatDirichlet n).map (fun p ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![subtreeMass (fun x ↦ p x) (leftExtension u),
          subtreeMass (fun x ↦ p x) (rightExtension u)])) S = 0 := by
    rw [Measure.map_apply (by fun_prop) hS, measure_eq_zero_iff_ae_notMem]
    have hd_tree : 1 ≤ (asTreeNode u).1.val := hd
    have hlaw : HasLaw (fun p : EuclideanSpace ℝ (Bitstring n) ↦
        subtreeMass (fun x ↦ p x) (asTreeNode u))
        (betaMeasure (subtreeSize n u.1.val) ((2 ^ n : ℝ) - subtreeSize n u.1.val))
        (flatDirichlet n) :=
      ⟨(measurable_subtreeMass (asTreeNode u)).aemeasurable, map_subtreeMass_flatDirichlet hd_tree⟩
    filter_upwards [hasLaw_ae hlaw measurableSet_Ioo (ae_mem_Ioo_betaMeasure _ _)] with p hp
    intro hmem
    have hsum_child : subtreeMass (fun x ↦ p x) (leftExtension u) +
        subtreeMass (fun x ↦ p x) (rightExtension u) = 1 := by
      simpa [S] using hmem
    rw [← subtreeMass_left_add_right] at hsum_child
    exact hp.2.ne hsum_child
  rw [heq, hrhs] at hlhs
  exact one_ne_zero hlhs

/-- Depth-dependent branch-ratio standard deviation
$\sigma_K = \frac{1}{2 \sqrt{2 K + 1}}$ (`Frozen_Tree.tex:228, 297`, Eq. 10 `\label{Variance}`). -/
def branchSpread (K : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (2 * K + 1))

/-- Branch-ratio fidelity $F_\sigma = \sigma^{\mathrm{sample}} / \sigma^{\mathrm{ideal}}$
(`Frozen_Tree.tex:236`). -/
def branchRatioFidelity (sigmaSample : ℝ) (K : ℝ) : ℝ :=
  sigmaSample / branchSpread K

/-- `branchSpread K` is strictly positive whenever $K > 0$. -/
theorem branchSpread_pos {K : ℝ} (hK : 0 < K) : 0 < branchSpread K := by
  unfold branchSpread
  positivity

/-- Ideal branch-ratio fidelity equals `1` for every $K > 0$ (`Frozen_Tree.tex:408`). -/
@[simp]
theorem branchRatioFidelity_self {K : ℝ} (hK : 0 < K) :
    branchRatioFidelity (branchSpread K) K = 1 :=
  div_self (branchSpread_pos hK).ne'

/-- **Symmetric Beta Mean and Variance (`Frozen_Tree.tex:227-229`, Eq. 10 `\label{Variance}`).**
For $R \sim \mathrm{Beta}(K, K)$ ($K > 0$), $\mathbb{E}[R] = 1/2$,
$\mathrm{Var}[R] = \sigma_K^2 = \frac{1}{4(2K + 1)}$, and $\sqrt{\mathrm{Var}[R]} = \sigma_K$. -/
theorem beta_branchRatio_mean_and_spread {K : ℝ} (hK : 0 < K) :
    (∫ r, r ∂betaMeasure K K = 1 / 2) ∧
    (variance id (betaMeasure K K) = branchSpread K ^ 2) ∧
    (Real.sqrt (variance id (betaMeasure K K)) = branchSpread K) := by
  have hmean : ∫ r, r ∂betaMeasure K K = 1 / 2 := by
    rw [integral_id_betaMeasure hK hK]
    have h2K : K + K = 2 * K := by ring
    rw [h2K]
    field_simp [hK.ne']
  have hvar : variance id (betaMeasure K K) = branchSpread K ^ 2 := by
    rw [variance_id_betaMeasure hK hK]
    unfold branchSpread
    have hpos : 0 ≤ 2 * K + 1 := by linarith
    rw [div_pow, mul_pow, Real.sq_sqrt hpos]
    field_simp [hK.ne', (by linarith : 2 * K + 1 ≠ 0)]
    ring
  refine ⟨hmean, hvar, ?_⟩
  rw [hvar, Real.sqrt_sq (branchSpread_pos hK).le]

/-- Near-root concentration (`Frozen_Tree.tex:232-233`): $\lim_{K \to \infty} \sigma_K = 0$. -/
theorem tendsto_branchSpread_atTop :
    Tendsto branchSpread atTop (𝓝 0) := by
  unfold branchSpread
  have hlin : Tendsto (fun K : ℝ ↦ 2 * K + 1) atTop atTop :=
    (tendsto_id.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun K : ℝ ↦ 2 * Real.sqrt (2 * K + 1)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hlin).const_mul_atTop zero_lt_two
  exact tendsto_const_nhds.div_atTop hsqrt

/-- **FP64 Machine-Precision Root Regime (`Frozen_Tree.tex:290, 297-299`).**
Whenever $K > 2^{102}$ (in particular for `branchParam u` when $n - |u| > 103$),
$\sigma_K < 2^{-52}$. -/
theorem branchSpread_lt_fp64_eps {K : ℝ} (hK : (2 : ℝ) ^ (102 : ℕ) < K) :
    branchSpread K < (2 : ℝ) ^ (-52 : ℤ) := by
  unfold branchSpread
  have h2K : (2 : ℝ) ^ (102 : ℕ) < 2 * K + 1 := by linarith
  have hsq : ((2 : ℝ) ^ (51 : ℕ)) ^ 2 = (2 : ℝ) ^ (102 : ℕ) := by norm_num
  have h51 : (2 : ℝ) ^ (51 : ℕ) < Real.sqrt (2 * K + 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (51 : ℕ)), hsq]
    exact Real.sqrt_lt_sqrt (by positivity) h2K
  have hden : (2 : ℝ) ^ (52 : ℕ) < 2 * Real.sqrt (2 * K + 1) := by
    calc (2 : ℝ) ^ (52 : ℕ) = 2 * (2 : ℝ) ^ (51 : ℕ) := by norm_num
      _ < 2 * Real.sqrt (2 * K + 1) := by linarith
  have hzpow : (2 : ℝ) ^ (-52 : ℤ) = 1 / (2 : ℝ) ^ (52 : ℕ) := by norm_num
  rw [hzpow]
  exact one_div_lt_one_div_of_lt (by positivity) hden

/-- **Leaf-Parent Uniform Regime (`Frozen_Tree.tex:233-234`).**
At depth $|u| = n - 1$ ($K_u = 1$), the branch-ratio distribution `betaMeasure K_u K_u` is the
uniform distribution `uniformMeasure 0 1` on $[0, 1]$. -/
theorem betaMeasure_branchParam_leafParent {n : ℕ} {u : InternalNode n}
    (hdepth : u.1.val + 1 = n) :
    betaMeasure (branchParam u) (branchParam u) = uniformMeasure 0 1 := by
  rw [branchParam_of_succ_eq hdepth, betaMeasure_one_one]

end Papers.arxiv_2607_04054
