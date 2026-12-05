module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_25151.ExactMajoranaMargin
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate Information Budget, Generic Margin Bounds, and Width–Copy Tradeoff

This module formalizes the general quantum-information limits beyond Majorana operator geometry
from Stuart Hadfield, *"No Free Compression in Quantum Relaxations for Optimization"*
(`arXiv:2608.25151`):

* **Proposition 2** (`\label{thm:bias-budget}`, Eq. (10)–(11), §SIV Eq. (S22)–(S25)): coordinate
  information budget and Pinsker quadratic budget $\sum_i \beta_i^2 \le 2 \ln 2 \cdot n$.
* **Generic margin bounds** (Eq. (12), Eq. (14), Eq. (S26)): universal margin constraints
  $n \ge m [1 - H_2((1 + \delta)/2)]$ and $\delta \le \sqrt{2 \ln 2 \cdot n / m}$, plus
  sharpness for $m \le n$ via commuting Pauli-$Z$ observables and computational basis states.
* **Proposition S1** (`\label{supp:readout}`, Eq. (18), Eq. (S27)): multi-copy width–copy bound
  $n N \ge m [1 - H_2(p)]$ for arbitrary collective POVMs on $N$ copies $\rho_x^{\otimes N}$.

## Main definitions

* `binEntropyBits`: base-2 binary entropy $H_2(q) = -q\log_2 q - (1 - q)\log_2(1 - q)$.
* `avgAlignedBias`: average aligned coordinate bias $\beta_i = 2^{-m}\sum_x x_i \mathrm{Tr}(\rho_x
  A_i)$ (Eq. (10)).
* `genericStateMargin`, `genericTargetMargin`, `genericUniversalMargin`: state, target, and
  universal margins $\delta_x(\mathbf{A}), \Delta(\mathbf{A})$ for an arbitrary binary observable
  family (Eq. (12)).
* `kronPow`: $N$-fold tensor power density matrix $\rho^{\otimes N}$ on `Fin N → ι`.

## Main results

* `one_sub_binEntropyBits_eq_bernoulli_kl`, `one_sub_binEntropyBits_ge_sq_div_two_log_two`:
  Bernoulli KL identity and Pinsker inequality (Eq. (S25)).
* `qrac_coordinate_budget`: general Nayak QRAC coordinate information budget for arbitrary POVMs.
* `coordinate_information_budget`: **Proposition 2** (Eq. (11)).
* `generic_margin_bound_of_encoding`, `generic_universalMargin_bound`: Eq. (14) and Eq. (S26).
* `pauliZ_universalMargin_eq_one`: attainment $\Delta(\mathbf{A}) = 1$ for $m \le n$.
* `width_copy_bound`: **Proposition S1** (Eq. (18), Eq. (S27)).
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped ENNReal Kronecker ComplexOrder

/-! ### Base-2 binary entropy and Pinsker inequality (Eq. (S25)) -/

/-- Base-2 binary entropy $H_2(q) = (-q\ln q - (1 - q)\ln(1 - q)) / \ln 2$. -/
noncomputable def binEntropyBits (q : ℝ) : ℝ :=
  Real.binEntropy q / Real.log 2

theorem binEntropyBits_one_sub (q : ℝ) : binEntropyBits (1 - q) = binEntropyBits q := by
  simp [binEntropyBits, Real.binEntropy_one_sub]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num [Real.negMulLog]
  rw [one_div, Real.log_inv]
  field_simp [hlog2]
  ring

theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_antiOn : AntitoneOn binEntropyBits (Set.Icc (1 / 2 : ℝ) 1) := by
  intro a ha b hb hab
  unfold binEntropyBits
  rw [one_div] at ha hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictAntiOn.antitoneOn ha hb hab) hlog2.le

theorem continuous_binEntropyBits : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- Exact Bernoulli KL identity (Supplemental Material Eq. (S25), first equality):
$1 - H_2((1 + t)/2) = \frac{1}{\ln 2}\left(\frac{1+t}{2}\ln(1+t) + \frac{1-t}{2}\ln(1-t)\right)$
for all $t \in \mathbb{R}$ (in particular $t \in [-1, 1]$). -/
theorem one_sub_binEntropyBits_eq_bernoulli_kl (t : ℝ) :
    1 - binEntropyBits ((1 + t) / 2) =
      (((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t)) / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1]
  simp only [Real.negMulLog, neg_mul]
  have hL1 : ((1 + t) / 2) * Real.log ((1 + t) / 2) =
      ((1 + t) / 2) * Real.log (1 + t) - ((1 + t) / 2) * Real.log 2 := by
    by_cases h0 : 1 + t = 0
    · simp [h0]
    · rw [Real.log_div h0 (by norm_num)]; ring
  have hL2 : ((1 - t) / 2) * Real.log ((1 - t) / 2) =
      ((1 - t) / 2) * Real.log (1 - t) - ((1 - t) / 2) * Real.log 2 := by
    by_cases h0 : 1 - t = 0
    · simp [h0]
    · rw [Real.log_div h0 (by norm_num)]; ring
  rw [hL1, hL2]
  field_simp [hlog2]
  ring

/-- **Pinsker inequality for binary entropy** (Supplemental Material Eq. (S25)):
for all $t \in [-1, 1]$, $1 - H_2((1 + t) / 2) \ge t^2 / (2 \ln 2)$. -/
theorem one_sub_binEntropyBits_ge_sq_div_two_log_two {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    t ^ 2 / (2 * Real.log 2) ≤ 1 - binEntropyBits ((1 + t) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u ^ 2 / 2 ≤ Real.log 2 - Real.binEntropy ((1 + u) / 2) by
    have hcore : t ^ 2 / 2 ≤ Real.log 2 - Real.binEntropy ((1 + t) / 2) := by
      rcases le_total 0 t with ht0 | ht0
      · exact hnn t ht0 ht.2
      · have h1 := hnn (-t) (by linarith) (by linarith [ht.1])
        have hsym : Real.binEntropy ((1 + -t) / 2) = Real.binEntropy ((1 + t) / 2) := by
          have : (1 + -t) / 2 = 1 - (1 + t) / 2 := by ring
          rw [this, Real.binEntropy_one_sub]
        simpa [hsym, neg_sq] using h1
    rw [binEntropyBits]
    have h1 : 1 - Real.binEntropy ((1 + t) / 2) / Real.log 2 =
        (Real.log 2 - Real.binEntropy ((1 + t) / 2)) / Real.log 2 := by
      field_simp [hlog2.ne']
    rw [h1, show t ^ 2 / (2 * Real.log 2) = (t ^ 2 / 2) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right hcore hlog2.le
  intro u hu0 hu1
  rcases eq_or_lt_of_le hu1 with rfl | hult
  · have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    norm_num [Real.binEntropy_one]
    linarith
  · -- Define `f x = ((1 + x)/2) log(1 + x) + ((1 - x)/2) log(1 - x) - x^2 / 2` on `[0, 1)`.
    let f : ℝ → ℝ := fun x =>
      ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) - x ^ 2 / 2
    let f' : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.log (1 + x) - (1 / 2 : ℝ) * Real.log (1 - x) - x
    have hf_eq : ∀ x ∈ Set.Icc (0 : ℝ) u,
        Real.log 2 - Real.binEntropy ((1 + x) / 2) - x ^ 2 / 2 = f x := by
      intro x _hx
      have hkl := one_sub_binEntropyBits_eq_bernoulli_kl x
      rw [binEntropyBits] at hkl
      have hmul := congrArg (fun z => z * Real.log 2) hkl
      simp only [sub_mul, one_mul, div_mul_cancel₀ _ hlog2.ne'] at hmul
      dsimp only [f]
      linarith
    have hf_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' x) x := by
      intro x hx
      have hp : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
      have hm : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
      have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hd1 : HasDerivAt (fun y : ℝ => (1 + y) / 2) (1 / 2) x :=
        (hid.const_add 1).div_const 2
      have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
        simpa [one_div] using (hid.const_add 1).log hp
      have hd3 : HasDerivAt (fun y : ℝ => (1 - y) / 2) (-(1 / 2)) x := by
        have h := (hid.const_sub 1).div_const 2
        rwa [show (-1 : ℝ) / 2 = -(1 / 2) by ring] at h
      have hd4 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
        have h := (hid.const_sub 1).log hm
        rwa [show (-1 : ℝ) / (1 - x) = -(1 - x)⁻¹ by ring] at h
      have hd5 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert hsq.div_const 2 using 1; ring
      convert ((hd1.mul hd2).add (hd3.mul hd4)).sub hd5 using 1
      dsimp only [f']
      field_simp [hp, hm]
      ring
    have hf'_nonneg : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' x := by
      have hf'_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
          HasDerivAt f' (x ^ 2 / ((1 + x) * (1 - x))) x := by
        intro x hx
        have hp : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
        have hm : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
        have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
        have hd1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (1 + y))
            ((1 / 2 : ℝ) * (1 + x)⁻¹) x := by
          have h := ((hid.const_add 1).log hp).const_mul (1 / 2 : ℝ)
          rwa [show (1 : ℝ) / (1 + x) = (1 + x)⁻¹ by rw [one_div]] at h
        have hd2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (1 - y))
            ((1 / 2 : ℝ) * (-(1 - x)⁻¹)) x := by
          have h := ((hid.const_sub 1).log hm).const_mul (1 / 2 : ℝ)
          rwa [show (-1 : ℝ) / (1 - x) = -(1 - x)⁻¹ by ring] at h
        have hsub := (hd1.sub hd2).sub hid
        have heq : (1 / 2 : ℝ) * (1 + x)⁻¹ - (1 / 2 : ℝ) * -(1 - x)⁻¹ - 1 =
            x ^ 2 / ((1 + x) * (1 - x)) := by
          field_simp [hp, hm]; ring
        rwa [heq] at hsub
      have hf'_mono : MonotoneOn f' (Set.Ico 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
        · intro x hx
          exact (hf'_deriv x hx).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          exact (hf'_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          have hp : (0 : ℝ) < 1 + x := by linarith [hx.1]
          have hm : (0 : ℝ) < 1 - x := by linarith [hx.2]
          rw [(hf'_deriv x ⟨hx.1.le, hx.2⟩).deriv]
          positivity
      intro x hx
      have h0 : f' 0 ≤ f' x := hf'_mono ⟨le_rfl, by norm_num⟩ hx hx.1
      simp only [f', add_zero, sub_zero, Real.log_one, mul_zero, sub_self] at h0
      exact h0
    have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · intro x hx; exact (hf_deriv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hf_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hf_deriv x ⟨hx.1.le, hx.2⟩).deriv]
        exact hf'_nonneg x ⟨hx.1.le, hx.2⟩
    have h0 : f 0 ≤ f u := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hult⟩ hu0
    have hf0 : f 0 = 0 := by simp [f]
    have hfu : Real.log 2 - Real.binEntropy ((1 + u) / 2) - u ^ 2 / 2 = f u :=
      hf_eq u ⟨hu0, le_rfl⟩
    linarith

/-! ### Holevo superadditivity over independent coordinates (Eq. (S24)) -/

/-- Product distribution $p_X \otimes p_Y$ on $X \times Y$. -/
private noncomputable def prodPMF {X Y : Type*} (pX : PMF X) (pY : PMF Y) : PMF (X × Y) :=
  pX.bind fun x => pY.map (x, ·)

private theorem prodPMF_apply {X Y : Type*} (pX : PMF X) (pY : PMF Y) (x : X) (y : Y) :
    prodPMF pX pY (x, y) = pX x * pY y := by
  classical
  simp only [prodPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single x]
  · rw [tsum_eq_single y]
    · simp
    · intro y' hy'; simp [Ne.symm hy']
  · intro x' hx'
    simp [hx'.symm]

/-- **Superadditivity of Holevo information over an independent pair** (Eq. (S24) step):
for independent classical registers $X \sim p_X$ and $Y \sim p_Y$ encoded into states $\rho_{x,y}$,
$\chi(X : Q) + \chi(Y : Q) \le \chi(X, Y : Q)$. -/
private theorem holevoInformation_add_le_prod {X Y ι : Type*}
    [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (pX : PMF X) (pY : PMF Y) {ρ : X × Y → Matrix ι ι ℂ} (hρ : ∀ z, IsDensityMatrix (ρ z)) :
    holevoInformation pX (fun x => ∑ y, (pY y).toReal • ρ (x, y)) +
      holevoInformation pY (fun y => ∑ x, (pX x).toReal • ρ (x, y)) ≤
        holevoInformation (prodPMF pX pY) ρ := by
  classical
  let ρX : X → Matrix ι ι ℂ := fun x => ∑ y, (pY y).toReal • ρ (x, y)
  let ρY : Y → Matrix ι ι ℂ := fun y => ∑ x, (pX x).toReal • ρ (x, y)
  have hρX : ∀ x, IsDensityMatrix (ρX x) := fun x => by
    have h := (isDensityMatrix_classicalQuantumState pY (fun y => hρ (x, y))).partialTraceRight
    simpa [ρX, partialTraceRight_classicalQuantumState] using h
  have hρY : ∀ y, IsDensityMatrix (ρY y) := fun y => by
    have h := (isDensityMatrix_classicalQuantumState pX (fun x => hρ (x, y))).partialTraceRight
    simpa [ρY, partialTraceRight_classicalQuantumState] using h
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let μ : Matrix ι ι ℂ := partialTraceRight (classicalQuantumState (prodPMF pX pY) ρ)
  have hμX : partialTraceRight (classicalQuantumState pX ρX) = μ := by
    simp only [μ, partialTraceRight_classicalQuantumState, ρX, Finset.smul_sum, smul_smul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [prodPMF_apply, ENNReal.toReal_mul]
  have hμY : partialTraceRight (classicalQuantumState pY ρY) = μ := by
    rw [← hμX]
    simp only [partialTraceRight_classicalQuantumState, ρX, ρY, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm]
  have hIX : Real.log 2 * holevoInformation pX ρX =
      ∑ x, (pX x).toReal * relativeEntropyReal (ρX x) μ := by
    have h := mutualInformation_classicalQuantumState_eq_holevoInformation pX hρX
    rw [mutualInformation_classicalQuantumState_eq_coe_sum pX hρX, hμX] at h
    exact WithTop.coe_injective h.symm
  have hIY : Real.log 2 * holevoInformation pY ρY =
      ∑ y, (pY y).toReal * relativeEntropyReal (ρY y) μ := by
    have h := mutualInformation_classicalQuantumState_eq_holevoInformation pY hρY
    rw [mutualInformation_classicalQuantumState_eq_coe_sum pY hρY, hμY] at h
    exact WithTop.coe_injective h.symm
  have hIXY : Real.log 2 * holevoInformation (prodPMF pX pY) ρ =
      ∑ x, ∑ y, (pX x).toReal * (pY y).toReal * relativeEntropyReal (ρ (x, y)) μ := by
    have h := mutualInformation_classicalQuantumState_eq_holevoInformation (prodPMF pX pY) hρ
    rw [mutualInformation_classicalQuantumState_eq_coe_sum (prodPMF pX pY) hρ] at h
    have hr : Real.log 2 * holevoInformation (prodPMF pX pY) ρ =
        ∑ z : X × Y, ((prodPMF pX pY) z).toReal * relativeEntropyReal (ρ z) μ :=
      WithTop.coe_injective h.symm
    rw [hr, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [prodPMF_apply, ENNReal.toReal_mul]
  -- Chain decomposition for each `x ∈ pX.support`:
  have hchain : ∀ x ∈ pX.support,
      ∑ y, (pY y).toReal * relativeEntropyReal (ρ (x, y)) μ =
        (∑ y, (pY y).toReal * relativeEntropyReal (ρ (x, y)) (ρX x)) +
          relativeEntropyReal (ρX x) μ := by
    intro x hx
    have h := sum_weighted_relativeEntropy_eq_mutualInformation_add pY (fun y => hρ (x, y)) μ
    have hmarg : partialTraceRight (classicalQuantumState pY (fun y => ρ (x, y))) = ρX x :=
      partialTraceRight_classicalQuantumState pY (fun y => ρ (x, y))
    have hsupp_xy : ∀ y ∈ pY.support, SupportLE (ρ (x, y)) μ := fun y hy => by
      have hxy : (x, y) ∈ (prodPMF pX pY).support := by
        rw [PMF.mem_support_iff, prodPMF_apply]
        exact mul_ne_zero ((PMF.mem_support_iff pX x).mp hx) ((PMF.mem_support_iff pY y).mp hy)
      exact supportLE_partialTraceRight_classicalQuantumState (prodPMF pX pY) hρ hxy
    have hsupp_x : SupportLE (ρX x) μ := by
      rw [← hμX]
      exact supportLE_partialTraceRight_classicalQuantumState pX hρX hx
    have hL : (∑ y, ((pY y).toReal : WithTop ℝ) * relativeEntropy (ρ (x, y)) μ) =
        ((∑ y, (pY y).toReal * relativeEntropyReal (ρ (x, y)) μ : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ pY.support
      · rw [relativeEntropy_of_supportLE (hsupp_xy y hy), ← WithTop.coe_mul]
      · have h0 : pY y = 0 := (pY.apply_eq_zero_iff y).mpr hy
        simp [h0]
    rw [hL, mutualInformation_classicalQuantumState_eq_coe_sum pY (fun y => hρ (x, y)),
      hmarg, relativeEntropy_of_supportLE hsupp_x, ← WithTop.coe_add] at h
    exact WithTop.coe_injective h
  -- Joint convexity for each `y ∈ pY.support`:
  have hconv : ∀ y ∈ pY.support,
      relativeEntropyReal (ρY y) μ ≤
        ∑ x, (pX x).toReal * relativeEntropyReal (ρ (x, y)) (ρX x) := by
    intro y hy
    have hμ_sum : μ = ∑ x, (pX x).toReal • ρX x := by
      rw [← hμX, partialTraceRight_classicalQuantumState]
    have hjc := relativeEntropy_sum_smul_le (fun x => (pX x).toReal)
      (fun _ => ENNReal.toReal_nonneg) (fun x => ρ (x, y)) ρX
      (fun x => (hρ (x, y)).posSemidef) (fun x => (hρX x).posSemidef)
    rw [← hμ_sum] at hjc
    have hsupp_y : SupportLE (ρY y) μ := by
      rw [← hμY]
      exact supportLE_partialTraceRight_classicalQuantumState pY hρY hy
    have hsupp_xy : ∀ x : X, SupportLE (ρ (x, y)) (ρX x) := fun x => by
      have hmarg : partialTraceRight (classicalQuantumState pY (fun y => ρ (x, y))) = ρX x :=
        partialTraceRight_classicalQuantumState pY (fun y => ρ (x, y))
      rw [← hmarg]
      exact supportLE_partialTraceRight_classicalQuantumState pY (fun y => hρ (x, y)) hy
    have hR : (∑ x, ((pX x).toReal : WithTop ℝ) * relativeEntropy (ρ (x, y)) (ρX x)) =
        ((∑ x, (pX x).toReal * relativeEntropyReal (ρ (x, y)) (ρX x) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [relativeEntropy_of_supportLE (hsupp_xy x), ← WithTop.coe_mul]
    rw [relativeEntropy_of_supportLE hsupp_y, hR] at hjc
    exact WithTop.coe_le_coe.mp hjc
  have hmain : Real.log 2 * (holevoInformation pX ρX + holevoInformation pY ρY) ≤
      Real.log 2 * holevoInformation (prodPMF pX pY) ρ := by
    rw [mul_add, hIX, hIY, hIXY]
    have hsplit_xy :
        ∑ x, ∑ y, (pX x).toReal * (pY y).toReal * relativeEntropyReal (ρ (x, y)) μ =
          (∑ x, (pX x).toReal * relativeEntropyReal (ρX x) μ) +
          ∑ x, ∑ y, (pX x).toReal * ((pY y).toReal * relativeEntropyReal (ρ (x, y)) (ρX x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ pX.support
      · have h1 : ∑ y, (pX x).toReal * (pY y).toReal * relativeEntropyReal (ρ (x, y)) μ =
            (pX x).toReal * ∑ y, (pY y).toReal * relativeEntropyReal (ρ (x, y)) μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, hchain x hx, mul_add, Finset.mul_sum, add_comm]
      · have h0 : pX x = 0 := (pX.apply_eq_zero_iff x).mpr hx
        simp [h0]
    have hY_le :
        ∑ y, (pY y).toReal * relativeEntropyReal (ρY y) μ ≤
          ∑ x, ∑ y, (pX x).toReal * ((pY y).toReal * relativeEntropyReal (ρ (x, y)) (ρX x)) := by
      calc
        ∑ y, (pY y).toReal * relativeEntropyReal (ρY y) μ
          ≤ ∑ y, (pY y).toReal * ∑ x, (pX x).toReal * relativeEntropyReal (ρ (x, y)) (ρX x) := by
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases hy : y ∈ pY.support
              · exact mul_le_mul_of_nonneg_left (hconv y hy) ENNReal.toReal_nonneg
              · have h0 : pY y = 0 := (pY.apply_eq_zero_iff y).mpr hy
                simp [h0]
        _ = ∑ y, ∑ x, (pX x).toReal * ((pY y).toReal * relativeEntropyReal (ρ (x, y)) (ρX x)) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x, ∑ y, (pX x).toReal * ((pY y).toReal * relativeEntropyReal (ρ (x, y)) (ρX x)) :=
              Finset.sum_comm
    linarith
  exact le_of_mul_le_mul_left hmain hlog2

/-- Coordinate-$i$ conditional average density matrix given $x_i = b$, averaged uniformly over
all remaining $m - 1$ coordinates. -/
noncomputable def coordMarginal {m : ℕ} {ι : Type*}
    (ρ : (Fin m → Bool) → Matrix ι ι ℂ) (i : Fin m) (b : Bool) : Matrix ι ι ℂ :=
  ((2 : ℝ) ^ (m - 1))⁻¹ • ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x i = b), ρ x

theorem isDensityMatrix_coordMarginal {m : ℕ} {ι : Type*} [Fintype ι]
    {ρ : (Fin m → Bool) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (i : Fin m) (b : Bool) : IsDensityMatrix (coordMarginal ρ i b) := by
  classical
  have hm : 1 ≤ m := by have := i.isLt; omega
  have hcard : (Finset.univ.filter (fun x : Fin m → Bool => x i = b)).card = 2 ^ (m - 1) := by
    have hbij : (Finset.univ.filter (fun x : Fin m → Bool => x i = b)).card =
        (Finset.univ : Finset (Fin (m - 1) → Bool)).card := by
      cases m with
      | zero => exact Fin.elim0 i
      | succ k =>
        refine Finset.card_bij (fun x _ => fun j : Fin k => x (i.succAbove j)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁ i = b := (Finset.mem_filter.mp hx₁).2
          have h2 : x₂ i = b := (Finset.mem_filter.mp hx₂).2
          ext r
          by_cases hr : r = i
          · subst hr; rw [h1, h2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
            exact congrFun heq j
        · intro y _
          refine ⟨i.insertNth b y, ?_, ?_⟩
          · simp [Finset.mem_filter]
          · ext j; simp
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  refine ⟨?_, ?_⟩
  · have hsum_psd : (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x i = b), ρ x).PosSemidef :=
      Finset.sum_induction _ (fun M : Matrix ι ι ℂ => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
        Matrix.PosSemidef.zero (fun x _ => (hρ x).posSemidef)
    simpa [coordMarginal, Complex.real_smul] using
      hsum_psd.smul (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (m - 1))⁻¹)
  · simp only [coordMarginal, trace_smul, trace_sum, Complex.real_smul]
    have htr : ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x i = b), (ρ x).trace =
        (((2 : ℝ) ^ (m - 1) : ℝ) : ℂ) := by
      simp_rw [fun x => (hρ x).trace_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      push_cast; rfl
    rw [htr, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (m - 1) ≠ 0),
      Complex.ofReal_one]

private theorem holevoInformation_equiv {X Y ι : Type*}
    [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (e : X ≃ Y) (p : PMF Y) (ρ : Y → Matrix ι ι ℂ) :
    holevoInformation (p.map e.symm) (ρ ∘ e) = holevoInformation p ρ := by
  have hmap : ∀ x, (p.map e.symm) x = p (e x) := fun x => by
    rw [PMF.map_apply, tsum_eq_single (e x)]
    · simp
    · intro y hy
      have hne : x ≠ e.symm y := fun h => hy (by simp [h])
      simp [hne]
  simp only [holevoInformation, Function.comp_apply, hmap]
  congr 1
  · congr 1
    exact e.sum_comp (fun y => (p y).toReal • ρ y)
  · exact e.sum_comp (fun y => (p y).toReal * vonNeumannEntropy (ρ y))

/-- **Multi-coordinate Holevo superadditivity** (Eq. (S24)):
for any uniform $m$-bit classical encoding $x \mapsto \rho_x$ into states on $\mathbb{C}^\iota$,
$\sum_{i=1}^m \chi(Z_i : Q) \le \chi(Z : Q)$. -/
theorem sum_holevoInformation_coord_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {m : ℕ} (ρ : (Fin m → Bool) → Matrix ι ι ℂ), (∀ x, IsDensityMatrix (ρ x)) →
      ∑ i : Fin m, holevoInformation (uniformOfFintype Bool) (coordMarginal ρ i) ≤
        holevoInformation (uniformOfFintype (Fin m → Bool)) ρ
  | 0, ρ, hρ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact holevoInformation_nonneg _ hρ
  | m + 1, ρ, hρ => by
      let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
        Fin.consEquiv (fun _ => Bool)
      let ρ' : Bool × (Fin m → Bool) → Matrix ι ι ℂ := ρ ∘ e
      have hρ' : ∀ p, IsDensityMatrix (ρ' p) := fun p => hρ (e p)
      have hprod_eq : prodPMF (uniformOfFintype Bool) (uniformOfFintype (Fin m → Bool)) =
          (uniformOfFintype (Fin (m + 1) → Bool)).map e.symm := by
        ext ⟨b, y⟩
        rw [prodPMF_apply, PMF.map_apply, tsum_eq_single (e (b, y))]
        · simp only [Equiv.symm_apply_apply, ↓reduceIte, uniformOfFintype_apply,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          rw [pow_succ', Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
        · intro x hx
          have hne : (b, y) ≠ e.symm x :=
            fun h => hx (by simp [h])
          simp [hne]
      have hstep := holevoInformation_add_le_prod (uniformOfFintype Bool)
        (uniformOfFintype (Fin m → Bool)) hρ'
      rw [hprod_eq, holevoInformation_equiv e (uniformOfFintype (Fin (m + 1) → Bool)) ρ] at hstep
      -- Identify the first marginal with `coordMarginal ρ 0`.
      have h0_eq :
          (fun b => ∑ y : Fin m → Bool,
            ((uniformOfFintype (Fin m → Bool)) y).toReal • ρ' (b, y)) =
          coordMarginal ρ 0 := by
        ext b i j
        have hval : ∀ y : Fin m → Bool,
            ((uniformOfFintype (Fin m → Bool)) y).toReal = ((2 : ℝ) ^ m)⁻¹ := fun y => by
          simp [uniformOfFintype_apply]
        simp_rw [hval]
        rw [← Finset.smul_sum]
        have hsum : ∑ y : Fin m → Bool, ρ' (b, y) =
            ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → Bool => x 0 = b), ρ x := by
          refine Finset.sum_bij (fun y _ => e (b, y)) ?_ ?_ ?_ ?_
          · intro y _; simp [e]
          · intro y₁ _ y₂ _ h
            have h' := e.injective h
            exact congrArg Prod.snd h'
          · intro x hx
            have hx0 : x 0 = b := (Finset.mem_filter.mp hx).2
            refine ⟨fun j => x j.succ, Finset.mem_univ _, ?_⟩
            ext r
            refine Fin.cases ?_ (fun j => by simp [e]) r
            simpa [e] using hx0.symm
          · intro y _; rfl
        simp [coordMarginal, hsum]
      -- Identify the tail marginals with `coordMarginal ρ j.succ`.
      let σ : (Fin m → Bool) → Matrix ι ι ℂ :=
        fun y => ∑ b : Bool, ((uniformOfFintype Bool) b).toReal • ρ' (b, y)
      have hσ : ∀ y, IsDensityMatrix (σ y) := fun y => by
        have h := (isDensityMatrix_classicalQuantumState (uniformOfFintype Bool)
          (fun b => hρ' (b, y))).partialTraceRight
        simpa [σ, partialTraceRight_classicalQuantumState] using h
      have hsucc_eq : ∀ j : Fin m, coordMarginal σ j = coordMarginal ρ j.succ := by
        intro j
        ext b r s
        have h2 : ∀ c : Bool, ((uniformOfFintype Bool) c).toReal = (2 : ℝ)⁻¹ := fun c => by
          simp [uniformOfFintype_apply]
        have hmat : coordMarginal σ j b = coordMarginal ρ j.succ b := by
          simp only [coordMarginal, σ, h2, Nat.add_sub_cancel]
          simp_rw [← Finset.smul_sum]
          rw [smul_smul]
          have hpow : ((2 : ℝ) ^ (m - 1))⁻¹ * (2 : ℝ)⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
            have hm : 1 ≤ m := by have := j.isLt; omega
            rw [← mul_inv, ← pow_succ, Nat.sub_add_cancel hm]
          rw [hpow]
          congr 1
          have hpair :
              ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => y j = b),
                ∑ c : Bool, ρ' (c, y) =
              ∑ p ∈ (Finset.univ.filter (fun y : Fin m → Bool => y j = b)) ×ˢ
                (Finset.univ : Finset Bool), ρ' (p.2, p.1) := by
            rw [Finset.sum_product]
          rw [hpair]
          refine Finset.sum_bij (fun p _ => e (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            have hy : p.1 j = b := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            simp [e, hy]
          · intro p₁ _ p₂ _ h
            have h' := e.injective h
            exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
          · intro x hx
            have hxj : x j.succ = b := (Finset.mem_filter.mp hx).2
            refine ⟨(fun k => x k.succ, x 0), ?_, ?_⟩
            · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩,
                Finset.mem_univ _⟩
            · ext r
              refine Fin.cases ?_ (fun k => by simp [e]) r
              simp [e]
          · intro p _; rfl
        rw [hmat]
      have hih := sum_holevoInformation_coord_le σ hσ
      rw [Fin.sum_univ_succ]
      simp_rw [← hsucc_eq]
      rw [← h0_eq]
      linarith

/-! ### Master Nayak QRAC coordinate budget -/

/-- Average recovery probability of coordinate $i$ by POVM $M_i$ over uniformly random
$x \in \{\pm 1\}^m$. -/
noncomputable def avgRecoveryProb {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Fin m → POVM Bool ι) (ρ : (Fin m → Bool) → Matrix ι ι ℂ) (i : Fin m) : ℝ :=
  (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ x : Fin m → Bool, (M i).densityProb (ρ x) (x i)

/-- **Fano + Holevo single-coordinate lower bound** (Eq. (S22)–(S23)):
for every coordinate $i$ and any binary POVM $M_i$,
$1 - H_2(p_i) \le \chi(Z_i : Q)$. -/
theorem one_sub_binEntropyBits_avgRecoveryProb_le {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Fin m → POVM Bool ι) {ρ : (Fin m → Bool) → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (i : Fin m) :
    1 - binEntropyBits (avgRecoveryProb M ρ i) ≤
      holevoInformation (uniformOfFintype Bool) (coordMarginal ρ i) := by
  let p := uniformOfFintype Bool
  let σ := coordMarginal ρ i
  have hσ : ∀ b, IsDensityMatrix (σ b) := fun b => isDensityMatrix_coordMarginal hρ i b
  have hhol := mutualInfo_measureDensity_le_holevoInformation p hσ (M i)
  let joint : PMF (Bool × Bool) := p.bind fun b => ((M i).measureDensity (σ b) (hσ b)).map (b, ·)
  let joint' : PMF (Bool × Bool) := joint.map Prod.swap
  -- `mutualInfo joint' = mutualInfo joint`.
  have hmi_swap : mutualInfo joint' = mutualInfo joint := by
    have he1 : joint' = joint.map (fun z : Bool × Bool => (z.2, z.1)) := rfl
    have he2 : joint = joint.map (fun z : Bool × Bool => (z.1, z.2)) :=
      (PMF.map_id joint).symm
    rw [he1, mutualInfo_map]
    conv_rhs => rw [he2, mutualInfo_map]
    have hE : entropy (joint.map fun z : Bool × Bool => (z.2, z.1)) =
        entropy (joint.map fun z : Bool × Bool => (z.1, z.2)) := by
      refine entropy_map_eq_of_comp joint (e := Prod.swap) Prod.swap_injective ?_
      intro z _; rfl
    rw [hE]; ring
  -- Second marginal of `joint'` is `p = uniformOfFintype Bool`, with entropy `1`.
  have hmarg_snd : joint'.map Prod.snd = p := by
    ext b
    have hcomp : joint'.map Prod.snd = joint.map Prod.fst := by
      simp [joint', PMF.map_comp, Function.comp_def]
    rw [hcomp, PMF.map_bind]
    have hinner : ∀ x : Bool, (((M i).measureDensity (σ x) (hσ x)).map (x, ·)).map Prod.fst =
        PMF.pure x := by
      intro x
      rw [PMF.map_comp]
      exact PMF.map_const _ x
    simp_rw [hinner, PMF.bind_pure]
  have hent_snd : entropy (joint'.map Prod.snd) = 1 := by
    rw [hmarg_snd, entropy_bool]
    have hp : (p true).toReal = 1 / 2 := by
      simp [p, uniformOfFintype_apply]
    rw [hp]
    exact binEntropyBits_half
  -- Error probability under `joint'` is `1 - avgRecoveryProb M ρ i`.
  have hjoint_apply : ∀ a b : Bool,
      (joint (a, b)).toReal = (1 / 2 : ℝ) * (M i).densityProb (σ a) b := by
    intro a b
    simp only [joint, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single a]
    · rw [tsum_eq_single b]
      · simp only [↓reduceIte, p, uniformOfFintype_apply, Fintype.card_bool,
          POVM.measureDensity_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
          Nat.cast_ofNat, ENNReal.toReal_ofNat,
          ENNReal.toReal_ofReal ((M i).densityProb_nonneg (hσ a).posSemidef b)]
        ring
      · intro b' hb'; simp [Ne.symm hb']
    · intro a' ha'
      simp [ha'.symm]
  have hjoint'_apply : ∀ a b : Bool,
      (joint' (a, b)).toReal = (1 / 2 : ℝ) * (M i).densityProb (σ b) a := by
    intro a b
    have heq : joint' (a, b) = joint (b, a) := by
      simp only [joint', PMF.map_apply]
      rw [tsum_eq_single (b, a)]
      · simp
      · intro z hz
        have hne : (a, b) ≠ z.swap :=
          fun h => hz (Prod.ext (congrArg Prod.snd h.symm) (congrArg Prod.fst h.symm))
        simp [hne]
    rw [heq, hjoint_apply]
  have havg_eq : avgRecoveryProb M ρ i =
      (1 / 2 : ℝ) * ((M i).densityProb (σ false) false + (M i).densityProb (σ true) true) := by
    have hm : 1 ≤ m := by have := i.isLt; omega
    have hsplit : ∑ x : Fin m → Bool, (M i).densityProb (ρ x) (x i) =
        (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x i = false),
          (M i).densityProb (ρ x) false) +
        (∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => x i = true),
          (M i).densityProb (ρ x) true) := by
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin m → Bool => x i = false)
          (Finset.univ.filter fun x : Fin m → Bool => x i = true) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
      have hunion : (Finset.univ.filter fun x : Fin m → Bool => x i = false) ∪
          (Finset.univ.filter fun x : Fin m → Bool => x i = true) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases x i <;> simp
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      · refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    have hlin : ∀ (s : Finset (Fin m → Bool)) (b : Bool),
        (M i).densityProb (∑ x ∈ s, ρ x) b = ∑ x ∈ s, (M i).densityProb (ρ x) b := by
      intro s b
      induction s using Finset.cons_induction with
      | empty => simp [POVM.densityProb]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, POVM.densityProb_add, ih]
    have hcard : (Fintype.card (Fin m → Bool) : ℝ)⁻¹ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (m - 1))⁻¹ := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      push_cast
      rw [hpow, mul_inv]; ring
    simp only [avgRecoveryProb, hsplit, hcard, σ, coordMarginal, POVM.densityProb_smul, hlin]
    ring
  have hPe : (joint'.toOuterMeasure {z | z.1 ≠ z.2}).toReal = 1 - avgRecoveryProb M ρ i := by
    rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, ↓reduceIte,
      Bool.true_eq_false, not_false_eq_true, Bool.false_eq_true, zero_add, add_zero, hjoint'_apply]
    have hsum_f : (M i).densityProb (σ false) true + (M i).densityProb (σ false) false = 1 := by
      have h := (M i).sum_densityProb (σ false)
      rw [Fintype.sum_bool, (hσ false).trace_eq_one, Complex.one_re] at h
      exact h
    have hsum_t : (M i).densityProb (σ true) true + (M i).densityProb (σ true) false = 1 := by
      have h := (M i).sum_densityProb (σ true)
      rw [Fintype.sum_bool, (hσ true).trace_eq_one, Complex.one_re] at h
      exact h
    linarith
  have hfano := conditionalEntropy_le_binEntropy_add_mul_logb joint' id
  simp only [id_eq, Fintype.card_bool, Nat.cast_ofNat] at hfano
  have hlog1 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  rw [hlog1, mul_zero, add_zero, hPe] at hfano
  have hbin : Real.binEntropy (1 - avgRecoveryProb M ρ i) / Real.log 2 =
      binEntropyBits (avgRecoveryProb M ρ i) := by
    rw [Real.binEntropy_one_sub]; rfl
  rw [hbin] at hfano
  have hmi_eq : mutualInfo joint' = 1 - conditionalEntropy joint' := by
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hent_snd]
  linarith

/-- **Master Nayak QRAC coordinate budget**:
for any $m$-bit quantum encoding $x \mapsto \rho_x$ into states on $\mathbb{C}^\iota$ and any
family of binary POVMs $M_1, \dots, M_m$,
$\sum_{i=1}^m [1 - H_2(p_i)] \le \log_2 |\iota|$. -/
theorem qrac_coordinate_budget {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Fin m → POVM Bool ι) {ρ : (Fin m → Bool) → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∑ i : Fin m, (1 - binEntropyBits (avgRecoveryProb M ρ i)) ≤
      Real.logb 2 (Fintype.card ι) := by
  calc
    ∑ i : Fin m, (1 - binEntropyBits (avgRecoveryProb M ρ i))
      ≤ ∑ i : Fin m, holevoInformation (uniformOfFintype Bool) (coordMarginal ρ i) :=
          Finset.sum_le_sum fun i _ => one_sub_binEntropyBits_avgRecoveryProb_le M hρ i
    _ ≤ holevoInformation (uniformOfFintype (Fin m → Bool)) ρ := sum_holevoInformation_coord_le ρ hρ
    _ ≤ Real.logb 2 (Fintype.card ι) := holevoInformation_le_logb_card _ hρ

/-! ### Proposition 2: Coordinate information budget (Eq. (10)–(11)) -/

/-- Average aligned bias $\beta_i = 2^{-m} \sum_{x} x_i \mathrm{Tr}(\rho_x A_i)$ (Eq. (10)). -/
@[expose] noncomputable def avgAlignedBias {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Fin m → Matrix ι ι ℂ) (ρ : (Fin m → Bool) → Matrix ι ι ℂ) (i : Fin m) : ℝ :=
  (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
    ∑ x : Fin m → Bool, signVal (x i) * (ρ x * A i).trace.re

private theorem ofObservable_densityProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) (hO2 : O * O = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (b : Bool) :
    (POVM.ofObservable O hO hO2).densityProb ρ b =
      (1 + signVal b * (ρ * O).trace.re) / 2 := by
  rw [POVM.densityProb, POVM.ofObservable_effect]
  cases b
  · simp only [Bool.cond_false, signVal_false, one_mul, Matrix.smul_mul, Matrix.add_mul,
      trace_smul, trace_add, hρ.trace_eq_one, Matrix.trace_mul_comm O ρ,
      smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.one_re]
    norm_num
    ring
  · simp only [Bool.cond_true, signVal_true, neg_one_mul, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.one_mul, trace_smul, trace_sub, hρ.trace_eq_one, Matrix.trace_mul_comm O ρ,
      smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.one_re]
    norm_num
    ring

/-- **Proposition 2 (Coordinate information budget)** (`\label{thm:bias-budget}`, Main text
Eq. (11), Supplemental Material §SIV): for any family of $m$ Hermitian binary observables
$A_1, \dots, A_m$ ($A_i^2 = I$) on $n$ qubits and any encoding $x \mapsto \rho_x$,
$$\sum_{i=1}^m \left[1 - H_2\!\left(\frac{1 + |\beta_i|}{2}\right)\right] \le n,
\qquad \sum_{i=1}^m \beta_i^2 \le 2 \ln 2 \cdot n.$$ -/
theorem coordinate_information_budget {n m : ℕ}
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1)
    {ρ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (∑ i : Fin m, (1 - binEntropyBits ((1 + |avgAlignedBias A ρ i|) / 2)) ≤ (n : ℝ)) ∧
    (∑ i : Fin m, (avgAlignedBias A ρ i) ^ 2 ≤ 2 * Real.log 2 * (n : ℝ)) := by
  let M : Fin m → POVM Bool (Fin n → Bool) := fun i =>
    if 0 ≤ avgAlignedBias A ρ i then
      POVM.ofObservable (A i) (hAherm i) (hAsq i)
    else
      POVM.ofObservable (-(A i)) (hAherm i).neg (by rw [neg_mul_neg]; exact hAsq i)
  have hprob : ∀ i : Fin m, avgRecoveryProb M ρ i = (1 + |avgAlignedBias A ρ i|) / 2 := by
    intro i
    have hcard_ne : (Fintype.card (Fin m → Bool) : ℝ) ≠ 0 := by
      rw [Fintype.card_fun, Fintype.card_bool]; positivity
    dsimp only [avgRecoveryProb, M]
    by_cases hnn : 0 ≤ avgAlignedBias A ρ i
    · simp only [hnn, ↓reduceIte, abs_of_nonneg hnn]
      simp_rw [ofObservable_densityProb_eq (hAherm i) (hAsq i) (hρ _)]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      dsimp only [avgAlignedBias]
      field_simp [hcard_ne]
    · simp only [hnn, ↓reduceIte, abs_of_neg (lt_of_not_ge hnn)]
      simp_rw [ofObservable_densityProb_eq (hAherm i).neg (by rw [neg_mul_neg]; exact hAsq i)
        (hρ _), Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      have hneg : ∑ x : Fin m → Bool, signVal (x i) * -(ρ x * A i).trace.re =
          -∑ x : Fin m → Bool, signVal (x i) * (ρ x * A i).trace.re := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hneg]
      dsimp only [avgAlignedBias]
      field_simp [hcard_ne]
  have hqrac := qrac_coordinate_budget M hρ
  simp_rw [hprob] at hqrac
  have hlogcard : Real.logb 2 (Fintype.card (Fin n → Bool) : ℝ) = (n : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlogcard] at hqrac
  refine ⟨hqrac, ?_⟩
  have hβ_le : ∀ i : Fin m, |avgAlignedBias A ρ i| ≤ 1 := by
    intro i
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]; positivity
    dsimp only [avgAlignedBias]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    calc
      (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
          |∑ x : Fin m → Bool, signVal (x i) * (ρ x * A i).trace.re|
        ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
            ∑ x : Fin m → Bool, |signVal (x i) * (ρ x * A i).trace.re| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hcard_pos).le
      _ ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
              (inv_pos.mpr hcard_pos).le
            rw [abs_mul, abs_signVal, one_mul]
            exact abs_re_trace_mul_le_one_of_binary (hρ x) (hAherm i) (hAsq i)
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hcard_pos.ne']
  have hpinsk : ∑ i : Fin m, (avgAlignedBias A ρ i) ^ 2 / (2 * Real.log 2) ≤ (n : ℝ) := by
    calc
      ∑ i : Fin m, (avgAlignedBias A ρ i) ^ 2 / (2 * Real.log 2)
        = ∑ i : Fin m, |avgAlignedBias A ρ i| ^ 2 / (2 * Real.log 2) := by
            refine Finset.sum_congr rfl fun i _ => by rw [sq_abs]
      _ ≤ ∑ i : Fin m, (1 - binEntropyBits ((1 + |avgAlignedBias A ρ i|) / 2)) := by
            refine Finset.sum_le_sum fun i _ => one_sub_binEntropyBits_ge_sq_div_two_log_two
              ⟨by linarith [abs_nonneg (avgAlignedBias A ρ i)], hβ_le i⟩
      _ ≤ (n : ℝ) := hqrac
  rw [← Finset.sum_div] at hpinsk
  have h2log : (0 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  linarith [(div_le_iff₀ h2log).mp hpinsk]

/-! ### Generic margins, Eq. (14) / Eq. (S26), and Pauli-$Z$ tightness for $m \le n$ -/

/-- Minimum aligned expectation value $\min_i x_i \mathrm{Tr}(\rho A_i)$ for an arbitrary
observable family $\mathbf{A} = (A_1, \dots, A_m)$. -/
@[expose] noncomputable def genericStateMargin {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    (A : Fin m → Matrix ι ι ℂ) (x : Fin m → Bool) (ρ : Matrix ι ι ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i =>
    signVal (x i) * (ρ * A i).trace.re

/-- Target-specific margin $\delta_x(\mathbf{A}) = \sup_\rho \min_i x_i \mathrm{Tr}(\rho A_i)$
(Main text Eq. (12)). -/
@[expose] noncomputable def genericTargetMargin {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    (A : Fin m → Matrix ι ι ℂ) (x : Fin m → Bool) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧ r = genericStateMargin hm A x ρ }

/-- Universal margin $\Delta(\mathbf{A}) = \min_x \delta_x(\mathbf{A})$ (Main text Eq. (12)). -/
@[expose] noncomputable def genericUniversalMargin {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    (A : Fin m → Matrix ι ι ℂ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩) (genericTargetMargin hm A)

/-- **Generic margin bound for a concrete encoding** (Main text Eq. (14), Supplemental Material
Eq. (S26)): if $x_i \mathrm{Tr}(\rho_x A_i) \ge \delta \ge 0$ for every $x, i$, then
$m [1 - H_2((1 + \delta)/2)] \le n$ and (for $m \ge 1$) $\delta \le \sqrt{2 \ln 2 \cdot n / m}$. -/
theorem generic_margin_bound_of_encoding {n m : ℕ}
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1)
    {ρ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hmargin : ∀ x i, δ ≤ signVal (x i) * (ρ x * A i).trace.re) :
    ((m : ℝ) * (1 - binEntropyBits ((1 + δ) / 2)) ≤ (n : ℝ)) ∧
    (1 ≤ m → δ ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ))) := by
  have hbud := coordinate_information_budget A hAherm hAsq hρ
  have hβ_ge : ∀ i : Fin m, δ ≤ avgAlignedBias A ρ i := by
    intro i
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]; positivity
    dsimp only [avgAlignedBias]
    calc
      δ = (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, δ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
            ∑ x : Fin m → Bool, signVal (x i) * (ρ x * A i).trace.re :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hmargin x i)
              (inv_pos.mpr hcard_pos).le
  have hβ_le : ∀ i : Fin m, avgAlignedBias A ρ i ≤ 1 := by
    intro i
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]; positivity
    dsimp only [avgAlignedBias]
    calc
      (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
          ∑ x : Fin m → Bool, signVal (x i) * (ρ x * A i).trace.re
        ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
              (inv_pos.mpr hcard_pos).le
            have h1 := abs_re_trace_mul_le_one_of_binary (hρ x) (hAherm i) (hAsq i)
            have h2 : |signVal (x i) * (ρ x * A i).trace.re| ≤ 1 := by
              rw [abs_mul, abs_signVal, one_mul]; exact h1
            exact (abs_le.mp h2).2
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hcard_pos.ne']
  have hent : (m : ℝ) * (1 - binEntropyBits ((1 + δ) / 2)) ≤ (n : ℝ) := by
    calc
      (m : ℝ) * (1 - binEntropyBits ((1 + δ) / 2))
        = ∑ _i : Fin m, (1 - binEntropyBits ((1 + δ) / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, (1 - binEntropyBits ((1 + |avgAlignedBias A ρ i|) / 2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hbi_nn : 0 ≤ avgAlignedBias A ρ i := le_trans hδ_nn (hβ_ge i)
            have hbi_le : avgAlignedBias A ρ i ≤ 1 := hβ_le i
            have hδ_le1 : δ ≤ 1 := le_trans (hβ_ge i) hbi_le
            have hmono := binEntropyBits_antiOn
              (a := (1 + δ) / 2) ⟨by linarith, by linarith⟩
              (b := (1 + |avgAlignedBias A ρ i|) / 2)
              ⟨by linarith [abs_nonneg (avgAlignedBias A ρ i)], by
                rw [abs_of_nonneg hbi_nn]; linarith⟩
              (by rw [abs_of_nonneg hbi_nn]; linarith [hβ_ge i])
            linarith
      _ ≤ (n : ℝ) := hbud.1
  refine ⟨hent, fun hm => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsq : (m : ℝ) * δ ^ 2 ≤ 2 * Real.log 2 * (n : ℝ) := by
    calc
      (m : ℝ) * δ ^ 2 = ∑ _i : Fin m, δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, (avgAlignedBias A ρ i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => by nlinarith [hβ_ge i]
      _ ≤ 2 * Real.log 2 * (n : ℝ) := hbud.2
  have hsq' : δ ^ 2 ≤ 2 * Real.log 2 * (n : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
  calc
    δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_nn).symm
    _ ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hsq'

/-- **Generic universal margin bound** (Main text Eq. (14)):
if $\Delta(\mathbf{A}) \ge \delta \ge 0$, then $m [1 - H_2((1 + \delta)/2)] \le n$ and
$\delta \le \sqrt{2 \ln 2 \cdot n / m}$. -/
theorem generic_universalMargin_bound {n m : ℕ} (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ genericUniversalMargin hm A) :
    ((m : ℝ) * (1 - binEntropyBits ((1 + δ) / 2)) ≤ (n : ℝ)) ∧
    (δ ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ))) := by
  have hne : ∀ x : Fin m → Bool,
      { r : ℝ | ∃ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        IsDensityMatrix ρ ∧ r = genericStateMargin hm A x ρ }.Nonempty := by
    intro x
    let ρ0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) • (1 : Matrix _ _ ℂ)
    have hρ0 : IsDensityMatrix ρ0 := by
      refine ⟨?_, ?_⟩
      · have hpos : (0 : ℝ) ≤ ((Fintype.card (Fin n → Bool) : ℝ))⁻¹ := by positivity
        exact (Matrix.PosSemidef.one (n := Fin n → Bool) (R := ℂ)).smul hpos
      · simp only [ρ0, trace_smul, trace_one, Complex.real_smul]
        have hne_r : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 := by
          rw [Fintype.card_fun, Fintype.card_bool]; positivity
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hne_r,
          Complex.ofReal_one]
    exact ⟨genericStateMargin hm A x ρ0, ρ0, hρ0, rfl⟩
  -- For every `ε > 0`, pick states achieving margin at least `max 0 (δ - ε)`.
  have happrox : ∀ ε : ℝ, 0 < ε →
      (m : ℝ) * (1 - binEntropyBits ((1 + max 0 (δ - ε)) / 2)) ≤ (n : ℝ) ∧
      max 0 (δ - ε) ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)) := by
    intro ε hε
    by_cases hδε : δ ≤ ε
    · have hmax : max 0 (δ - ε) = 0 := max_eq_left (by linarith)
      rw [hmax]
      refine ⟨by norm_num [binEntropyBits_half], Real.sqrt_nonneg _⟩
    · push Not at hδε
      have hmax : max 0 (δ - ε) = δ - ε := max_eq_right (by linarith)
      rw [hmax]
      have hex : ∀ x : Fin m → Bool,
          ∃ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
            IsDensityMatrix ρ ∧ ∀ i, δ - ε ≤ signVal (x i) * (ρ * A i).trace.re := by
        intro x
        have hlt : δ - ε < genericTargetMargin hm A x := by
          have hx : genericUniversalMargin hm A ≤ genericTargetMargin hm A x :=
            Finset.inf'_le _ (Finset.mem_univ x)
          linarith
        obtain ⟨r, ⟨ρ, hρ, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hne x) hlt
        refine ⟨ρ, hρ, fun i => le_trans hr.le (Finset.inf'_le _ (Finset.mem_univ i))⟩
      choose ρ hρ hmargin using hex
      have hres := generic_margin_bound_of_encoding A hAherm hAsq hρ (by linarith) hmargin
      exact ⟨hres.1, hres.2 hm⟩
  -- Take `ε → 0⁺` via continuity of `binEntropyBits`.
  constructor
  · let f : ℝ → ℝ := fun t => (m : ℝ) * (1 - binEntropyBits ((1 + t) / 2))
    have hf_cont : Continuous f := by
      unfold f
      exact continuous_const.mul (continuous_const.sub
        (continuous_binEntropyBits.comp ((continuous_const.add continuous_id).div_const 2)))
    by_contra hgt
    push Not at hgt
    have hopen : ∀ᶠ t in nhds δ, (n : ℝ) < f t :=
      hf_cont.continuousAt.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hopen
    obtain ⟨r, hr_pos, hr⟩ := hopen
    let ε := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    have hdist : dist (max 0 (δ - ε)) δ < r := by
      have hε_lt : ε < r := half_lt_self hr_pos
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : δ - ε ≤ max 0 (δ - ε) := le_max_right _ _
        linarith
      · have : max 0 (δ - ε) ≤ δ := max_le hδ_nn (by linarith)
        linarith
    have hstrict := hr hdist
    exact not_le_of_gt hstrict (happrox ε hε_pos).1
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := (happrox ε hε).2
    have h2 : δ - ε ≤ max 0 (δ - ε) := le_max_right _ _
    linarith

/-- Unconditional square-root upper bound on the universal margin (Eq. (14)):
$\Delta(\mathbf{A}) \le \sqrt{2 \ln 2 \cdot n / m}$ for every binary observable family on $n$
qubits with $m \ge 1$. -/
theorem genericUniversalMargin_le_sqrt {n m : ℕ} (hm : 1 ≤ m)
    (A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAherm : ∀ i, (A i).IsHermitian) (hAsq : ∀ i, A i * A i = 1) :
    genericUniversalMargin hm A ≤ Real.sqrt (2 * Real.log 2 * (n : ℝ) / (m : ℝ)) := by
  by_cases hnn : 0 ≤ genericUniversalMargin hm A
  · exact (generic_universalMargin_bound hm A hAherm hAsq hnn le_rfl).2
  · exact le_trans (le_of_not_ge hnn) (Real.sqrt_nonneg _)

/-- Single-qubit Pauli-$Z$ observable on qubit $k$ of an $n$-qubit register. -/
@[expose] def pauliZ (n : ℕ) (k : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun z => (signVal (z k) : ℂ)

theorem pauliZ_isHermitian (n : ℕ) (k : Fin n) : (pauliZ n k).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  simp only [pauliZ, conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hxy : y = x
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

theorem pauliZ_mul_self (n : ℕ) (k : Fin n) : pauliZ n k * pauliZ n k = 1 := by
  ext x y
  simp only [pauliZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
  · simp [hxy]

/-- **Tightness without compression** (Main text, p. 3): when $1 \le m \le n$, commuting
single-qubit Pauli-$Z$ observables and computational-basis product states attain universal margin
$\Delta(\mathbf{A}) = 1$. -/
theorem pauliZ_universalMargin_eq_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    genericUniversalMargin hm (fun i : Fin m => pauliZ n ⟨i.val, by omega⟩) = 1 := by
  let A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    fun i => pauliZ n ⟨i.val, by omega⟩
  have hAherm : ∀ i, (A i).IsHermitian := fun i => pauliZ_isHermitian n ⟨i.val, by omega⟩
  have hAsq : ∀ i, A i * A i = 1 := fun i => pauliZ_mul_self n ⟨i.val, by omega⟩
  have htarget_eq : ∀ x : Fin m → Bool, genericTargetMargin hm A x = 1 := by
    intro x
    let z : Fin n → Bool := fun k => if hk : k.val < m then x ⟨k.val, hk⟩ else false
    let ψ : EuclideanSpace ℂ (Fin n → Bool) := ket z
    have hψ : ‖ψ‖ = 1 := norm_ket z
    let ρ := pureState ψ
    have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState hψ
    have hexp : ∀ i : Fin m, (ρ * A i).trace.re = signVal (x i) := by
      intro i
      have htr : (ρ * A i).trace = (signVal (x i) : ℂ) := by
        simp only [ρ, A, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.diagonal_apply, pureState_apply, ψ, ket_apply]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single z]
          · simp [z, i.isLt]
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (mem_univ _) h
        · intro y _ hy
          refine Finset.sum_eq_zero fun w _ => ?_
          simp [hy]
        · intro h; exact absurd (mem_univ _) h
      rw [htr, Complex.ofReal_re]
    have hstate : genericStateMargin hm A x ρ = 1 := by
      have hconst : ∀ i : Fin m, signVal (x i) * (ρ * A i).trace.re = 1 := fun i => by
        rw [hexp i, signVal_mul_self]
      dsimp only [genericStateMargin]
      apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq (hconst _)
      · exact Finset.le_inf' _ _ fun i _ => (hconst i).ge
    have hle1 : ∀ σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        IsDensityMatrix σ → genericStateMargin hm A x σ ≤ 1 := by
      intro σ hσ
      let i0 : Fin m := ⟨0, by omega⟩
      calc
        genericStateMargin hm A x σ
          ≤ signVal (x i0) * (σ * A i0).trace.re := Finset.inf'_le _ (Finset.mem_univ i0)
        _ ≤ |signVal (x i0) * (σ * A i0).trace.re| := le_abs_self _
        _ = |(σ * A i0).trace.re| := by rw [abs_mul, abs_signVal, one_mul]
        _ ≤ 1 := abs_re_trace_mul_le_one_of_binary hσ (hAherm i0) (hAsq i0)
    have hbdd : BddAbove { r : ℝ | ∃ σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        IsDensityMatrix σ ∧ r = genericStateMargin hm A x σ } :=
      ⟨1, by rintro r ⟨σ, hσ, rfl⟩; exact hle1 σ hσ⟩
    apply le_antisymm
    · refine csSup_le ⟨1, ρ, hρ, hstate.symm⟩ ?_
      rintro r ⟨σ, hσ, rfl⟩
      exact hle1 σ hσ
    · rw [← hstate]
      exact le_csSup hbdd ⟨ρ, hρ, rfl⟩
  dsimp only [genericUniversalMargin]
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (fun _ => false))).trans_eq (htarget_eq _)
  · exact Finset.le_inf' _ _ fun x _ => (htarget_eq x).ge

/-! ### Multi-copy Kronecker powers and Proposition S1 (Width–copy bound, Eq. (18), Eq. (S27)) -/

/-- $N$-fold tensor power $\rho^{\otimes N}$ represented on `Fin N → ι`. -/
@[expose] def kronPow {ι : Type*} (ρ : Matrix ι ι ℂ) (N : ℕ) :
    Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  Matrix.of fun x y => ∏ k : Fin N, ρ (x k) (y k)

theorem kronPow_apply {ι : Type*} (ρ : Matrix ι ι ℂ) (N : ℕ) (x y : Fin N → ι) :
    kronPow ρ N x y = ∏ k : Fin N, ρ (x k) (y k) := rfl

theorem isDensityMatrix_kronPow {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∀ N : ℕ, IsDensityMatrix (kronPow ρ N)
  | 0 => by
      classical
      refine ⟨?_, ?_⟩
      · have hone : kronPow ρ 0 = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
          ext x y
          have hxy : x = y := funext fun k => Fin.elim0 k
          subst hxy; simp [kronPow]
        rw [hone]; exact Matrix.PosSemidef.one
      · have hone : kronPow ρ 0 = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
          ext x y
          have hxy : x = y := funext fun k => Fin.elim0 k
          subst hxy; simp [kronPow]
        rw [hone, trace_one, Fintype.card_unique, Nat.cast_one]
  | N + 1 => by
      classical
      have hih := isDensityMatrix_kronPow hρ N
      let e : ι × (Fin N → ι) ≃ (Fin (N + 1) → ι) := Fin.consEquiv (fun _ => ι)
      have hsub : kronPow ρ (N + 1) = (ρ ⊗ₖ kronPow ρ N).submatrix e.symm e.symm := by
        ext x y
        simp only [kronPow, of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Fin.prod_univ_succ]
        rfl
      have hpsd : (ρ ⊗ₖ kronPow ρ N).PosSemidef := hρ.posSemidef.kronecker hih.posSemidef
      refine ⟨?_, ?_⟩
      · rw [hsub]; exact hpsd.submatrix e.symm
      · rw [hsub]
        have htr : ((ρ ⊗ₖ kronPow ρ N).submatrix e.symm e.symm).trace =
            (ρ ⊗ₖ kronPow ρ N).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
          exact e.symm.sum_comp (fun p => (ρ ⊗ₖ kronPow ρ N) p p)
        rw [htr, Matrix.trace_kronecker, hρ.trace_eq_one, hih.trace_eq_one, mul_one]

/-- **Proposition S1 (Width–copy bound)** (Main text Eq. (18), Supplemental Material Eq. (S27)):
if $x \mapsto \rho_x$ encodes $m$ bits into $n$ qubits and for each coordinate $i$ there exists an
arbitrary collective POVM $M_i$ on $N$ copies $\rho_x^{\otimes N}$ returning $x_i$ with worst-case
success probability at least $p \in [1/2, 1]$, then $m [1 - H_2(p)] \le n N$. -/
theorem width_copy_bound {n m N : ℕ}
    {ρ : (Fin m → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : Fin m → POVM Bool (Fin N → Fin n → Bool))
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hsucc : ∀ x i, p ≤ (M i).densityProb (kronPow (ρ x) N) (x i)) :
    (m : ℝ) * (1 - binEntropyBits p) ≤ (n : ℝ) * (N : ℝ) := by
  have hρN : ∀ x, IsDensityMatrix (kronPow (ρ x) N) := fun x => isDensityMatrix_kronPow (hρ x) N
  have hqrac := qrac_coordinate_budget M hρN
  have hlogcard : Real.logb 2 (Fintype.card (Fin N → Fin n → Bool) : ℝ) = (n : ℝ) * (N : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
      ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul]
  rw [hlogcard] at hqrac
  have havg_ge : ∀ i : Fin m, p ≤ avgRecoveryProb M (fun x => kronPow (ρ x) N) i := by
    intro i
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]; positivity
    dsimp only [avgRecoveryProb]
    calc
      p = (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, p := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
            ∑ x : Fin m → Bool, (M i).densityProb (kronPow (ρ x) N) (x i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hsucc x i)
              (inv_pos.mpr hcard_pos).le
  have havg_le : ∀ i : Fin m, avgRecoveryProb M (fun x => kronPow (ρ x) N) i ≤ 1 := by
    intro i
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool]; positivity
    dsimp only [avgRecoveryProb]
    calc
      (Fintype.card (Fin m → Bool) : ℝ)⁻¹ *
          ∑ x : Fin m → Bool, (M i).densityProb (kronPow (ρ x) N) (x i)
        ≤ (Fintype.card (Fin m → Bool) : ℝ)⁻¹ * ∑ _x : Fin m → Bool, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
              (inv_pos.mpr hcard_pos).le
            have hsum := (M i).sum_densityProb (kronPow (ρ x) N)
            rw [Fintype.sum_bool, (hρN x).trace_eq_one, Complex.one_re] at hsum
            have hnn_t := (M i).densityProb_nonneg (hρN x).posSemidef true
            have hnn_f := (M i).densityProb_nonneg (hρN x).posSemidef false
            cases x i <;> linarith
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hcard_pos.ne']
  calc
    (m : ℝ) * (1 - binEntropyBits p)
      = ∑ _i : Fin m, (1 - binEntropyBits p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin m, (1 - binEntropyBits (avgRecoveryProb M (fun x => kronPow (ρ x) N) i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hanti := binEntropyBits_antiOn hp
            ⟨le_trans hp.1 (havg_ge i), havg_le i⟩ (havg_ge i)
          linarith
    _ ≤ (n : ℝ) * (N : ℝ) := hqrac

end Papers.arxiv_2608_25151
