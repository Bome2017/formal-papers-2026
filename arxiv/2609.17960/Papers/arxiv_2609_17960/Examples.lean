module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Howlett, Brendan K Beare, "The natural
   components of an autoregressive time series on Banach space", arXiv:2609.17960,
   https://arxiv.org/abs/2609.17960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.AlgebraicCore
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_17960.SpectralDecomposition
public import Papers.arxiv_2609_17960.WeightedDifferences

/-!
# Volterra AR(1) Example and Multi-Regime Spectral Witnesses

Formalization of Example 1 (`ex:1`) of Howlett and Beare (`arXiv:2609.17960`), analyzing the
$\mathrm{AR}(1)$ system $V \mathbf{x}_t + \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$ on
$L^2([0, 1]; \mathbb{C})$ driven by the Volterra integral operator $V$, together with a concrete
multi-regime diagonal operator pencil on $\mathbb{C}^4$ simultaneously realizing all four spectral
regimes ($|\zeta| > 1$, $0 < |\zeta| < 1$, $|\zeta| = 1$, and $\zeta = \infty$).

## Main declarations

* Volterra $\mathrm{AR}(1)$ spectral analysis (`ex:1`):
  `Papers.arxiv_2609_17960.volterraPencil_isUnit_of_ne_zero`,
  `Papers.arxiv_2609_17960.volterra_resolventAt_eq_tsum`,
  `Papers.arxiv_2609_17960.volterra_finiteSpectrum_eq`,
  `Papers.arxiv_2609_17960.volterra_not_inftyMemSpectrum`,
  `Papers.arxiv_2609_17960.volterra_extendedSpectrum_eq`,
  `Papers.arxiv_2609_17960.volterra_hasIsolatedFiniteSpectrum`,
  `Papers.arxiv_2609_17960.volterra_laurentCoeff_neg`,
  `Papers.arxiv_2609_17960.volterra_projX_zero`,
  `Papers.arxiv_2609_17960.volterra_projY_zero`, and
  `Papers.arxiv_2609_17960.volterra_propagatorZero`.
* Volterra two-sided backward flow and nontrivial complementary series (`mr:e12`):
  `Papers.arxiv_2609_17960.volterra_backward_flow_formula`,
  `Papers.arxiv_2609_17960.volterra_nontrivial_complementary_witness`, and
  `Papers.arxiv_2609_17960.finiteDimensional_propagatorZero_algebraicCore_eq_bot`.
* Multi-regime diagonal pencil witness on $\mathbb{C}^4$:
  `Papers.arxiv_2609_17960.MultiRegimeSpace`,
  `Papers.arxiv_2609_17960.multiRegimeA₀`,
  `Papers.arxiv_2609_17960.multiRegimeA₁`,
  `Papers.arxiv_2609_17960.multiRegime_extendedSpectrum_eq`,
  `Papers.arxiv_2609_17960.multiRegime_hasIsolatedFiniteSpectrum`,
  `Papers.arxiv_2609_17960.multiRegime_all_regimes`, and
  `Papers.arxiv_2609_17960.multiRegimeWitness_isAR1Solution`.

## Source correspondence

* Section 4 (`ex:1`, `mr:e12`): `volterraPencil_isUnit_of_ne_zero`,
  `volterra_resolventAt_eq_tsum`, `volterra_finiteSpectrum_eq`, `volterra_not_inftyMemSpectrum`,
  `volterra_extendedSpectrum_eq`, `volterra_laurentCoeff_neg`, `volterra_projX_zero`,
  `volterra_projY_zero`, `volterra_propagatorZero`, `volterra_backward_flow_formula`,
  `volterra_nontrivial_complementary_witness`, and
  `finiteDimensional_propagatorZero_algebraicCore_eq_bot`.
* Sections 2 and 4 (intended-domain non-vacuity across all spectral regimes):
  `MultiRegimeSpace`, `multiRegimeA₀`, `multiRegimeA₁`, `multiRegime_extendedSpectrum_eq`,
  `multiRegime_hasIsolatedFiniteSpectrum`, `multiRegime_all_regimes`, and
  `multiRegimeWitness_isAR1Solution`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal Topology

namespace Papers.arxiv_2609_17960

open ContinuousLinearMap (VolterraL2Space volterraL2 volterraL2_ae_eq norm_volterraL2_le_one
  norm_volterraL2_pow_le isQuasinilpotent_volterraL2 injective_volterraL2 not_surjective_volterraL2
  nontrivial_algebraicCore_volterraL2)

/-! ### 1. Example 1: Volterra AR(1) Time Series on $L^2([0, 1]; \mathbb{C})$ -/

section VolterraExample

private noncomputable abbrev VOp : VolterraL2Space →L[ℂ] VolterraL2Space :=
  volterraL2

private noncomputable abbrev IOp : VolterraL2Space →L[ℂ] VolterraL2Space :=
  1

/-- For every nonzero $z \in \mathbb{C}$, the Volterra pencil $A(z) = V + z I$ is invertible in
$\mathcal{B}(L^2([0, 1]; \mathbb{C}))$. -/
theorem volterraPencil_isUnit_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    IsUnit (linearPencil volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) z) := by
  have hu := isQuasinilpotent_volterraL2.isUnit_sub_smul (neg_ne_zero.mpr hz)
  rw [Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add] at hu
  exact hu

/-- Every nonzero complex number lies outside the finite spectrum of $V + z I$. -/
theorem volterra_not_mem_finiteSpectrum_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    z ∉ finiteSpectrum volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) := by
  rw [not_mem_finiteSpectrum_iff]
  obtain ⟨u, hu⟩ := volterraPencil_isUnit_of_ne_zero hz
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℂ VolterraL2Space u, ?_⟩
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hu x

/-- Neumann-series summability for $R(z) = (V + z I)^{-1}$ at any $z \ne 0$. -/
theorem hasSum_volterra_resolventAt {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => ((-1 : ℂ) ^ k * z ^ (-((k : ℤ) + 1))) • (volterraL2 ^ k))
      (resolventAt volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) z) := by
  let M : VolterraL2Space →L[ℂ] VolterraL2Space := (-z⁻¹) • VOp
  have hM_qn : IsQuasinilpotent M := isQuasinilpotent_volterraL2.smul (-z⁻¹)
  have hM_sum : Summable (fun k : ℕ => M ^ k) := by
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M (r := 1 / 2)
      (by rw [isQuasinilpotent_iff.mp hM_qn]; norm_num)
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C) hC
  have h1M : ((1 : VolterraL2Space →L[ℂ] VolterraL2Space) - M) * (∑' k : ℕ, M ^ k) = 1 :=
    hM_sum.one_sub_mul_tsum_pow
  have hlin_eq : linearPencil VOp IOp z = z • ((1 : _) - M) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [M, VOp, IOp, smul_smul, mul_inv_cancel₀ hz, add_comm]
  have hright : (linearPencil VOp IOp z) * (z⁻¹ • ∑' k : ℕ, M ^ k) = 1 := by
    rw [hlin_eq, smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, h1M]
  have hres_eq : resolventAt VOp IOp z = z⁻¹ • ∑' k : ℕ, M ^ k := by
    have hL := resolventAt_mul_linearPencil (volterra_not_mem_finiteSpectrum_of_ne_zero hz)
    have hL' : (resolventAt VOp IOp z) * (linearPencil VOp IOp z) = 1 :=
      ContinuousLinearMap.ext fun x => DFunLike.congr_fun hL x
    calc
      resolventAt VOp IOp z
          = (resolventAt VOp IOp z) * 1 := (mul_one _).symm
      _ = (resolventAt VOp IOp z) * ((linearPencil VOp IOp z) * (z⁻¹ • ∑' k : ℕ, M ^ k)) := by
            rw [hright]
      _ = ((resolventAt VOp IOp z) * (linearPencil VOp IOp z)) * (z⁻¹ • ∑' k : ℕ, M ^ k) := by
            rw [mul_assoc]
      _ = 1 * (z⁻¹ • ∑' k : ℕ, M ^ k) := by rw [hL']
      _ = z⁻¹ • ∑' k : ℕ, M ^ k := one_mul _
  rw [hres_eq]
  refine (hM_sum.hasSum.const_smul z⁻¹).congr_fun fun k => ?_
  have hMk : M ^ k = ((-z⁻¹) ^ k) • (VOp ^ k) := smul_pow (-z⁻¹) VOp k
  rw [hMk, smul_smul]
  congr 1
  have hexp : -((k : ℤ) + 1) = -1 + -(k : ℤ) := by ring
  rw [hexp, zpow_add₀ hz, zpow_neg_one, zpow_neg, zpow_natCast, ← inv_pow, ← neg_one_mul,
    mul_pow]
  ring

/-- Laurent series expansion $R(z) = (V + z I)^{-1} = \sum_{k=0}^\infty (-1)^k z^{-(k+1)} V^k$
valid for all $z \ne 0$. -/
theorem volterra_resolventAt_eq_tsum {z : ℂ} (hz : z ≠ 0) :
    resolventAt volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) z =
      ∑' k : ℕ, ((-1 : ℂ) ^ k * z ^ (-((k : ℤ) + 1))) • (volterraL2 ^ k) :=
  (hasSum_volterra_resolventAt hz).tsum_eq.symm

/-- The finite spectrum of the Volterra pencil $V + z I$ is $\{0\}$. -/
theorem volterra_finiteSpectrum_eq :
    finiteSpectrum volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) = {0} := by
  ext z
  simp only [mem_singleton_iff]
  constructor
  · intro hz
    by_contra hne
    exact volterra_not_mem_finiteSpectrum_of_ne_zero hne hz
  · rintro rfl ⟨u, hu⟩
    apply not_surjective_volterraL2
    intro y
    refine ⟨u.symm y, ?_⟩
    have h0 := DFunLike.congr_fun hu (u.symm y)
    simpa [linearPencil_zero] using h0.symm

/-- Infinity does not belong to the extended spectrum of $V + z I$ since $A_1 = I$ is invertible. -/
theorem volterra_not_inftyMemSpectrum :
    ¬ inftyMemSpectrum volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) := by
  rw [inftyMemSpectrum_iff, not_not]
  exact ⟨ContinuousLinearEquiv.refl ℂ VolterraL2Space, rfl⟩

/-- The extended spectrum of the Volterra pencil $V + z I$ is $\{0\} \subset \mathbb{C}_\infty$. -/
theorem volterra_extendedSpectrum_eq :
    extendedSpectrum volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) =
      {((0 : ℂ) : OnePoint ℂ)} := by
  ext ζ
  cases ζ with
  | infty =>
    rw [infty_mem_extendedSpectrum_iff, mem_singleton_iff]
    exact ⟨fun h => absurd h volterra_not_inftyMemSpectrum,
      fun h => absurd h (OnePoint.infty_ne_coe (x := (0 : ℂ)))⟩
  | coe z =>
    rw [coe_mem_extendedSpectrum_iff, volterra_finiteSpectrum_eq, mem_singleton_iff,
      mem_singleton_iff, OnePoint.coe_eq_coe]

/-- The Volterra pencil $V + z I$ satisfies the standing isolated-finite-spectrum assumption. -/
theorem volterra_hasIsolatedFiniteSpectrum :
    HasIsolatedFiniteSpectrum volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) where
  nonempty := ⟨((0 : ℂ) : OnePoint ℂ), by rw [volterra_extendedSpectrum_eq]; exact rfl⟩
  finite := by rw [volterra_extendedSpectrum_eq]; exact Set.finite_singleton _

private noncomputable def volterraLaurentModel :
    ℤ → (VolterraL2Space →L[ℂ] VolterraL2Space)
  | (n : ℕ) => 0
  | Int.negSucc k => (-1 : ℂ) ^ k • (volterraL2 ^ k)

private lemma volterra_laurentCoeff_eq (j : ℤ) :
    laurentCoeff volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) 0 j =
      volterraLaurentModel j := by
  have hsub : Metric.ball (0 : ℂ) 1 \ {0} ⊆ (finiteSpectrum VOp IOp)ᶜ := by
    rw [volterra_finiteSpectrum_eq]
    exact fun _ hz => hz.2
  have hserR := hasLaurentSeriesOnAnnulus_resolventAt zero_lt_one hsub
  have hserC : TauCeti.HasLaurentSeriesOnAnnulus (resolventAt VOp IOp)
      volterraLaurentModel 0 0 (ENNReal.ofReal 1) :=
    ⟨le_rfl, by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr zero_lt_one,
      fun {z} hz => by
        have hz0 : z ≠ 0 := by simpa [Metric.closedBall_zero] using hz.2
        have hpos : HasSum (fun n : ℕ =>
            (z - 0) ^ (n : ℤ) • volterraLaurentModel (n : ℤ)) 0 := by
          simp_rw [volterraLaurentModel, smul_zero]
          exact hasSum_zero
        have hneg : HasSum (fun k : ℕ =>
            (z - 0) ^ (-((k : ℤ) + 1)) • volterraLaurentModel (-((k : ℤ) + 1)))
            (resolventAt VOp IOp z) := by
          refine (hasSum_volterra_resolventAt hz0).congr_fun fun k => ?_
          have hidx : -((k : ℤ) + 1) = Int.negSucc k := rfl
          rw [hidx, sub_zero]
          dsimp [volterraLaurentModel]
          rw [smul_smul, mul_comm]
        simpa using HasSum.of_nat_of_neg_add_one
          (f := fun i : ℤ => (z - 0) ^ i • volterraLaurentModel i) hpos hneg⟩
  exact congrFun (hserR.coeff_unique hserC) j

/-- Negative Laurent coefficients $R_{0, -(k+1)} = (-1)^k V^k$ of $(V + z I)^{-1}$ at $0$. -/
theorem volterra_laurentCoeff_neg (k : ℕ) :
    laurentCoeff volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space)
      0 (-((k : ℤ) + 1)) = (-1 : ℂ) ^ k • (volterraL2 ^ k) :=
  volterra_laurentCoeff_eq (Int.negSucc k)

/-- Non-negative Laurent coefficients $R_{0, n} = 0$ of $(V + z I)^{-1}$ at $0$. -/
theorem volterra_laurentCoeff_nonneg (n : ℕ) :
    laurentCoeff volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) 0 (n : ℤ) = 0 :=
  volterra_laurentCoeff_eq (n : ℤ)

/-- The spectral projection $P_0 = R_{0, -1} A_1$ at $\zeta = 0$ is the identity $I$. -/
theorem volterra_projX_zero :
    projX volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) 0 = 1 := by
  have h1 := volterra_laurentCoeff_neg 0
  simp only [Nat.cast_zero, zero_add, pow_zero, one_smul] at h1
  change (laurentCoeff volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) 0 (-1)).comp 1 = 1
  rw [h1]
  exact ContinuousLinearMap.ext fun x => rfl

/-- The output spectral projection $Q_0 = A_1 R_{0, -1}$ at $\zeta = 0$ is the identity $I$. -/
theorem volterra_projY_zero :
    projY volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) 0 = 1 := by
  have h1 := volterra_laurentCoeff_neg 0
  simp only [Nat.cast_zero, zero_add, pow_zero, one_smul] at h1
  change (1 : VolterraL2Space →L[ℂ] VolterraL2Space).comp
    (laurentCoeff volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) 0 (-1)) = 1
  rw [h1]
  exact ContinuousLinearMap.ext fun y => rfl

/-- The propagating operator $G_0 = R_{0, -1} A_0$ at $\zeta = 0$ equals $V$. -/
theorem volterra_propagatorZero :
    propagatorZero volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) = volterraL2 := by
  have h1 := volterra_laurentCoeff_neg 0
  simp only [Nat.cast_zero, zero_add, pow_zero, one_smul] at h1
  rw [propagatorZero_def, h1]
  exact ContinuousLinearMap.ext fun x => rfl

/-- Particular backward cumulation series
$\sum_{k=0}^\infty (-1)^k V^k \boldsymbol{\varepsilon}_{t+k+1}$ for the Volterra $\mathrm{AR}(1)$
system. -/
noncomputable def volterraParticularSeries (ε : ℤ → VolterraL2Space) (t : ℤ) : VolterraL2Space :=
  ∑' k : ℕ, ((-1 : ℂ) ^ k) • ((volterraL2 ^ k) (ε (t + (k + 1))))

/-- Absolute summability of the particular backward cumulation series for any subexponential
innovation sequence $\boldsymbol{\varepsilon}$ and any $t \in \mathbb{Z}$. -/
theorem summable_volterraParticularSeries
    {ε : ℤ → VolterraL2Space} (hε : IsSubexponentialSeries ε) (t : ℤ) :
    Summable (fun k : ℕ => ((-1 : ℂ) ^ k) • ((volterraL2 ^ k) (ε (t + (k + 1))))) := by
  have hqn := isQuasinilpotent_volterraL2
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt VOp (r := 1 / 2)
    (by rw [isQuasinilpotent_iff.mp hqn]; norm_num)
  have hsub : Summable (fun k : ℕ => ‖ε (t + 1 + (k : ℤ))‖ * (1 / 2 : ℝ) ^ k) :=
    hε.summable_norm_mul_pow_add (t + 1) ⟨by norm_num, by norm_num⟩
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (hsub.mul_left C)).of_norm
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hidx : t + ((k : ℤ) + 1) = t + 1 + (k : ℤ) := by ring
  rw [hidx]
  calc
    ‖(VOp ^ k) (ε (t + 1 + (k : ℤ)))‖
        ≤ ‖VOp ^ k‖ * ‖ε (t + 1 + (k : ℤ))‖ := (VOp ^ k).le_opNorm _
    _ ≤ (C * (1 / 2 : ℝ) ^ k) * ‖ε (t + 1 + (k : ℤ))‖ :=
          mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
    _ = C * (‖ε (t + 1 + (k : ℤ))‖ * (1 / 2 : ℝ) ^ k) := by ring

/-- The particular backward cumulation series solves $V \mathbf{x}_{p, t} + \mathbf{x}_{p, t-1} =
\boldsymbol{\varepsilon}_t$ for every $t \in \mathbb{Z}$. -/
theorem isAR1Solution_volterraParticularSeries
    {ε : ℤ → VolterraL2Space} (hε : IsSubexponentialSeries ε) :
    IsAR1Solution volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space)
      (volterraParticularSeries ε) ε := by
  intro t
  simp only [one_apply_eq_self]
  have hsum_t := summable_volterraParticularSeries hε t
  have hsum_tm1 := summable_volterraParticularSeries hε (t - 1)
  rw [volterraParticularSeries, volterraParticularSeries, hsum_tm1.tsum_eq_zero_add]
  have h0 : ((-1 : ℂ) ^ 0) • ((volterraL2 ^ 0) (ε (t - 1 + (((0 : ℕ) : ℤ) + 1)))) = ε t := by
    simp
  rw [h0, ← add_assoc, add_comm (volterraL2 _), add_assoc, add_eq_left]
  have hsum_Vt := (hsum_t.hasSum.map volterraL2 volterraL2.continuous).summable
  have hsum_tail := hsum_tm1.comp_injective (add_left_injective 1)
  rw [← (hsum_t.hasSum.map volterraL2 volterraL2.continuous).tsum_eq]
  change (∑' b : ℕ,
      (⇑volterraL2 ∘ fun k : ℕ ↦ (-1 : ℂ) ^ k • (volterraL2 ^ k) (ε (t + (↑k + 1)))) b) +
    (∑' b : ℕ, ((fun k : ℕ ↦ (-1 : ℂ) ^ k • (volterraL2 ^ k) (ε (t - 1 + (↑k + 1)))) ∘
      fun x : ℕ ↦ x + 1) b) = 0
  rw [← hsum_Vt.tsum_add hsum_tail]
  simp [pow_succ (-1 : ℂ), pow_succ' volterraL2, mul_apply_eq_comp, neg_smul]

private lemma volterra_ar1_partial_expansion
    {x ε : ℤ → VolterraL2Space}
    (hx : IsAR1Solution volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) x ε)
    (t : ℤ) (N : ℕ) :
    x t = (∑ k ∈ Finset.range N, ((-1 : ℂ) ^ k) • ((VOp ^ k) (ε (t + (k + 1))))) +
      ((-1 : ℂ) ^ N) • ((VOp ^ N) (x (t + N))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := hx (t + (N : ℤ) + 1)
    simp only [one_apply_eq_self, add_sub_cancel_right] at hstep
    have hxtN : x (t + (N : ℤ)) = ε (t + (N : ℤ) + 1) - VOp (x (t + (N : ℤ) + 1)) :=
      eq_sub_of_add_eq' hstep
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [hxtN, map_sub, smul_sub, sub_eq_add_neg, pow_succ (-1 : ℂ), mul_neg_one, neg_smul,
      pow_succ VOp, mul_apply_eq_comp, add_assoc t (N : ℤ) 1,
      show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring]

/-- Complete two-sided backward-flow representation (`mr:e12`) for the Volterra $\mathrm{AR}(1)$
time series $V \mathbf{x}_t + \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$:
for $t \le 0$, $\mathbf{x}_t$ is the sum of the particular cumulation series and
$(-1)^{-t} V^{-t} \mathbf{c}_{0, 0, \infty}$; for $t > 0$, $\mathbf{x}_t$ is uniquely determined
via the iterated backward preimage of $\mathbf{c}_{0, 0, \infty} \in \mathcal{C}(V)$. -/
theorem volterra_backward_flow_formula
    {ε : ℤ → VolterraL2Space} (hε : IsSubexponentialSeries ε)
    {c : VolterraL2Space} (hc : c ∈ volterraL2.algebraicCore)
    {x : ℤ → VolterraL2Space}
    (hx : IsAR1Solution volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) x ε)
    (hlim : Tendsto (fun r : ℕ => ((-1 : ℂ) ^ r) • ((volterraL2 ^ r) (x r))) atTop (𝓝 c)) :
    (∀ t : ℤ, t ≤ 0 →
      x t = (∑' k : ℕ, ((-1 : ℂ) ^ k) • ((volterraL2 ^ k) (ε (t + (k + 1))))) +
        ((-1 : ℂ) ^ (-t)) • ((volterraL2 ^ (-t).toNat) c)) ∧
    (∀ t : ℤ, 0 < t →
      x t = ((-1 : ℂ) ^ t) •
        (ContinuousLinearMap.algebraicCorePreimageIter volterraL2
          injective_volterraL2.injOn t.toNat ⟨c, hc⟩ : VolterraL2Space) +
        ∑' k : ℕ, ((-1 : ℂ) ^ k) • ((volterraL2 ^ k) (ε (t + (k + 1))))) := by
  have hle0 : ∀ t : ℤ, t ≤ 0 →
      x t = volterraParticularSeries ε t +
        ((-1 : ℂ) ^ (-t)) • ((VOp ^ (-t).toNat) c) := by
    intro t ht
    let m : ℕ := (-t).toNat
    have hm_cast : (m : ℤ) = -t := Int.toNat_of_nonneg (neg_nonneg.mpr ht)
    have hsum_tend : Tendsto
        (fun r : ℕ => ∑ k ∈ Finset.range (r + m),
          ((-1 : ℂ) ^ k) • ((VOp ^ k) (ε (t + (k + 1)))))
        atTop (𝓝 (volterraParticularSeries ε t)) :=
      (summable_volterraParticularSeries hε t).hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat m)
    let L : VolterraL2Space →L[ℂ] VolterraL2Space := ((-1 : ℂ) ^ m) • (VOp ^ m)
    have hrem_eq : (fun r : ℕ =>
        ((-1 : ℂ) ^ (r + m)) • ((VOp ^ (r + m)) (x (t + ((r + m : ℕ) : ℤ))))) =
        fun r : ℕ => L (((-1 : ℂ) ^ r) • ((VOp ^ r) (x r))) := by
      funext r
      have hidx : t + ((r + m : ℕ) : ℤ) = (r : ℤ) := by push_cast; omega
      rw [hidx, pow_add (-1 : ℂ) r m, mul_comm ((-1 : ℂ) ^ r), Nat.add_comm r m, pow_add VOp m r,
        mul_apply_eq_comp]
      change (((-1 : ℂ) ^ m * (-1 : ℂ) ^ r) • ((VOp ^ m) ((VOp ^ r) (x r)))) =
        ((-1 : ℂ) ^ m) • ((VOp ^ m) (((-1 : ℂ) ^ r) • ((VOp ^ r) (x r))))
      rw [map_smul, smul_smul]
    have hrem_tend : Tendsto (fun r : ℕ =>
        ((-1 : ℂ) ^ (r + m)) • ((VOp ^ (r + m)) (x (t + ((r + m : ℕ) : ℤ)))))
        atTop (𝓝 (L c)) := by
      rw [hrem_eq]
      exact L.continuous.continuousAt.tendsto.comp hlim
    have hconst_tend : Tendsto (fun _ : ℕ => x t) atTop
        (𝓝 (volterraParticularSeries ε t + L c)) := by
      have heq : (fun _ : ℕ => x t) = fun r : ℕ =>
          (∑ k ∈ Finset.range (r + m), ((-1 : ℂ) ^ k) • ((VOp ^ k) (ε (t + (k + 1))))) +
          ((-1 : ℂ) ^ (r + m)) • ((VOp ^ (r + m)) (x (t + ((r + m : ℕ) : ℤ)))) :=
        funext fun r => volterra_ar1_partial_expansion hx t (r + m)
      rw [heq]
      exact hsum_tend.add hrem_tend
    have hres := tendsto_nhds_unique tendsto_const_nhds hconst_tend
    have hzpow : (-1 : ℂ) ^ (-t) = (-1 : ℂ) ^ m := by
      rw [← hm_cast, zpow_natCast]
    rw [hzpow]
    exact hres
  refine ⟨hle0, ?_⟩
  intro t ht
  let y : ℤ → VolterraL2Space := x - volterraParticularSeries ε
  have hy_sol : IsAR1Solution VOp IOp y 0 := by
    simpa [y] using hx.sub (isAR1Solution_volterraParticularSeries hε)
  have hy0 : y 0 = c := by
    have hx0 := hle0 0 le_rfl
    simp [y, hx0]
  let u : ℕ → VolterraL2Space := fun n => ((-1 : ℂ) ^ n) • y n
  have hu0 : u 0 = (⟨c, hc⟩ : VOp.algebraicCore) := by
    simp [u, hy0]
  have hu_step : ∀ n : ℕ, VOp (u (n + 1)) = u n := by
    intro n
    have hstep := hy_sol ((n : ℤ) + 1)
    simp only [Pi.zero_apply, one_apply_eq_self, add_sub_cancel_right] at hstep
    have hVy : VOp (y ((n : ℤ) + 1)) = -y n := eq_neg_of_add_eq_zero_left hstep
    dsimp [u]
    rw [map_smul, hVy, pow_succ (-1 : ℂ), mul_neg_one, neg_smul, smul_neg, neg_neg]
  have hu_eq : u t.toNat =
      (ContinuousLinearMap.algebraicCorePreimageIter VOp
        injective_volterraL2.injOn t.toNat ⟨c, hc⟩ : VolterraL2Space) :=
    ContinuousLinearMap.eq_algebraicCorePreimageIter_of_orbit
      injective_volterraL2.injOn hu0 hu_step t.toNat
  have hsign : (-1 : ℂ) ^ t.toNat * (-1 : ℂ) ^ t.toNat = 1 := by
    rw [← mul_pow]; norm_num
  have hyt_nat : y (t.toNat : ℤ) = ((-1 : ℂ) ^ t.toNat) • (u t.toNat) := by
    dsimp [u]
    rw [smul_smul, hsign, one_smul]
  have ht_cast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht.le
  have hzpow_t : (-1 : ℂ) ^ t = (-1 : ℂ) ^ t.toNat := by
    conv_lhs => rw [← ht_cast]
    rw [zpow_natCast]
  have hyt : y t = ((-1 : ℂ) ^ t) •
      (ContinuousLinearMap.algebraicCorePreimageIter VOp
        injective_volterraL2.injOn t.toNat ⟨c, hc⟩ : VolterraL2Space) := by
    rw [← ht_cast, hyt_nat, hu_eq, ht_cast, hzpow_t]
  have hxt : x t = y t + volterraParticularSeries ε t := by
    simp [y]
  rw [hxt, hyt]
  rfl

/-- Canonical two-sided homogeneous Volterra backward flow
$\mathbf{x}_{c, t} = (-1)^t V^{-t} \mathbf{c}$ associated with any
$\mathbf{c} \in \mathcal{C}(V)$. -/
noncomputable def volterraComplementaryFlow
    (c : volterraL2.algebraicCore) (t : ℤ) : VolterraL2Space :=
  if 0 ≤ t then
    ((-1 : ℂ) ^ t.toNat) •
      (ContinuousLinearMap.algebraicCorePreimageIter volterraL2
        injective_volterraL2.injOn t.toNat c : VolterraL2Space)
  else
    ((-1 : ℂ) ^ (-t).toNat) • ((volterraL2 ^ (-t).toNat) (c : VolterraL2Space))

/-- Nontriviality of the algebraic core $\mathcal{C}(V)$ yields an explicit nonzero
complementary two-sided solution to the homogeneous Volterra $\mathrm{AR}(1)$ equation
$V \mathbf{x}_t + \mathbf{x}_{t-1} = \mathbf{0}$. -/
theorem volterra_nontrivial_complementary_witness :
    ∃ (c : volterraL2.algebraicCore) (x : ℤ → VolterraL2Space),
      (c : VolterraL2Space) ≠ 0 ∧
      x 0 = (c : VolterraL2Space) ∧
      IsAR1Solution volterraL2 (1 : VolterraL2Space →L[ℂ] VolterraL2Space) x 0 ∧
      Tendsto (fun r : ℕ => ((-1 : ℂ) ^ r) • ((volterraL2 ^ r) (x r)))
        atTop (𝓝 (c : VolterraL2Space)) := by
  have _ : Nontrivial volterraL2.algebraicCore := nontrivial_algebraicCore_volterraL2
  obtain ⟨c, hc_ne⟩ := exists_ne (0 : volterraL2.algebraicCore)
  refine ⟨c, volterraComplementaryFlow c, Subtype.coe_ne_coe.mpr hc_ne, ?_, ?_, ?_⟩
  · simp [volterraComplementaryFlow]
  · intro t
    simp only [Pi.zero_apply, one_apply_eq_self]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have ht0 : ¬ (0 ≤ t) := not_le.mpr hlt
      have htm1 : ¬ (0 ≤ t - 1) := by omega
      have hnat : (-(t - 1)).toNat = (-t).toNat + 1 := by omega
      simp only [volterraComplementaryFlow, ht0, htm1, ↓reduceIte, hnat]
      rw [map_smul, pow_succ' VOp, mul_apply_eq_comp, pow_succ (-1 : ℂ), mul_neg_one, neg_smul,
        add_neg_cancel]
    · simp only [volterraComplementaryFlow, le_rfl, ↓reduceIte, Int.toNat_zero, pow_zero, one_smul,
        ContinuousLinearMap.algebraicCorePreimageIter_zero, zero_sub,
        show ¬ (0 ≤ (-1 : ℤ)) by decide, show (-(-1 : ℤ)).toNat = 1 by decide, pow_one,
        neg_smul, add_neg_cancel]
    · have ht0 : 0 ≤ t := hgt.le
      have htm1 : 0 ≤ t - 1 := by omega
      have hnat : t.toNat = (t - 1).toNat + 1 := by omega
      simp only [volterraComplementaryFlow, ht0, htm1, ↓reduceIte, hnat]
      rw [map_smul, ContinuousLinearMap.apply_algebraicCorePreimageIter_succ,
        pow_succ (-1 : ℂ), mul_neg_one, neg_smul, neg_add_cancel]
  · have hconst : (fun r : ℕ => ((-1 : ℂ) ^ r) • ((VOp ^ r) (volterraComplementaryFlow c r))) =
        fun _ => (c : VolterraL2Space) := by
      ext r
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      simp only [volterraComplementaryFlow, hr0, ↓reduceIte, Int.toNat_natCast, map_smul,
        ContinuousLinearMap.pow_apply_algebraicCorePreimageIter, smul_smul]
      have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
      rw [hsign, one_smul]
    rw [hconst]
    exact tendsto_const_nhds

/-- Contrast with finite-dimensional spaces: when $\dim_{\mathbb{C}} X < \infty$, the
quasinilpotent propagating operator $G_0$ has trivial algebraic core $\mathcal{C}(G_0) = \{0\}$,
so no nontrivial complementary backward flow exists. -/
theorem finiteDimensional_propagatorZero_algebraicCore_eq_bot
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {A₀ A₁ : X →L[ℂ] Y} (h : HasIsolatedFiniteSpectrum A₀ A₁) :
    (propagatorZero A₀ A₁).algebraicCore = ⊥ := by
  obtain ⟨r, hr, hsub⟩ := h.exists_punctured_ball_subset_compl 0
  have hqn := isQuasinilpotent_propagatorZero hr hsub
  let G : X →L[ℂ] X := propagatorZero A₀ A₁
  let Gcore : G.algebraicCore →ₗ[ℂ] G.algebraicCore :=
    G.toLinearMap.restrict fun _ hx => G.mapsTo_algebraicCore hx
  have hsurj : Function.Surjective Gcore := by
    intro y
    have hy : (y : X) ∈ G.algebraicCore.map G.toLinearMap := G.map_algebraicCore.symm ▸ y.2
    obtain ⟨x, hx, hGx⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hGx⟩
  have hinj_core : Function.Injective Gcore :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hInjOn : Set.InjOn G G.algebraicCore := by
    intro x hx y hy hxy
    have heq : Gcore ⟨x, hx⟩ = Gcore ⟨y, hy⟩ := Subtype.ext hxy
    exact congrArg Subtype.val (hinj_core heq)
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  by_contra hc0
  let _ : Nontrivial G.algebraicCore := ⟨⟨⟨c, hc⟩, 0, Subtype.coe_ne_coe.mp hc0⟩⟩
  let e : G.algebraicCore ≃ₗ[ℂ] G.algebraicCore := LinearEquiv.ofBijective Gcore ⟨hinj_core, hsurj⟩
  let einv : G.algebraicCore →L[ℂ] G.algebraicCore := e.symm.toLinearMap.toContinuousLinearMap
  let u : ℕ → X := fun n =>
    (ContinuousLinearMap.algebraicCorePreimageIter G hInjOn n ⟨c, hc⟩ : X)
  have hu0 : u 0 = c := rfl
  have hu_step : ∀ n : ℕ, G (u (n + 1)) = u n := fun n =>
    ContinuousLinearMap.apply_algebraicCorePreimageIter_succ G hInjOn n ⟨c, hc⟩
  have hu_eq : ∀ n : ℕ, u n = ((einv ^ n) ⟨c, hc⟩ : X) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : Gcore ⟨u (n + 1),
          (ContinuousLinearMap.algebraicCorePreimageIter G hInjOn (n + 1) ⟨c, hc⟩).2⟩ =
          ⟨u n, (ContinuousLinearMap.algebraicCorePreimageIter G hInjOn n ⟨c, hc⟩).2⟩ :=
        Subtype.ext (hu_step n)
      have h2 := congrArg e.symm h1
      change e.symm (e ⟨u (n + 1), _⟩) = e.symm ⟨u n, _⟩ at h2
      rw [e.symm_apply_apply] at h2
      have h3 : ContinuousLinearMap.algebraicCorePreimageIter G hInjOn (n + 1) ⟨c, hc⟩ =
          einv (ContinuousLinearMap.algebraicCorePreimageIter G hInjOn n ⟨c, hc⟩) := h2
      have h4 := congrArg Subtype.val h3
      change u (n + 1) =
        (einv (ContinuousLinearMap.algebraicCorePreimageIter G hInjOn n ⟨c, hc⟩) : X) at h4
      have hsub_eq : ContinuousLinearMap.algebraicCorePreimageIter G hInjOn n ⟨c, hc⟩ =
          (einv ^ n) ⟨c, hc⟩ := Subtype.ext ih
      rw [h4, hsub_eq, pow_succ', mul_apply_eq_comp]
  have hgrowth := hqn.tendsto_norm_rpow_of_orbit_ne_zero hc0 hu_step
  have hev_gt : ∀ᶠ n : ℕ in atTop, ‖einv‖ * 2 + 1 < ‖u n‖ ^ (n : ℝ)⁻¹ :=
    hgrowth.eventually_gt_atTop (‖einv‖ * 2 + 1)
  have hlim_c : Tendsto (fun n : ℕ => ‖c‖ ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Real.continuous_const_rpow (norm_ne_zero_iff.mpr hc0)).tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat
  have hev_c : ∀ᶠ n : ℕ in atTop, ‖c‖ ^ (n : ℝ)⁻¹ < 2 :=
    hlim_c.eventually_lt_const (by norm_num)
  have hev_bound : ∀ᶠ n : ℕ in atTop, ‖u n‖ ^ (n : ℝ)⁻¹ ≤ ‖einv‖ * 2 := by
    filter_upwards [hev_c, eventually_ge_atTop 1] with n hcn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnorm_u : ‖u n‖ ≤ (‖einv‖ * 2) ^ n := by
      calc
        ‖u n‖ = ‖(einv ^ n) ⟨c, hc⟩‖ := by rw [hu_eq n]; rfl
        _ ≤ ‖einv ^ n‖ * ‖c‖ := (einv ^ n).le_opNorm _
        _ ≤ ‖einv‖ ^ n * ‖c‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le einv n) (norm_nonneg _)
        _ ≤ ‖einv‖ ^ n * (2 : ℝ) ^ n := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
              have hlt : ‖c‖ < (2 : ℝ) ^ n := by
                calc
                  ‖c‖ = (‖c‖ ^ (n : ℝ)⁻¹) ^ (n : ℝ) := by
                        rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hn_pos.ne',
                          Real.rpow_one]
                  _ < (2 : ℝ) ^ (n : ℝ) :=
                        Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hcn hn_pos
                  _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n
              exact hlt.le
        _ = (‖einv‖ * 2) ^ n := (mul_pow ‖einv‖ 2 n).symm
    calc
      ‖u n‖ ^ (n : ℝ)⁻¹
          ≤ ((‖einv‖ * 2) ^ n) ^ (n : ℝ)⁻¹ :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_u (inv_nonneg.mpr hn_pos.le)
      _ = ‖einv‖ * 2 :=
            Real.pow_rpow_inv_natCast (by positivity) (Nat.one_le_iff_ne_zero.mp hn1)
  obtain ⟨n, hgt, hle⟩ := (hev_gt.and hev_bound).exists
  linarith

end VolterraExample

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witness Across All Spectral Regimes -/

section MultiRegimeWitness

/-- Four-dimensional complex Hilbert space $\mathbb{C}^4$ hosting one spectral block in each of
the four regimes $|\zeta_1| > 1$, $0 < |\zeta_2| < 1$, $|\zeta_3| = 1$, and $\zeta_4 = \infty$. -/
abbrev MultiRegimeSpace := EuclideanSpace ℂ (Fin 4)

/-- Diagonal bounded linear operator on $\mathbb{C}^4$ with diagonal entries `d : Fin 4 → ℂ`. -/
noncomputable def diagCLM (d : Fin 4 → ℂ) : MultiRegimeSpace →L[ℂ] MultiRegimeSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => d i * x.ofLp i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

@[simp]
theorem diagCLM_apply (d : Fin 4 → ℂ) (x : MultiRegimeSpace) (i : Fin 4) :
    (diagCLM d x).ofLp i = d i * x.ofLp i := rfl

@[simp]
theorem diagCLM_one : diagCLM (fun _ => (1 : ℂ)) = 1 := by
  ext x i
  simp

theorem diagCLM_add (d₁ d₂ : Fin 4 → ℂ) :
    diagCLM d₁ + diagCLM d₂ = diagCLM (fun i => d₁ i + d₂ i) := by
  ext x i
  simp [add_mul]

theorem diagCLM_smul (z : ℂ) (d : Fin 4 → ℂ) :
    z • diagCLM d = diagCLM (fun i => z * d i) := by
  ext x i
  simp [mul_assoc]

theorem diagCLM_comp (d₁ d₂ : Fin 4 → ℂ) :
    (diagCLM d₁).comp (diagCLM d₂) = diagCLM (fun i => d₁ i * d₂ i) := by
  ext x i
  simp [mul_assoc]

/-- Invertible diagonal operator on $\mathbb{C}^4$ when every diagonal entry is nonzero. -/
noncomputable def diagCLE (d : Fin 4 → ℂ) (hd : ∀ i, d i ≠ 0) :
    MultiRegimeSpace ≃L[ℂ] MultiRegimeSpace :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := diagCLM d
      map_add' := (diagCLM d).map_add
      map_smul' := (diagCLM d).map_smul
      invFun := diagCLM (fun i => (d i)⁻¹)
      left_inv := fun x => by
        ext i
        simp only [diagCLM_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hd i), one_mul]
      right_inv := fun x => by
        ext i
        simp only [diagCLM_apply]
        rw [← mul_assoc, mul_inv_cancel₀ (hd i), one_mul] }

theorem diagCLE_toCLM (d : Fin 4 → ℂ) (hd : ∀ i, d i ≠ 0) :
    ((diagCLE d hd : MultiRegimeSpace ≃L[ℂ] MultiRegimeSpace) :
      MultiRegimeSpace →L[ℂ] MultiRegimeSpace) = diagCLM d := rfl

private lemma not_isUnit_diagCLM_of_zero {d : Fin 4 → ℂ} {i₀ : Fin 4} (hi₀ : d i₀ = 0) :
    ¬ ∃ u : MultiRegimeSpace ≃L[ℂ] MultiRegimeSpace,
      (u : MultiRegimeSpace →L[ℂ] MultiRegimeSpace) = diagCLM d := by
  rintro ⟨u, hu⟩
  let e : MultiRegimeSpace := WithLp.toLp 2 (Pi.single i₀ (1 : ℂ))
  have he_ne : e ≠ 0 := by
    intro h0
    have hi := congrFun (congrArg WithLp.ofLp h0) i₀
    simp [e] at hi
  have hde : diagCLM d e = 0 := by
    ext i
    simp only [diagCLM_apply, e, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases h : i = i₀
    · subst h; simp [hi₀]
    · simp [Pi.single_eq_of_ne h]
  have hue : u e = 0 := by
    change (u : MultiRegimeSpace →L[ℂ] MultiRegimeSpace) e = 0
    rw [hu, hde]
  exact he_ne (u.injective (hue.trans (map_zero u).symm))

/-- Diagonal entries $\mathrm{diag}(-2, -1/2, -1, 1)$ of $A_0$. -/
noncomputable def multiRegimeD₀ : Fin 4 → ℂ := ![(-2 : ℂ), -(1 / 2 : ℂ), -1, 1]

/-- Diagonal entries $\mathrm{diag}(1, 1, 1, 0)$ of $A_1$. -/
def multiRegimeD₁ : Fin 4 → ℂ := ![1, 1, 1, 0]

/-- Leading operator $A_0 = \mathrm{diag}(-2, -1/2, -1, 1) \in \mathcal{B}(\mathbb{C}^4)$. -/
noncomputable def multiRegimeA₀ : MultiRegimeSpace →L[ℂ] MultiRegimeSpace :=
  diagCLM multiRegimeD₀

/-- Lag operator $A_1 = \mathrm{diag}(1, 1, 1, 0) \in \mathcal{B}(\mathbb{C}^4)$. -/
noncomputable def multiRegimeA₁ : MultiRegimeSpace →L[ℂ] MultiRegimeSpace :=
  diagCLM multiRegimeD₁

private lemma linearPencil_multiRegime_eq (z : ℂ) :
    linearPencil multiRegimeA₀ multiRegimeA₁ z =
      diagCLM (fun i => multiRegimeD₀ i + z * multiRegimeD₁ i) := by
  rw [linearPencil_def, multiRegimeA₀, multiRegimeA₁, diagCLM_smul, diagCLM_add]

/-- The finite spectrum of $A_0 + z A_1$ on $\mathbb{C}^4$ is $\{2, 1/2, 1\}$. -/
theorem multiRegime_finiteSpectrum_eq :
    finiteSpectrum multiRegimeA₀ multiRegimeA₁ = {(2 : ℂ), (1 / 2 : ℂ), (1 : ℂ)} := by
  ext z
  simp only [mem_finiteSpectrum_iff, linearPencil_multiRegime_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · intro hnot
    by_contra hne
    push Not at hne
    obtain ⟨hz2, hzhalf, hz1⟩ := hne
    have hall : ∀ i : Fin 4, multiRegimeD₀ i + z * multiRegimeD₁ i ≠ 0 := by
      intro i
      fin_cases i
      · dsimp [multiRegimeD₀, multiRegimeD₁]
        intro h
        exact hz2 (by linear_combination h)
      · dsimp [multiRegimeD₀, multiRegimeD₁]
        intro h
        exact hzhalf (by linear_combination h)
      · dsimp [multiRegimeD₀, multiRegimeD₁]
        intro h
        exact hz1 (by linear_combination h)
      · dsimp [multiRegimeD₀, multiRegimeD₁]
        norm_num
    exact hnot ⟨diagCLE _ hall, diagCLE_toCLM _ hall⟩
  · rintro (rfl | rfl | rfl)
    · exact not_isUnit_diagCLM_of_zero (i₀ := 0) (by dsimp [multiRegimeD₀, multiRegimeD₁]; norm_num)
    · exact not_isUnit_diagCLM_of_zero (i₀ := 1) (by dsimp [multiRegimeD₀, multiRegimeD₁]; norm_num)
    · exact not_isUnit_diagCLM_of_zero (i₀ := 2) (by dsimp [multiRegimeD₀, multiRegimeD₁]; norm_num)

/-- Infinity belongs to the extended spectrum because $A_1 = \mathrm{diag}(1, 1, 1, 0)$ is not
invertible while $A_0$ is invertible on the fourth block. -/
theorem multiRegime_inftyMemSpectrum :
    inftyMemSpectrum multiRegimeA₀ multiRegimeA₁ :=
  not_isUnit_diagCLM_of_zero (i₀ := 3) (by dsimp [multiRegimeD₁])

/-- The extended spectrum of the multi-regime pencil on $\mathbb{C}^4$ is
$\{2, 1/2, 1, \infty\} \subset \mathbb{C}_\infty$. -/
theorem multiRegime_extendedSpectrum_eq :
    extendedSpectrum multiRegimeA₀ multiRegimeA₁ =
      {((2 : ℂ) : OnePoint ℂ), ((1 / 2 : ℂ) : OnePoint ℂ),
        ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} := by
  ext ζ
  cases ζ with
  | infty =>
    rw [infty_mem_extendedSpectrum_iff]
    exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => multiRegime_inftyMemSpectrum⟩
  | coe z =>
    rw [coe_mem_extendedSpectrum_iff, multiRegime_finiteSpectrum_eq]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (h | h | h | h)
      · exact Or.inl (OnePoint.coe_injective h)
      · exact Or.inr (Or.inl (OnePoint.coe_injective h))
      · exact Or.inr (Or.inr (OnePoint.coe_injective h))
      · exact absurd h (OnePoint.coe_ne_infty (x := z))

/-- The multi-regime pencil on $\mathbb{C}^4$ satisfies the standing isolated-finite-spectrum
hypothesis. -/
theorem multiRegime_hasIsolatedFiniteSpectrum :
    HasIsolatedFiniteSpectrum multiRegimeA₀ multiRegimeA₁ where
  nonempty := ⟨OnePoint.infty, by
    rw [multiRegime_extendedSpectrum_eq]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  finite := by
    rw [multiRegime_extendedSpectrum_eq]
    exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- Simultaneous realization of all four spectral regimes in $\sigma(A)$:
forward flow ($|\zeta_1| = |2| > 1$), backward flow ($0 < |\zeta_2| = |1/2| < 1$),
outward flow ($|\zeta_3| = |1| = 1$), and infinite spectral point ($\zeta_4 = \infty$). -/
theorem multiRegime_all_regimes :
    (((2 : ℂ) : OnePoint ℂ) ∈ extendedSpectrum multiRegimeA₀ multiRegimeA₁ ∧
      1 < ‖(2 : ℂ)‖) ∧
    (((1 / 2 : ℂ) : OnePoint ℂ) ∈ extendedSpectrum multiRegimeA₀ multiRegimeA₁ ∧
      0 < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1) ∧
    (((1 : ℂ) : OnePoint ℂ) ∈ extendedSpectrum multiRegimeA₀ multiRegimeA₁ ∧
      ‖(1 : ℂ)‖ = 1) ∧
    ((OnePoint.infty : OnePoint ℂ) ∈ extendedSpectrum multiRegimeA₀ multiRegimeA₁) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [multiRegime_extendedSpectrum_eq]
    exact Set.mem_insert _ _
  · norm_num
  · rw [multiRegime_extendedSpectrum_eq]
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · norm_num
  · norm_num
  · rw [multiRegime_extendedSpectrum_eq]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · norm_num
  · rw [multiRegime_extendedSpectrum_eq]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Canonical Banach-space product equivalence
$\mathbb{C}^4 \simeq_L \prod_{\zeta \in \sigma(A)} X_\zeta$ for the multi-regime pencil. -/
noncomputable def multiRegimeSpectralProductEquiv :
    MultiRegimeSpace ≃L[ℂ]
      (∀ ζ : multiRegime_hasIsolatedFiniteSpectrum.finset,
        spectralSubspaceX multiRegimeA₀ multiRegimeA₁ ζ.1) :=
  spectralProductEquivX multiRegime_hasIsolatedFiniteSpectrum

/-- Explicit two-sided $\mathrm{AR}(1)$ trajectory on $\mathbb{C}^4$ combining all four spectral
regimes: $x_0(t) = 2^{-t}$ ($|\zeta_1| > 1$), $x_1(t) = 2^t$ ($0 < |\zeta_2| < 1$),
$x_2(t) = 1$ ($|\zeta_3| = 1$), and $x_3(t) = (1/2)^{|t|}$ ($\zeta_4 = \infty$). -/
noncomputable def multiRegimeWitnessX (t : ℤ) : MultiRegimeSpace :=
  WithLp.toLp 2 ![(2 : ℂ) ^ (-t), (2 : ℂ) ^ t, (1 : ℂ), ((1 / 2 : ℂ) ^ t.natAbs)]

/-- Subexponential innovation sequence $\boldsymbol{\varepsilon}_t = (0, 0, 0, (1/2)^{|t|})$ on
$\mathbb{C}^4$. -/
noncomputable def multiRegimeWitnessEps (t : ℤ) : MultiRegimeSpace :=
  WithLp.toLp 2 ![0, 0, 0, ((1 / 2 : ℂ) ^ t.natAbs)]

private noncomputable def multiRegimeUnit4 : MultiRegimeSpace :=
  WithLp.toLp 2 ![0, 0, 0, (1 : ℂ)]

private lemma multiRegimeWitnessEps_eq_smul (t : ℤ) :
    multiRegimeWitnessEps t = ((1 / 2 : ℂ) ^ t.natAbs) • multiRegimeUnit4 := by
  ext i
  fin_cases i <;> simp [multiRegimeWitnessEps, multiRegimeUnit4]

/-- The innovation sequence `multiRegimeWitnessEps` is subexponential. -/
theorem multiRegimeWitnessEps_isSubexponential :
    IsSubexponentialSeries multiRegimeWitnessEps := by
  refine isSubexponentialSeries_of_summable_nat ?_ ?_
  · intro r hr
    let q : ℝ := (1 / 2 : ℝ) * r
    have hq0 : 0 ≤ q := by dsimp [q]; linarith [hr.1]
    have hq1 : q < 1 := by dsimp [q]; linarith [hr.2]
    refine ((summable_geometric_of_lt_one hq0 hq1).mul_left ‖multiRegimeUnit4‖).congr fun n => ?_
    rw [multiRegimeWitnessEps_eq_smul, Int.natAbs_natCast, norm_smul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    dsimp [q]
    rw [mul_pow]
    ring
  · intro r hr
    let q : ℝ := (1 / 2 : ℝ) * r
    have hq0 : 0 ≤ q := by dsimp [q]; linarith [hr.1]
    have hq1 : q < 1 := by dsimp [q]; linarith [hr.2]
    have hshift : Summable (fun n : ℕ => ‖multiRegimeUnit4‖ * q ^ (n + 1)) :=
      ((summable_geometric_of_lt_one hq0 hq1).mul_left ‖multiRegimeUnit4‖).comp_injective
        (add_left_injective 1)
    refine hshift.congr fun n => ?_
    have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [multiRegimeWitnessEps_eq_smul, habs, norm_smul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    dsimp [q]
    rw [mul_pow]
    ring

/-- The trajectory `multiRegimeWitnessX` solves the multi-regime $\mathrm{AR}(1)$ equation
$A_0 \mathbf{x}_t + A_1 \mathbf{x}_{t-1} = \boldsymbol{\varepsilon}_t$ for all $t \in \mathbb{Z}$.
-/
theorem multiRegimeWitness_isAR1Solution :
    IsAR1Solution multiRegimeA₀ multiRegimeA₁ multiRegimeWitnessX multiRegimeWitnessEps := by
  intro t
  ext i
  simp only [multiRegimeA₀, multiRegimeA₁, diagCLM_apply, WithLp.ofLp_add, Pi.add_apply]
  fin_cases i
  · dsimp [multiRegimeD₀, multiRegimeD₁, multiRegimeWitnessX, multiRegimeWitnessEps]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hexp : -(t - 1) = 1 + -t := by ring
    rw [hexp, zpow_add₀ h2, zpow_one]
    ring
  · dsimp [multiRegimeD₀, multiRegimeD₁, multiRegimeWitnessX, multiRegimeWitnessEps]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hexp : t = 1 + (t - 1) := by ring
    rw [hexp, zpow_add₀ h2, zpow_one, add_sub_cancel_left]
    calc
      -(1 / 2 : ℂ) * (2 * (2 : ℂ) ^ (t - 1)) + 1 * (2 : ℂ) ^ (t - 1)
          = (-(1 / 2 : ℂ) * 2 + 1) * (2 : ℂ) ^ (t - 1) := by ring
      _ = 0 := by norm_num
  · dsimp [multiRegimeD₀, multiRegimeD₁, multiRegimeWitnessX, multiRegimeWitnessEps]
    norm_num
  · dsimp [multiRegimeD₀, multiRegimeD₁, multiRegimeWitnessX, multiRegimeWitnessEps]
    simp only [one_mul, zero_mul, add_zero]

/-- Componentwise decoupling of `multiRegimeWitnessX` across all four spectral regimes
$\zeta \in \{2, 1/2, 1, \infty\}$. -/
theorem multiRegimeWitness_components_isAR1Solution :
    ∀ ζ ∈ extendedSpectrum multiRegimeA₀ multiRegimeA₁,
      IsAR1Solution multiRegimeA₀ multiRegimeA₁
        (fun t => specProjX multiRegimeA₀ multiRegimeA₁ ζ (multiRegimeWitnessX t))
        (fun t => specProjY multiRegimeA₀ multiRegimeA₁ ζ (multiRegimeWitnessEps t)) :=
  (isAR1Solution_iff_components multiRegime_hasIsolatedFiniteSpectrum
    multiRegimeWitnessX multiRegimeWitnessEps).mp multiRegimeWitness_isAR1Solution

end MultiRegimeWitness

end Papers.arxiv_2609_17960
