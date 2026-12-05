module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import Papers.arxiv_2608_01479.PolynomialConsistency
public import PaperLib.Probability.MarkovianBSDEDiffusion.FeynmanKac
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Probability.BrownianMotion.ExponentialMartingale

/-!
# General-Process Feynman–Kac Moment Equations, Interpolation, Projection, and NPCA

Formalizes linear interpolation across discrete backward time grids, weighted `L^2` polynomial
projection, Nonparametric Consistency Analysis bin unbiasedness and bias bounds, backward
Feynman–Kac moment and coupling PDEs, compiling positive-GBM counterexamples for printed `eq:fc`
and `alg:coupling-function`, and discrete backward coupling iteration for `arXiv:2608.01479v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.gridLinearInterp`
* `Papers.arxiv_2608_01479.weightedPolyMap`,
  `Papers.arxiv_2608_01479.exists_weighted_l2_poly_projection`
* `Papers.arxiv_2608_01479.npcaBinMean`,
  `Papers.arxiv_2608_01479.npcaBinMean_condExp_eq`,
  `Papers.arxiv_2608_01479.npca_singlePath_bin_bias_bound`
* `Papers.arxiv_2608_01479.horizonMomentIntegral`,
  `Papers.arxiv_2608_01479.feynmanKac_backward_condExp`,
  `Papers.arxiv_2608_01479.feynmanKac_repaired_moment_eq`,
  `Papers.arxiv_2608_01479.horizonMomentIntegral_condExp_eq`,
  `Papers.arxiv_2608_01479.feynmanKac_backward_psi_eq`,
  `Papers.arxiv_2608_01479.gbm_moment_repaired_pde`,
  `Papers.arxiv_2608_01479.erratum_eq_fc_gbm_counterexample`
* `Papers.arxiv_2608_01479.backwardCouplingStep`,
  `Papers.arxiv_2608_01479.backwardCouplingSlice`,
  `Papers.arxiv_2608_01479.alg_coupling_backward_invariant`,
  `Papers.arxiv_2608_01479.alg_getTerminalCurve_repaired`,
  `Papers.arxiv_2608_01479.erratum_alg_getTerminalCurve_loop_bound`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  Section 2.5 (`subsec:general_processes`, lines 536–557), Section 2.6 (`subsec:backward`,
  `prcd:npca`, lines 558–601), and Appendix C (`alg:coupling-function`, lines 921–967).

## Formalization Notes

* `eq:fc` (`L548`): printed forward-in-`\tau` PDE with terminal condition at `t + \Theta` fails
  on driftless GBM (`erratum_eq_fc_gbm_counterexample`); repaired in
  `feynmanKac_repaired_moment_eq` and `gbm_moment_repaired_pde`.
* `alg:coupling-function` (`L936`): printed loop `0..m-1` omits `k = m`, leaving `m = 2`
  underdetermined (`erratum_alg_getTerminalCurve_loop_bound`); repaired in
  `alg_getTerminalCurve_repaired`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology ENNReal Matrix

namespace Papers.arxiv_2608_01479

/-! ### 5. Backward Grid Linear Interpolation, Weighted `L²` Projection, and NPCA -/

section BackwardInterpolationProjectionAndNPCA

/-- Continuous piecewise-linear interpolation of time slices `\psiSlice_0, \dots, \psiSlice_N`
along a grid `t_0 < t_1 < \dots < t_N` (`main_after_refactor.tex`, line 578). -/
def gridLinearInterp {N : ℕ} (t : Fin (N + 1) → ℝ) (ψSlice : Fin (N + 1) → ℝ → ℝ) (s x : ℝ) : ℝ :=
  ψSlice 0 x + ∑ k : Fin N,
    ((min (max s (t k.castSucc)) (t k.succ) - t k.castSucc) / (t k.succ - t k.castSucc)) *
      (ψSlice k.succ x - ψSlice k.castSucc x)

/-- Function-level unfolding of `gridLinearInterp`. -/
lemma gridLinearInterp_def {N : ℕ} (t : Fin (N + 1) → ℝ) (ψSlice : Fin (N + 1) → ℝ → ℝ) :
    gridLinearInterp t ψSlice = fun s x ↦ ψSlice 0 x + ∑ k : Fin N,
      ((min (max s (t k.castSucc)) (t k.succ) - t k.castSucc) / (t k.succ - t k.castSucc)) *
        (ψSlice k.succ x - ψSlice k.castSucc x) := by rfl

/-- Pointwise evaluation of `gridLinearInterp`. -/
@[simp, grind =] lemma gridLinearInterp_apply {N : ℕ} (t : Fin (N + 1) → ℝ)
    (ψSlice : Fin (N + 1) → ℝ → ℝ) (s x : ℝ) :
    gridLinearInterp t ψSlice s x = ψSlice 0 x + ∑ k : Fin N,
      ((min (max s (t k.castSucc)) (t k.succ) - t k.castSucc) / (t k.succ - t k.castSucc)) *
        (ψSlice k.succ x - ψSlice k.castSucc x) := by rfl

/-- Joint continuity of `gridLinearInterp` whenever every slice `\psi_{t_k}` is continuous. -/
theorem gridLinearInterp_continuous {N : ℕ} (t : Fin (N + 1) → ℝ)
    (ψSlice : Fin (N + 1) → ℝ → ℝ) (hcont : ∀ j : Fin (N + 1), Continuous (ψSlice j)) :
    Continuous (Function.uncurry (gridLinearInterp t ψSlice)) := by
  have hsum : Continuous (∑ k : Fin N, fun z : ℝ × ℝ ↦
      ((min (max z.1 (t k.castSucc)) (t k.succ) - t k.castSucc) / (t k.succ - t k.castSucc)) *
        (ψSlice k.succ z.2 - ψSlice k.castSucc z.2)) :=
    Finset.sum_induction _ (fun g : ℝ × ℝ → ℝ ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
      continuous_const fun k _ ↦
        ((((continuous_fst.max continuous_const).min continuous_const).sub
          continuous_const).div_const _).mul
          (((hcont k.succ).comp continuous_snd).sub ((hcont k.castSucc).comp continuous_snd))
  rw [show Function.uncurry (gridLinearInterp t ψSlice) = fun z : ℝ × ℝ ↦ ψSlice 0 z.2 +
      (∑ k : Fin N, fun z : ℝ × ℝ ↦ ((min (max z.1 (t k.castSucc)) (t k.succ) - t k.castSucc) /
        (t k.succ - t k.castSucc)) * (ψSlice k.succ z.2 - ψSlice k.castSucc z.2)) z from
    funext fun ⟨s, x⟩ ↦ by
      simp only [Function.uncurry_apply_pair, Finset.sum_apply, gridLinearInterp_apply]]
  exact ((hcont 0).comp continuous_snd).add hsum

/-- Spatial `C^\infty` regularity of `gridLinearInterp` when every slice is `C^\infty`. -/
theorem gridLinearInterp_contDiff {N : ℕ} (t : Fin (N + 1) → ℝ) (ψSlice : Fin (N + 1) → ℝ → ℝ)
    (hcd : ∀ j : Fin (N + 1), ContDiff ℝ (⊤ : ℕ∞) (ψSlice j)) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gridLinearInterp t ψSlice s) := by
  rw [show gridLinearInterp t ψSlice s = fun x ↦ ψSlice 0 x + ∑ k : Fin N,
      ((min (max s (t k.castSucc)) (t k.succ) - t k.castSucc) / (t k.succ - t k.castSucc)) *
        (ψSlice k.succ x - ψSlice k.castSucc x) from
    funext (gridLinearInterp_apply t ψSlice s)]
  exact (hcd 0).add (ContDiff.sum fun k _ ↦ contDiff_const.mul ((hcd k.succ).sub (hcd k.castSucc)))

/-- Exact subinterval formula (`main_after_refactor.tex`, line 578): for `s ∈ [t_n, t_{n+1}]`,
`gridLinearInterp` equals the convex combination of `\psi_{t_n}` and `\psi_{t_{n+1}}`. -/
theorem gridLinearInterp_eq_on_interval {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (ψSlice : Fin (N + 1) → ℝ → ℝ) (n : Fin N) {s : ℝ}
    (hs1 : t n.castSucc ≤ s) (hs2 : s ≤ t n.succ) (x : ℝ) :
    gridLinearInterp t ψSlice s x =
      ((t n.succ - s) / (t n.succ - t n.castSucc)) * ψSlice n.castSucc x +
        ((s - t n.castSucc) / (t n.succ - t n.castSucc)) * ψSlice n.succ x := by
  rw [gridLinearInterp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    max_eq_left hs1, min_eq_left hs2]
  have hterm : ∀ k ∈ Finset.univ.erase n,
      ((min (max s (t k.castSucc)) (t k.succ) - t k.castSucc) / (t k.succ - t k.castSucc)) *
        (ψSlice k.succ x - ψSlice k.castSucc x) =
      if (k : ℕ) < (n : ℕ) then ψSlice k.succ x - ψSlice k.castSucc x else 0 := fun k hk ↦ by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1) with hlt | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have hk_le : t k.succ ≤ t n.castSucc := ht.monotone (Fin.le_def.mpr (by simp; omega))
      have hdiff_pos : 0 < t k.succ - t k.castSucc := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))
      rw [min_eq_right (le_max_of_le_left (hk_le.trans hs1)), div_self hdiff_pos.ne', one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
      have hk_ge : t n.succ ≤ t k.castSucc := ht.monotone (Fin.le_def.mpr (by simp; omega))
      rw [max_eq_right (hs2.trans hk_ge), min_eq_left (ht.monotone (Fin.le_def.mpr (by simp))),
        sub_self, zero_div, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  let f : ℕ → ℝ := fun j ↦ if hj : j < N + 1 then ψSlice ⟨j, hj⟩ x else 0
  have htel : ∑ k ∈ (Finset.univ.erase n).filter (fun k : Fin N ↦ (k : ℕ) < (n : ℕ)),
      (ψSlice k.succ x - ψSlice k.castSucc x) = ψSlice n.castSucc x - ψSlice 0 x := by
    have hmap : ∑ k ∈ (Finset.univ.erase n).filter (fun k : Fin N ↦ (k : ℕ) < (n : ℕ)),
        (ψSlice k.succ x - ψSlice k.castSucc x) = ∑ j ∈ Finset.range (n : ℕ), (f (j + 1) - f j) :=
      Finset.sum_nbij (fun k : Fin N ↦ (k : ℕ))
        (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ let hjn := Finset.mem_range.mp hj
          ⟨⟨j, hjn.trans n.isLt⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne hjn.ne, Finset.mem_univ _⟩, hjn⟩, rfl⟩)
        (fun k _ ↦ by simp [f, k.isLt]; rfl)
    rw [hmap, Finset.sum_range_sub f (n : ℕ)]
    simp only [f, n.isLt.trans (Nat.lt_succ_self N), Nat.succ_pos N, ↓reduceDIte]
    exact congrArg₂ (· - ·) rfl rfl
  have hdiff_ne : t n.succ - t n.castSucc ≠ 0 :=
    (sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))).ne'
  rw [add_left_comm, ← add_assoc, htel]; field_simp; ring

/-- Linear map embedding `Polynomial.degreeLE ℝ k` into `Lp ℝ 2 \mu` via `q \mapsto
(x \mapsto q(x) / x^k)` for the weighted `L²` polynomial projection problem (`eq:min`, line 555). -/
def weightedPolyMap (μ : Measure ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      MemLp (fun x ↦ q.eval x / x ^ k) 2 μ) :
    Polynomial.degreeLE ℝ (k : WithBot ℕ) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun q := (hmem q.1 q.2).toLp (fun x ↦ q.1.eval x / x ^ k)
  map_add' q₁ q₂ := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (hmem (q₁ + q₂).1 (q₁ + q₂).2),
      MemLp.coeFn_toLp (hmem q₁.1 q₁.2), MemLp.coeFn_toLp (hmem q₂.1 q₂.2),
      Lp.coeFn_add ((hmem q₁.1 q₁.2).toLp _) ((hmem q₂.1 q₂.2).toLp _)] with x h12 h1 h2 hadd
    simp only [Pi.add_apply, Submodule.coe_add, Polynomial.eval_add] at hadd h12 ⊢
    rw [h12, hadd, h1, h2, add_div]
  map_smul' c q := by
    ext1
    filter_upwards [MemLp.coeFn_toLp (hmem (c • q).1 (c • q).2),
      MemLp.coeFn_toLp (hmem q.1 q.2), Lp.coeFn_smul c ((hmem q.1 q.2).toLp _)]
      with x hcq h1 hsmul
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul,
      Polynomial.eval_smul] at hsmul hcq ⊢
    rw [hcq, hsmul, h1, mul_div_assoc]

/-- **Existence, `L²`-optimality, and normal equations for the weighted polynomial projection**
(`eq:min`, lines 552–556): `p_k = \mathrm{arginf}_{q \in \mathcal{P}_k}
\|x^{-k}(q - \bar{M}_t^k)\|_2`. -/
theorem exists_weighted_l2_poly_projection (μ : Measure ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      MemLp (fun x ↦ q.eval x / x ^ k) 2 μ)
    {Mbar : ℝ → ℝ} (hM : MemLp (fun x ↦ Mbar x / x ^ k) 2 μ) :
    ∃ p ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      (∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
        eLpNorm (fun x ↦ (p.eval x - Mbar x) / x ^ k) 2 μ ≤
          eLpNorm (fun x ↦ (q.eval x - Mbar x) / x ^ k) 2 μ) ∧
      eLpNorm (fun x ↦ (p.eval x - Mbar x) / x ^ k) 2 μ =
        ⨅ q : Polynomial.degreeLE ℝ (k : WithBot ℕ),
          eLpNorm (fun x ↦ (q.1.eval x - Mbar x) / x ^ k) 2 μ ∧
      (∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
        ∫ x, ((p.eval x - Mbar x) / x ^ k) * (q.eval x / x ^ k) ∂μ = 0) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let T := weightedPolyMap μ k hmem
  let S : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.range T
  have _ : FiniteDimensional ℝ (Polynomial.degreeLE ℝ (k : WithBot ℕ)) := by
    rw [Polynomial.degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite (K := ℝ) (Finset.finite_toSet _)
  have _ : FiniteDimensional ℝ S := LinearMap.finiteDimensional_range T
  have _ : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have _ : S.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_completeSpace.mpr inferInstance
  let f : Lp ℝ 2 μ := hM.toLp (fun x ↦ Mbar x / x ^ k)
  obtain ⟨pSub, hpSub⟩ := LinearMap.mem_range.mp (S.orthogonalProjectionOnto f).2
  have hp_coe : (T pSub : Lp ℝ 2 μ) = S.starProjection f := by rw [hpSub]; rfl
  have heLp_eq : ∀ q (hq : q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ)),
      eLpNorm (fun x ↦ (q.eval x - Mbar x) / x ^ k) 2 μ = ENNReal.ofReal ‖T ⟨q, hq⟩ - f‖ :=
    fun q hq ↦ by
      have hdiff : (fun x ↦ (q.eval x - Mbar x) / x ^ k) =ᵐ[μ] ⇑(T ⟨q, hq⟩ - f) := by
        filter_upwards [MemLp.coeFn_toLp (hmem q hq), MemLp.coeFn_toLp hM,
          Lp.coeFn_sub (T ⟨q, hq⟩) f] with x hq_ae hM_ae hsub
        dsimp only [T, weightedPolyMap, LinearMap.coe_mk, AddHom.coe_mk, f] at hsub ⊢
        rw [hsub, Pi.sub_apply, hq_ae, hM_ae, sub_div]
      rw [eLpNorm_congr_ae hdiff, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hle : ∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      eLpNorm (fun x ↦ (pSub.1.eval x - Mbar x) / x ^ k) 2 μ ≤
        eLpNorm (fun x ↦ (q.eval x - Mbar x) / x ^ k) 2 μ := fun q hq ↦ by
    rw [heLp_eq pSub.1 pSub.2, heLp_eq q hq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_sub_rev (T pSub) f, hp_coe, S.starProjection_minimal f, norm_sub_rev (T ⟨q, hq⟩) f]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨T ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩⟩ : S)
  refine ⟨pSub.1, pSub.2, hle,
    le_antisymm (le_ciInf fun q ↦ hle q.1 q.2) (ciInf_le (OrderBot.bddBelow _) pSub), fun q hq ↦ ?_⟩
  have hortho := S.starProjection_inner_eq_zero f (T ⟨q, hq⟩) ⟨⟨q, hq⟩, rfl⟩
  rw [← hp_coe, ← neg_eq_zero, ← inner_neg_left, neg_sub, L2.inner_def] at hortho
  refine (integral_congr_ae ?_).trans hortho
  filter_upwards [MemLp.coeFn_toLp (hmem pSub.1 pSub.2), MemLp.coeFn_toLp hM,
    MemLp.coeFn_toLp (hmem q hq), Lp.coeFn_sub (T pSub) f] with x hp_ae hM_ae hq_ae hsub
  simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply]
  dsimp only [T, weightedPolyMap, LinearMap.coe_mk, AddHom.coe_mk, f]
  rw [hp_ae, hM_ae, hq_ae, sub_div, mul_comm]

/-- Empirical bin mean `\widehat{m}(x_b) = |\mathcal{I}_b|^{-1} \sum_{i \in \mathcal{I}_b} y_i`
in Non-Parametric Consistency Analysis (`prcd:npca`, line 589). -/
def npcaBinMean {ι : Type*} (y : ι → ℝ) (Ib : Finset ι) : ℝ := (Ib.card : ℝ)⁻¹ * ∑ i ∈ Ib, y i

/-- Function-level unfolding of `npcaBinMean`. -/
lemma npcaBinMean_def {ι : Type*} (y : ι → ℝ) (Ib : Finset ι) :
    npcaBinMean y Ib = (Ib.card : ℝ)⁻¹ * ∑ i ∈ Ib, y i := by rfl

/-- Pointwise evaluation of `npcaBinMean`. -/
@[simp, grind =] lemma npcaBinMean_apply {ι : Type*} (y : ι → ℝ) (Ib : Finset ι) :
    npcaBinMean y Ib = (Ib.card : ℝ)⁻¹ * ∑ i ∈ Ib, y i := by rfl

/-- **NPCA bin sample-mean conditional unbiasedness (`prcd:npca`, lines 581–600)**: for finite
paths `i : ι` partitioned by `I_b(\omega) = \{i \mid x_i(\omega) \in B\}`, if `x_i` are
`𝒢`-measurable and `E[y_i \mid 𝒢] = m(x_i)` a.s., then
`E[\widehat{m}(x_b) \mid 𝒢] = |\mathcal{I}_b|^{-1} \sum_{i \in \mathcal{I}_b} m(x_i)` a.s. -/
theorem npcaBinMean_condExp_eq {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {P : Measure Ω} {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (B : Set ℝ) [DecidablePred (· ∈ B)] (hB : MeasurableSet B) (x y : ι → Ω → ℝ) (m : ℝ → ℝ)
    (hx_meas : ∀ i, Measurable[𝒢] (x i)) (hy_int : ∀ i, Integrable (y i) P)
    (hcond : ∀ i, P[y i | 𝒢] =ᵐ[P] fun ω ↦ m (x i ω)) :
    let Ib : Ω → Finset ι := fun ω ↦ Finset.univ.filter (fun i ↦ x i ω ∈ B)
    P[fun ω ↦ npcaBinMean (fun i ↦ y i ω) (Ib ω) | 𝒢] =ᵐ[P]
      fun ω ↦ npcaBinMean (fun i ↦ m (x i ω)) (Ib ω) := by
  intro Ib
  classical
  let E : Finset ι → Set Ω := fun S ↦ {ω | Ib ω = S}
  have hE_meas : ∀ S : Finset ι, MeasurableSet[𝒢] (E S) := fun S ↦ by
    have heq : E S = (⋂ i ∈ S, (x i) ⁻¹' B) ∩ ⋂ i ∈ (Finset.univ \ S), (x i) ⁻¹' Bᶜ := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Finset.mem_sdiff, Ib]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi hm ↦ absurd ((h i).mp hm) hi⟩,
        fun ⟨h1, h2⟩ i ↦ ⟨fun hm ↦ by by_contra hn; exact h2 i hn hm, h1 i⟩⟩
    rw [heq]
    exact (MeasurableSet.biInter (Finset.countable_toSet S) fun i _ ↦ (hx_meas i) hB).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ (hx_meas i) hB.compl)
  have hdecomp : ∀ (f : ι → Ω → ℝ) (ω : Ω), npcaBinMean (fun i ↦ f i ω) (Ib ω) =
      ∑ S : Finset ι, (E S).indicator (fun ω' ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ω') ω :=
    fun f ω ↦ by
      rw [Finset.sum_eq_single (Ib ω)
        (fun S _ hne ↦ Set.indicator_of_notMem (fun (hm : ω ∈ E S) ↦ hne hm.symm) _)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot), Set.indicator_of_mem rfl, npcaBinMean_apply]
  have hint_S : ∀ S : Finset ι,
      Integrable ((E S).indicator (fun ω ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i ω)) P := fun S ↦ by
    have hsum : Integrable (fun ω ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i ω) P := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum S fun i _ ↦ hy_int i).const_mul (S.card : ℝ)⁻¹
    exact hsum.indicator (h𝒢 _ (hE_meas S))
  rw [show (fun ω ↦ npcaBinMean (fun i ↦ y i ω) (Ib ω)) =
      ∑ S : Finset ι, (E S).indicator (fun ω ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i ω) from
    funext fun ω ↦ by simp only [Finset.sum_apply]; exact hdecomp y ω]
  filter_upwards [condExp_finsetSum (m := 𝒢) (μ := P) (fun S _ ↦ hint_S S),
    ae_all_iff.mpr fun S : Finset ι ↦ condExp_indicator (μ := P) (m := 𝒢)
      ((integrable_finsetSum S fun i _ ↦ hy_int i).const_mul (S.card : ℝ)⁻¹) (hE_meas S),
    ae_all_iff.mpr fun S : Finset ι ↦
      condExp_smul (𝕜 := ℝ) (S.card : ℝ)⁻¹ (fun ω ↦ ∑ i ∈ S, y i ω) 𝒢,
    ae_all_iff.mpr fun S : Finset ι ↦
      condExp_finsetSum (m := 𝒢) (μ := P) (fun i (_ : i ∈ S) ↦ hy_int i),
    ae_all_iff.mpr hcond] with ω hsum_ce hind_ce hsmul_ce hinner_ce hcond_i
  rw [hsum_ce, hdecomp (fun i ω' ↦ m (x i ω')) ω]; simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hind_ce S]
  by_cases hωE : ω ∈ E S
  · simp only [Set.indicator_of_mem hωE]
    rw [show (fun ω' ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, y i ω') =
        (S.card : ℝ)⁻¹ • fun ω' ↦ ∑ i ∈ S, y i ω' from funext fun _ ↦ rfl, hsmul_ce S,
      Pi.smul_apply, smul_eq_mul,
      show (fun ω' ↦ ∑ i ∈ S, y i ω') = ∑ i ∈ S, y i from
        funext fun _ ↦ (Finset.sum_apply _ _ _).symm, hinner_ce S]
    simp only [Finset.sum_apply]
    exact congrArg ((S.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ hcond_i i)
  · simp only [Set.indicator_of_notMem hωE]

/-- **NPCA 45-degree bin bias bound** (`prcd:npca`, lines 595–600): when `X` satisfies
`IsConsistentVDV`, conditioning `forwardAvgVariance \Theta v t` on `{X_t \in B}` matches `x_b^2`
within the bin oscillation `\sup_{z \in B} |z^2 - x_b^2|`. -/
theorem npca_singlePath_bin_bias_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {t₀ : ℝ≥0} {Θ : ℝ}
    {X v : ℝ≥0 → Ω → ℝ} {ψ : ℝ → ℝ → ℝ} (hcons : IsConsistentVDV ℱ P t₀ Θ X ψ)
    (hv_eq : ∀ t ω, v t ω = ψ (t : ℝ) (X t ω)) {t : ℝ≥0} (ht : t₀ ≤ t)
    (hXt_meas : Measurable[ℱ t] (X t)) (hfav_int : Integrable (forwardAvgVariance Θ v t) P)
    {B : Set ℝ} (hB : MeasurableSet B) {x_b δ_b : ℝ}
    (hB_osc : ∀ z ∈ B, |z ^ 2 - x_b ^ 2| ≤ δ_b) (hpos : 0 < P (X t ⁻¹' B)) :
    |(P (X t ⁻¹' B)).toReal⁻¹ *
        ∫ ω in X t ⁻¹' B, forwardAvgVariance Θ v t ω ∂P - x_b ^ 2| ≤ δ_b := by
  have hfav_eq : forwardAvgVariance Θ v t =
      forwardAvgVariance Θ (fun u ω' ↦ ψ (u : ℝ) (X u ω')) t :=
    funext fun ω ↦ by simp only [forwardAvgVariance_apply, hv_eq]
  have hce := (isConsistentVDV_iff.mp hcons).2 t ht
  rw [← hfav_eq] at hce
  have hE_meas : MeasurableSet[ℱ t] (X t ⁻¹' B) := hXt_meas hB
  have hX2_int : Integrable (fun ω ↦ X t ω ^ 2) P :=
    (integrable_condExp (μ := P) (m := ℱ t) (f := forwardAvgVariance Θ v t)).congr hce.symm
  have hset_eq : ∫ ω in X t ⁻¹' B, forwardAvgVariance Θ v t ω ∂P =
      ∫ ω in X t ⁻¹' B, X t ω ^ 2 ∂P := by
    rw [← setIntegral_condExp (ℱ.le t) hfav_int hE_meas]
    exact setIntegral_congr_ae (ℱ.le t _ hE_meas) (hce.symm.mono fun _ h _ ↦ h)
  have hP_pos : 0 < (P (X t ⁻¹' B)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top P _)
  have hsub_eq : (P (X t ⁻¹' B)).toReal⁻¹ *
      ∫ ω in X t ⁻¹' B, forwardAvgVariance Θ v t ω ∂P - x_b ^ 2 =
      (P (X t ⁻¹' B)).toReal⁻¹ * ∫ ω in X t ⁻¹' B, (X t ω ^ 2 - x_b ^ 2) ∂P := by
    rw [hset_eq, integral_sub hX2_int.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul, Measure.real_def]
    field_simp [hP_pos.ne']
  rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hP_pos)]
  have hnorm := norm_setIntegral_le_of_norm_le_const (μ := P) (s := X t ⁻¹' B) (C := δ_b)
    (measure_lt_top P _) fun ω hω ↦ (Real.norm_eq_abs _).trans_le (hB_osc (X t ω) hω)
  rw [Real.norm_eq_abs, Measure.real_def] at hnorm
  calc (P (X t ⁻¹' B)).toReal⁻¹ * |∫ ω in X t ⁻¹' B, (X t ω ^ 2 - x_b ^ 2) ∂P|
      ≤ (P (X t ⁻¹' B)).toReal⁻¹ * (δ_b * (P (X t ⁻¹' B)).toReal) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hP_pos.le)
    _ = δ_b := by field_simp [hP_pos.ne']

end BackwardInterpolationProjectionAndNPCA

/-! ### 6. Backward Feynman–Kac PDEs (`eq:fc`, `eq:fc_for_psi`) & `alg:coupling-function` -/

section BackwardFeynmanKacAndAlgorithm

/-- Time-shifted filtration `r ↦ \mathcal{F}_{t_0 + r}` on `[0, \infty)`. -/
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq r := ℱ (t₀ + r)
  mono' _ _ h := ℱ.mono (by gcongr)
  le' r := ℱ.le (t₀ + r)

/-- Evaluation of `shiftedFiltration` at increment `r`. -/
@[simp, grind =]
lemma shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (t₀ r : ℝ≥0) : shiftedFiltration ℱ t₀ r = ℱ (t₀ + r) := by rfl

/-- Integrated conditional `k`-th moment `\bar{M}_t^k(x) = \int_t^{t+\Theta} M_t^k(s; x)\,ds`
(`subsec:general_processes`, line 542). -/
def horizonMomentIntegral (M : ℝ → ℝ → ℝ) (t Θ x : ℝ) : ℝ := ∫ s in t..(t + Θ), M s x

/-- Function-level unfolding of `horizonMomentIntegral`. -/
lemma horizonMomentIntegral_def (M : ℝ → ℝ → ℝ) (t Θ : ℝ) :
    horizonMomentIntegral M t Θ = fun x ↦ ∫ s in t..(t + Θ), M s x := by rfl

/-- Pointwise evaluation of `horizonMomentIntegral`. -/
@[simp, grind =]
lemma horizonMomentIntegral_apply (M : ℝ → ℝ → ℝ) (t Θ x : ℝ) :
    horizonMomentIntegral M t Θ x = ∫ s in t..(t + Θ), M s x := by rfl

/-- **Backward Feynman–Kac conditional-expectation representation on `[t₀, t₀ + Θ]`**
(`eq:fc` repaired & `eq:fc_for_psi`, lines 548, 568–571): any classical terminal-value solution
of `(\partial_s + \mathcal{L}_X) u(s, x) = 0` on `(t₀, t₀ + Θ)` with `u(t₀ + Θ, x) = \Phi(x)` and
shifted Dynkin martingale property satisfies
`u(t₀ + r, X_{t₀ + r}) = \mathbb{E}[\Phi(X_{t₀ + \Theta}) \mid \mathcal{F}_{t₀ + r}]` a.s. -/
theorem feynmanKac_backward_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {μ σ : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t₀ Θ : ℝ≥0} (hΘ : 0 < (Θ : ℝ)) (X : ℝ≥0 → Ω → ℝ)
    (hDyn : SolvesSpaceTimeDynkinOn (fun r y ↦ μ ((t₀ : ℝ) + r) y)
      (fun r y ↦ σ ((t₀ : ℝ) + r) y) (shiftedFiltration ℱ t₀) P Θ
      (fun r ↦ X (t₀ + r)) (fun r y ↦ u ((t₀ : ℝ) + r) y))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) ×ˢ univ))
    (hu_cd : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) → ∀ x, ContDiffAt ℝ 2 (u s) x)
    (hu_diff : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) → ∀ x,
      DifferentiableAt ℝ (fun r ↦ u r x) s)
    (hu_pde : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) → ∀ x,
      deriv (fun r ↦ u r x) s + μ s x * deriv (u s) x +
        (1 / 2 : ℝ) * σ s x ^ 2 * deriv (deriv (u s)) x = 0)
    (hu_term : ∀ x, u ((t₀ : ℝ) + (Θ : ℝ)) x = Φ x)
    {r : ℝ≥0} (hr : r ≤ Θ) :
    (fun ω ↦ u ((t₀ + r : ℝ≥0) : ℝ) (X (t₀ + r) ω)) =ᵐ[P]
      P[fun ω' ↦ Φ (X (t₀ + Θ) ω') | ℱ (t₀ + r)] := by
  let b' : ℝ → ℝ → ℝ := fun r y ↦ μ ((t₀ : ℝ) + r) y
  let σ' : ℝ → ℝ → ℝ := fun r y ↦ σ ((t₀ : ℝ) + r) y
  let u' : ℝ → ℝ → ℝ := fun r y ↦ u ((t₀ : ℝ) + r) y
  have hcl : IsClassicalBSDESolution b' σ' 0 Φ (Θ : ℝ) u' := by
    refine isClassicalBSDESolution_iff.mpr ⟨hΘ, ?_, ?_, ?_, ?_, fun x ↦ hu_term x⟩
    · have hsh : Continuous fun p : ℝ × ℝ ↦ ((t₀ : ℝ) + p.1, p.2) := by fun_prop
      exact hu_cont.comp hsh.continuousOn fun p hp ↦
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    · intro s hs x; exact hu_cd ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
    · intro s hs x
      exact (hu_diff ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).comp s
        ((differentiableAt_const (t₀ : ℝ)).add differentiableAt_id)
    · intro s hs x
      have hs' : (t₀ : ℝ) + s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [bsdeSemilinearResidual_zero_driver, itoGenerator_apply]
      have hd : deriv (fun q ↦ u' q x) s = deriv (fun q ↦ u q x) ((t₀ : ℝ) + s) :=
        deriv_comp_const_add (fun q ↦ u q x) (t₀ : ℝ) s
      dsimp only [u', b', σ']; rw [hd]; linarith [hu_pde hs' x]
  have hce := hDyn.condExp_bsde_ae_eq_of_isClassicalBSDESolution hcl hr
  simpa only [u', NNReal.coe_add, Pi.zero_apply, intervalIntegral.integral_zero, add_zero,
    shiftedFiltration_apply] using hce

/-- **Repaired `eq:fc` conditional moment PDE**: solving the backward PDE
`(\partial_s + \mathcal{L}_X) u(s, x) = 0` on `(t₀, s₀)` (`s₀ = t₀ + τ`) with terminal payoff
`u(s₀, x) = x^k` yields `u(t₀, X_{t₀}) = \mathbb{E}[X_{t₀ + \tau}^k \mid \mathcal{F}_{t₀}]`
almost surely. -/
theorem feynmanKac_repaired_moment_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {μ σ : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} (k : ℕ) {t₀ τ : ℝ≥0} (hτ : 0 < (τ : ℝ))
    (X : ℝ≥0 → Ω → ℝ)
    (hDyn : SolvesSpaceTimeDynkinOn (fun r y ↦ μ ((t₀ : ℝ) + r) y)
      (fun r y ↦ σ ((t₀ : ℝ) + r) y) (shiftedFiltration ℱ t₀) P τ
      (fun r ↦ X (t₀ + r)) (fun r y ↦ u ((t₀ : ℝ) + r) y))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (t₀ : ℝ) ((t₀ : ℝ) + (τ : ℝ)) ×ˢ univ))
    (hu_cd : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (τ : ℝ)) → ∀ x, ContDiffAt ℝ 2 (u s) x)
    (hu_diff : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (τ : ℝ)) → ∀ x,
      DifferentiableAt ℝ (fun r ↦ u r x) s)
    (hu_pde : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (τ : ℝ)) → ∀ x,
      deriv (fun r ↦ u r x) s + μ s x * deriv (u s) x +
        (1 / 2 : ℝ) * σ s x ^ 2 * deriv (deriv (u s)) x = 0)
    (hu_term : ∀ x, u ((t₀ : ℝ) + (τ : ℝ)) x = x ^ k) :
    (fun ω ↦ u (t₀ : ℝ) (X t₀ ω)) =ᵐ[P] P[fun ω' ↦ X (t₀ + τ) ω' ^ k | ℱ t₀] := by
  simpa only [add_zero] using
    feynmanKac_backward_condExp (Φ := fun x ↦ x ^ k) hτ X hDyn hu_cont hu_cd hu_diff hu_pde
      hu_term (zero_le (a := τ))

/-- **Integrated backward Feynman–Kac conditional moment equation** (`subsec:general_processes`,
lines 541–551): integrating the terminal-time moment PDE solutions `s ↦ u(s, t₀, x)` over
`s ∈ (t₀, t₀ + Θ]` and applying `feynmanKac_repaired_moment_eq`, Fubini's theorem, and
`setIntegral_condExp` proves `horizonMomentIntegral (fun s x ↦ u s t₀ x) t₀ Θ (X t₀ ω) =
\mathbb{E}[\int_{t₀}^{t₀+\Theta} X_s^k\,ds \mid \mathcal{F}_{t₀}]` almost surely. -/
theorem horizonMomentIntegral_condExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {μ σ : ℝ → ℝ → ℝ} (u : ℝ → ℝ → ℝ → ℝ) (k : ℕ) {t₀ Θ : ℝ≥0} (hΘ : 0 < (Θ : ℝ))
    (X : ℝ≥0 → Ω → ℝ) (hX_sm : StronglyMeasurable[ℱ t₀] (X t₀))
    (hXk_prod : Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)))).prod P))
    (hu_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ u p.1 (t₀ : ℝ) p.2))
    (hDyn : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      SolvesSpaceTimeDynkinOn (fun r y ↦ μ ((t₀ : ℝ) + r) y)
        (fun r y ↦ σ ((t₀ : ℝ) + r) y) (shiftedFiltration ℱ t₀) P (s - (t₀ : ℝ)).toNNReal
        (fun r ↦ X (t₀ + r)) (fun r y ↦ u s ((t₀ : ℝ) + r) y))
    (hu_cont : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      ContinuousOn (Function.uncurry (u s)) (Icc (t₀ : ℝ) s ×ˢ univ))
    (hu_cd : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      ∀ ⦃r⦄, r ∈ Ioo (t₀ : ℝ) s → ∀ x, ContDiffAt ℝ 2 (u s r) x)
    (hu_diff : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      ∀ ⦃r⦄, r ∈ Ioo (t₀ : ℝ) s → ∀ x, DifferentiableAt ℝ (fun q ↦ u s q x) r)
    (hu_pde : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      ∀ ⦃r⦄, r ∈ Ioo (t₀ : ℝ) s → ∀ x, deriv (fun q ↦ u s q x) r + μ r x * deriv (u s r) x +
        (1 / 2 : ℝ) * σ r x ^ 2 * deriv (deriv (u s r)) x = 0)
    (hu_term : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)), ∀ x, u s s x = x ^ k) :
    (fun ω ↦ horizonMomentIntegral (fun s x ↦ u s (t₀ : ℝ) x) (t₀ : ℝ) (Θ : ℝ) (X t₀ ω)) =ᵐ[P]
      P[fun ω' ↦ ∫ s in (t₀ : ℝ)..((t₀ : ℝ) + (Θ : ℝ)), X s.toNNReal ω' ^ k | ℱ t₀] := by
  let μt : Measure ℝ := volume.restrict (Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)))
  have _ : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hle : (t₀ : ℝ) ≤ (t₀ : ℝ) + (Θ : ℝ) := by linarith [hΘ.le]
  have hs_ce : ∀ s ∈ Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      (fun ω ↦ u s (t₀ : ℝ) (X t₀ ω)) =ᵐ[P] P[fun ω' ↦ X s.toNNReal ω' ^ k | ℱ t₀] :=
    fun s hs ↦ by
      let τ : ℝ≥0 := (s - (t₀ : ℝ)).toNNReal
      have hτ_coe : (τ : ℝ) = s - (t₀ : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hs.1.le)
      have hτ_pos : 0 < (τ : ℝ) := hτ_coe ▸ sub_pos.mpr hs.1
      have hs_eq : (t₀ : ℝ) + (τ : ℝ) = s := by linarith
      have htτ : t₀ + τ = s.toNNReal := NNReal.coe_injective (by
        rw [NNReal.coe_add, hs_eq, Real.coe_toNNReal s (t₀.coe_nonneg.trans hs.1.le)])
      have hfk := feynmanKac_repaired_moment_eq k hτ_pos X (hDyn s hs)
        (hs_eq ▸ hu_cont s hs) (hs_eq ▸ hu_cd s hs) (hs_eq ▸ hu_diff s hs)
        (hs_eq ▸ hu_pde s hs) (hs_eq ▸ hu_term s hs)
      simpa only [htτ] using hfk
  have hu_sm_prod : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1 (t₀ : ℝ) (X t₀ q.2)) :=
    hu_sm.comp_measurable (measurable_fst.prodMk ((hX_sm.mono (ℱ.le t₀)).measurable.comp
      measurable_snd))
  have hu_prod : Integrable (fun q : ℝ × Ω ↦ u q.1 (t₀ : ℝ) (X t₀ q.2)) (μt.prod P) := by
    refine ⟨hu_sm_prod.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    rw [lintegral_prod _ hu_sm_prod.aestronglyMeasurable.eNorm]
    have hfin : ∫⁻ s, ∫⁻ ω', ‖X s.toNNReal ω' ^ k‖ₑ ∂P ∂μt < ⊤ := by
      rw [← lintegral_prod _ hXk_prod.aestronglyMeasurable.eNorm]
      exact hXk_prod.hasFiniteIntegral
    refine (lintegral_mono_ae ?_).trans_lt hfin
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hXk_prod.prod_right_ae] with s hs hs_int
    have hce_sm : StronglyMeasurable (P[fun ω' ↦ X s.toNNReal ω' ^ k | ℱ t₀]) :=
      stronglyMeasurable_condExp.mono (ℱ.le t₀)
    have hu_s_asm : AEStronglyMeasurable (fun ω ↦ u s (t₀ : ℝ) (X t₀ ω)) P :=
      hce_sm.aestronglyMeasurable.congr (hs_ce s hs).symm
    have heq_eLp := eLpNorm_congr_ae (hs_ce s hs) (p := 1)
    have hle_eLp := eLpNorm_condExp_le_eLpNorm (m := ℱ t₀) (μ := P)
      (fun ω' ↦ X s.toNNReal ω' ^ k) (p := 1) le_rfl
    rw [eLpNorm_one_eq_lintegral_eNorm hu_s_asm,
      eLpNorm_one_eq_lintegral_eNorm hce_sm.aestronglyMeasurable] at heq_eLp
    rw [eLpNorm_one_eq_lintegral_eNorm hce_sm.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hs_int.aestronglyMeasurable] at hle_eLp
    exact heq_eLp.le.trans hle_eLp
  have hg_int : Integrable
      (fun ω ↦ horizonMomentIntegral (fun s x ↦ u s (t₀ : ℝ) x) (t₀ : ℝ) (Θ : ℝ) (X t₀ ω)) P := by
    simpa only [horizonMomentIntegral_apply, intervalIntegral.integral_of_le hle] using
      hu_prod.integral_prod_right
  have hg_sm : StronglyMeasurable[ℱ t₀]
      (fun ω ↦ horizonMomentIntegral (fun s x ↦ u s (t₀ : ℝ) x) (t₀ : ℝ) (Θ : ℝ) (X t₀ ω)) := by
    have hinner : StronglyMeasurable
        (fun x ↦ horizonMomentIntegral (fun s y ↦ u s (t₀ : ℝ) y) (t₀ : ℝ) (Θ : ℝ) x) := by
      simpa only [horizonMomentIntegral_def, intervalIntegral.integral_of_le hle] using
        StronglyMeasurable.integral_prod_left (μ := μt) hu_sm
    exact hinner.comp_measurable hX_sm.measurable
  have hRHS_int : Integrable (fun ω' ↦ ∫ s in (t₀ : ℝ)..((t₀ : ℝ) + (Θ : ℝ)),
      X s.toNNReal ω' ^ k) P := by
    simpa only [intervalIntegral.integral_of_le hle] using hXk_prod.integral_prod_right
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t₀) hRHS_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable
  have hLHS_swap : ∫ ω in A, horizonMomentIntegral (fun s x ↦ u s (t₀ : ℝ) x) (t₀ : ℝ) (Θ : ℝ)
      (X t₀ ω) ∂P = ∫ s in Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
        ∫ ω in A, u s (t₀ : ℝ) (X t₀ ω) ∂P := by
    simp_rw [horizonMomentIntegral_apply, intervalIntegral.integral_of_le hle]
    exact (MeasureTheory.integral_integral_swap (hu_prod.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm
  have hslice : ∀ᵐ s ∂μt, ∫ ω in A, u s (t₀ : ℝ) (X t₀ ω) ∂P =
      ∫ ω in A, X s.toNNReal ω ^ k ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hXk_prod.prod_right_ae] with s hs hs_int
    rw [setIntegral_congr_ae (ℱ.le t₀ _ hA) ((hs_ce s hs).mono fun _ h _ ↦ h),
      setIntegral_condExp (ℱ.le t₀) hs_int hA]
  have hRHS_swap : ∫ s in Ioc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)),
      ∫ ω in A, X s.toNNReal ω ^ k ∂P =
      ∫ ω in A, (∫ s in (t₀ : ℝ)..((t₀ : ℝ) + (Θ : ℝ)), X s.toNNReal ω ^ k) ∂P := by
    simp_rw [intervalIntegral.integral_of_le hle]
    exact MeasureTheory.integral_integral_swap (hXk_prod.mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self))
  exact hLHS_swap.trans ((integral_congr_ae hslice).trans hRHS_swap)

/-- **Feynman–Kac backward step PDE (`eq:fc_for_psi`, lines 569–571)**: solving
`(\partial_s + \mathcal{L}_X)\varphi_s(x) = 0` on `(t₀, t₀ + \Theta)` with terminal condition
`\varphi_{t₀ + \Theta}(x) = \psi_{t₀ + \Theta}(x)` computes
`\varphi_{t₀}(X_{t₀}) = \mathbb{E}[\psi_{t₀ + \Theta}(X_{t₀ + \Theta}) \mid \mathcal{F}_{t₀}]`
almost surely. -/
theorem feynmanKac_backward_psi_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {μ σ ψ φ : ℝ → ℝ → ℝ} {t₀ Θ : ℝ≥0} (hΘ : 0 < (Θ : ℝ)) (X : ℝ≥0 → Ω → ℝ)
    (hDyn : SolvesSpaceTimeDynkinOn (fun r y ↦ μ ((t₀ : ℝ) + r) y)
      (fun r y ↦ σ ((t₀ : ℝ) + r) y) (shiftedFiltration ℱ t₀) P Θ
      (fun r ↦ X (t₀ + r)) (fun r y ↦ φ ((t₀ : ℝ) + r) y))
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) ×ˢ univ))
    (hφ_cd : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) → ∀ x, ContDiffAt ℝ 2 (φ s) x)
    (hφ_diff : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) → ∀ x,
      DifferentiableAt ℝ (fun r ↦ φ r x) s)
    (hφ_pde : ∀ ⦃s⦄, s ∈ Ioo (t₀ : ℝ) ((t₀ : ℝ) + (Θ : ℝ)) → ∀ x,
      deriv (fun r ↦ φ r x) s + μ s x * deriv (φ s) x +
        (1 / 2 : ℝ) * σ s x ^ 2 * deriv (deriv (φ s)) x = 0)
    (hφ_term : ∀ x, φ ((t₀ : ℝ) + (Θ : ℝ)) x = ψ ((t₀ : ℝ) + (Θ : ℝ)) x) :
    (fun ω ↦ φ (t₀ : ℝ) (X t₀ ω)) =ᵐ[P]
      P[fun ω' ↦ ψ ((t₀ : ℝ) + (Θ : ℝ)) (X (t₀ + Θ) ω') | ℱ t₀] := by
  simpa only [add_zero] using
    feynmanKac_backward_condExp (Φ := fun x ↦ ψ ((t₀ : ℝ) + (Θ : ℝ)) x) hΘ X hDyn hφ_cont hφ_cd
      hφ_diff hφ_pde hφ_term (zero_le (a := Θ))

private lemma isItoProcess_gbm_zero_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (X₀ σ₀ : ℝ) :
    IsItoProcess ℱ W P (geometricBrownianMotion X₀ 0 σ₀ W) 0
      (fun t ω ↦ σ₀ * geometricBrownianMotion X₀ 0 σ₀ W t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWa : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hWp : IsStronglyPredictable ℱ W := hWa.isStronglyPredictable_of_continuous hcW
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (0 - σ₀ ^ 2 / 2) * (t : ℝ) + σ₀ * W t ω
  have hY_ito : IsItoProcess ℱ W P Y (fun _ _ ↦ -(σ₀ ^ 2 / 2)) (fun _ _ ↦ σ₀) := by
    refine ⟨hW, .of_forall hcW, (((NNReal.continuous_coe.measurable.const_mul
        (0 - σ₀ ^ 2 / 2)).comp ℱ.measurable_fst_predictable).stronglyMeasurable).add
        (hWp.const_mul σ₀),
      .of_forall fun ω ↦
        (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul (hcW ω)),
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_const
        (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist (.of_forall hcW) (ξ := fun _ ↦ σ₀)
        stronglyMeasurable_const] with ω hW0 hl t
    rw [show Y 0 ω = 0 by simp [Y, hW0], zero_add, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, hl t, hW0, sub_zero]
    simp only [Y]; ring
  let F : ℝ → ℝ := fun y ↦ X₀ * Real.exp y
  have hcomp := hY_ito.comp_contDiff (F := F) (contDiff_const.mul Real.contDiff_exp)
  have hd1 : deriv F = F := funext fun y ↦ by
    change deriv (fun z ↦ X₀ * Real.exp z) y = X₀ * Real.exp y
    rw [deriv_const_mul _ Real.differentiableAt_exp, Real.deriv_exp]
  rwa [show (fun t ω ↦ F (Y t ω)) = geometricBrownianMotion X₀ 0 σ₀ W by
      ext t ω; simp [F, Y, geometricBrownianMotion_def],
    show (fun t ω ↦ deriv F (Y t ω) * (-(σ₀ ^ 2 / 2)) +
      (1 / 2 : ℝ) * deriv (deriv F) (Y t ω) * (σ₀ : ℝ) ^ 2) = 0 by
      ext t ω; rw [hd1, hd1]; simp only [Pi.zero_apply]; ring,
    show (fun t ω ↦ deriv F (Y t ω) * (σ₀ : ℝ)) =
      fun t ω ↦ σ₀ * geometricBrownianMotion X₀ 0 σ₀ W t ω by
      ext t ω; rw [hd1]; simp [F, Y, geometricBrownianMotion_def, mul_comm]] at hcomp

/-- **End-to-end GBM realization of repaired `eq:fc`** (`feynmanKac_backward_condExp`): for
driftless GBM `X_t = geometricBrownianMotion X₀ 0 σ₀ W`, `u(s, x) = x^2 \exp(\sigma_0^2(T - s))`
jointly satisfies `IsClassicalBSDESolution` (`(\partial_s + \mathcal{L}_X) u = 0`, `u(T, x) = x^2`)
and `SolvesSpaceTimeDynkinOn`, recovering `u(t, X_t) = \mathbb{E}[X_T^2 \mid \mathcal{F}_t]`
almost surely. -/
theorem gbm_moment_repaired_pde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (X₀ σ₀ : ℝ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    let X := geometricBrownianMotion X₀ 0 σ₀ W
    let u : ℝ → ℝ → ℝ := fun s x ↦ x ^ 2 * Real.exp (σ₀ ^ 2 * ((T : ℝ) - s))
    IsClassicalBSDESolution (fun _ _ ↦ 0) (fun _ y ↦ σ₀ * y) 0 (fun x ↦ x ^ 2) (T : ℝ) u ∧
    SolvesSpaceTimeDynkinOn (fun _ _ ↦ 0) (fun _ y ↦ σ₀ * y) ℱ P T X u ∧
    ∀ t : ℝ≥0, t ≤ T → (fun ω ↦ u (t : ℝ) (X t ω)) =ᵐ[P] P[fun ω' ↦ X T ω' ^ 2 | ℱ t] := by
  intro X u
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hu_cd : ∀ s x, ContDiffAt ℝ 2 (u s) x := fun s x ↦ by dsimp [u]; fun_prop
  have hu_diff : ∀ s x, DifferentiableAt ℝ (fun r ↦ u r x) s := fun s x ↦ by
    dsimp [u]; fun_prop
  have hu_pde : ∀ s x : ℝ,
      deriv (fun r ↦ u r x) s + 0 * deriv (u s) x +
        (1 / 2 : ℝ) * (σ₀ * x) ^ 2 * deriv (deriv (u s)) x = 0 := fun s x ↦ by
    have hdt : HasDerivAt (fun r ↦ u r x)
        (-(σ₀ ^ 2) * (x ^ 2 * Real.exp (σ₀ ^ 2 * ((T : ℝ) - s)))) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ σ₀ ^ 2 * ((T : ℝ) - r)) (-(σ₀ ^ 2)) s := by
        convert ((hasDerivAt_const s (T : ℝ)).sub (hasDerivAt_id' s)).const_mul (σ₀ ^ 2)
          using 1; ring
      convert hlin.exp.const_mul (x ^ 2) using 1; ring
    have hd1 : deriv (u s) = fun y ↦ 2 * y * Real.exp (σ₀ ^ 2 * ((T : ℝ) - s)) := funext fun y ↦ by
      change deriv (fun z ↦ z ^ 2 * Real.exp (σ₀ ^ 2 * ((T : ℝ) - s))) y = _
      exact (((hasDerivAt_pow 2 y).mul_const _).congr_deriv (by simp)).deriv
    have hd2 : deriv (deriv (u s)) x = 2 * Real.exp (σ₀ ^ 2 * ((T : ℝ) - s)) := by
      rw [hd1]
      exact ((((hasDerivAt_id' x).const_mul 2).mul_const _).congr_deriv (by simp)).deriv
    rw [hdt.deriv, hd2]; ring
  have hcl : IsClassicalBSDESolution (fun _ _ ↦ 0) (fun _ y ↦ σ₀ * y) 0 (fun x ↦ x ^ 2)
      (T : ℝ) u := by
    refine isClassicalBSDESolution_iff.mpr ⟨hT, ?_, fun _ _ x ↦ hu_cd _ x,
      fun _ _ x ↦ hu_diff _ x, fun s _ x ↦ ?_, fun x ↦ by simp [u]⟩
    · exact (by fun_prop : Continuous (Function.uncurry u)).continuousOn
    · rw [bsdeSemilinearResidual_zero_driver, itoGenerator_apply]; linarith [hu_pde s x]
  have hgen : ∀ s x : ℝ, spaceTimeItoGenerator (fun _ _ ↦ 0) (fun _ y ↦ σ₀ * y) u s x = 0 :=
    fun s x ↦ by rw [spaceTimeItoGenerator_apply, itoGenerator_apply]; linarith [hu_pde s x]
  have hu_exp : ∀ r : ℝ≥0, ∀ ω : Ω,
      u (r : ℝ) (X r ω) =
        (X₀ ^ 2 * Real.exp (σ₀ ^ 2 * (T : ℝ))) * exponentialMartingale (2 * σ₀) W r ω :=
    fun r ω ↦ by
      have hsq := rpow_exponentialMartingale σ₀ 2 W r ω
      simp only [Real.rpow_two, show (2 : ℝ) * ((2 : ℝ) - 1) * σ₀ ^ 2 * (r : ℝ) / 2 =
        σ₀ ^ 2 * (r : ℝ) by ring] at hsq
      dsimp only [u, X]
      rw [geometricBrownianMotion_eq_mul_exponentialMartingale, zero_mul, Real.exp_zero, mul_one,
        mul_pow, hsq]
      calc (X₀ ^ 2 * (Real.exp (σ₀ ^ 2 * (r : ℝ)) * exponentialMartingale (2 * σ₀) W r ω)) *
              Real.exp (σ₀ ^ 2 * ((T : ℝ) - (r : ℝ)))
          = X₀ ^ 2 * ((Real.exp (σ₀ ^ 2 * (r : ℝ)) * Real.exp (σ₀ ^ 2 * ((T : ℝ) - (r : ℝ)))) *
              exponentialMartingale (2 * σ₀) W r ω) := by ring
        _ = (X₀ ^ 2 * Real.exp (σ₀ ^ 2 * (T : ℝ))) * exponentialMartingale (2 * σ₀) W r ω := by
              rw [← Real.exp_add, show σ₀ ^ 2 * (r : ℝ) + σ₀ ^ 2 * ((T : ℝ) - (r : ℝ)) =
                σ₀ ^ 2 * (T : ℝ) by ring]; ring
  have hDyn : SolvesSpaceTimeDynkinOn (fun _ _ ↦ 0) (fun _ y ↦ σ₀ * y) ℱ P T X u := by
    refine ⟨⟨fun t ↦ (((hW.adapted.stronglyAdapted_geometricBrownianMotion X₀ 0 σ₀ t).pow 2)
          |>.mul_const _), fun t _ ↦ by
        simpa only [u, Real.rpow_two] using
          (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion X₀ 0 σ₀ 2 t).mul_const
            _⟩,
      fun _ _ ↦ ?_, ?_⟩
    · simp only [hgen, intervalIntegral.integral_zero]
      exact ⟨.of_forall fun _ ↦ IntervalIntegrable.zero, integrable_zero _ _ _⟩
    · have hM := hW.martingale_exponentialMartingale (2 * σ₀)
      have hM_stop : Martingale (fun t ω ↦ exponentialMartingale (2 * σ₀) W (min t T) ω) ℱ P := by
        simpa only [min_comm T] using hM.const_min T
      have hM0 := martingale_const_fun ℱ P (hM.stronglyAdapted 0) (hM.integrable 0)
      rw [show (fun t ω ↦ spaceTimeDynkinProcess (fun _ _ ↦ 0) (fun _ y ↦ σ₀ * y) X u (min t T) ω) =
          (X₀ ^ 2 * Real.exp (σ₀ ^ 2 * (T : ℝ))) •
            ((fun t ω ↦ exponentialMartingale (2 * σ₀) W (min t T) ω) -
              fun _ ω ↦ exponentialMartingale (2 * σ₀) W 0 ω) from funext₂ fun t ω ↦ by
        rw [spaceTimeDynkinProcess_apply]; simp_rw [hgen]
        have hu0 : u 0 (X 0 ω) =
            (X₀ ^ 2 * Real.exp (σ₀ ^ 2 * (T : ℝ))) * exponentialMartingale (2 * σ₀) W 0 ω := by
          simpa only [NNReal.coe_zero] using hu_exp 0 ω
        simp only [intervalIntegral.integral_zero, sub_zero, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, hu_exp, hu0]; ring]
      exact (hM_stop.sub hM0).smul _
  refine ⟨hcl, hDyn, fun t ht ↦ ?_⟩
  simpa only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero] using
    hDyn.condExp_bsde_ae_eq_of_isClassicalBSDESolution hcl ht

/-- **Compiling `README.md#formalization-notes` counterexample for printed `eq:fc`**:
driftless GBM `X_t = geometricBrownianMotion X₀ 0 σ₀ W t` (`X₀ > 0`, `\sigma_0 \ne 0`, `\Theta > 0`)
satisfies every standing assumption (`IsItoProcess`, strictly positive paths, linear growth), and
its exact conditional second moment `M(\tau, x) = x^2 \exp(\sigma_0^2 \tau)` violates both the
printed boundary condition `M(\Theta, x) = x^2` and the printed PDE
`(\partial_\tau + \mathcal{L}_X) M(\tau, x) = 0` for all `x \ne 0`. -/
theorem erratum_eq_fc_gbm_counterexample {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    {X₀ σ₀ Θ : ℝ} (hX₀ : 0 < X₀) (hσ₀ : σ₀ ≠ 0) (hΘ : 0 < Θ) :
    let X := geometricBrownianMotion X₀ 0 σ₀ W
    let M : ℝ → ℝ → ℝ := fun τ x ↦ x ^ 2 * Real.exp (σ₀ ^ 2 * τ)
    IsItoProcess ℱ W P X 0 (fun t ω ↦ σ₀ * X t ω) ∧
    (∀ t ω, 0 < X t ω) ∧
    (∀ _t x : ℝ, 0 < x → |(0 : ℝ)| + |σ₀ * x| ≤ (|σ₀| + 1) * (1 + x)) ∧
    (∀ t τnn : ℝ≥0, P[fun ω ↦ X (t + τnn) ω ^ 2 | ℱ t] =ᵐ[P] fun ω ↦ M (τnn : ℝ) (X t ω)) ∧
    (∀ x : ℝ, x ≠ 0 → M Θ x ≠ x ^ 2) ∧
    (∀ τ x : ℝ, x ≠ 0 →
      deriv (fun r ↦ M r x) τ + itoGenerator (fun _ ↦ 0) (fun y ↦ σ₀ * y) (M τ) x ≠ 0) := by
  intro X M
  refine ⟨isItoProcess_gbm_zero_drift hW hcW X₀ σ₀,
    fun t ω ↦ geometricBrownianMotion_pos hX₀ 0 σ₀ W t ω, fun _ x hx ↦ ?_, fun t τnn ↦ ?_,
    fun x hx ↦ ?_, fun τ x hx ↦ ?_⟩
  · rw [abs_zero, zero_add, abs_mul, abs_of_pos hx]
    nlinarith [abs_nonneg σ₀]
  · have h := hW.condExp_rpow_geometricBrownianMotion X₀ 0 σ₀ 2 (le_self_add : t ≤ t + τnn)
    simp only [Real.rpow_two, mul_zero, zero_add, NNReal.coe_add, add_sub_cancel_left] at h
    rw [show (2 : ℝ) * (2 - 1) * σ₀ ^ 2 / 2 = σ₀ ^ 2 by ring] at h
    exact h.mono fun ω hω ↦ by rw [hω]; dsimp only [M]; ring
  · intro heq
    have hgt : 1 < Real.exp (σ₀ ^ 2 * Θ) := Real.one_lt_exp_iff.mpr (mul_pos (sq_pos_of_ne_zero hσ₀)
      hΘ)
    have hmul : x ^ 2 * Real.exp (σ₀ ^ 2 * Θ) = x ^ 2 * 1 := by simpa [M] using heq
    exact hgt.ne' (mul_left_cancel₀ (pow_ne_zero 2 hx) hmul)
  · have hdt : HasDerivAt (fun r ↦ M r x) (σ₀ ^ 2 * (x ^ 2 * Real.exp (σ₀ ^ 2 * τ))) τ := by
      convert (((hasDerivAt_id' τ).const_mul (σ₀ ^ 2)).exp).const_mul (x ^ 2) using 1; ring
    have hd1 : deriv (M τ) = fun y ↦ 2 * y * Real.exp (σ₀ ^ 2 * τ) := funext fun y ↦ by
      change deriv (fun z ↦ z ^ 2 * Real.exp (σ₀ ^ 2 * τ)) y = _
      exact (((hasDerivAt_pow 2 y).mul_const _).congr_deriv (by simp)).deriv
    have hd2 : deriv (deriv (M τ)) x = 2 * Real.exp (σ₀ ^ 2 * τ) := by
      rw [hd1]
      exact ((((hasDerivAt_id' x).const_mul 2).mul_const _).congr_deriv (by simp)).deriv
    rw [hdt.deriv, itoGenerator_apply, hd2]
    have hpos : 0 < 2 * σ₀ ^ 2 * x ^ 2 * Real.exp (σ₀ ^ 2 * τ) :=
      mul_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ₀)) (sq_pos_of_ne_zero hx))
        (Real.exp_pos _)
    linarith

/-- Single backward step `\psi_{\mathrm{prev}}(x) = \mathbb{E}[\psi_{\mathrm{next}}(X_{t+\Theta})
\mid X_t = x] - \Theta(2 x \mu(t, x) + \sigma(t, x)^2)` (`ApplyBackwardEquation`, Appendix C,
lines 947–951). -/
def backwardCouplingStep (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ : ℝ) (μ σ : ℝ → ℝ → ℝ) (t : ℝ)
    (ψNext : ℝ → ℝ) (x : ℝ) : ℝ :=
  twoParamSemigroupOp Q t (t + Θ) ψNext x - Θ * (2 * x * μ t x + σ t x ^ 2)

/-- Function-level unfolding of `backwardCouplingStep`. -/
lemma backwardCouplingStep_def (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ : ℝ) (μ σ : ℝ → ℝ → ℝ) (t : ℝ)
    (ψNext : ℝ → ℝ) :
    backwardCouplingStep Q Θ μ σ t ψNext = fun x ↦
      twoParamSemigroupOp Q t (t + Θ) ψNext x - Θ * (2 * x * μ t x + σ t x ^ 2) := by rfl

/-- Pointwise evaluation of `backwardCouplingStep`. -/
@[simp, grind =]
lemma backwardCouplingStep_apply (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ : ℝ) (μ σ : ℝ → ℝ → ℝ) (t : ℝ)
    (ψNext : ℝ → ℝ) (x : ℝ) :
    backwardCouplingStep Q Θ μ σ t ψNext x =
      twoParamSemigroupOp Q t (t + Θ) ψNext x - Θ * (2 * x * μ t x + σ t x ^ 2) := by rfl

/-- Backward grid timestamp `t_n = T_F - n \Theta` generated by `GetCouplingFunction` (`L960`). -/
def backwardGridTime (TF Θ : ℝ) (n : ℕ) : ℝ := TF - (n : ℝ) * Θ

/-- Function-level unfolding of `backwardGridTime`. -/
lemma backwardGridTime_def (TF Θ : ℝ) :
    backwardGridTime TF Θ = fun n : ℕ ↦ TF - (n : ℝ) * Θ := by rfl

/-- Pointwise evaluation of `backwardGridTime`. -/
@[simp, grind =]
lemma backwardGridTime_apply (TF Θ : ℝ) (n : ℕ) :
    backwardGridTime TF Θ n = TF - (n : ℝ) * Θ := by rfl

/-- Recursive slice sequence `\Psi[n]` constructed by `GetCouplingFunction` (`L955–965`),
starting from `\psi_{T_F}` at `n = 0`. -/
def backwardCouplingSlice (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ TF : ℝ) (μ σ : ℝ → ℝ → ℝ)
    (ψTF : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => ψTF
  | n + 1 => backwardCouplingStep Q Θ μ σ (backwardGridTime TF Θ (n + 1))
      (backwardCouplingSlice Q Θ TF μ σ ψTF n)

/-- Base slice `backwardCouplingSlice ... 0 = \psi_{T_F}`. -/
@[simp, grind =]
lemma backwardCouplingSlice_zero (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ TF : ℝ) (μ σ : ℝ → ℝ → ℝ)
    (ψTF : ℝ → ℝ) : backwardCouplingSlice Q Θ TF μ σ ψTF 0 = ψTF := by rfl

/-- Inductive step for `backwardCouplingSlice`. -/
@[simp, grind =]
lemma backwardCouplingSlice_succ (Q : ℝ → ℝ → Kernel ℝ ℝ) (Θ TF : ℝ) (μ σ : ℝ → ℝ → ℝ)
    (ψTF : ℝ → ℝ) (n : ℕ) :
    backwardCouplingSlice Q Θ TF μ σ ψTF (n + 1) =
      backwardCouplingStep Q Θ μ σ (backwardGridTime TF Θ (n + 1))
        (backwardCouplingSlice Q Θ TF μ σ ψTF n) := by rfl

/-- **Soundness of `ApplyBackwardEquation` and `GetCouplingFunction`** (`alg:coupling-function`,
lines 947–965): any time-dependent coupling function matching `backwardCouplingSlice` at the
grid points `t_n = T_F - n \Theta` satisfies `HasVDVBackwardRelation` at every step `t_{n+1}`. -/
theorem alg_coupling_backward_invariant {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ TF : ℝ}
    {μ σ : ℝ → ℝ → ℝ} (ψTF : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (hgrid : ∀ n : ℕ, ψ (backwardGridTime TF Θ n) = backwardCouplingSlice Q Θ TF μ σ ψTF n)
    (n : ℕ) (x : ℝ) :
    HasVDVBackwardRelation Q Θ μ σ ψ (backwardGridTime TF Θ (n + 1)) x := by
  have hplus : backwardGridTime TF Θ (n + 1) + Θ = backwardGridTime TF Θ n := by
    simp only [backwardGridTime_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [hasVDVBackwardRelation_iff, horizonExpectation_apply, hplus, hgrid (n + 1), hgrid n,
    backwardCouplingSlice_succ, backwardCouplingStep_apply, hplus]

/-- **Repaired `GetTerminalCurve` (`k = 0 \dots m`, lines 934–943)**: running the full loop over
all `0 \le k \le m` (including `k = m`) wires `feynmanKac_repaired_moment_eq` and
`horizonMomentIntegral_condExp_eq` to `exists_weighted_l2_poly_projection` for every `k \le m`,
deduces `(p_0).coeff 0 = \Theta` on any nonzero measure `\nu`, and solves the upper-triangular
linear system via `polyLinearSystem_exists` to construct an exact degree-`2` terminal polynomial
`\psi_{T_F} \in Polynomial.degreeLE ℝ m`. -/
theorem alg_getTerminalCurve_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {μ σ : ℝ → ℝ → ℝ} (u : ℕ → ℝ → ℝ → ℝ → ℝ) {m : ℕ} (hm : 2 ≤ m)
    {TF Θ : ℝ≥0} (hΘ : 0 < (Θ : ℝ)) (X : ℝ≥0 → Ω → ℝ) (ν : Measure ℝ) (hν : ν ≠ 0)
    (hu₀ : ∀ s r x, u 0 s r x = 1)
    (hX_sm : StronglyMeasurable[ℱ TF] (X TF))
    (hXk_prod : ∀ k ≤ m, Integrable (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2 ^ k)
      ((volume.restrict (Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)))).prod P))
    (hu_sm : ∀ k ≤ m, StronglyMeasurable (fun p : ℝ × ℝ ↦ u k p.1 (TF : ℝ) p.2))
    (hDyn : ∀ k ≤ m, ∀ s ∈ Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)),
      SolvesSpaceTimeDynkinOn (fun r y ↦ μ ((TF : ℝ) + r) y)
        (fun r y ↦ σ ((TF : ℝ) + r) y) (shiftedFiltration ℱ TF) P (s - (TF : ℝ)).toNNReal
        (fun r ↦ X (TF + r)) (fun r y ↦ u k s ((TF : ℝ) + r) y))
    (hu_cont : ∀ k ≤ m, ∀ s ∈ Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)),
      ContinuousOn (Function.uncurry (u k s)) (Icc (TF : ℝ) s ×ˢ univ))
    (hu_cd : ∀ k ≤ m, ∀ s ∈ Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)),
      ∀ ⦃r⦄, r ∈ Ioo (TF : ℝ) s → ∀ x, ContDiffAt ℝ 2 (u k s r) x)
    (hu_diff : ∀ k ≤ m, ∀ s ∈ Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)),
      ∀ ⦃r⦄, r ∈ Ioo (TF : ℝ) s → ∀ x, DifferentiableAt ℝ (fun q ↦ u k s q x) r)
    (hu_pde : ∀ k ≤ m, ∀ s ∈ Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)),
      ∀ ⦃r⦄, r ∈ Ioo (TF : ℝ) s → ∀ x,
        deriv (fun q ↦ u k s q x) r + μ r x * deriv (u k s r) x +
          (1 / 2 : ℝ) * σ r x ^ 2 * deriv (deriv (u k s r)) x = 0)
    (hu_term : ∀ k ≤ m, ∀ s ∈ Ioc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)), ∀ x, u k s s x = x ^ k)
    (hmem : ∀ k ≤ m, ∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      MemLp (fun x ↦ q.eval x / x ^ k) 2 ν)
    (hMbar_mem : ∀ k ≤ m, MemLp
      (fun x ↦ horizonMomentIntegral (fun s y ↦ u k s (TF : ℝ) y) (TF : ℝ) (Θ : ℝ) x / x ^ k)
      2 ν)
    (hpos₁ : ∀ q ∈ Polynomial.degreeLE ℝ (1 : WithBot ℕ),
      (∀ r ∈ Polynomial.degreeLE ℝ (1 : WithBot ℕ),
        eLpNorm (fun x ↦ (q.eval x - horizonMomentIntegral
          (fun s y ↦ u 1 s (TF : ℝ) y) (TF : ℝ) (Θ : ℝ) x) / x ^ 1) 2 ν ≤
        eLpNorm (fun x ↦ (r.eval x - horizonMomentIntegral
          (fun s y ↦ u 1 s (TF : ℝ) y) (TF : ℝ) (Θ : ℝ) x) / x ^ 1) 2 ν) → 0 < q.coeff 1)
    (hpos₂ : ∀ q ∈ Polynomial.degreeLE ℝ (2 : WithBot ℕ),
      (∀ r ∈ Polynomial.degreeLE ℝ (2 : WithBot ℕ),
        eLpNorm (fun x ↦ (q.eval x - horizonMomentIntegral
          (fun s y ↦ u 2 s (TF : ℝ) y) (TF : ℝ) (Θ : ℝ) x) / x ^ 2) 2 ν ≤
        eLpNorm (fun x ↦ (r.eval x - horizonMomentIntegral
          (fun s y ↦ u 2 s (TF : ℝ) y) (TF : ℝ) (Θ : ℝ) x) / x ^ 2) 2 ν) → 0 < q.coeff 2) :
    let Mbar : ℕ → ℝ → ℝ :=
      fun k x ↦ horizonMomentIntegral (fun s y ↦ u k s (TF : ℝ) y) (TF : ℝ) (Θ : ℝ) x
    ∃ (p : ℕ → Polynomial ℝ) (ψTF : Polynomial ℝ),
      (∀ k ≤ m, p k ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ) ∧
        (∀ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
          eLpNorm (fun x ↦ ((p k).eval x - Mbar k x) / x ^ k) 2 ν ≤
            eLpNorm (fun x ↦ (q.eval x - Mbar k x) / x ^ k) 2 ν) ∧
        (fun ω ↦ Mbar k (X TF ω)) =ᵐ[P]
          P[fun ω' ↦ ∫ s in (TF : ℝ)..((TF : ℝ) + (Θ : ℝ)), X s.toNNReal ω' ^ k | ℱ TF]) ∧
      (p 0).coeff 0 = (Θ : ℝ) ∧ 0 < (p 1).coeff 1 ∧ 0 < (p 2).coeff 2 ∧
      ψTF ∈ Polynomial.degreeLE ℝ (m : WithBot ℕ) ∧ ψTF.natDegree = 2 ∧
      momentMatrix (fun _ l k ↦ (p k).coeff l / (Θ : ℝ)) (TF : ℝ) (Θ : ℝ) m *ᵥ
        polyCoeffVec m ψTF = polyRhsVec (Θ : ℝ) m := by
  intro Mbar
  classical
  have hMbar_ce : ∀ k ≤ m, (fun ω ↦ Mbar k (X TF ω)) =ᵐ[P]
      P[fun ω' ↦ ∫ s in (TF : ℝ)..((TF : ℝ) + (Θ : ℝ)), X s.toNNReal ω' ^ k | ℱ TF] :=
    fun k hk ↦ horizonMomentIntegral_condExp_eq (u k) k hΘ X hX_sm (hXk_prod k hk)
      (hu_sm k hk) (hDyn k hk) (hu_cont k hk) (hu_cd k hk) (hu_diff k hk) (hu_pde k hk)
      (hu_term k hk)
  have hex : ∀ k ≤ m, ∃ q ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      ∀ r ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
        eLpNorm (fun x ↦ (q.eval x - Mbar k x) / x ^ k) 2 ν ≤
          eLpNorm (fun x ↦ (r.eval x - Mbar k x) / x ^ k) 2 ν := fun k hk ↦ by
    obtain ⟨q, hqm, hmin, _⟩ := exists_weighted_l2_poly_projection ν k (hmem k hk) (hMbar_mem k hk)
    exact ⟨q, hqm, hmin⟩
  let p : ℕ → Polynomial ℝ := fun k ↦ if hk : k ≤ m then Classical.choose (hex k hk) else 0
  have hp_mem : ∀ k ≤ m, p k ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ) := fun k hk ↦ by
    simp only [p, hk, ↓reduceDIte]
    exact (Classical.choose_spec (hex k hk)).1
  have hp_min : ∀ k ≤ m, ∀ r ∈ Polynomial.degreeLE ℝ (k : WithBot ℕ),
      eLpNorm (fun x ↦ ((p k).eval x - Mbar k x) / x ^ k) 2 ν ≤
        eLpNorm (fun x ↦ (r.eval x - Mbar k x) / x ^ k) 2 ν := fun k hk ↦ by
    simp only [p, hk, ↓reduceDIte]
    exact (Classical.choose_spec (hex k hk)).2
  have hp₀ : (p 0).coeff 0 = (Θ : ℝ) := by
    have hMbar0 : ∀ x, Mbar 0 x = (Θ : ℝ) := fun x ↦ by
      simp [Mbar, horizonMomentIntegral_apply, hu₀]
    have hp0_C : p 0 = Polynomial.C ((p 0).coeff 0) :=
      Polynomial.degree_le_zero_iff.mp (Polynomial.mem_degreeLE.mp (hp_mem 0 (Nat.zero_le m)))
    have hmin0 := hp_min 0 (Nat.zero_le m) (Polynomial.C (Θ : ℝ))
      (Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le)
    have hzero : eLpNorm (fun x ↦ ((Polynomial.C (Θ : ℝ)).eval x - Mbar 0 x) / x ^ 0) 2 ν = 0 := by
      simp [hMbar0]
    rw [hzero, le_zero_iff] at hmin0
    have hconst : (fun x ↦ ((p 0).eval x - Mbar 0 x) / x ^ 0) =
        fun _ ↦ (p 0).coeff 0 - (Θ : ℝ) := by
      ext x
      conv_lhs => rw [hp0_C, Polynomial.eval_C]
      rw [hMbar0, pow_zero, div_one]
    rw [hconst] at hmin0
    have hae := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hmin0
    have _ : (ae ν).NeBot := ae_neBot.mpr hν
    obtain ⟨_, hx⟩ := hae.exists
    exact sub_eq_zero.mp hx
  have hp₁ : 0 < (p 1).coeff 1 := hpos₁ (p 1) (hp_mem 1 (by omega)) (hp_min 1 (by omega))
  have hp₂ : 0 < (p 2).coeff 2 := hpos₂ (p 2) (hp_mem 2 hm) (hp_min 2 hm)
  let b : ℝ → ℕ → ℕ → ℝ := fun _ l k ↦ (p k).coeff l / (Θ : ℝ)
  have hb_cont : ∀ l k : ℕ, l ≤ k → k ≤ 2 →
      ContinuousOn (fun u ↦ b u l k) (Icc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ))) :=
    fun _ _ _ _ ↦ continuousOn_const
  have hb00 : ∀ u ∈ Icc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)), b u 0 0 = 1 :=
    fun _ _ ↦ by simp [b, hp₀, hΘ.ne']
  have hb11 : ∀ u ∈ Icc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)), 0 < b u 1 1 :=
    fun _ _ ↦ div_pos hp₁ hΘ
  have hb22 : ∀ u ∈ Icc (TF : ℝ) ((TF : ℝ) + (Θ : ℝ)), 0 < b u 2 2 :=
    fun _ _ ↦ div_pos hp₂ hΘ
  obtain ⟨_, _, hdeg, hmem_m, hsys, _⟩ := polyLinearSystem_exists hm hΘ hb_cont hb00 hb11 hb22
  exact ⟨p, _, fun k hk ↦ ⟨hp_mem k hk, hp_min k hk, hMbar_ce k hk⟩,
    hp₀, hp₁, hp₂, hmem_m, hdeg, hsys⟩

/-- **Compiling `README.md#formalization-notes` counterexample for printed `alg:coupling-function`
(`L936`)**:
truncating the `GetTerminalCurve` loop at `k \le m - 1` omits `k = m`; for `m = 2` on GBM
(`\bar{M}^0(x) = \Theta`, `\bar{M}^1(x) = \Theta x`), no `(a_0, a_1)` solves
`a_0 \bar{M}^0(x) + a_1 \bar{M}^1(x) = \Theta x^2`. -/
theorem erratum_alg_getTerminalCurve_loop_bound {Θ : ℝ} (hΘ : 0 < Θ) :
    ¬ ∃ a₀ a₁ : ℝ, ∀ x : ℝ, a₀ * Θ + a₁ * (Θ * x) = Θ * x ^ 2 := by
  rintro ⟨a₀, a₁, h⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  nlinarith

end BackwardFeynmanKacAndAlgorithm


end Papers.arxiv_2608_01479

end
