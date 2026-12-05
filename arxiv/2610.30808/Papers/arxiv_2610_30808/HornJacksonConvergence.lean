module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30808.Defs
public import Papers.arxiv_2610_30808.BarrierConfinement

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Horn–Jackson Entropy Dissipation, Global Convergence, and Class Stability

Entropy dissipation identities, exponential parameterization of positive equilibria, uniqueness
within positive stoichiometric compatibility classes, bounded-speed cluster-point descent, the
main global convergence theorem (Theorem 1.1 / Theorem 3.21), and Lyapunov/global asymptotic
stability within the positive stoichiometric compatibility class (Corollary 3.23).

## Main declarations

* `Papers.arxiv_2610_30808.logRatio`: logarithmic concentration ratio `L_y(x)` relative to
  `xStar`.
* `Papers.arxiv_2610_30808.hornJacksonEntropy`: Horn–Jackson pseudo-Helmholtz Lyapunov function
  `V(x)`.
* `Papers.arxiv_2610_30808.entropyDissipation`: directional derivative `D(x) = ∇V(x) · f(x)`.
* `Papers.arxiv_2610_30808.hornJacksonEntropy_nonneg`,
  `Papers.arxiv_2610_30808.hasDerivAt_hornJacksonEntropy_comp`,
  `Papers.arxiv_2610_30808.continuousOn_entropyDissipation`: nonnegativity, trajectory
  derivative, and continuity of `V` and `D` on `ℝ_{>0}^d`.
* `Papers.arxiv_2610_30808.two_mul_entropyDissipation_eq`,
  `Papers.arxiv_2610_30808.entropyDissipation_nonpos`,
  `Papers.arxiv_2610_30808.entropyDissipation_eq_zero_iff_logRatio_eq`: detailed-balance
  dissipation sum-of-nonpositive-terms identity and zero-dissipation characterization.
* `Papers.arxiv_2610_30808.stoichOrth`, `Papers.arxiv_2610_30808.expParam`,
  `Papers.arxiv_2610_30808.positive_equilibria_eq_zero_dissipation`,
  `Papers.arxiv_2610_30808.positive_equilibria_eq_expParam_orth`,
  `Papers.arxiv_2610_30808.expParam_invOn_positive_equilibria`,
  `Papers.arxiv_2610_30808.expParam_bijOn_positive_equilibria`: exponential parameterization of
  positive equilibria by the orthogonal complement `S^⊥` of the stoichiometric subspace.
* `Papers.arxiv_2610_30808.unique_positive_equilibrium_in_class`: uniqueness of positive
  equilibria inside each positive stoichiometric compatibility class.
* `Papers.arxiv_2610_30808.entropyDissipation_eq_zero_of_clusterPoint`: bounded-speed descent
  showing every cluster point in a compact positive invariant set has zero entropy dissipation.
* `Papers.arxiv_2610_30808.db_unique_equilibrium_attracts`: main global convergence theorem for
  detailed balanced mass-action systems for all `d : ℕ` (Theorem 1.1 / Theorem 3.21).
* `Papers.arxiv_2610_30808.equilibrium_strict_global_min_on_class`,
  `Papers.arxiv_2610_30808.equilibrium_lyapunov_stable_on_class`,
  `Papers.arxiv_2610_30808.equilibrium_globally_asymptotically_stable_on_class`: strict global
  minimality of `V`, Lyapunov stability, and global asymptotic stability within the compatibility
  class (Corollary 3.23).

## Source correspondence

* Section 3.2, Equation (3.7), Equation (3.8), Lemma 3.16, Lemma 3.17, Lemma 3.18, Lemma 3.19,
  Lemma 3.20 (`main.tex:418-489`).
* Section 3.3, Theorem 3.21 (Theorem 1.1), Remark 3.22, Corollary 3.23 (`main.tex:490-510`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset
open scoped Topology

public section

/-- Logarithmic concentration ratio `L_y(x) = ∑ i, y_i (ln x_i - ln x^*_i)`. -/
@[expose] noncomputable def logRatio {d : ℕ} (xStar x : Fin d → ℝ) (y : Fin d → ℕ) : ℝ :=
  ∑ i : Fin d, (y i : ℝ) * (Real.log (x i) - Real.log (xStar i))

lemma logRatio_def {d : ℕ} (xStar x : Fin d → ℝ) (y : Fin d → ℕ) :
    logRatio xStar x y = ∑ i : Fin d, (y i : ℝ) * (Real.log (x i) - Real.log (xStar i)) := rfl

/-- Monomial identity `x^y = (x^*)^y * exp(L_y(x))` on `ℝ_{>0}^d`. -/
lemma xPow_eq_xPow_mul_exp_logRatio {d : ℕ} {xStar x : Fin d → ℝ}
    (hxStar : InOpenOrthant xStar) (hx : InOpenOrthant x) (y : Fin d → ℕ) :
    xPow x y = xPow xStar y * Real.exp (logRatio xStar x y) := by
  rw [logRatio_def, Real.exp_sum, xPow_def, xPow_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (hx i), Real.exp_log (hxStar i),
    ← mul_pow, mul_div_cancel₀ _ (hxStar i).ne']

/-- Difference of logarithmic ratios across a reaction `e` equals
`reactionVec e · (ln x - ln x^*)`. -/
lemma logRatio_target_sub_source {d : ℕ} {N : CRN d} (xStar x : Fin d → ℝ) (e : RxnIdx N) :
    logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e) =
      dotProduct (reactionVec e) (fun i ↦ Real.log (x i) - Real.log (xStar i)) := by
  simp [logRatio_def, dotProduct, reactionVec_apply, sub_mul, Finset.sum_sub_distrib]

/-- Horn–Jackson pseudo-Helmholtz Lyapunov function
`V(x) = ∑ i, (x_i (ln x_i - ln x^*_i) - x_i + x^*_i)`. -/
@[expose] noncomputable def hornJacksonEntropy {d : ℕ} (xStar x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i * (Real.log (x i) - Real.log (xStar i)) - x i + xStar i)

lemma hornJacksonEntropy_def {d : ℕ} (xStar x : Fin d → ℝ) :
    hornJacksonEntropy xStar x =
      ∑ i : Fin d, (x i * (Real.log (x i) - Real.log (xStar i)) - x i + xStar i) := rfl

/-- Entropy dissipation `D(x) = ∑ i, (ln x_i - ln x^*_i) f_i(x)`. -/
@[expose] noncomputable def entropyDissipation {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ)
    (xStar x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (Real.log (x i) - Real.log (xStar i)) * rateField N κ x i

lemma entropyDissipation_def {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (xStar x : Fin d → ℝ) :
    entropyDissipation N κ xStar x =
      ∑ i : Fin d, (Real.log (x i) - Real.log (xStar i)) * rateField N κ x i := rfl

/-- Nonnegativity of the Horn–Jackson entropy `V(x) ≥ 0` on `ℝ_{>0}^d` (Lemma 3.16(a)). -/
theorem hornJacksonEntropy_nonneg {d : ℕ} {xStar x : Fin d → ℝ}
    (hxStar : InOpenOrthant xStar) (hx : InOpenOrthant x) :
    0 ≤ hornJacksonEntropy xStar x := by
  rw [hornJacksonEntropy_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have ha : 0 < x i := hx i
  have hb : 0 < xStar i := hxStar i
  have hlog : Real.log (xStar i) - Real.log (x i) ≤ xStar i / x i - 1 := by
    rw [← Real.log_div hb.ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hmul : x i * (Real.log (xStar i) - Real.log (x i)) ≤ x i * (xStar i / x i - 1) :=
    mul_le_mul_of_nonneg_left hlog ha.le
  have hcancel : x i * (xStar i / x i - 1) = xStar i - x i := by
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
  linarith

/-- Derivative of `s ↦ V(x(s))` along a differentiable trajectory in `ℝ_{>0}^d` equals
`D(x(t))` (Lemma 3.16(b)). -/
theorem hasDerivAt_hornJacksonEntropy_comp {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {xStar : Fin d → ℝ} {x : ℝ → Fin d → ℝ} {t : ℝ}
    (hx : HasDerivAt x (rateField N κ (x t)) t) (hpos : InOpenOrthant (x t)) :
    HasDerivAt (fun s ↦ hornJacksonEntropy xStar (x s))
      (entropyDissipation N κ xStar (x t)) t := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun s ↦ x s i * (Real.log (x s i) - Real.log (xStar i)) - x s i + xStar i)
        ((Real.log (x t i) - Real.log (xStar i)) * rateField N κ (x t) i) t := by
    intro i _
    have hxi : HasDerivAt (fun s ↦ x s i) (rateField N κ (x t) i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        hx
    have hlogi : HasDerivAt (fun s ↦ Real.log (x s i) - Real.log (xStar i))
        ((x t i)⁻¹ * rateField N κ (x t) i) t := by
      simpa using ((Real.hasDerivAt_log (hpos i).ne').comp t hxi).sub_const (Real.log (xStar i))
    have hprod := hxi.mul hlogi
    have hsub := (hprod.sub hxi).add_const (xStar i)
    convert hsub using 1
    have hinv : x t i * ((x t i)⁻¹ * rateField N κ (x t) i) = rateField N κ (x t) i :=
      mul_inv_cancel_left₀ (hpos i).ne' _
    linarith
  have hsum_fn : (fun s ↦ hornJacksonEntropy xStar (x s)) =
      ∑ i ∈ (Finset.univ : Finset (Fin d)),
        fun s ↦ x s i * (Real.log (x s i) - Real.log (xStar i)) - x s i + xStar i := by
    ext s
    simp [hornJacksonEntropy_def]
  rw [hsum_fn]
  exact HasDerivAt.sum hcoord

/-- Continuity of the entropy dissipation `D` on `ℝ_{>0}^d` (Lemma 3.16(c)). -/
theorem continuousOn_entropyDissipation {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ)
    (xStar : Fin d → ℝ) :
    ContinuousOn (entropyDissipation N κ xStar) {x | InOpenOrthant x} := by
  have hrate : Continuous (rateField N κ) := by
    rw [continuous_pi_iff]
    intro i
    simp only [rateField_apply, xPow_def]
    fun_prop
  have heq : entropyDissipation N κ xStar =
      fun x ↦ ∑ i ∈ (Finset.univ : Finset (Fin d)),
        (Real.log (x i) - Real.log (xStar i)) * rateField N κ x i := rfl
  rw [heq]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ContinuousOn.add (ContinuousOn.mul ?_ ((continuous_apply i).comp hrate).continuousOn) ih
    exact ((continuous_apply i).continuousOn.log fun x hx ↦ (hx i).ne').sub continuousOn_const

private lemma mul_exp_sub_exp_nonpos (a b : ℝ) :
    (b - a) * (Real.exp a - Real.exp b) ≤ 0 := by
  rcases le_total a b with hab | hba
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))

/-- Detailed-balance dissipation identity (Equation (3.8) / Lemma 3.17). -/
theorem two_mul_entropyDissipation_eq {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {xStar x : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) (hx : InOpenOrthant x) :
    2 * entropyDissipation N κ xStar x =
      ∑ e : RxnIdx N, dbFlux κ xStar e *
        (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e)) *
        (Real.exp (logRatio xStar x (sourceComplex e)) -
          Real.exp (logRatio xStar x (targetComplex e))) := by
  let G : RxnIdx N → ℝ := fun e ↦
    κ e * xPow x (sourceComplex e) *
      (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e))
  have hD : entropyDissipation N κ xStar x = ∑ e : RxnIdx N, G e := by
    rw [entropyDissipation_def]
    simp_rw [rateField_apply, ← reactionVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change ∑ i : Fin d,
        (Real.log (x i) - Real.log (xStar i)) *
          (κ e * xPow x (sourceComplex e) * reactionVec e i) =
      κ e * xPow x (sourceComplex e) *
        (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e))
    rw [logRatio_target_sub_source, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hG_eq : ∀ e : RxnIdx N,
      G e = dbFlux κ xStar e * Real.exp (logRatio xStar x (sourceComplex e)) *
        (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e)) := by
    intro e
    change κ e * xPow x (sourceComplex e) *
        (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e)) = _
    rw [xPow_eq_xPow_mul_exp_logRatio hDB.pos hx (sourceComplex e), ← mul_assoc, dbFlux_def]
  have hG_opp : ∀ e : RxnIdx N,
      G (oppRxn hDB.rev e) = dbFlux κ xStar e * Real.exp (logRatio xStar x (targetComplex e)) *
        (logRatio xStar x (sourceComplex e) - logRatio xStar x (targetComplex e)) := by
    intro e
    rw [hG_eq, hDB.dbFlux_oppRxn e]
    rfl
  have hsum_opp : ∑ e : RxnIdx N, G (oppRxn hDB.rev e) = ∑ e : RxnIdx N, G e :=
    Fintype.sum_bijective (oppRxn hDB.rev)
      (Function.Involutive.bijective (oppRxn_involutive hDB.rev)) _ _ fun _ ↦ rfl
  calc 2 * entropyDissipation N κ xStar x
    _ = entropyDissipation N κ xStar x + entropyDissipation N κ xStar x := two_mul _
    _ = (∑ e : RxnIdx N, G e) + ∑ e : RxnIdx N, G (oppRxn hDB.rev e) := by
      rw [hD, hsum_opp]
    _ = ∑ e : RxnIdx N, (G e + G (oppRxn hDB.rev e)) := by rw [← Finset.sum_add_distrib]
    _ = ∑ e : RxnIdx N, dbFlux κ xStar e *
          (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e)) *
          (Real.exp (logRatio xStar x (sourceComplex e)) -
            Real.exp (logRatio xStar x (targetComplex e))) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hG_eq e, hG_opp e]
      ring

/-- Nonpositivity of entropy dissipation `D(x) ≤ 0` on `ℝ_{>0}^d` (Lemma 3.17). -/
theorem entropyDissipation_nonpos {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar x : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) (hx : InOpenOrthant x) :
    entropyDissipation N κ xStar x ≤ 0 := by
  have htwo : 2 * entropyDissipation N κ xStar x ≤ 0 := by
    rw [two_mul_entropyDissipation_eq hDB hx]
    refine Finset.sum_nonpos fun e _ ↦ ?_
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (hDB.dbFlux_pos hκ e).le (mul_exp_sub_exp_nonpos _ _)
  linarith

/-- Zero dissipation holds on `ℝ_{>0}^d` iff `L_{s(e)}(x) = L_{t(e)}(x)` for every reaction
(Lemma 3.17). -/
theorem entropyDissipation_eq_zero_iff_logRatio_eq {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar x : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) (hx : InOpenOrthant x) :
    entropyDissipation N κ xStar x = 0 ↔
      ∀ e : RxnIdx N, logRatio xStar x (sourceComplex e) = logRatio xStar x (targetComplex e) := by
  have hnonpos : ∀ e ∈ (Finset.univ : Finset (RxnIdx N)),
      dbFlux κ xStar e *
        (logRatio xStar x (targetComplex e) - logRatio xStar x (sourceComplex e)) *
        (Real.exp (logRatio xStar x (sourceComplex e)) -
          Real.exp (logRatio xStar x (targetComplex e))) ≤ 0 := by
    intro e _
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (hDB.dbFlux_pos hκ e).le (mul_exp_sub_exp_nonpos _ _)
  have hiff2 : entropyDissipation N κ xStar x = 0 ↔ 2 * entropyDissipation N κ xStar x = 0 := by
    constructor <;> intro h <;> linarith
  rw [hiff2, two_mul_entropyDissipation_eq hDB hx,
    Finset.sum_eq_zero_iff_of_nonpos hnonpos]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · have he := h e (Finset.mem_univ e)
    rw [mul_assoc, mul_eq_zero] at he
    rcases he with hflux | hprod
    · exact absurd hflux (hDB.dbFlux_pos hκ e).ne'
    · rw [mul_eq_zero] at hprod
      rcases hprod with hsub | hexp
      · exact (sub_eq_zero.mp hsub).symm
      · exact Real.exp_injective (sub_eq_zero.mp hexp)
  · rw [h e, sub_self, mul_zero, zero_mul]

/-- Orthogonal complement `S^⊥` of the span of reaction vectors in `ℝ^d` with respect to
the Euclidean dot product. -/
def stoichOrth {d : ℕ} (N : CRN d) : Submodule ℝ (Fin d → ℝ) where
  carrier := {u | ∀ v ∈ Submodule.span ℝ (Set.range (reactionVec (N := N))), dotProduct v u = 0}
  zero_mem' _ _ := by simp
  add_mem' {_ _} hu₁ hu₂ v hv := by simp [dotProduct_add, hu₁ v hv, hu₂ v hv]
  smul_mem' _ {_} hu v hv := by simp [dotProduct_smul, hu v hv]

lemma mem_stoichOrth_iff {d : ℕ} {N : CRN d} {u : Fin d → ℝ} :
    u ∈ stoichOrth N ↔
      ∀ v ∈ Submodule.span ℝ (Set.range (reactionVec (N := N))), dotProduct v u = 0 := Iff.rfl

/-- Membership in `S^⊥` is equivalent to orthogonality to every reaction vector `t(e) - s(e)`. -/
lemma mem_stoichOrth_iff_forall_rxn {d : ℕ} {N : CRN d} {u : Fin d → ℝ} :
    u ∈ stoichOrth N ↔ ∀ e : RxnIdx N, dotProduct (reactionVec e) u = 0 := by
  refine ⟨fun hu e ↦ hu _ (Submodule.subset_span ⟨e, rfl⟩), fun hu v hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨e, rfl⟩ := hw
    exact hu e
  | zero => simp
  | add w₁ w₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul c w _ ih => simp [ih]

/-- Exponential parameterization `Φ(u) = (x^*_i exp(u_i))_{i=1}^d` around `xStar`. -/
@[expose] noncomputable def expParam {d : ℕ} (xStar u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ xStar i * Real.exp (u i)

lemma expParam_def {d : ℕ} (xStar u : Fin d → ℝ) :
    expParam xStar u = fun i ↦ xStar i * Real.exp (u i) := rfl

@[simp]
lemma expParam_apply {d : ℕ} (xStar u : Fin d → ℝ) (i : Fin d) :
    expParam xStar u i = xStar i * Real.exp (u i) := rfl

lemma expParam_pos {d : ℕ} {xStar : Fin d → ℝ} (hxStar : InOpenOrthant xStar)
    (u : Fin d → ℝ) :
    InOpenOrthant (expParam xStar u) :=
  fun i ↦ mul_pos (hxStar i) (Real.exp_pos (u i))

lemma log_expParam_sub {d : ℕ} {xStar : Fin d → ℝ} (hxStar : InOpenOrthant xStar)
    (u : Fin d → ℝ) (i : Fin d) :
    Real.log (expParam xStar u i) - Real.log (xStar i) = u i := by
  simp [Real.log_mul (hxStar i).ne' (Real.exp_ne_zero _), Real.log_exp]

lemma expParam_log_sub {d : ℕ} {xStar x : Fin d → ℝ}
    (hxStar : InOpenOrthant xStar) (hx : InOpenOrthant x) :
    expParam xStar (fun i ↦ Real.log (x i) - Real.log (xStar i)) = x := by
  ext i
  simp [Real.exp_sub, Real.exp_log (hx i), Real.exp_log (hxStar i),
    mul_div_cancel₀ _ (hxStar i).ne']

private lemma rateField_eq_zero_of_forall_logRatio_eq {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {xStar x : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) (hx : InOpenOrthant x)
    (hlog : ∀ e : RxnIdx N,
      logRatio xStar x (sourceComplex e) = logRatio xStar x (targetComplex e)) :
    rateField N κ x = 0 := by
  have hflux : ∀ e : RxnIdx N,
      κ e * xPow x (sourceComplex e) = κ (oppRxn hDB.rev e) * xPow x (targetComplex e) := by
    intro e
    rw [xPow_eq_xPow_mul_exp_logRatio hDB.pos hx (sourceComplex e),
      xPow_eq_xPow_mul_exp_logRatio hDB.pos hx (targetComplex e),
      ← mul_assoc, ← mul_assoc, hDB.eq e, hlog e]
  have hsum_opp : rateField N κ x =
      ∑ e : RxnIdx N, (κ (oppRxn hDB.rev e) * xPow x (targetComplex e)) • (-reactionVec e) := by
    rw [rateField_def]
    refine Fintype.sum_bijective (oppRxn hDB.rev)
      (Function.Involutive.bijective (oppRxn_involutive hDB.rev)) _ _ fun e ↦ ?_
    rw [reactionVec_oppRxn, neg_neg]
    rfl
  have htwo : (2 : ℝ) • rateField N κ x = 0 := by
    calc (2 : ℝ) • rateField N κ x
      _ = rateField N κ x + rateField N κ x := two_smul ℝ _
      _ = (∑ e : RxnIdx N, (κ e * xPow x (sourceComplex e)) • reactionVec e) +
            ∑ e : RxnIdx N,
              (κ (oppRxn hDB.rev e) * xPow x (targetComplex e)) • (-reactionVec e) := by
        nth_rw 1 [rateField_def]
        rw [hsum_opp]
      _ = ∑ e : RxnIdx N,
            ((κ e * xPow x (sourceComplex e)) • reactionVec e +
              (κ (oppRxn hDB.rev e) * xPow x (targetComplex e)) • (-reactionVec e)) := by
        rw [← Finset.sum_add_distrib]
      _ = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [hflux e, smul_neg, add_neg_cancel]
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Positive equilibria coincide with positive zeros of entropy dissipation (Lemma 3.18). -/
theorem positive_equilibria_eq_zero_dissipation {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) :
    {x | InOpenOrthant x ∧ rateField N κ x = 0} =
      {x | InOpenOrthant x ∧ entropyDissipation N κ xStar x = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hx
  refine ⟨fun hf ↦ ?_, fun hD ↦ ?_⟩
  · rw [entropyDissipation_def]
    simp only [congrFun hf, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · exact rateField_eq_zero_of_forall_logRatio_eq hDB hx
      ((entropyDissipation_eq_zero_iff_logRatio_eq hκ hDB hx).mp hD)

/-- Positive equilibria are parameterized by `expParam xStar` on `stoichOrth N` (Lemma 3.18). -/
theorem positive_equilibria_eq_expParam_orth {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) :
    {x | InOpenOrthant x ∧ rateField N κ x = 0} =
      expParam xStar '' (stoichOrth N : Set (Fin d → ℝ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨hx, hf⟩
    have hD : entropyDissipation N κ xStar x = 0 := by
      rw [entropyDissipation_def]
      simp only [congrFun hf, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hlog := (entropyDissipation_eq_zero_iff_logRatio_eq hκ hDB hx).mp hD
    refine ⟨fun i ↦ Real.log (x i) - Real.log (xStar i), ?_, expParam_log_sub hDB.pos hx⟩
    rw [mem_stoichOrth_iff_forall_rxn]
    intro e
    rw [← logRatio_target_sub_source, sub_eq_zero]
    exact (hlog e).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨expParam_pos hDB.pos u, rateField_eq_zero_of_forall_logRatio_eq hDB
      (expParam_pos hDB.pos u) fun e ↦ ?_⟩
    symm
    rw [← sub_eq_zero, logRatio_target_sub_source]
    have hfun : (fun i ↦ Real.log (expParam xStar u i) - Real.log (xStar i)) = u :=
      funext (log_expParam_sub hDB.pos u)
    rw [hfun]
    exact (mem_stoichOrth_iff_forall_rxn.mp hu) e

/-- Two-sided inverse relation between `expParam xStar` and `x ↦ ln x - ln x^*` on `S^⊥` and the
positive equilibria (Lemma 3.18). -/
theorem expParam_invOn_positive_equilibria {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) :
    Set.InvOn (fun x i ↦ Real.log (x i) - Real.log (xStar i)) (expParam xStar)
      (stoichOrth N : Set (Fin d → ℝ)) {x | InOpenOrthant x ∧ rateField N κ x = 0} :=
  ⟨fun u _ ↦ funext (log_expParam_sub hDB.pos u), fun _ hx ↦ expParam_log_sub hDB.pos hx.1⟩

/-- Bijectivity of `expParam xStar : S^⊥ → {x ∈ ℝ_{>0}^d : f(x) = 0}` (Lemma 3.18). -/
theorem expParam_bijOn_positive_equilibria {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) :
    Set.BijOn (expParam xStar) (stoichOrth N : Set (Fin d → ℝ))
      {x | InOpenOrthant x ∧ rateField N κ x = 0} := by
  refine (expParam_invOn_positive_equilibria hDB).bijOn ?_ ?_
  · rw [positive_equilibria_eq_expParam_orth hκ hDB]
    exact Set.mapsTo_image _ _
  · intro x hx
    rw [positive_equilibria_eq_expParam_orth hκ hDB] at hx
    rcases hx with ⟨u, hu, rfl⟩
    have hfun : (fun i ↦ Real.log (expParam xStar u i) - Real.log (xStar i)) = u :=
      funext (log_expParam_sub hDB.pos u)
    dsimp only
    rwa [hfun]

/-- Uniqueness of positive equilibria in each stoichiometric compatibility class (Lemma 3.19). -/
theorem unique_positive_equilibrium_in_class {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar a b : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) (ha : InOpenOrthant a) (hb : InOpenOrthant b)
    (hfa : rateField N κ a = 0) (hfb : rateField N κ b = 0)
    (hclass : a - b ∈ Submodule.span ℝ (Set.range (reactionVec (N := N)))) :
    a = b := by
  have ha_mem : a ∈ expParam xStar '' (stoichOrth N : Set (Fin d → ℝ)) := by
    rw [← positive_equilibria_eq_expParam_orth hκ hDB]
    exact ⟨ha, hfa⟩
  have hb_mem : b ∈ expParam xStar '' (stoichOrth N : Set (Fin d → ℝ)) := by
    rw [← positive_equilibria_eq_expParam_orth hκ hDB]
    exact ⟨hb, hfb⟩
  obtain ⟨u, hu, rfl⟩ := ha_mem
  obtain ⟨v, hv, rfl⟩ := hb_mem
  have huv : u - v ∈ stoichOrth N := (stoichOrth N).sub_mem hu hv
  have horth : dotProduct (expParam xStar u - expParam xStar v) (u - v) = 0 :=
    huv (expParam xStar u - expParam xStar v) hclass
  have hsum : ∑ i : Fin d, xStar i * (u i - v i) * (Real.exp (u i) - Real.exp (v i)) = 0 := by
    convert horth using 1
    simp only [dotProduct, Pi.sub_apply, expParam_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ xStar i * (u i - v i) * (Real.exp (u i) - Real.exp (v i)) := by
    intro i _
    rw [mul_assoc]
    refine mul_nonneg (hDB.pos i).le ?_
    rcases le_total (u i) (v i) with huv_le | hvu_le
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv_le)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr huv_le))
    · exact mul_nonneg (sub_nonneg.mpr hvu_le) (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu_le))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  have huv_eq : u = v := by
    ext i
    have hi := hzero i (Finset.mem_univ i)
    rw [mul_assoc, mul_eq_zero] at hi
    rcases hi with hxs | hprod
    · exact absurd hxs (hDB.pos i).ne'
    · rw [mul_eq_zero] at hprod
      rcases hprod with hsub | hexp
      · exact sub_eq_zero.mp hsub
      · exact Real.exp_injective (sub_eq_zero.mp hexp)
  rw [huv_eq]

/-- Bounded-speed descent argument: any cluster point in a compact positive invariant set has
zero entropy dissipation (Lemma 3.20). -/
theorem entropyDissipation_eq_zero_of_clusterPoint {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) {x : ℝ → Fin d → ℝ}
    (hx_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (rateField N κ (x t)) t)
    {K : Set (Fin d → ℝ)} (_hK : IsCompact K) (hK_pos : K ⊆ {w | InOpenOrthant w})
    (hxK : ∀ t ≥ 0, x t ∈ K) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ w ∈ K, ‖rateField N κ w‖ ≤ B)
    {z : Fin d → ℝ} (hzK : z ∈ K)
    (hcluster : ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ x (t n)) Filter.atTop (𝓝 z)) :
    entropyDissipation N κ xStar z = 0 := by
  by_contra hDz_ne
  have hz_pos : InOpenOrthant z := hK_pos hzK
  have hDz_lt : entropyDissipation N κ xStar z < 0 :=
    lt_of_le_of_ne (entropyDissipation_nonpos hκ hDB hz_pos) hDz_ne
  let W : ℝ → ℝ := fun t ↦ hornJacksonEntropy xStar (x t)
  have hW_nonneg : ∀ t ≥ 0, 0 ≤ W t := fun t ht ↦
    hornJacksonEntropy_nonneg hDB.pos (hK_pos (hxK t ht))
  have hW_deriv : ∀ t ≥ 0, HasDerivAt W (entropyDissipation N κ xStar (x t)) t := fun t ht ↦
    hasDerivAt_hornJacksonEntropy_comp (hx_deriv t ht) (hK_pos (hxK t ht))
  have hW_antitone : AntitoneOn W (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hW_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hW_deriv t ht0).deriv]
      exact entropyDissipation_nonpos hκ hDB (hK_pos (hxK t ht0))
  let η : ℝ := -entropyDissipation N κ xStar z / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hOpen : IsOpen {w : Fin d → ℝ | InOpenOrthant w} := by
    have heq : {w : Fin d → ℝ | InOpenOrthant w} = ⋂ i : Fin d, {w | 0 < w i} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hContAt : ContinuousAt (entropyDissipation N κ xStar) z :=
    (continuousOn_entropyDissipation N κ xStar).continuousAt (hOpen.mem_nhds hz_pos)
  have hnhds : {w | InOpenOrthant w} ∩ {w | entropyDissipation N κ xStar w < -η} ∈ 𝓝 z :=
    Filter.inter_mem (hOpen.mem_nhds hz_pos)
      (hContAt.eventually (gt_mem_nhds (by dsimp [η]; linarith)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := r / (2 * B)
  have hδ : 0 < δ := div_pos hr (by linarith)
  have hBδ : B * δ = r / 2 := by
    dsimp [δ]
    field_simp [hB.ne']
  let S : Set ℝ := W '' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨W 0, 0, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hW_nonneg t ht⟩
  let c : ℝ := sInf S
  obtain ⟨_, ⟨T, hT, rfl⟩, hWT⟩ :=
    exists_lt_of_csInf_lt hS_ne (by linarith [mul_pos hη hδ] : c < c + η * δ)
  obtain ⟨t_seq, ht_tendsto, hx_tendsto⟩ := hcluster
  have hev_T : ∀ᶠ n in Filter.atTop, T ≤ t_seq n := Filter.tendsto_atTop.mp ht_tendsto T
  have hev_ball : ∀ᶠ n in Filter.atTop, dist (x (t_seq n)) z < r / 2 :=
    Metric.tendsto_nhds.mp hx_tendsto (r / 2) (half_pos hr)
  obtain ⟨n, htT, hxt_dist⟩ := (hev_T.and hev_ball).exists
  let t : ℝ := t_seq n
  have ht0 : 0 ≤ t := hT.trans htT
  have hstep : ∀ s ∈ Set.Icc t (t + δ), dist (x s) (x t) ≤ B * (s - t) := by
    intro s hs
    rw [dist_eq_norm]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x) (f' := fun u ↦ rateField N κ (x u)) (s := Set.Icc t (t + δ)) (C := B)
      (fun u hu ↦ (hx_deriv u (ht0.trans hu.1)).hasDerivWithinAt)
      (fun u hu ↦ hbound (x u) (hxK u (ht0.trans hu.1)))
      (convex_Icc t (t + δ)) (Set.left_mem_Icc.mpr (by linarith)) hs
    simpa [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)] using hmv
  have hball_Icc : ∀ s ∈ Set.Icc t (t + δ), x s ∈ Metric.ball z r := by
    intro s hs
    rw [Metric.mem_ball]
    calc dist (x s) z
      _ ≤ dist (x s) (x t) + dist (x t) z := dist_triangle _ _ _
      _ ≤ B * (s - t) + dist (x t) z := add_le_add_left (hstep s hs) _
      _ ≤ B * δ + dist (x t) z :=
        add_le_add_left (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hB.le) _
      _ = r / 2 + dist (x t) z := by rw [hBδ]
      _ < r / 2 + r / 2 := add_lt_add_right hxt_dist _
      _ = r := add_halves r
  have hW_anti_loc : AntitoneOn (fun u ↦ W u + η * u) (Set.Icc t (t + δ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t (t + δ)) ?_ ?_ ?_
    · exact fun u hu ↦
        ((hW_deriv u (ht0.trans hu.1)).add
          ((hasDerivAt_id u).const_mul η)).continuousAt.continuousWithinAt
    · exact fun u hu ↦
        ((hW_deriv u (ht0.trans (interior_subset hu).1)).add
          ((hasDerivAt_id u).const_mul η)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu_ioo : u ∈ Set.Ioo t (t + δ) := by rwa [interior_Icc] at hu
      have hu0 : 0 ≤ u := ht0.trans hu_ioo.1.le
      have hdu : HasDerivAt (fun s ↦ W s + η * s)
          (entropyDissipation N κ xStar (x u) + η) u := by
        convert (hW_deriv u hu0).add ((hasDerivAt_id u).const_mul η) using 1
        · rfl
        · ring
      rw [hdu.deriv]
      have hDu : entropyDissipation N κ xStar (x u) < -η :=
        (hball (hball_Icc u ⟨hu_ioo.1.le, hu_ioo.2.le⟩)).2
      linarith
  have hW_dec : W (t + δ) + η * (t + δ) ≤ W t + η * t :=
    hW_anti_loc (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      (by linarith)
  have hWt_le_WT : W t ≤ W T := hW_antitone hT ht0 htT
  have hc_le : c ≤ W (t + δ) := csInf_le hS_bdd ⟨t + δ, Set.mem_Ici.mpr (by linarith), rfl⟩
  linarith

private lemma tendsto_of_compact_unique_cluster {E : Type*} [MetricSpace E]
    {K : Set E} (hK : IsCompact K) {x : ℝ → E} (hxK : ∀ t ≥ 0, x t ∈ K)
    {xBar : E} (hxBar_unique : ∀ z ∈ K,
      (∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ x (t n)) Filter.atTop (𝓝 z)) → z = xBar) :
    Filter.Tendsto x Filter.atTop (𝓝 xBar) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hchoose : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ε ≤ dist (x t) xBar := fun n ↦ hfreq n
  choose t ht_ge hdist using hchoose
  have ht_top : Filter.Tendsto t Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
  have hmem : ∀ n : ℕ, x (t n) ∈ K := fun n ↦ hxK (t n) (le_trans (Nat.cast_nonneg n) (ht_ge n))
  obtain ⟨z, hzK, φ, hφ_strict, hz_lim⟩ := hK.tendsto_subseq hmem
  have ht_sub_top : Filter.Tendsto (t ∘ φ) Filter.atTop Filter.atTop :=
    ht_top.comp hφ_strict.tendsto_atTop
  have hz_eq : z = xBar := hxBar_unique z hzK ⟨t ∘ φ, ht_sub_top, hz_lim⟩
  subst hz_eq
  rw [Metric.tendsto_atTop] at hz_lim
  obtain ⟨N, hN⟩ := hz_lim ε hε
  have h1 := hN N le_rfl
  dsimp only [Function.comp_apply] at h1
  have h2 := hdist (φ N)
  linarith

private lemma exists_cluster_of_compact {E : Type*} [MetricSpace E]
    {K : Set E} (hK : IsCompact K) {x : ℝ → E} (hxK : ∀ t ≥ 0, x t ∈ K) :
    ∃ z ∈ K, ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ x (t n)) Filter.atTop (𝓝 z) := by
  let t : ℕ → ℝ := Nat.cast
  have hmem : ∀ n : ℕ, x (t n) ∈ K := fun n ↦ hxK (t n) (Nat.cast_nonneg n)
  obtain ⟨z, hzK, φ, hφ_strict, hz_lim⟩ := hK.tendsto_subseq hmem
  exact ⟨z, hzK, t ∘ φ, tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop, hz_lim⟩

/-- Main theorem (Theorem 1.1 / Theorem 3.21, including `d = 0` via Remark 3.22(2)): for a
finite mass-action network with positive rate constants `κ` that is detailed balanced at
`xStar ∈ ℝ_{>0}^d`, every initial state `x₀ ∈ ℝ_{>0}^d` admits a unique positive equilibrium
`xBar ∈ (x₀ + S) ∩ ℝ_{>0}^d`, admits a global forward solution `x` starting at `x₀`, and every
global forward solution starting at `x₀` converges to `xBar` as `t → ∞`. -/
theorem db_unique_equilibrium_attracts {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ)
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar)
    (x₀ : Fin d → ℝ) (hx₀ : InOpenOrthant x₀) :
    ∃ xBar : Fin d → ℝ,
      InOpenOrthant xBar ∧
      rateField N κ xBar = 0 ∧
      xBar - x₀ ∈ stoichSpan N ∧
      (∀ z : Fin d → ℝ, InOpenOrthant z → rateField N κ z = 0 →
        z - x₀ ∈ stoichSpan N → z = xBar) ∧
      (∃ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x) ∧
      ∀ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x → Filter.Tendsto x Filter.atTop (𝓝 xBar) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨x₀, hx₀, Subsingleton.elim _ _, ?_, fun z _ _ _ ↦ Subsingleton.elim z x₀, ?_, ?_⟩
    · rw [sub_self]
      exact (stoichSpan N).zero_mem
    · refine ⟨fun _ ↦ x₀, rfl, fun t _ ↦ ?_⟩
      rw [Subsingleton.elim (rateField N κ x₀) 0]
      exact hasDerivAt_const t x₀
    · intro x _
      rw [Subsingleton.elim x (fun _ ↦ x₀)]
      exact tendsto_const_nhds
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    obtain ⟨L, B, _, hB_pos, hex, htrap, hK_compact, hK_pos, hbound⟩ :=
      exists_compact_class_container hd hκ hDB hx₀
    let K : Set (Fin d → ℝ) :=
      {w | (∀ i : Fin d, Real.exp (-L) ≤ w i ∧ w i ≤ Real.exp L) ∧ w - x₀ ∈ stoichSpan N}
    have ⟨x₁, hx₁⟩ := hex
    obtain ⟨xBar, hxBar_K, hcluster₁⟩ :=
      exists_cluster_of_compact hK_compact (htrap x₁ hx₁)
    have hD_xBar : entropyDissipation N κ xStar xBar = 0 :=
      entropyDissipation_eq_zero_of_clusterPoint hκ hDB (fun t ht ↦ hx₁.2 t ht)
        hK_compact hK_pos (htrap x₁ hx₁) hB_pos hbound hxBar_K hcluster₁
    have hxBar_pos : InOpenOrthant xBar := hK_pos hxBar_K
    have hxBar_eq : rateField N κ xBar = 0 := by
      have hmem : xBar ∈ {w | InOpenOrthant w ∧ entropyDissipation N κ xStar w = 0} :=
        ⟨hxBar_pos, hD_xBar⟩
      rw [← positive_equilibria_eq_zero_dissipation hκ hDB] at hmem
      exact hmem.2
    have hxBar_class : xBar - x₀ ∈ stoichSpan N := hxBar_K.2
    have huniq : ∀ z : Fin d → ℝ, InOpenOrthant z → rateField N κ z = 0 →
        z - x₀ ∈ stoichSpan N → z = xBar := by
      intro z hz_pos hz_eq hz_class
      refine unique_positive_equilibrium_in_class hκ hDB hz_pos hxBar_pos hz_eq hxBar_eq ?_
      rw [← stoichSpan_def]
      have hdiff : z - xBar = (z - x₀) - (xBar - x₀) := by abel
      rw [hdiff]
      exact (stoichSpan N).sub_mem hz_class hxBar_class
    refine ⟨xBar, hxBar_pos, hxBar_eq, hxBar_class, huniq, hex, fun x hx ↦ ?_⟩
    refine tendsto_of_compact_unique_cluster hK_compact (htrap x hx) fun z hzK hcl ↦ ?_
    have hDz : entropyDissipation N κ xStar z = 0 :=
      entropyDissipation_eq_zero_of_clusterPoint hκ hDB (fun t ht ↦ hx.2 t ht)
        hK_compact hK_pos (htrap x hx) hB_pos hbound hzK hcl
    have hz_pos : InOpenOrthant z := hK_pos hzK
    have hz_eq : rateField N κ z = 0 := by
      have hmem : z ∈ {w | InOpenOrthant w ∧ entropyDissipation N κ xStar w = 0} :=
        ⟨hz_pos, hDz⟩
      rw [← positive_equilibria_eq_zero_dissipation hκ hDB] at hmem
      exact hmem.2
    exact huniq z hz_pos hz_eq hzK.2

/-- Strict global minimality of the Horn–Jackson entropy `V` at the equilibrium `xBar` within its
positive stoichiometric compatibility class `Π = posCompatClass N xBar` (Corollary 3.23,
first part). -/
theorem equilibrium_strict_global_min_on_class {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar xBar : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) (hxBar_pos : InOpenOrthant xBar)
    (hxBar_eq : rateField N κ xBar = 0) :
    ∀ x ∈ posCompatClass N xBar, x ≠ xBar →
      hornJacksonEntropy xStar xBar < hornJacksonEntropy xStar x := by
  intro x hx hne
  have hx_class : x - xBar ∈ stoichSpan N := hx.1
  have hx_pos : InOpenOrthant x := hx.2
  have hxBar_mem : xBar ∈ expParam xStar '' (stoichOrth N : Set (Fin d → ℝ)) := by
    rw [← positive_equilibria_eq_expParam_orth hκ hDB]
    exact ⟨hxBar_pos, hxBar_eq⟩
  obtain ⟨u, hu_orth, hu_eq⟩ := hxBar_mem
  have hu_log : (fun i ↦ Real.log (xBar i) - Real.log (xStar i)) = u := by
    ext i
    rw [← hu_eq]
    exact log_expParam_sub hDB.pos u i
  have horth_zero : dotProduct (x - xBar) (fun i ↦ Real.log (xBar i) - Real.log (xStar i)) = 0 := by
    rw [hu_log]
    exact hu_orth (x - xBar) hx_class
  have hident : hornJacksonEntropy xStar x - hornJacksonEntropy xStar xBar =
      hornJacksonEntropy xBar x +
        dotProduct (x - xBar) (fun i ↦ Real.log (xBar i) - Real.log (xStar i)) := by
    simp only [hornJacksonEntropy_def, dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hpos_sum : 0 < hornJacksonEntropy xBar x := by
    have hcoord_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ x i * (Real.log (x i) - Real.log (xBar i)) - x i + xBar i := by
      intro i _
      have ha : 0 < x i := hx_pos i
      have hb : 0 < xBar i := hxBar_pos i
      have hlog : Real.log (xBar i) - Real.log (x i) ≤ xBar i / x i - 1 := by
        rw [← Real.log_div hb.ne' ha.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hb ha)
      have hmul := mul_le_mul_of_nonneg_left hlog ha.le
      have hcancel : x i * (xBar i / x i - 1) = xBar i - x i := by
        rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
      linarith
    have hex_diff : ∃ i : Fin d, x i ≠ xBar i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_diff
    have ha : 0 < x i₀ := hx_pos i₀
    have hb : 0 < xBar i₀ := hxBar_pos i₀
    have hdiv_ne : xBar i₀ / x i₀ ≠ 1 := by
      intro hdiv
      apply hi₀
      have : xBar i₀ = x i₀ := (div_eq_one_iff_eq ha.ne').1 hdiv
      exact this.symm
    have hstrict_log : Real.log (xBar i₀) - Real.log (x i₀) < xBar i₀ / x i₀ - 1 := by
      rw [← Real.log_div hb.ne' ha.ne']
      exact Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv_ne
    have hmul_strict : x i₀ * (Real.log (xBar i₀) - Real.log (x i₀)) <
        x i₀ * (xBar i₀ / x i₀ - 1) := mul_lt_mul_of_pos_left hstrict_log ha
    have hcancel : x i₀ * (xBar i₀ / x i₀ - 1) = xBar i₀ - x i₀ := by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
    have hterm_pos : 0 < x i₀ * (Real.log (x i₀) - Real.log (xBar i₀)) - x i₀ + xBar i₀ := by
      linarith
    rw [hornJacksonEntropy_def]
    exact Finset.sum_pos' hcoord_nonneg ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  linarith

/-- Lyapunov stability of the equilibrium `xBar` within its positive stoichiometric compatibility
class `Π = posCompatClass N xBar` (Corollary 3.23, second part). -/
theorem equilibrium_lyapunov_stable_on_class {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar xBar : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) (hxBar_pos : InOpenOrthant xBar)
    (hxBar_eq : rateField N κ xBar = 0) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀ ∈ posCompatClass N xBar, dist x₀ xBar < δ →
        ∀ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x →
          ∀ t : ℝ, 0 ≤ t → x t ∈ posCompatClass N xBar ∧ dist (x t) xBar < η := by
  intro η hη
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨η, hη, fun _ _ _ x _ t _ ↦ ?_⟩
    have hxt : x t = xBar := Subsingleton.elim _ _
    rw [hxt, dist_self]
    exact ⟨⟨by rw [sub_self]; exact (stoichSpan N).zero_mem, hxBar_pos⟩, hη⟩
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hmin_coord : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i : Fin d, m₀ ≤ xBar i := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d)) xBar
        (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
      exact ⟨xBar i₀, hxBar_pos i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
    obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := hmin_coord
    let ρ : ℝ := min (η / 2) (m₀ / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hη) (half_pos hm₀_pos)
    have hρ_lt_η : ρ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
    have hball_pos : Metric.closedBall xBar ρ ⊆ {w | InOpenOrthant w} := by
      intro w hw i
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hcoord : |w i - xBar i| ≤ ρ := (norm_le_pi_norm (w - xBar) i).trans hw
      have h1 : xBar i - ρ ≤ w i := by linarith [(abs_le.1 hcoord).1]
      have hρ_lt_m₀ : ρ < m₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hm₀_pos)
      linarith [hm₀_le i]
    have hV_cont_open : ContinuousOn (hornJacksonEntropy xStar) {w | InOpenOrthant w} := by
      have heq : hornJacksonEntropy xStar = fun w ↦ ∑ i ∈ (Finset.univ : Finset (Fin d)),
          (w i * (Real.log (w i) - Real.log (xStar i)) - w i + xStar i) := rfl
      rw [heq]
      induction (Finset.univ : Finset (Fin d)) using Finset.induction with
      | empty => simp [continuousOn_const]
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hwi : ContinuousOn (fun w : Fin d → ℝ ↦ w i) {w | InOpenOrthant w} :=
          (continuous_apply i).continuousOn
        have hlog : ContinuousOn (fun w : Fin d → ℝ ↦ Real.log (w i) - Real.log (xStar i))
            {w | InOpenOrthant w} :=
          (hwi.log fun w hw ↦ (hw i).ne').sub continuousOn_const
        exact (((hwi.mul hlog).sub hwi).add continuousOn_const).add ih
    let S_sphere : Set (Fin d → ℝ) :=
      {w | dist w xBar = ρ ∧ w - xBar ∈ stoichSpan N}
    have hS_sphere_compact : IsCompact S_sphere := by
      have heq : S_sphere =
          Metric.sphere xBar ρ ∩ {w : Fin d → ℝ | w - xBar ∈ stoichSpan N} := rfl
      rw [heq]
      have hclosed_sph : IsClosed (Metric.sphere xBar ρ) :=
        isClosed_eq (continuous_id.dist continuous_const) continuous_const
      have hsph : IsCompact (Metric.sphere xBar ρ) :=
        (isCompact_closedBall xBar ρ).of_isClosed_subset
          hclosed_sph Metric.sphere_subset_closedBall
      have hcoset : IsClosed {w : Fin d → ℝ | w - xBar ∈ stoichSpan N} :=
        (stoichSpan N).isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
      exact hsph.inter_right hcoset
    have hS_sphere_pos : S_sphere ⊆ {w | InOpenOrthant w} := by
      intro w hw
      exact hball_pos (Metric.sphere_subset_closedBall hw.1)
    by_cases hS_empty : S_sphere = ∅
    · refine ⟨ρ, hρ_pos, fun x₀ hx₀ hx₀_dist x hx t ht ↦ ?_⟩
      have hclass : x t - xBar ∈ stoichSpan N := by
        have h1 := forward_solution_sub_mem_stoichSpan hx ht
        have hdiff : x t - xBar = (x t - x₀) + (x₀ - xBar) := by abel
        rw [hdiff]
        exact (stoichSpan N).add_mem h1 hx₀.1
      have hdist_lt : dist (x t) xBar < ρ := by
        by_contra hnot
        push Not at hnot
        have hcont : ContinuousOn (fun s ↦ dist (x s) xBar) (Set.Icc 0 t) :=
          (continuous_id.dist continuous_const).comp_continuousOn
            fun s hs ↦ (hx.2 s hs.1).continuousAt.continuousWithinAt
        have h0_lt : dist (x 0) xBar < ρ := by rwa [hx.1]
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc ht hcont ⟨h0_lt.le, hnot⟩
        have ht₁_mem : x t₁ ∈ S_sphere := by
          refine ⟨ht₁_eq, ?_⟩
          have h1 := forward_solution_sub_mem_stoichSpan hx ht₁.1
          have hdiff : x t₁ - xBar = (x t₁ - x₀) + (x₀ - xBar) := by abel
          rw [hdiff]
          exact (stoichSpan N).add_mem h1 hx₀.1
        rw [hS_empty] at ht₁_mem
        exact ht₁_mem
      have hpos : InOpenOrthant (x t) := hball_pos (Metric.mem_closedBall.2 hdist_lt.le)
      exact ⟨⟨hclass, hpos⟩, lt_trans hdist_lt hρ_lt_η⟩
    · have hS_ne : S_sphere.Nonempty := Set.nonempty_iff_ne_empty.2 hS_empty
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
        hS_sphere_compact.exists_isMinOn hS_ne (hV_cont_open.mono hS_sphere_pos)
      let m : ℝ := hornJacksonEntropy xStar w₀ - hornJacksonEntropy xStar xBar
      have hw₀_ne : w₀ ≠ xBar := by
        intro heq
        rw [heq] at hw₀_mem
        have hdist := hw₀_mem.1
        rw [dist_self] at hdist
        linarith
      have hm_pos : 0 < m := sub_pos.2
        (equilibrium_strict_global_min_on_class hκ hDB hxBar_pos hxBar_eq w₀
          ⟨hw₀_mem.2, hS_sphere_pos hw₀_mem⟩ hw₀_ne)
      have hopen_orth : IsOpen {w : Fin d → ℝ | InOpenOrthant w} := by
        have heq : {w : Fin d → ℝ | InOpenOrthant w} = ⋂ i : Fin d, {w | 0 < w i} := by
          ext w; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
      have hcont_at : ContinuousAt (hornJacksonEntropy xStar) xBar :=
        hV_cont_open.continuousAt (hopen_orth.mem_nhds hxBar_pos)
      have hnhds : ∀ᶠ w in 𝓝 xBar, hornJacksonEntropy xStar w - hornJacksonEntropy xStar xBar < m :=
        (hcont_at.sub continuousAt_const).eventually (gt_mem_nhds (by simpa using hm_pos))
      obtain ⟨δ₀, hδ₀_pos, hball_δ₀⟩ := Metric.eventually_nhds_iff.1 hnhds
      let δ : ℝ := min ρ δ₀
      have hδ_pos : 0 < δ := lt_min hρ_pos hδ₀_pos
      refine ⟨δ, hδ_pos, fun x₀ hx₀ hx₀_dist x hx t ht ↦ ?_⟩
      obtain ⟨_, _, _, _, _, htrap, _, hK_pos, _⟩ :=
        exists_compact_class_container hd hκ hDB hx₀.2
      have hx_pos : ∀ s ≥ 0, InOpenOrthant (x s) := fun s hs ↦ hK_pos (htrap x hx s hs)
      have hx_class : ∀ s ≥ 0, x s - xBar ∈ stoichSpan N := fun s hs ↦ by
        have h1 := forward_solution_sub_mem_stoichSpan hx hs
        have hdiff : x s - xBar = (x s - x₀) + (x₀ - xBar) := by abel
        rw [hdiff]
        exact (stoichSpan N).add_mem h1 hx₀.1
      have hV_mono : AntitoneOn (fun s ↦ hornJacksonEntropy xStar (x s)) (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
        · intro s hs
          have hd_s :=
            hasDerivAt_hornJacksonEntropy_comp (xStar := xStar) (hx.2 s hs) (hx_pos s hs)
          exact hd_s.continuousAt.continuousWithinAt
        · intro s hs
          have hd_s := hasDerivAt_hornJacksonEntropy_comp (xStar := xStar)
            (hx.2 s (interior_subset hs)) (hx_pos s (interior_subset hs))
          exact hd_s.differentiableAt.differentiableWithinAt
        · intro s hs
          have hs0 : 0 ≤ s := interior_subset hs
          rw [(hasDerivAt_hornJacksonEntropy_comp (xStar := xStar)
            (hx.2 s hs0) (hx_pos s hs0)).deriv]
          exact entropyDissipation_nonpos hκ hDB (hx_pos s hs0)
      have hdist_lt : dist (x t) xBar < ρ := by
        by_contra hnot
        push Not at hnot
        have hcont : ContinuousOn (fun s ↦ dist (x s) xBar) (Set.Icc 0 t) :=
          (continuous_id.dist continuous_const).comp_continuousOn
            fun s hs ↦ (hx.2 s hs.1).continuousAt.continuousWithinAt
        have h0_lt_ρ : dist (x 0) xBar < ρ := by
          rw [hx.1]
          exact lt_of_lt_of_le hx₀_dist (min_le_left _ _)
        obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc ht hcont ⟨h0_lt_ρ.le, hnot⟩
        have ht₁_mem : x t₁ ∈ S_sphere := ⟨ht₁_eq, hx_class t₁ ht₁.1⟩
        have hmin_le : m ≤ hornJacksonEntropy xStar (x t₁) - hornJacksonEntropy xStar xBar :=
          sub_le_sub_right (hw₀_min ht₁_mem) _
        have h0_lt_m : hornJacksonEntropy xStar (x 0) - hornJacksonEntropy xStar xBar < m := by
          rw [hx.1]
          exact hball_δ₀ (lt_of_lt_of_le hx₀_dist (min_le_right _ _))
        have hanti := hV_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht₁.1) ht₁.1
        linarith
      exact ⟨⟨hx_class t ht, hx_pos t ht⟩, lt_trans hdist_lt hρ_lt_η⟩

/-- Global asymptotic stability of the equilibrium `xBar` within its positive stoichiometric
compatibility class `Π = posCompatClass N xBar` (Corollary 3.23, third part). -/
theorem equilibrium_globally_asymptotically_stable_on_class {d : ℕ} {N : CRN d}
    {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e) {xStar xBar : Fin d → ℝ}
    (hDB : IsDetailedBalanced N κ xStar) (hxBar_pos : InOpenOrthant xBar)
    (hxBar_eq : rateField N κ xBar = 0) :
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀ ∈ posCompatClass N xBar, dist x₀ xBar < δ →
        ∀ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x →
          ∀ t : ℝ, 0 ≤ t → x t ∈ posCompatClass N xBar ∧ dist (x t) xBar < η) ∧
    (∀ x₀ ∈ posCompatClass N xBar,
      (∃ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x) ∧
      ∀ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x → Filter.Tendsto x Filter.atTop (𝓝 xBar)) := by
  refine ⟨equilibrium_lyapunov_stable_on_class hκ hDB hxBar_pos hxBar_eq, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨z, hz_pos, hz_eq, hz_class, _, hex, hconv⟩ :=
    db_unique_equilibrium_attracts N κ hκ hDB x₀ hx₀.2
  have hz_bar : z = xBar := by
    refine unique_positive_equilibrium_in_class hκ hDB hz_pos hxBar_pos hz_eq hxBar_eq ?_
    rw [← stoichSpan_def]
    have hdiff : z - xBar = (z - x₀) + (x₀ - xBar) := by abel
    rw [hdiff]
    exact (stoichSpan N).add_mem hz_class hx₀.1
  subst hz_bar
  exact ⟨hex, hconv⟩

end

end Papers.arxiv_2610_30808
