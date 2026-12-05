module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.ParameterSchedule

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parameter Compatibility, Small-$t_0$ Counterexample, and Non-Monotone Joint Witness

This module formalizes under standard Lean axioms the compatibility analysis of the Remark 4.1
parameter schedule from `arXiv:2609.02479`:

1. **Infinite-dimensional non-monotone carrier and small-$t_0$ `(C2)` counterexample**: a concrete
   infinite-dimensional non-monotone maximally $(-1/5)$-comonotone operator on
   $\ell^2(\mathbb{R}^2 \times \ell^2(\mathbb{N}))$ showing that without a sufficiently large
   initial-time threshold $t_0 \ge T_0$ (equivalently small $\delta_0 / t_0^{q-1}$), the dissipation
   weight $\mathcal{W}_T(t)$ in `(C2)` can be strictly negative near $t_0 = 1$.
2. **Sharp repaired compatibility theorem (`exists_t0_remarkParams_compatible`)**: for every
   admissible scalar parameter tuple, there exists $T_0 \ge 1$ such that for all $t_0 \ge T_0$,
   `AssumptionH1Full`, `AssumptionH3`, `LyapunovFuncReg`, and all conditions `(C1)`–`(C12)` hold
   simultaneously on $[t_0, +\infty)$.
3. **End-to-end infinite-dimensional non-monotone accelerated weak convergence witness**: joint
   instantiation of global well-posedness, Lyapunov energy monotonicity, $o(1/t)$ velocity decay,
   $o(1/t^2)$ splitting-operator decay, $\mathcal{O}(1/t^2)$ acceleration decay, and weak trajectory
   convergence on a genuinely non-monotone infinite-dimensional Hilbert-space inclusion.

## Main declarations

- `Papers.«arxiv-2609.02479».exists_remarkParams_not_conditionC2_at_one`
- `Papers.«arxiv-2609.02479».exists_t0_remarkParams_compatible`
- `Papers.«arxiv-2609.02479».exists_infiniteDimensional_nonmonotone_accelerated_weak_convergence`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Remark 4.1 (`\label{sec:Analysis of Parameter Conditions}`, lines 938–951):
  `exists_remarkParams_not_conditionC2_at_one`, `exists_t0_remarkParams_compatible`.
- Joint end-to-end instantiation of Section 3 and Section 4 on an infinite-dimensional non-monotone
  comonotone inclusion:
  `exists_infiniteDimensional_nonmonotone_accelerated_weak_convergence`.

## Formalization notes

In Remark 4.1 (`arXiv:2609.02479`, lines 938–951), the parameter configuration is stated to satisfy
`(C1)`–`(C12)` simultaneously on $[t_0, +\infty)$ for every $t_0 \ge 1$ satisfying
$g_\psi - \theta \Delta / t_0 > 0$, $\delta > 0$, and
$0 < \theta < 2 c g_\psi (a^2 + c) \Omega(\gamma) / a^3$. Without requiring $t_0$ to be
sufficiently large (equivalently $\delta / t_0^{q-1}$ sufficiently small, and $\theta / t_0 \le 1$
for $\theta(t) \in [0, 1]$ in `(H1)`), the Lyapunov dissipation weight $\mathcal{W}_T(t)$ in `(C2)`
can be strictly negative on a positive-measure interval near $t_0 = 1$, as witnessed by
`exists_remarkParams_not_conditionC2_at_one` ($\mathcal{W}_T(1) = -37/32$ for $a = 2, c_0 = 2,
\delta_0 = 15, \theta_0 = 1$). Taking $t_0 \ge T_0$ restores `(H1)`–`(H3)`, `LyapunovFuncReg`, and
all of `(C1)`–`(C12)` simultaneously, as proved in `exists_t0_remarkParams_compatible`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Asymptotics ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Infinite-dimensional non-monotone carrier and small-$t_0$ `(C2)` counterexample -/

section NonMonotoneCarrierAndCounterexample

private abbrev RemarkSpiralL2Space : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin 2) × lp (fun _ : ℕ ↦ ℝ) 2)

private lemma remark_withLp_prod_ext {E F : Type*} {x y : WithLp 2 (E × F)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private noncomputable def remarkSpiralL2Map (a b c : ℝ) (x : RemarkSpiralL2Space) :
    RemarkSpiralL2Space :=
  WithLp.toLp 2 (MonotoneOperator.planarSpiralOp a b x.fst, c • x.snd)

private lemma remarkSpiralL2Map_comp_inv (x : RemarkSpiralL2Space) :
    remarkSpiralL2Map (-1 / 5) (-2 / 5) 1 (remarkSpiralL2Map (-1) 2 1 x) = x ∧
      remarkSpiralL2Map (-1) 2 1 (remarkSpiralL2Map (-1 / 5) (-2 / 5) 1 x) = x := by
  have hp1 : MonotoneOperator.planarSpiralOp (-1 / 5) (-2 / 5)
      (MonotoneOperator.planarSpiralOp (-1) 2 x.fst) = x.fst := by
    ext i; fin_cases i
    · change (-1 / 5) * ((-1) * x.fst 0 - 2 * x.fst 1) -
        (-2 / 5) * (2 * x.fst 0 + (-1) * x.fst 1) = x.fst 0; ring
    · change (-2 / 5) * ((-1) * x.fst 0 - 2 * x.fst 1) +
        (-1 / 5) * (2 * x.fst 0 + (-1) * x.fst 1) = x.fst 1; ring
  have hp2 : MonotoneOperator.planarSpiralOp (-1) 2
      (MonotoneOperator.planarSpiralOp (-1 / 5) (-2 / 5) x.fst) = x.fst := by
    ext i; fin_cases i
    · change (-1) * ((-1 / 5) * x.fst 0 - (-2 / 5) * x.fst 1) -
        2 * ((-2 / 5) * x.fst 0 + (-1 / 5) * x.fst 1) = x.fst 0; ring
    · change 2 * ((-1 / 5) * x.fst 0 - (-2 / 5) * x.fst 1) +
        (-1) * ((-2 / 5) * x.fst 0 + (-1 / 5) * x.fst 1) = x.fst 1; ring
  exact ⟨remark_withLp_prod_ext hp1 (by simp [remarkSpiralL2Map]),
    remark_withLp_prod_ext hp2 (by simp [remarkSpiralL2Map])⟩

private lemma not_finiteDimensional_remarkSpiralL2Space :
    ¬ FiniteDimensional ℝ RemarkSpiralL2Space := by
  intro _
  let inr : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] RemarkSpiralL2Space :=
    { toFun := fun v ↦ WithLp.toLp 2 (0, v)
      map_add' := fun _ _ ↦ remark_withLp_prod_ext (by simp) rfl
      map_smul' := fun _ _ ↦ remark_withLp_prod_ext (by simp) rfl }
  have _ : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    FiniteDimensional.of_injective inr fun _ _ huv ↦ congrArg WithLp.snd huv
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have _ : Finite ℕ :=
    Module.Finite.finite_basis (Module.Basis.span b.orthonormal.linearIndependent)
  exact _root_.not_finite ℕ

private lemma remarkSpiralL2Op_isMaximalRhoComonotone :
    IsMaximalRhoComonotone (-1 / 5)
        (MonotoneOperator.ofFun (remarkSpiralL2Map (-1) 2 1)) ∧
      ¬ MonotoneOperator.IsSetMonotone
        (MonotoneOperator.ofFun (remarkSpiralL2Map (-1) 2 1)) := by
  let A : RemarkSpiralL2Space → Set RemarkSpiralL2Space :=
    MonotoneOperator.ofFun (remarkSpiralL2Map (-1) 2 1)
  have hA_max : IsMaximalRhoComonotone (-1 / 5) A := by
    rw [isMaximalRhoComonotone_iff_isMaximalMonotone_opInv_sub]
    have hopInv : MonotoneOperator.opInv A =
        MonotoneOperator.ofFun (remarkSpiralL2Map (-1 / 5) (-2 / 5) 1) := by
      funext u; ext x
      simp only [A, MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff]
      exact ⟨fun hxu ↦ hxu ▸ (remarkSpiralL2Map_comp_inv x).1.symm,
        fun hux ↦ hux ▸ (remarkSpiralL2Map_comp_inv u).2.symm⟩
    have hshift : MonotoneOperator.opAdd
        (MonotoneOperator.ofFun (remarkSpiralL2Map (-1 / 5) (-2 / 5) 1))
        (MonotoneOperator.ofFun fun u : RemarkSpiralL2Space ↦ -((-1 / 5 : ℝ) • u)) =
        MonotoneOperator.ofFun (remarkSpiralL2Map 0 (-2 / 5) (6 / 5)) := by
      rw [MonotoneOperator.opAdd_ofFun]; congr 1; funext u
      refine remark_withLp_prod_ext ?_ ?_
      · rw [WithLp.add_fst, WithLp.neg_fst, WithLp.smul_fst]
        ext i; (fin_cases i <;> simp [remarkSpiralL2Map]); ring
      · rw [WithLp.add_snd, WithLp.neg_snd, WithLp.smul_snd]
        simp only [remarkSpiralL2Map, WithLp.toLp_snd]; module
    rw [hopInv, hshift]
    let e :=
      WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2)) (lp (fun _ : ℕ ↦ ℝ) 2)
    have hcont : Continuous (remarkSpiralL2Map 0 (-2 / 5) (6 / 5)) :=
      e.symm.continuous.comp
        (((MonotoneOperator.lipschitzWith_planarSpiralOp 0 (-2 / 5)).continuous.comp
          (WithLp.fstL 2 ℝ _ _).continuous).prodMk
          (((WithLp.sndL 2 ℝ _ _).continuous).const_smul (6 / 5 : ℝ)))
    refine MonotoneOperator.isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_) hcont
    have hsub_map : remarkSpiralL2Map 0 (-2 / 5) (6 / 5) x -
        remarkSpiralL2Map 0 (-2 / 5) (6 / 5) y =
        remarkSpiralL2Map 0 (-2 / 5) (6 / 5) (x - y) :=
      remark_withLp_prod_ext (MonotoneOperator.planarSpiralOp_sub 0 (-2 / 5) x.fst y.fst).symm
        (by change (6 / 5 : ℝ) • x.snd - (6 / 5 : ℝ) • y.snd = (6 / 5 : ℝ) • (x - y).snd
            rw [WithLp.sub_snd, smul_sub])
    rw [hsub_map, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, remarkSpiralL2Map,
      MonotoneOperator.inner_planarSpiralOp_self, zero_mul, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hA_not_mono : ¬ MonotoneOperator.IsSetMonotone A := fun hmono ↦ by
    apply isMaximalRhoComonotone_planarSpiralOp_witness.2
    rw [MonotoneOperator.isSetMonotone_iff]; intro x y u v hu hv
    rw [MonotoneOperator.mem_ofFun_iff] at hu hv; subst hu hv
    have hin := hmono (x := WithLp.toLp 2 (x, 0)) (y := WithLp.toLp 2 (y, 0))
      (MonotoneOperator.mem_ofFun_iff.mpr rfl) (MonotoneOperator.mem_ofFun_iff.mpr rfl)
    rw [WithLp.prod_inner_apply] at hin; simpa [remarkSpiralL2Map] using hin
  exact ⟨hA_max, hA_not_mono⟩

private lemma remarkSpiralL2Op_zeroSet_eq_singleton :
    MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd
          (MonotoneOperator.ofFun (remarkSpiralL2Map (-1) 2 1))
          (MonotoneOperator.ofFun (id : RemarkSpiralL2Space → RemarkSpiralL2Space))) =
      {0} := by
  ext x
  rw [Set.mem_singleton_iff, MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hu hv
    have h0 : remarkSpiralL2Map (-1) 2 1 x + x = 0 := by
      have hv_id : v = x := hv
      rwa [hu, hv_id] at huv
    have hfst : MonotoneOperator.planarSpiralOp (-1) 2 x.fst + x.fst = 0 := by
      have h := congrArg WithLp.fst h0
      simpa [remarkSpiralL2Map] using h
    have hsnd : (2 : ℝ) • x.snd = 0 := by
      have h := congrArg WithLp.snd h0
      simp only [WithLp.add_snd, remarkSpiralL2Map, WithLp.toLp_snd, one_smul,
        WithLp.zero_snd] at h
      simpa [two_smul] using h
    have hx_fst : x.fst = 0 := by
      have h0' := congrFun (congrArg WithLp.ofLp hfst) 0
      have h1' := congrFun (congrArg WithLp.ofLp hfst) 1
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
        MonotoneOperator.planarSpiralOp_apply_zero,
        MonotoneOperator.planarSpiralOp_apply_one] at h0' h1'
      ext i; fin_cases i
      · change (WithLp.fst x).ofLp 0 = 0; linarith
      · change (WithLp.fst x).ofLp 1 = 0; linarith
    have hx_snd : x.snd = 0 := (smul_eq_zero.mp hsnd).resolve_left (by norm_num)
    exact remark_withLp_prod_ext (by simpa using hx_fst) (by simpa using hx_snd)
  · rintro rfl
    refine ⟨0, ?_, 0, rfl, add_zero 0⟩
    rw [MonotoneOperator.mem_ofFun_iff]
    refine remark_withLp_prod_ext ?_ (by simp [remarkSpiralL2Map])
    ext i; fin_cases i <;> simp [remarkSpiralL2Map]

private lemma isAdmissibleRemarkParams_counterexample :
    IsAdmissibleRemarkParams (-1 / 5) 1 0 0 2 2 1 1 1 15 := by
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [omegaConst_def]
  norm_num

/-- **Counterexample showing that small-$t_0$ / large-$\delta$ schedules violate `(C2)`.**
On the infinite-dimensional Hilbert space
$H = \ell^2(\mathbb{R}^2 \times \ell^2(\mathbb{N}))$ with maximally $(-1/5)$-comonotone yet
non-monotone $A$ and $1$-cocoercive $B = \mathrm{id}$, the concrete parameter tuple
$\rho = -1/5$, $\nu = 1$, $t_0 = 1$, $k_\phi = k_\psi = 0$, $a = 2$, $c_0 = 2$ ($q = 4$),
$\gamma_0 = 1$, $\lambda_0 = 1$, $\theta_0 = 1$, and $\delta_0 = 15$ satisfies
`IsAdmissibleRemarkParams`, `(H1)`–`(H3)`, `LyapunovFuncReg`, `(C1)`, `(C3)`, and `(C4)`,
yet $\mathcal{W}_T(1) = -37/32 < 0$ and `ConditionC2` fails on $[1, +\infty)$. -/
theorem exists_remarkParams_not_conditionC2_at_one :
    let H := WithLp 2 (EuclideanSpace ℝ (Fin 2) × lp (fun _ : ℕ ↦ ℝ) 2)
    let Γ1 := auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)
    let α1 := auxAlpha (remarkDelta 2 2 15) Γ1
    let β1 := auxBeta (remarkLam 1) (remarkTheta 1) Γ1
    let b1 := auxB (remarkLam 1) (remarkTheta 1) (remarkDelta 2 2 15) Γ1
    let c1 := remarkC 0 0 2 2 1 15
    ¬ FiniteDimensional ℝ H ∧
      ∃ (A : H → Set H) (B : H → H),
        IsMaximalRhoComonotone (-1 / 5) A ∧ ¬ MonotoneOperator.IsSetMonotone A ∧
        IsCocoercive 1 B ∧
        IsAdmissibleRemarkParams (-1 / 5) 1 0 0 2 2 1 1 1 15 ∧
        0 < (1 - (0 : ℝ)) - (1 : ℝ) * ((0 : ℝ) - 0) / 1 ∧
        AssumptionH1Full (-1 / 5) 1 1 1 1 A B (remarkLam 1) (remarkGamma 1)
          (remarkDelta 2 2 15) (remarkTheta 1) (remarkPhi 0) (remarkPsi 0) ∧
        AssumptionH2 A B ∧ AssumptionH3 1 α1 β1 b1 ∧
        LyapunovFuncReg 1 (remarkA 2) remarkM c1 ∧
        ConditionC1 1 α1 (remarkA 2) remarkM c1 ∧
        ConditionC3 1 (remarkA 2) c1 ∧
        ConditionC4 1 c1 ∧
        shdsWeightT (-1 / 5) 1 (remarkLam 1) (remarkGamma 1) α1 β1 b1 (remarkA 2) remarkM c1 1 =
          -37 / 32 ∧
        ¬ ConditionC2 (-1 / 5) 1 1 (remarkLam 1) (remarkGamma 1) α1 β1 b1
            (remarkA 2) remarkM c1 := by
  dsimp only
  refine ⟨not_finiteDimensional_remarkSpiralL2Space, ?_⟩
  let A : RemarkSpiralL2Space → Set RemarkSpiralL2Space :=
    MonotoneOperator.ofFun (remarkSpiralL2Map (-1) 2 1)
  let B : RemarkSpiralL2Space → RemarkSpiralL2Space := id
  refine ⟨A, B, remarkSpiralL2Op_isMaximalRhoComonotone.1,
    remarkSpiralL2Op_isMaximalRhoComonotone.2, fun x y ↦ by simp [B],
    isAdmissibleRemarkParams_counterexample, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcore : AssumptionH1Core (-1 / 5) 1 1 1 1 A B (remarkLam 1) (remarkGamma 1) := by
      refine ⟨remarkSpiralL2Op_isMaximalRhoComonotone.1, by norm_num, fun x y ↦ by simp [B],
        contDiffOn_remarkLam 1 _, contDiffOn_const, by norm_num, by norm_num, fun t ht ↦ ?_,
        11 / 16, by norm_num, fun t ht ↦ ?_⟩
      · have ht1 : (1 : ℝ) ≤ t := ht
        exact ⟨by rw [remarkLam_apply]; positivity, ⟨le_rfl, le_rfl⟩⟩
      · have ht1 : (1 : ℝ) ≤ t := ht
        have hω : omegaConst (-1 / 5) 1 (remarkGamma 1 t) = 11 / 16 := by
          rw [remarkGamma_apply, omegaConst_def]; norm_num
        rw [cocoercivityConst_def, hω, remarkLam_apply, one_mul]
        nlinarith
    refine ⟨hcore, contDiffOn_remarkDelta (by norm_num), contDiffOn_remarkTheta (by norm_num),
      contDiffOn_const, contDiffOn_const, fun t ht ↦ ?_⟩
    have ht1 : (1 : ℝ) ≤ t := ht
    have ht_pos : 0 < t := by linarith
    refine ⟨?_, ⟨?_, ?_⟩, le_rfl, le_rfl, ?_⟩
    · rw [remarkDelta_apply]; exact div_pos (by norm_num) (Real.rpow_pos_of_pos ht_pos _)
    · rw [remarkTheta_apply]; positivity
    · rw [remarkTheta_apply]; exact (div_le_one ht_pos).mpr ht1
    · rw [remark_auxGamma_apply]; norm_num
  · refine ⟨0, ?_⟩
    rw [remarkSpiralL2Op_zeroSet_eq_singleton]
    exact Set.mem_singleton 0
  · refine ⟨fun t ht ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_⟩
    · have ht1 : (1 : ℝ) ≤ t := ht
      have ht_pos : 0 < t := by linarith
      have hα_eq := remark_auxAlpha_eq (kφ := 0) (kψ := 0) (a := 2) (c₀ := 2) (θ₀ := 1)
        (δ₀ := 15) ht_pos (by norm_num)
      have hb_eq := remark_auxB_eq (kφ := 0) (kψ := 0) (a := 2) (c₀ := 2) (lam₀ := 1)
        (θ₀ := 1) (δ₀ := 15) ht_pos (by norm_num)
      have hβ_eq := remark_auxBeta_eq (kφ := 0) (kψ := 0) (lam₀ := 1) (θ₀ := 1) ht_pos.ne'
      have hq_pos : 0 < remarkExponentQ 2 2 := by rw [remarkExponentQ_apply]; norm_num
      have hp_pos : 0 < t ^ remarkExponentQ 2 2 := Real.rpow_pos_of_pos ht_pos _
      refine ⟨?_, ?_, ?_⟩
      · rw [hα_eq]; simp only [sub_zero, mul_zero, zero_div, add_zero, div_one]; positivity
      · rw [hb_eq]; simp only [sub_zero, mul_zero, zero_div, div_one]; positivity
      · rw [hβ_eq]; simp only [sub_zero, mul_zero, zero_div, div_one]; positivity
    · exact integrableOn_auxAlpha (contDiffOn_remarkDelta (by norm_num))
        (contDiffOn_remarkTheta (by norm_num)) contDiffOn_const contDiffOn_const
        (fun t ht ↦ div_pos (by norm_num)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) ht) _))
        (fun t _ ↦ by rw [remark_auxGamma_apply]; norm_num)
    · exact integrableOn_auxB (contDiffOn_remarkLam 1 _) (contDiffOn_remarkTheta (by norm_num))
        (contDiffOn_remarkDelta (by norm_num)) contDiffOn_const contDiffOn_const
        (fun t ht ↦ div_pos (by norm_num)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) ht) _))
        (fun t _ ↦ by rw [remark_auxGamma_apply]; norm_num)
    · exact isLocallyACOnIci_auxBeta (contDiffOn_remarkLam 1 _)
        (contDiffOn_remarkTheta (by norm_num)) contDiffOn_const contDiffOn_const
        (fun t _ ↦ by rw [remark_auxGamma_apply]; norm_num)
  · refine ⟨contDiffOn_const, contDiffOn_id,
      contDiffOn_remarkC (by norm_num) (by norm_num) (by norm_num), fun t ht ↦ ?_⟩
    have ht1 : (1 : ℝ) ≤ t := ht
    have ht_pos : 0 < t := by linarith
    refine ⟨by rw [remarkA_apply]; norm_num, by rw [remarkM_apply]; exact ht_pos, ?_⟩
    rw [remarkC_apply]
    have hp : 0 < t ^ (remarkExponentQ 2 2 - 1) := Real.rpow_pos_of_pos ht_pos _
    simp only [sub_zero, mul_zero, zero_div, add_zero, div_one]
    positivity
  · refine conditionC1_of_forall fun t ht ↦ ?_
    exact remark_conditionC1_pointwise (lt_trans one_pos ht) (by norm_num) (by norm_num)
  · refine conditionC3_of_forall fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans one_pos ht
    have hda : deriv (remarkA 2) t = 0 := by rw [remarkA_def]; exact (hasDerivAt_const t _).deriv
    have hdc := remark_deriv_remarkC_le_zero (kφ := 0) (kψ := 0) (a := 2) (c₀ := 2) (θ₀ := 1)
      (δ₀ := 15) ht_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num)
    rw [remarkA_apply, hda]
    linarith
  · refine ⟨2, by norm_num, fun t ht ↦ ?_⟩
    have ht1 : (1 : ℝ) ≤ t := ht
    have ht_pos : 0 < t := by linarith
    rw [remarkC_apply]
    have hp : 0 < t ^ (remarkExponentQ 2 2 - 1) := Real.rpow_pos_of_pos ht_pos _
    simp only [sub_zero, mul_zero, zero_div, add_zero, div_one]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 15) hp.le]
  · have hQ1 : shdsAuxQ1 (auxAlpha (remarkDelta 2 2 15)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (auxBeta (remarkLam 1) (remarkTheta 1)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (auxB (remarkLam 1) (remarkTheta 1) (remarkDelta 2 2 15)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (remarkA 2) remarkM (remarkC 0 0 2 2 1 15) 1 = 6 := by
      rw [remark_shdsAuxQ1_eq one_pos (by norm_num) (by norm_num) (by norm_num),
        remark_auxBeta_eq one_ne_zero]
      norm_num
    have hQ2 : shdsAuxQ2 (auxAlpha (remarkDelta 2 2 15)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (auxBeta (remarkLam 1) (remarkTheta 1)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (auxB (remarkLam 1) (remarkTheta 1) (remarkDelta 2 2 15)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (remarkA 2) remarkM 1 = -13 := by
      rw [remark_shdsAuxQ2_eq one_pos (by norm_num) (by norm_num) (by norm_num),
        remark_auxBeta_eq one_ne_zero]
      norm_num
    have hWv : shdsWeightV (auxAlpha (remarkDelta 2 2 15)
          (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
        (remarkA 2) remarkM 1 = 16 := by
      rw [remark_shdsWeightV_eq one_pos (by norm_num) (by norm_num), remarkC_apply]
      norm_num
    have hΛ : cocoercivityConst (-1 / 5) 1 (remarkLam 1 1) (remarkGamma 1 1) = 11 / 16 := by
      rw [cocoercivityConst_def, remarkLam_apply, remarkGamma_apply, omegaConst_def]
      norm_num
    rw [shdsWeightT_apply, hQ1, hQ2, hWv, hΛ]
    norm_num
  · intro hC2
    set WT : ℝ → ℝ := shdsWeightT (-1 / 5) 1 (remarkLam 1) (remarkGamma 1)
      (auxAlpha (remarkDelta 2 2 15) (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
      (auxBeta (remarkLam 1) (remarkTheta 1) (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
      (auxB (remarkLam 1) (remarkTheta 1) (remarkDelta 2 2 15)
        (auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)))
      (remarkA 2) remarkM (remarkC 0 0 2 2 1 15)
    have hWT_eq : ∀ t > 0, WT t =
        (6 * t) * (11 / 16 * t ^ 2) -
          (t * (2 - 15 / t ^ 3) * t) ^ 2 / (2 * ((2 * (15 / t ^ 3) + 2) / 2 * t)) := fun t ht ↦ by
      have hQ1 := remark_shdsAuxQ1_eq (kφ := 0) (kψ := 0) (a := 2) (c₀ := 2) (lam₀ := 1)
        (θ₀ := 1) (δ₀ := 15) ht (by norm_num) (by norm_num) (by norm_num)
      have hQ2 := remark_shdsAuxQ2_eq (kφ := 0) (kψ := 0) (a := 2) (c₀ := 2) (lam₀ := 1)
        (θ₀ := 1) (δ₀ := 15) ht (by norm_num) (by norm_num) (by norm_num)
      have hWv := remark_shdsWeightV_eq (kφ := 0) (kψ := 0) (a := 2) (c₀ := 2) (θ₀ := 1)
        (δ₀ := 15) ht (by norm_num) (by norm_num)
      have hβ := remark_auxBeta_eq (kφ := 0) (kψ := 0) (lam₀ := 1) (θ₀ := 1) ht.ne'
      have hq : remarkExponentQ 2 2 - 1 = (3 : ℕ) := by rw [remarkExponentQ_apply]; norm_num
      have hΛ : cocoercivityConst (-1 / 5) 1 (remarkLam 1 t) (remarkGamma 1 t) =
          11 / 16 * t ^ 2 := by
        rw [cocoercivityConst_def, remarkLam_apply, remarkGamma_apply, omegaConst_def]
        ring
      change shdsAuxQ1 _ _ _ _ _ _ t *
          cocoercivityConst (-1 / 5) 1 (remarkLam 1 t) (remarkGamma 1 t) -
        shdsAuxQ2 _ _ _ _ _ t ^ 2 / (2 * shdsWeightV _ _ _ t) = _
      rw [hQ1, hQ2, hWv, hβ, remarkC_apply, hq, Real.rpow_natCast, hΛ]
      simp only [sub_zero, mul_zero, zero_div, add_zero, sub_self, div_one]
      ring
    have hWT_cont : ContinuousAt WT 1 := by
      let G : ℝ → ℝ := fun t ↦
        (6 * t) * (11 / 16 * t ^ 2) -
          (t * (2 - 15 / t ^ 3) * t) ^ 2 / (2 * ((2 * (15 / t ^ 3) + 2) / 2 * t))
      have hG_cont : ContinuousOn G (Ioi 0) := by
        refine ContinuousOn.sub ?_ (ContinuousOn.div ?_ ?_ fun t ht ↦ ?_)
        · fun_prop
        · refine ContinuousOn.pow ?_ 2
          refine ContinuousOn.mul ?_ continuousOn_id
          refine ContinuousOn.mul continuousOn_id ?_
          exact continuousOn_const.sub
            (continuousOn_const.div (continuousOn_pow 3) fun t ht ↦ (pow_pos ht 3).ne')
        · refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ continuousOn_id)
          refine ContinuousOn.div ?_ continuousOn_const (by norm_num)
          refine ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
          exact continuousOn_const.div (continuousOn_pow 3) fun t ht ↦ (pow_pos ht 3).ne'
        · have ht_pos : 0 < t := ht
          have hp : 0 < t ^ 3 := pow_pos ht_pos 3
          positivity
      have hG_at : ContinuousAt G 1 := hG_cont.continuousAt (Ioi_mem_nhds one_pos)
      have hev : G =ᶠ[𝓝 1] WT := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
        exact (hWT_eq t ht).symm
      exact hG_at.congr hev
    have hWT_at1 : WT 1 = -37 / 32 := by
      have h := hWT_eq 1 one_pos
      norm_num at h ⊢
      exact h
    have hneg_ev : ∀ᶠ t in 𝓝 (1 : ℝ), WT t < 0 := by
      have hlt : WT 1 < 0 := by rw [hWT_at1]; norm_num
      exact hWT_cont.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hneg_ev
    obtain ⟨ε, hε, hball⟩ := hneg_ev
    let U : Set ℝ := Ioo 1 (1 + ε)
    have hU_open : IsOpen U := isOpen_Ioo
    have hU_ne : U.Nonempty := ⟨1 + ε / 2, by linarith, by linarith⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hae : ∀ᵐ t ∂volume, t ∈ Ici (1 : ℝ) → 0 < WT t :=
      (ae_restrict_iff' measurableSet_Ici).mp (hC2.mono fun _ h ↦ h.2)
    have hnull : volume U = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae)
      intro himp
      have hpos := himp ht.1.le
      have hmem : dist t 1 < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [ht.2]
      exact (hball hmem).not_ge hpos.le
    exact hU_pos.ne' hnull

end NonMonotoneCarrierAndCounterexample

/-! ### 2. Sharp repaired compatibility theorem for sufficiently large $t_0$ -/

section RepairedCompatibility

private lemma tendsto_remarkC_atTop {kφ kψ a c₀ θ₀ δ₀ : ℝ}
    (ha : 1 < a) (hc₀ : 0 < c₀) (hkψ : kψ < 1) :
    Tendsto (remarkC kφ kψ a c₀ θ₀ δ₀) atTop (𝓝 c₀) := by
  have hq1 : 0 < remarkExponentQ a c₀ - 1 := by
    have := remarkExponentQ_gt_two ha hc₀; linarith
  have hδ_zero : Tendsto (fun t : ℝ ↦ δ₀ / t ^ (remarkExponentQ a c₀ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hq1)
  have hθ_zero : Tendsto (fun t : ℝ ↦ θ₀ * (kφ - kψ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hN : Tendsto (fun t : ℝ ↦ δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t)
      atTop (𝓝 0) := by
    simpa using hδ_zero.add hθ_zero
  have hD : Tendsto (fun t : ℝ ↦ (1 - kψ) - θ₀ * (kφ - kψ) / t) atTop (𝓝 (1 - kψ)) := by
    simpa using tendsto_const_nhds.sub hθ_zero
  have hgψ : 1 - kψ ≠ 0 := (sub_pos.mpr hkψ).ne'
  have hlim : Tendsto (remarkC kφ kψ a c₀ θ₀ δ₀) atTop
      (𝓝 (a * (0 / (1 - kψ)) + c₀)) := by
    change Tendsto (fun t ↦ a * ((δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) /
      ((1 - kψ) - θ₀ * (kφ - kψ) / t)) + c₀) atTop _
    exact (tendsto_const_nhds.mul (hN.div hD hgψ)).add tendsto_const_nhds
  simpa using hlim

private lemma tendsto_shdsWeightT_div_pow_three {ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ : ℝ}
    (hP : IsAdmissibleRemarkParams ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀) :
    let L_WT : ℝ := (lam₀ ^ 2 * θ₀ / (1 - kψ)) *
      ((a ^ 2 + c₀) * omegaConst ρ ν γ₀ - a ^ 3 * θ₀ / (2 * c₀ * (1 - kψ)))
    0 < L_WT ∧
      Tendsto (fun t ↦
        shdsWeightT ρ ν (remarkLam lam₀) (remarkGamma γ₀)
          (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t / t ^ 3) atTop (𝓝 L_WT) := by
  dsimp only
  obtain ⟨hν, hkψ, hkψφ, hkφ, ha, hc₀, hγ₀, hlam₀, hδ₀, hθ₀, hθ_ub⟩ := hP
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hgψ_pos : 0 < 1 - kψ := sub_pos.mpr (lt_of_le_of_lt hkψφ hkφ)
  have hω_pos : 0 < omegaConst ρ ν γ₀ := omegaConst_pos hν hγ₀
  have hL_pos : 0 < (lam₀ ^ 2 * θ₀ / (1 - kψ)) *
      ((a ^ 2 + c₀) * omegaConst ρ ν γ₀ - a ^ 3 * θ₀ / (2 * c₀ * (1 - kψ))) := by
    have hmul : θ₀ * a ^ 3 < 2 * c₀ * (1 - kψ) * (a ^ 2 + c₀) * omegaConst ρ ν γ₀ :=
      (lt_div_iff₀ (pow_pos ha_pos 3)).mp hθ_ub
    have hsub : 0 < (a ^ 2 + c₀) * omegaConst ρ ν γ₀ - a ^ 3 * θ₀ / (2 * c₀ * (1 - kψ)) := by
      have hden : 0 < 2 * c₀ * (1 - kψ) := by positivity
      rw [sub_pos, div_lt_iff₀ hden]
      nlinarith
    exact mul_pos (div_pos (mul_pos (sq_pos_of_pos hlam₀) hθ₀) hgψ_pos) hsub
  refine ⟨hL_pos, ?_⟩
  have hq1 : 0 < remarkExponentQ a c₀ - 1 := by
    have := remarkExponentQ_gt_two ha hc₀; linarith
  have hδ_zero : Tendsto (fun t : ℝ ↦ δ₀ / t ^ (remarkExponentQ a c₀ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hq1)
  have hθ_zero : Tendsto (fun t : ℝ ↦ θ₀ * (kφ - kψ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hD_lim : Tendsto (fun t : ℝ ↦ (1 - kψ) - θ₀ * (kφ - kψ) / t) atTop (𝓝 (1 - kψ)) := by
    simpa using tendsto_const_nhds.sub hθ_zero
  have hQ1_lim : Tendsto (fun t : ℝ ↦
      (a ^ 2 + c₀ + a * (θ₀ * (kφ - kψ) / t) / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) *
        (lam₀ * θ₀ / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) * (lam₀ * omegaConst ρ ν γ₀))
      atTop (𝓝 ((a ^ 2 + c₀) * (lam₀ * θ₀ / (1 - kψ)) * (lam₀ * omegaConst ρ ν γ₀))) := by
    have hA : Tendsto (fun t : ℝ ↦
        a ^ 2 + c₀ + a * (θ₀ * (kφ - kψ) / t) / ((1 - kψ) - θ₀ * (kφ - kψ) / t))
        atTop (𝓝 (a ^ 2 + c₀)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds.mul hθ_zero).div hD_lim hgψ_pos.ne')
    have hB : Tendsto (fun t : ℝ ↦ lam₀ * θ₀ / ((1 - kψ) - θ₀ * (kφ - kψ) / t))
        atTop (𝓝 (lam₀ * θ₀ / (1 - kψ))) :=
      tendsto_const_nhds.div hD_lim hgψ_pos.ne'
    exact (hA.mul hB).mul tendsto_const_nhds
  have hQ2_lim : Tendsto (fun t : ℝ ↦
      ((a - (δ₀ / t ^ (remarkExponentQ a c₀ - 1)) / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) *
        (lam₀ * θ₀ / ((1 - kψ) - θ₀ * (kφ - kψ) / t))) ^ 2 /
        (2 * (remarkC kφ kψ a c₀ θ₀ δ₀ t / a)))
      atTop (𝓝 ((a * (lam₀ * θ₀ / (1 - kψ))) ^ 2 / (2 * (c₀ / a)))) := by
    have hF1 : Tendsto (fun t : ℝ ↦
        a - (δ₀ / t ^ (remarkExponentQ a c₀ - 1)) / ((1 - kψ) - θ₀ * (kφ - kψ) / t))
        atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub (hδ_zero.div hD_lim hgψ_pos.ne')
    have hF2 : Tendsto (fun t : ℝ ↦ lam₀ * θ₀ / ((1 - kψ) - θ₀ * (kφ - kψ) / t))
        atTop (𝓝 (lam₀ * θ₀ / (1 - kψ))) :=
      tendsto_const_nhds.div hD_lim hgψ_pos.ne'
    have hDen : Tendsto (fun t : ℝ ↦ 2 * (remarkC kφ kψ a c₀ θ₀ δ₀ t / a))
        atTop (𝓝 (2 * (c₀ / a))) :=
      tendsto_const_nhds.mul
        ((tendsto_remarkC_atTop ha hc₀ (lt_of_le_of_lt hkψφ hkφ)).div_const a)
    exact ((hF1.mul hF2).pow 2).div hDen (by positivity)
  have hlim_eq : (a ^ 2 + c₀) * (lam₀ * θ₀ / (1 - kψ)) * (lam₀ * omegaConst ρ ν γ₀) -
      (a * (lam₀ * θ₀ / (1 - kψ))) ^ 2 / (2 * (c₀ / a)) =
      (lam₀ ^ 2 * θ₀ / (1 - kψ)) *
        ((a ^ 2 + c₀) * omegaConst ρ ν γ₀ - a ^ 3 * θ₀ / (2 * c₀ * (1 - kψ))) := by
    field_simp [hgψ_pos.ne', ha_pos.ne', hc₀.ne']
  have hdiff_lim := hlim_eq ▸ (hQ1_lim.sub hQ2_lim)
  refine hdiff_lim.congr' ?_
  have hT_ev : ∀ᶠ t in atTop,
      0 < t ∧ 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_order.mp hD_lim).1 0 hgψ_pos] with t ht hD
    exact ⟨ht, hD⟩
  filter_upwards [hT_ev] with t ⟨ht, hD⟩
  have hQ1 := remark_shdsAuxQ1_eq (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (lam₀ := lam₀)
    (θ₀ := θ₀) (δ₀ := δ₀) ht ha_pos.ne' hδ₀.ne' hD
  have hQ2 := remark_shdsAuxQ2_eq (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (lam₀ := lam₀)
    (θ₀ := θ₀) (δ₀ := δ₀) ht ha_pos.ne' hδ₀.ne' hD
  have hWv := remark_shdsWeightV_eq (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (θ₀ := θ₀)
    (δ₀ := δ₀) ht ha_pos.ne' hδ₀.ne'
  have hβ := remark_auxBeta_eq (kφ := kφ) (kψ := kψ) (lam₀ := lam₀) (θ₀ := θ₀) ht.ne'
  rw [shdsWeightT_apply, hQ1, hQ2, hWv, hβ, cocoercivityConst_def, remarkLam_apply,
    remarkGamma_apply]
  have hc_pos : 0 < remarkC kφ kψ a c₀ θ₀ δ₀ t := by
    have hp : 0 < t ^ (remarkExponentQ a c₀ - 1) := Real.rpow_pos_of_pos ht _
    have hΔ : 0 ≤ kφ - kψ := sub_nonneg.mpr hkψφ
    rw [remarkC_apply]; positivity
  field_simp [ht.ne', hD.ne', ha_pos.ne', hc_pos.ne']

/-- **Sharp repaired compatibility theorem.** For any operators $A, B$ on a real inner product
space $H$ and any admissible parameter tuple satisfying `IsMaximalRhoComonotone ρ A`,
`IsCocoercive ν B`, and `IsAdmissibleRemarkParams`, there exists a threshold $T_0 \ge 1$ such that
for **every** $t_0 \ge T_0$, the Remark 4.1 schedule satisfies
$(1 - k_\psi) - \theta_0 (k_\phi - k_\psi) / t_0 > 0$, `AssumptionH1Full`, `AssumptionH3`,
`LyapunovFuncReg`, and all convergence conditions `(C1)`–`(C12)` simultaneously on
$[t_0, +\infty)$. -/
theorem exists_t0_remarkParams_compatible {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H → Set H} {B : H → H}
    {ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀ : ℝ}
    (hA : IsMaximalRhoComonotone ρ A) (hB : IsCocoercive ν B)
    (hP : IsAdmissibleRemarkParams ρ ν kφ kψ a c₀ γ₀ lam₀ θ₀ δ₀) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t₀ ≥ T₀,
      let Γ := auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)
      let α := auxAlpha (remarkDelta a c₀ δ₀) Γ
      let β := auxBeta (remarkLam lam₀) (remarkTheta θ₀) Γ
      let b := auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀) Γ
      let cFn := remarkC kφ kψ a c₀ θ₀ δ₀
      0 < (1 - kψ) - θ₀ * (kφ - kψ) / t₀ ∧
        AssumptionH1Full ρ ν t₀ γ₀ γ₀ A B (remarkLam lam₀) (remarkGamma γ₀)
          (remarkDelta a c₀ δ₀) (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ) ∧
        AssumptionH3 t₀ α β b ∧
        LyapunovFuncReg t₀ (remarkA a) remarkM cFn ∧
        ConditionC1 t₀ α (remarkA a) remarkM cFn ∧
        ConditionC2 ρ ν t₀ (remarkLam lam₀) (remarkGamma γ₀) α β b (remarkA a) remarkM cFn ∧
        ConditionC3 t₀ (remarkA a) cFn ∧
        ConditionC4 t₀ cFn ∧
        ConditionC5 t₀ (remarkLam lam₀) β (remarkA a) remarkM ∧
        ConditionC6 t₀ (remarkGamma γ₀) remarkM ∧
        ConditionC7 (remarkLam lam₀) (remarkGamma γ₀) remarkM ∧
        ConditionC8 ρ ν t₀ (remarkLam lam₀) (remarkGamma γ₀) α β b (remarkA a) remarkM cFn ∧
        ConditionC9 t₀ (remarkLam lam₀) remarkM ∧
        ConditionC10 ρ ν t₀ (remarkLam lam₀) (remarkGamma γ₀) α β b (remarkA a) remarkM cFn ∧
        ConditionC11 ρ ν (remarkLam lam₀) (remarkGamma γ₀) α β b (remarkA a) remarkM cFn ∧
        ConditionC12 (remarkLam lam₀) β b (remarkA a) cFn remarkM := by
  have hWT_all := tendsto_shdsWeightT_div_pow_three hP
  obtain ⟨hν, hkψ, hkψφ, hkφ, ha, hc₀, hγ₀, hlam₀, hδ₀, hθ₀, -⟩ := hP
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hgψ_pos : 0 < 1 - kψ := sub_pos.mpr (lt_of_le_of_lt hkψφ hkφ)
  have hθΔ : 0 ≤ θ₀ * (kφ - kψ) := mul_nonneg hθ₀.le (sub_nonneg.mpr hkψφ)
  have hω_pos : 0 < omegaConst ρ ν γ₀ := omegaConst_pos hν hγ₀
  set L_WT : ℝ := (lam₀ ^ 2 * θ₀ / (1 - kψ)) *
    ((a ^ 2 + c₀) * omegaConst ρ ν γ₀ - a ^ 3 * θ₀ / (2 * c₀ * (1 - kψ)))
  have hL_WT_pos : 0 < L_WT := hWT_all.1
  have hWT_lim : Tendsto (fun t ↦ shdsWeightT ρ ν (remarkLam lam₀) (remarkGamma γ₀)
      (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t / t ^ 3) atTop (𝓝 L_WT) := hWT_all.2
  obtain ⟨T_WT, hT_WT⟩ := eventually_atTop.mp ((tendsto_order.mp hWT_lim).1 (L_WT / 2)
    (half_lt_self hL_WT_pos))
  let T_D : ℝ := 2 * θ₀ * (kφ - kψ) / (1 - kψ)
  let T₀ : ℝ := max 1 (max θ₀ (max T_D T_WT))
  refine ⟨T₀, le_max_left _ _, fun t₀ ht₀ ↦ ?_⟩
  dsimp only
  have ht₀_ge_one : 1 ≤ t₀ := le_trans (le_max_left _ _) ht₀
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge_one
  have ht₀_ge_θ₀ : θ₀ ≤ t₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht₀
  have ht₀_ge_TD : T_D ≤ t₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) ht₀
  have ht₀_ge_TWT : T_WT ≤ t₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) ht₀
  have hD₀_ge : (1 - kψ) / 2 ≤ (1 - kψ) - θ₀ * (kφ - kψ) / t₀ := by
    have hdiv : θ₀ * (kφ - kψ) / t₀ ≤ (1 - kψ) / 2 := by
      rw [div_le_div_iff₀ ht₀_pos zero_lt_two]
      have hmul : 2 * θ₀ * (kφ - kψ) ≤ (1 - kψ) * t₀ := by
        calc 2 * θ₀ * (kφ - kψ) = T_D * (1 - kψ) := by dsimp only [T_D]; field_simp [hgψ_pos.ne']
          _ ≤ t₀ * (1 - kψ) := mul_le_mul_of_nonneg_right ht₀_ge_TD hgψ_pos.le
          _ = (1 - kψ) * t₀ := mul_comm _ _
      linarith
    linarith
  have hD₀ : 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t₀ := lt_of_lt_of_le (half_pos hgψ_pos) hD₀_ge
  have hD_ge : ∀ t ≥ t₀, (1 - kψ) / 2 ≤ (1 - kψ) - θ₀ * (kφ - kψ) / t := fun t ht ↦ by
    have hdiv := div_le_div_of_nonneg_left hθΔ ht₀_pos ht
    linarith
  have hD_pos : ∀ t ≥ t₀, 0 < (1 - kψ) - θ₀ * (kφ - kψ) / t := fun t ht ↦
    lt_of_lt_of_le (half_pos hgψ_pos) (hD_ge t ht)
  have hD_le : ∀ t ≥ t₀, (1 - kψ) - θ₀ * (kφ - kψ) / t ≤ 1 - kψ := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hnn : 0 ≤ θ₀ * (kφ - kψ) / t := div_nonneg hθΔ ht_pos.le
    linarith
  have hc_pos : ∀ t ≥ t₀, c₀ ≤ remarkC kφ kψ a c₀ θ₀ δ₀ t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hp : 0 < t ^ (remarkExponentQ a c₀ - 1) := Real.rpow_pos_of_pos ht_pos _
    have hDp := hD_pos t ht
    rw [remarkC_apply]
    have hnn : 0 ≤ a * ((δ₀ / t ^ (remarkExponentQ a c₀ - 1) + θ₀ * (kφ - kψ) / t) /
        ((1 - kψ) - θ₀ * (kφ - kψ) / t)) := by positivity
    linarith
  have hWT_ge : ∀ t ≥ t₀, (L_WT / 2) * t ^ 3 ≤
      shdsWeightT ρ ν (remarkLam lam₀) (remarkGamma γ₀)
        (auxAlpha (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have h1 := hT_WT t (le_trans ht₀_ge_TWT ht)
    exact (le_div_iff₀ (pow_pos ht_pos 3)).mp h1.le
  have hH1_core : AssumptionH1Core ρ ν t₀ γ₀ γ₀ A B (remarkLam lam₀) (remarkGamma γ₀) := by
    refine ⟨hA, hν, hB, contDiffOn_remarkLam lam₀ _, contDiffOn_const, hγ₀.1, hγ₀.2, fun t ht ↦ ?_,
      lam₀ * t₀ ^ 2 * omegaConst ρ ν γ₀, by positivity, fun t ht ↦ ?_⟩
    · have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
      exact ⟨by rw [remarkLam_apply]; positivity, ⟨le_rfl, le_rfl⟩⟩
    · have ht1 : t₀ ≤ t := ht
      rw [cocoercivityConst_def, remarkLam_apply, remarkGamma_apply]
      have hsq : t₀ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht₀_pos.le ht1 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hlam₀.le) hω_pos.le
  have hH1_full : AssumptionH1Full ρ ν t₀ γ₀ γ₀ A B (remarkLam lam₀) (remarkGamma γ₀)
      (remarkDelta a c₀ δ₀) (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ) := by
    refine ⟨hH1_core, contDiffOn_remarkDelta ht₀_pos, contDiffOn_remarkTheta ht₀_pos,
      contDiffOn_const, contDiffOn_const, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hθ_ge0 : 0 ≤ remarkTheta θ₀ t := by rw [remarkTheta_apply]; positivity
    have hθ_le1 : remarkTheta θ₀ t ≤ 1 := by
      rw [remarkTheta_apply]; exact (div_le_one ht_pos).mpr (le_trans ht₀_ge_θ₀ ht)
    have hΓ_lt : auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ) t < 1 := by
      rw [← sub_pos, remark_one_sub_auxGamma]; exact hD_pos t ht
    refine ⟨?_, ⟨hθ_ge0, hθ_le1⟩, le_trans hkψ hkψφ, hkψ, hΓ_lt⟩
    rw [remarkDelta_apply]; exact div_pos hδ₀ (Real.rpow_pos_of_pos ht_pos _)
  have hH3 : AssumptionH3 t₀
      (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ))) := by
    refine assumptionH3_auxCoeffs_of_pos hH1_full fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hDp := hD_pos t ht
    have hα := remark_auxAlpha_eq (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (θ₀ := θ₀)
      (δ₀ := δ₀) ht_pos hδ₀.ne'
    have hb := remark_auxB_eq (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (lam₀ := lam₀)
      (θ₀ := θ₀) (δ₀ := δ₀) ht_pos hδ₀.ne'
    have hβ := remark_auxBeta_eq (kφ := kφ) (kψ := kψ) (lam₀ := lam₀) (θ₀ := θ₀) ht_pos.ne'
    have hq_pos : 0 < remarkExponentQ a c₀ :=
      lt_trans zero_lt_two (remarkExponentQ_gt_two ha hc₀)
    have hp : 0 < t ^ remarkExponentQ a c₀ := Real.rpow_pos_of_pos ht_pos _
    refine ⟨?_, ?_, ?_⟩
    · rw [hα]; positivity
    · rw [hb]; positivity
    · rw [hβ]; positivity
  have hReg : LyapunovFuncReg t₀ (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) := by
    refine ⟨contDiffOn_const, contDiffOn_id, contDiffOn_remarkC ht₀_pos hD₀ hθΔ, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    exact ⟨by rw [remarkA_apply]; exact ha_pos, by rw [remarkM_apply]; exact ht_pos,
      lt_of_lt_of_le hc₀ (hc_pos t ht)⟩
  have hC1 : ConditionC1 t₀ (auxAlpha (remarkDelta a c₀ δ₀)
      (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) :=
    conditionC1_of_forall fun t ht ↦
      remark_conditionC1_pointwise (lt_trans ht₀_pos ht) ha_pos.ne' hδ₀.ne'
  have hC2 : ConditionC2 ρ ν t₀ (remarkLam lam₀) (remarkGamma γ₀)
      (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) := by
    refine conditionC2_of_forall fun t ht ↦ ⟨?_, ?_⟩
    · have ht_pos : 0 < t := lt_trans ht₀_pos ht
      rw [remark_shdsWeightV_eq ht_pos ha_pos.ne' hδ₀.ne']
      exact mul_pos (div_pos (lt_of_lt_of_le hc₀ (hc_pos t ht.le)) ha_pos) ht_pos
    · have ht_pos : 0 < t := lt_trans ht₀_pos ht
      exact lt_of_lt_of_le (mul_pos (half_pos hL_WT_pos) (pow_pos ht_pos 3)) (hWT_ge t ht.le)
  have hC3 : ConditionC3 t₀ (remarkA a) (remarkC kφ kψ a c₀ θ₀ δ₀) := by
    refine conditionC3_of_forall fun t ht ↦ ?_
    have hda : deriv (remarkA a) t = 0 := by rw [remarkA_def]; exact (hasDerivAt_const t _).deriv
    have hdc := remark_deriv_remarkC_le_zero (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (θ₀ := θ₀)
      (δ₀ := δ₀) (lt_trans ht₀_pos ht) ha hc₀ hδ₀.le hθ₀.le hkψφ (hD_pos t ht.le)
    rw [remarkA_apply, hda]
    linarith
  have hC4 : ConditionC4 t₀ (remarkC kφ kψ a c₀ θ₀ δ₀) := ⟨c₀, hc₀, hc_pos⟩
  have hC5 : ConditionC5 t₀ (remarkLam lam₀)
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM := by
    refine ⟨⟨a, fun t _ ↦ by rw [remarkA_apply]⟩, ⟨θ₀ / ((1 - kψ) / 2), fun t ht ↦ ?_⟩⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hD_g := hD_ge t ht
    rw [remarkM_apply, remark_auxBeta_eq ht_pos.ne', remarkLam_apply]
    have heq : t * (lam₀ * θ₀ * t / ((1 - kψ) - θ₀ * (kφ - kψ) / t)) / (lam₀ * t ^ 2) =
        θ₀ / ((1 - kψ) - θ₀ * (kφ - kψ) / t) := by
      field_simp [ht_pos.ne', hlam₀.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left hθ₀.le (half_pos hgψ_pos) hD_g
  have hC6 : ConditionC6 t₀ (remarkGamma γ₀) remarkM := by
    refine conditionC6_of_forall (m'High := 1) zero_lt_one (fun t ht ↦ ?_)
      (lt_of_le_of_lt (le_max_left _ _) hγ₀.1) (fun t _ ↦ by rw [remarkGamma_apply])
    have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
    rw [hdm, remarkM_apply]
    exact ⟨le_rfl, le_rfl, le_trans ht₀_ge_one ht.le⟩
  have hC7 : ConditionC7 (remarkLam lam₀) (remarkGamma γ₀) remarkM := by
    constructor
    · refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards with t
      have hdγ : deriv (remarkGamma γ₀) t = 0 := by
        rw [remarkGamma_def]; exact (hasDerivAt_const t _).deriv
      simp [hdγ]
    · refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hd_lam : deriv (remarkLam lam₀) t = 2 * lam₀ * t := by
        rw [remarkLam_def, ((hasDerivAt_pow 2 t).const_mul lam₀).deriv]
        norm_num; ring
      have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
      rw [hd_lam, remarkLam_apply, hdm, remarkM_apply]
      have h1 : |2 * lam₀ * t| / (lam₀ * t ^ 2) = 2 * (1 / t) := by
        rw [abs_of_pos (by positivity)]; field_simp [ht.ne', hlam₀.ne']
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (by positivity)), h1,
        Real.norm_of_nonneg (one_div_nonneg.mpr ht.le)]
  have hq_gt : 2 < remarkExponentQ a c₀ := remarkExponentQ_gt_two ha hc₀
  have hq_pos : 0 < remarkExponentQ a c₀ := lt_trans zero_lt_two hq_gt
  have hC8 : ConditionC8 ρ ν t₀ (remarkLam lam₀) (remarkGamma γ₀)
      (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) := by
    have hα_bigO : auxAlpha (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) =O[atTop]
        (fun t ↦ deriv remarkM t / remarkM t) := by
      let Cα : ℝ := (δ₀ + θ₀ * (kφ - kψ)) / ((1 - kψ) / 2) + remarkExponentQ a c₀
      refine Asymptotics.IsBigO.of_bound Cα ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have ht1 : 1 ≤ t := le_trans ht₀_ge_one ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
      rw [remark_auxAlpha_eq ht_pos hδ₀.ne', hdm, remarkM_apply]
      have hDp := hD_pos t ht
      have hD_g := hD_ge t ht
      have hpow1 : 1 ≤ t ^ (remarkExponentQ a c₀ - 1) := Real.one_le_rpow ht1 (by linarith)
      have hpow_ge : t ≤ t ^ remarkExponentQ a c₀ := by
        calc t = 1 * t := (one_mul t).symm
          _ ≤ t ^ (remarkExponentQ a c₀ - 1) * t := mul_le_mul_of_nonneg_right hpow1 ht_pos.le
          _ = t ^ remarkExponentQ a c₀ := by
              conv_rhs => rw [show remarkExponentQ a c₀ = (remarkExponentQ a c₀ - 1) + 1 by ring]
              rw [Real.rpow_add ht_pos, Real.rpow_one]
      have h1 : δ₀ / t ^ remarkExponentQ a c₀ ≤ δ₀ / t :=
        div_le_div_of_nonneg_left hδ₀.le ht_pos hpow_ge
      have h2 : θ₀ * (kφ - kψ) / t ^ 2 ≤ θ₀ * (kφ - kψ) / t :=
        div_le_div_of_nonneg_left hθΔ ht_pos (by nlinarith)
      have hnum : δ₀ / t ^ remarkExponentQ a c₀ + θ₀ * (kφ - kψ) / t ^ 2 ≤
          (δ₀ + θ₀ * (kφ - kψ)) / t := by
        rw [add_div]
        exact add_le_add h1 h2
      have hquot : (δ₀ / t ^ remarkExponentQ a c₀ + θ₀ * (kφ - kψ) / t ^ 2) /
          ((1 - kψ) - θ₀ * (kφ - kψ) / t) ≤
          ((δ₀ + θ₀ * (kφ - kψ)) / ((1 - kψ) / 2)) * (1 / t) := by
        calc (δ₀ / t ^ remarkExponentQ a c₀ + θ₀ * (kφ - kψ) / t ^ 2) /
              ((1 - kψ) - θ₀ * (kφ - kψ) / t)
            ≤ ((δ₀ + θ₀ * (kφ - kψ)) / t) / ((1 - kψ) / 2) :=
              div_le_div₀ (by positivity) hnum (half_pos hgψ_pos) hD_g
          _ = ((δ₀ + θ₀ * (kφ - kψ)) / ((1 - kψ) / 2)) * (1 / t) := by ring
      have hpos : 0 ≤ (δ₀ / t ^ remarkExponentQ a c₀ + θ₀ * (kφ - kψ) / t ^ 2) /
          ((1 - kψ) - θ₀ * (kφ - kψ) / t) + remarkExponentQ a c₀ / t := by positivity
      rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (one_div_nonneg.mpr ht_pos.le)]
      dsimp only [Cα]
      linarith [show remarkExponentQ a c₀ / t = remarkExponentQ a c₀ * (1 / t) by ring,
        show ((δ₀ + θ₀ * (kφ - kψ)) / ((1 - kψ) / 2) + remarkExponentQ a c₀) * (1 / t) =
          ((δ₀ + θ₀ * (kφ - kψ)) / ((1 - kψ) / 2)) * (1 / t) +
            remarkExponentQ a c₀ * (1 / t) by ring]
    have hβ_bigO : auxBeta (remarkLam lam₀) (remarkTheta θ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) =O[atTop]
        (fun t ↦ remarkM t / deriv remarkM t) := by
      refine Asymptotics.IsBigO.of_bound (lam₀ * θ₀ / ((1 - kψ) / 2)) ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
      have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
      rw [remark_auxBeta_eq ht_pos.ne', hdm, remarkM_apply, div_one]
      have hDp := hD_pos t ht
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) hDp.le),
        Real.norm_of_nonneg ht_pos.le]
      calc lam₀ * θ₀ * t / ((1 - kψ) - θ₀ * (kφ - kψ) / t)
          ≤ lam₀ * θ₀ * t / ((1 - kψ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (half_pos hgψ_pos) (hD_ge t ht)
        _ = (lam₀ * θ₀ / ((1 - kψ) / 2)) * t := by ring
    set B_bd : ℝ := lam₀ * θ₀ * (1 + remarkExponentQ a c₀) / ((1 - kψ) / 2)
    have hB_bd_pos : 0 < B_bd := by dsimp only [B_bd]; positivity
    have hb_bigO : auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound B_bd ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
      have hDp := hD_pos t ht
      rw [remark_auxB_eq ht_pos hδ₀.ne',
        Real.norm_of_nonneg (div_nonneg (by positivity) hDp.le), norm_one, mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (half_pos hgψ_pos) (hD_ge t ht)
    let Cb : ℝ := B_bd ^ 2 / (L_WT / 2)
    refine conditionC8_of_forall hα_bigO hβ_bigO hb_bigO
      (div_pos (sq_pos_of_pos hB_bd_pos) (half_pos hL_WT_pos)) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans ht₀_pos ht
    have hDp := hD_pos t ht.le
    have hb_le : auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t ≤ B_bd := by
      rw [remark_auxB_eq ht_pos hδ₀.ne']
      exact div_le_div_of_nonneg_left (by positivity) (half_pos hgψ_pos) (hD_ge t ht.le)
    have hb_nn : 0 ≤ auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t := by
      rw [remark_auxB_eq ht_pos hδ₀.ne']; positivity
    have hsq := pow_le_pow_left₀ hb_nn hb_le 2
    have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
    have hWT_div : L_WT / 2 ≤ deriv remarkM t * shdsWeightT ρ ν (remarkLam lam₀) (remarkGamma γ₀)
        (auxAlpha (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
        (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t / remarkM t ^ 3 := by
      rw [hdm, one_mul, remarkM_apply]
      exact (le_div_iff₀ (pow_pos ht_pos 3)).mpr (hWT_ge t ht.le)
    calc auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
          (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)) t ^ 2
        ≤ B_bd ^ 2 := hsq
      _ = Cb * (L_WT / 2) := by dsimp only [Cb]; field_simp [hL_WT_pos.ne']
      _ ≤ Cb * _ := mul_le_mul_of_nonneg_left hWT_div (div_nonneg (sq_nonneg _)
          (half_pos hL_WT_pos).le)
  have hC9 : ConditionC9 t₀ (remarkLam lam₀) remarkM :=
    conditionC9_of_forall hlam₀ fun t _ ↦ by rw [remarkLam_apply, remarkM_apply]
  have hC10 : ConditionC10 ρ ν t₀ (remarkLam lam₀) (remarkGamma γ₀)
      (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) := by
    refine conditionC10_of_forall (div_pos hc₀ ha_pos) (half_pos hL_WT_pos) fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans ht₀_pos ht
    have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
    refine ⟨?_, ?_⟩
    · rw [remark_shdsWeightV_eq ht_pos ha_pos.ne' hδ₀.ne', hdm, remarkM_apply, mul_one]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc_pos t ht.le) ha_pos.le)
        ht_pos.le
    · rw [hdm, remarkM_apply, mul_one]
      have hpow : t ^ 2 ≤ t ^ 3 := by nlinarith [le_trans ht₀_ge_one ht.le]
      exact (mul_le_mul_of_nonneg_left hpow (half_pos hL_WT_pos).le).trans (hWT_ge t ht.le)
  have hC11 : ConditionC11 ρ ν (remarkLam lam₀) (remarkGamma γ₀)
      (auxAlpha (remarkDelta a c₀ δ₀) (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) := by
    rw [conditionC11_iff_exists_eventually_ge]
    refine ⟨(L_WT / 2) / lam₀ ^ 2, div_pos (half_pos hL_WT_pos) (sq_pos_of_pos hlam₀), ?_⟩
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
    have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
    rw [hdm, remarkM_apply, one_mul, remarkLam_apply]
    have hrew : t * shdsWeightT ρ ν (remarkLam lam₀) (remarkGamma γ₀)
          (auxAlpha (remarkDelta a c₀ δ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t / (lam₀ * t ^ 2) ^ 2 =
        (shdsWeightT ρ ν (remarkLam lam₀) (remarkGamma γ₀)
          (auxAlpha (remarkDelta a c₀ δ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
            (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
          (remarkA a) remarkM (remarkC kφ kψ a c₀ θ₀ δ₀) t / t ^ 3) / lam₀ ^ 2 := by
      field_simp [ht_pos.ne', hlam₀.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (hT_WT t (le_trans ht₀_ge_TWT ht)).le (sq_nonneg _)
  have hC12 : ConditionC12 (remarkLam lam₀)
      (auxBeta (remarkLam lam₀) (remarkTheta θ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (auxB (remarkLam lam₀) (remarkTheta θ₀) (remarkDelta a c₀ δ₀)
        (auxGamma (remarkTheta θ₀) (remarkPhi kφ) (remarkPsi kψ)))
      (remarkA a) (remarkC kφ kψ a c₀ θ₀ δ₀) remarkM := by
    refine ⟨⟨a ^ 2 + c₀, by positivity, ?_⟩, ?_⟩
    · refine Tendsto.congr (fun t ↦ by rw [remarkA_apply]) ?_
      exact tendsto_const_nhds.add (tendsto_remarkC_atTop ha hc₀ (lt_of_le_of_lt hkψφ hkφ))
    · let K12 : ℝ := lam₀ * θ₀ * (2 + remarkExponentQ a c₀) / ((1 - kψ) / 2) ^ 2
      refine Asymptotics.IsBigO.of_bound (K12 / lam₀) ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht
      have hDp := hD_pos t ht
      have hD_g := hD_ge t ht
      have hdβ := deriv_remark_auxBeta (kφ := kφ) (kψ := kψ) (lam₀ := lam₀) (θ₀ := θ₀) ht_pos hDp
      have hb_eq := remark_auxB_eq (kφ := kφ) (kψ := kψ) (a := a) (c₀ := c₀) (lam₀ := lam₀)
        (θ₀ := θ₀) (δ₀ := δ₀) ht_pos hδ₀.ne'
      have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
      rw [hdβ, hb_eq, hdm, remarkLam_apply, remarkM_apply, mul_one, mul_div_cancel_right₀ _
        (pow_ne_zero 2 ht_pos.ne')]
      have hnum_le : |(lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t)) -
          lam₀ * θ₀ * (1 + remarkExponentQ a c₀) * ((1 - kψ) - θ₀ * (kφ - kψ) / t)| ≤
          lam₀ * θ₀ * (2 + remarkExponentQ a c₀) := by
        have hrew : (lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t)) -
            lam₀ * θ₀ * (1 + remarkExponentQ a c₀) * ((1 - kψ) - θ₀ * (kφ - kψ) / t) =
            -(lam₀ * θ₀ * (remarkExponentQ a c₀ * ((1 - kψ) - θ₀ * (kφ - kψ) / t) +
              θ₀ * (kφ - kψ) / t)) := by ring
        rw [hrew, abs_neg, abs_of_pos]
        · have h1 : (1 - kψ) - θ₀ * (kφ - kψ) / t ≤ 1 := by linarith [hD_le t ht]
          have h2 : θ₀ * (kφ - kψ) / t ≤ 1 - kψ := by linarith
          have h3 : θ₀ * (kφ - kψ) / t ≤ 2 := by linarith
          have hq_le : remarkExponentQ a c₀ * ((1 - kψ) - θ₀ * (kφ - kψ) / t) ≤
              remarkExponentQ a c₀ := by
            simpa using mul_le_mul_of_nonneg_left h1 hq_pos.le
          have hinner : remarkExponentQ a c₀ * ((1 - kψ) - θ₀ * (kφ - kψ) / t) +
              θ₀ * (kφ - kψ) / t ≤ 2 + remarkExponentQ a c₀ := by linarith
          exact mul_le_mul_of_nonneg_left hinner (mul_nonneg hlam₀.le hθ₀.le)
        · have hnn : 0 ≤ θ₀ * (kφ - kψ) / t := div_nonneg hθΔ ht_pos.le
          positivity
      have hsub_eq : lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t) /
            ((1 - kψ) - θ₀ * (kφ - kψ) / t) ^ 2 -
          lam₀ * θ₀ * (1 + remarkExponentQ a c₀) / ((1 - kψ) - θ₀ * (kφ - kψ) / t) =
          (lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t) -
            lam₀ * θ₀ * (1 + remarkExponentQ a c₀) * ((1 - kψ) - θ₀ * (kφ - kψ) / t)) /
            ((1 - kψ) - θ₀ * (kφ - kψ) / t) ^ 2 := by
        field_simp [hDp.ne']
      rw [hsub_eq, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hDp),
        Real.norm_of_nonneg hlam₀.le]
      calc |lam₀ * θ₀ * ((1 - kψ) - 2 * θ₀ * (kφ - kψ) / t) -
              lam₀ * θ₀ * (1 + remarkExponentQ a c₀) * ((1 - kψ) - θ₀ * (kφ - kψ) / t)| /
            ((1 - kψ) - θ₀ * (kφ - kψ) / t) ^ 2
          ≤ (lam₀ * θ₀ * (2 + remarkExponentQ a c₀)) / ((1 - kψ) / 2) ^ 2 :=
            div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos (half_pos hgψ_pos))
              (pow_le_pow_left₀ (half_pos hgψ_pos).le hD_g 2)
        _ = (K12 / lam₀) * lam₀ := by dsimp only [K12]; field_simp [hlam₀.ne']
  exact ⟨hD₀, hH1_full, hH3, hReg, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12⟩

end RepairedCompatibility

/-! ### 3. End-to-end infinite-dimensional non-monotone accelerated weak convergence witness -/

section EndToEndWitness

/-- **End-to-end infinite-dimensional non-monotone accelerated convergence witness.**
On the infinite-dimensional complete real Hilbert space
$H = \ell^2(\mathbb{R}^2 \times \ell^2(\mathbb{N}))$ with maximally $(-1/5)$-comonotone
non-monotone operator $A$ and $1$-cocoercive $B = \mathrm{id}$ (so $\mathrm{zer}(A+B) = \{0\}$),
there exist $t_0 \ge 1$ and explicit Remark 4.1 parameters ($m(t) = t$, $\lambda(t) = t^2$,
$\gamma(t) = 1$, $a = 2$, $c_0 = 2$, $k_\phi = k_\psi = 0$, $\theta_0 = 1$, $\delta_0 = 15$)
jointly satisfying `AssumptionH1Full`, `AssumptionH2`, `AssumptionH3`, `LyapunovFuncReg`, and
`(C1)`–`(C12)` on $[t_0, +\infty)$ such that:
1. Every Cauchy datum $(x_0, u_0) \in H \times H$ admits a unique strong global solution $x$ on
   $[t_0, +\infty)$ enjoying non-increasing Lyapunov energy, global boundedness, velocity decay
   $\|\dot{x}(t)\| = o(1/t)$, splitting-operator decay
   $\|T_{t^2, 1}(x(t))\| = o(1/t^2)$, forward-backward residual convergence
   $R_1(x(t)) \to 0$, almost-everywhere acceleration rate $\|\ddot{x}(t)\| = \mathcal{O}(1/t^2)$,
   anchor-distance limits, and weak convergence to the unique zero $x^* = 0 \in \mathrm{zer}(A+B)$.
2. There exist initial data $(x_0, u_0)$ with $x(t_0) \notin \mathrm{zer}(A + B)$, so the
   converging trajectories are genuinely non-stationary. -/
theorem exists_infiniteDimensional_nonmonotone_accelerated_weak_convergence :
    let H := WithLp 2 (EuclideanSpace ℝ (Fin 2) × lp (fun _ : ℕ ↦ ℝ) 2)
    let Γw := auxGamma (remarkTheta 1) (remarkPhi 0) (remarkPsi 0)
    let αw := auxAlpha (remarkDelta 2 2 15) Γw
    let βw := auxBeta (remarkLam 1) (remarkTheta 1) Γw
    let bw := auxB (remarkLam 1) (remarkTheta 1) (remarkDelta 2 2 15) Γw
    let cw := remarkC 0 0 2 2 1 15
    ¬ FiniteDimensional ℝ H ∧
      ∃ (t₀ : ℝ) (A : H → Set H) (B : H → H),
        1 ≤ t₀ ∧ IsMaximalRhoComonotone (-1 / 5) A ∧ ¬ MonotoneOperator.IsSetMonotone A ∧
        IsCocoercive 1 B ∧
        MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) = {0} ∧
        AssumptionH1Full (-1 / 5) 1 t₀ 1 1 A B (remarkLam 1) (remarkGamma 1)
          (remarkDelta 2 2 15) (remarkTheta 1) (remarkPhi 0) (remarkPsi 0) ∧
        AssumptionH2 A B ∧ AssumptionH3 t₀ αw βw bw ∧
        LyapunovFuncReg t₀ (remarkA 2) remarkM cw ∧
        ConditionC1 t₀ αw (remarkA 2) remarkM cw ∧
        ConditionC2 (-1 / 5) 1 t₀ (remarkLam 1) (remarkGamma 1) αw βw bw (remarkA 2) remarkM cw ∧
        ConditionC3 t₀ (remarkA 2) cw ∧ ConditionC4 t₀ cw ∧
        ConditionC5 t₀ (remarkLam 1) βw (remarkA 2) remarkM ∧
        ConditionC6 t₀ (remarkGamma 1) remarkM ∧
        ConditionC7 (remarkLam 1) (remarkGamma 1) remarkM ∧
        ConditionC8 (-1 / 5) 1 t₀ (remarkLam 1) (remarkGamma 1) αw βw bw (remarkA 2) remarkM cw ∧
        ConditionC9 t₀ (remarkLam 1) remarkM ∧
        ConditionC10 (-1 / 5) 1 t₀ (remarkLam 1) (remarkGamma 1) αw βw bw (remarkA 2) remarkM cw ∧
        ConditionC11 (-1 / 5) 1 (remarkLam 1) (remarkGamma 1) αw βw bw (remarkA 2) remarkM cw ∧
        ConditionC12 (remarkLam 1) βw bw (remarkA 2) cw remarkM ∧
        (∃ x₀ : H, x₀ ∉
          MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) ∧
        ∀ x₀ u₀ : H, ∃ x : ℝ → H,
          IsStrongGlobalSol t₀ A B (remarkLam 1) (remarkGamma 1) αw βw bw x₀ u₀ x ∧
            (∀ y : ℝ → H,
              IsStrongGlobalSol t₀ A B (remarkLam 1) (remarkGamma 1) αw βw bw x₀ u₀ y →
                EqOn y x (Ici t₀)) ∧
            AntitoneOn (lyapunovEnergy t₀ A B (remarkLam 1) (remarkGamma 1) βw
              (remarkA 2) remarkM cw 0 x) (Ici t₀) ∧
            (∃ Mx : ℝ, ∀ t ∈ Ici t₀, ‖x t‖ ≤ Mx) ∧
            ((fun t ↦ ‖deriv x t‖) =o[atTop] (fun t ↦ 1 / t)) ∧
            ((fun t ↦ ‖splittingOp A B (t ^ 2) 1 (x t)‖) =o[atTop] (fun t ↦ 1 / t ^ 2)) ∧
            Tendsto (fun t ↦ fbResidualOp A B 1 (x t)) atTop (𝓝 0) ∧
            ((fun t ↦ ‖deriv (deriv x) t‖) =O[atTop ⊓ ae volume] (fun t ↦ 1 / t ^ 2)) ∧
            ((fun t ↦ ‖MonotoneOperator.yosidaApprox A 1 (x t - B (x t)) + B (x t)‖)
              =o[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
            (∀ xBar ∈
              MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
              ∃ d : ℝ, Tendsto (fun t ↦ ‖x t - xBar‖) atTop (𝓝 d)) ∧
            ∃ xStar ∈
              MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
              Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
                ∀ y : H,
                  Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H y)) →
                    y = xStar := by
  dsimp only
  refine ⟨not_finiteDimensional_remarkSpiralL2Space, ?_⟩
  let A : RemarkSpiralL2Space → Set RemarkSpiralL2Space :=
    MonotoneOperator.ofFun (remarkSpiralL2Map (-1) 2 1)
  let B : RemarkSpiralL2Space → RemarkSpiralL2Space := id
  have hB : IsCocoercive (1 : ℝ) B := fun x y ↦ by simp [B]
  have hH2 : AssumptionH2 A B := by
    refine ⟨0, ?_⟩
    rw [remarkSpiralL2Op_zeroSet_eq_singleton]
    exact Set.mem_singleton 0
  obtain ⟨T₀, hT₀, hcompat⟩ := exists_t0_remarkParams_compatible
    remarkSpiralL2Op_isMaximalRhoComonotone.1 hB isAdmissibleRemarkParams_counterexample
  obtain ⟨-, hH1, hH3, hReg, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12⟩ :=
    hcompat T₀ le_rfl
  refine ⟨T₀, A, B, hT₀, remarkSpiralL2Op_isMaximalRhoComonotone.1,
    remarkSpiralL2Op_isMaximalRhoComonotone.2, hB, remarkSpiralL2Op_zeroSet_eq_singleton,
    hH1, hH2, hH3, hReg, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, ?_, ?_⟩
  · let x_nz : RemarkSpiralL2Space := WithLp.toLp 2 (EuclideanSpace.single 0 (1 : ℝ), 0)
    refine ⟨x_nz, fun hx ↦ ?_⟩
    rw [remarkSpiralL2Op_zeroSet_eq_singleton, Set.mem_singleton_iff] at hx
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg WithLp.fst hx)) 0
    simp [x_nz] at h0
  · intro x₀ u₀
    obtain ⟨x, hxSol, huniq⟩ := existsUnique_strongGlobalSol hH1.core hH2 hH3 x₀ u₀
    have hx0_mem :
        (0 : RemarkSpiralL2Space) ∈
          MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
      rw [remarkSpiralL2Op_zeroSet_eq_singleton]
      exact Set.mem_singleton 0
    obtain ⟨hant, ⟨Mx, hMx⟩, -, -, -⟩ :=
      lyapunovEnergy_bounds_and_integrable hH1.core hH3 hReg hC1 hC2 hC3 hC4 hxSol hx0_mem
    have hMx' : ∃ Mx : ℝ, ∀ t ∈ Ici T₀, ‖x t‖ ≤ Mx :=
      ⟨Mx, fun t ht ↦ by simpa only [sub_zero] using hMx t ht⟩
    have hdx_o := isLittleO_deriv_x_inv_m hH1.core hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
      hC9 hC10 hC11 hxSol
    have hT_o := isLittleO_splittingOp_inv_lam hH1.core hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7
      hC11 hxSol
    have hfb := tendsto_fbResidualOp_zero hH1.core hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11
      hxSol
    have hddx_O := isBigO_ae_deriv_deriv_x hH1.core hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
      hC9 hxSol
    have hyosida_o := isLittleO_yosidaApprox_backward_add_inv_gamma hH1.core hH2 hH3 hReg hC1 hC2
      hC3 hC4 hC5 hC6 hC7 hC11 hxSol
    have hdist := exists_tendsto_norm_sub_zeroSet hH1.core hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC8
      hC10 hC12 hxSol
    have hweak := existsUnique_weak_tendsto_zeroSet hH1.core hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6
      hC7 hC8 hC10 hC11 hC12 hxSol
    refine ⟨x, hxSol, huniq, hant, hMx', ?_, ?_, ?_, ?_, ?_, hdist, hweak⟩
    · simpa [remarkM_def] using hdx_o
    · simpa [remarkLam_def, remarkGamma_def] using hT_o
    · simpa [remarkGamma_def] using hfb
    · have hdm_eq : (fun t ↦ deriv remarkM t / remarkM t ^ 2) = fun t ↦ 1 / t ^ 2 := by
        funext t
        have hdm : deriv remarkM t = 1 := by rw [remarkM_def]; exact (hasDerivAt_id t).deriv
        rw [hdm, remarkM_apply]
      rwa [← hdm_eq]
    · simpa [remarkGamma_def] using hyosida_o

end EndToEndWitness

end Papers.arxiv_2609_02479
