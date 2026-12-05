module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Papers.arxiv_2606_13339.TensorProblem

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality

/-!
# Worst-Case Error, Information Complexity, and Weak Tractability

This module formalizes under standard Lean axioms the worst-case error, information complexity,
and algebraic/exponential $(s, t)$-weak tractability framework for linear tensor product problems
$S = (S_d)_{d \ge 1}$ under arbitrary continuous linear functional evaluations
$\Lambda^{\mathrm{all}}$.

Building on `Papers.«arxiv-2606.13339».TensorProblem`, we define arbitrary algorithms
$A_n(f) = \phi(L_1(f), \dots, L_n(f))$ using $n$ continuous linear functionals
$L_1, \dots, L_n \in \Lambda^{\mathrm{all}}$, their worst-case error over the closed unit ball,
the minimal $n$-th worst-case error $e(n, T)$, and the initial error $e(0, T)$. We prove the
Hilbert-space worst-case error identity $e(n, T) = a_n(T)$ via finite-rank orthogonal projection on
the upper bound and Gelfand-number / symmetry on the lower bound, yielding
$e(n, S_d) = \sqrt{\lambda_{d, n+1}}$ and $e(0, S_d) = \lambda_1^{d/2}$. We then formalize the
absolute (`ABS`) and normalized (`NOR`) error criteria, information complexity
$n^X(\varepsilon, T)$, the scaling relations between `ABS` and `NOR`, and the superlevel-cardinality
formula `(1.1)` relating $n^X(\varepsilon, S_d)$ to tensor-product eigenvalues
$\prod_{k=1}^d \lambda_{j_k}$.
Finally, we define the joint IBC filter $\varepsilon^{-1} + d \to \infty$ on
$(0, 1) \times \mathbb{N}_+$, prove its nontriviality and slice restrictions, and formalize
algebraic and exponential $(s, t)$-weak tractability (`IsAlgWeaklyTractable`,
`IsExpWeaklyTractable`).

## Main declarations

* `Papers.«arxiv-2606.13339».LinearInfoAlgorithm`, `Papers.«arxiv-2606.13339».worstCaseError`,
  `Papers.«arxiv-2606.13339».initialError`,
  `Papers.«arxiv-2606.13339».worstCaseError_eq_singularValue`,
  `Papers.«arxiv-2606.13339».worstCaseError_tensorOp_eq_sqrt`,
  `Papers.«arxiv-2606.13339».initialError_tensorOp_eq`: $\Lambda^{\mathrm{all}}$ algorithms,
  worst-case and initial errors, and the Hilbert-space singular-value identities.
* `Papers.«arxiv-2606.13339».ErrorCriterion`, `Papers.«arxiv-2606.13339».critFactor`,
  `Papers.«arxiv-2606.13339».infoComplexity`,
  `Papers.«arxiv-2606.13339».infoComplexity_abs_eq_nor`,
  `Papers.«arxiv-2606.13339».infoComplexity_abs_mul_initialError`,
  `Papers.«arxiv-2606.13339».infoComplexity_nor_smul`,
  `Papers.«arxiv-2606.13339».infoComplexity_eq_sInf_eigenvalue`,
  `Papers.«arxiv-2606.13339».infoComplexity_eq_ncard`: absolute/normalized error criteria,
  information complexity, scaling identities, and equation `(1.1)`.
* `Papers.«arxiv-2606.13339».IBCDomain`, `Papers.«arxiv-2606.13339».tractabilityFilter`,
  `Papers.«arxiv-2606.13339».tendsto_tractabilityFilter_nhds_zero_iff`,
  `Papers.«arxiv-2606.13339».IsAlgWeaklyTractable`,
  `Papers.«arxiv-2606.13339».IsExpWeaklyTractable`,
  `Papers.«arxiv-2606.13339».posLog_natCast_eq_log`: joint IBC tractability filter, slice
  convergence lemmas, and algebraic/exponential $(s, t)$-weak tractability predicates.

## Source correspondence

From `wt8.tex` (Section 1.1, lines 366–432):
* Lines 366–410 ($\Lambda^{\mathrm{all}}$, $A_{n, d}$, $e(n, d)$, $e(0, d)$, $\mathrm{CRI}_d$,
  $n^X(\varepsilon, S_d)$, `\label{1.1}`): `LinearInfoAlgorithm`, `algoWorstCaseErrorENNReal`,
  `worstCaseError`, `initialError`, `worstCaseError_eq_singularValue`,
  `worstCaseError_tensorOp_eq_sqrt`, `initialError_tensorOp_eq`, `ErrorCriterion`, `critFactor`,
  `infoComplexity`, `infoComplexity_abs_eq_nor`, `infoComplexity_abs_mul_initialError`,
  `infoComplexity_nor_smul`, `infoComplexity_eq_sInf_eigenvalue`, `infoComplexity_eq_ncard`.
* Lines 412–432 (ALG-$(s, t)$-WT and EXP-$(s, t)$-WT as $\varepsilon^{-1} + d \to \infty$):
  `IBCDomain`, `tractabilityFilter`, `tendsto_tractabilityFilter_nhds_zero_iff`,
  `IsAlgWeaklyTractable`, `IsExpWeaklyTractable`, `posLog_natCast_eq_log`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_13339

/-! ### Worst-case error under $\Lambda^{\mathrm{all}}$ and information complexity -/

section WorstCaseAndComplexity

/-- A general algorithm $A_n(f) = \phi(L_1(f), \dots, L_n(f))$ using $n$ continuous linear
functional evaluations $L_1, \dots, L_n \in \Lambda^{\mathrm{all}} = E^*$ and an arbitrary
reconstruction map $\phi : \mathbb{R}^n \to F$. -/
structure LinearInfoAlgorithm (E F : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) where
  /-- The $n$ continuous linear functional evaluations $L_1, \dots, L_n \in E^*$. -/
  info : Fin n → (E →L[ℝ] ℝ)
  /-- Arbitrary (not necessarily linear or continuous) reconstruction map $\phi : \mathbb{R}^n
  \to F$. -/
  phi : (Fin n → ℝ) → F

/-- Evaluation of a `LinearInfoAlgorithm` at an input $f \in E$:
$A_n(f) = \phi(L_1(f), \dots, L_n(f))$. -/
def LinearInfoAlgorithm.eval {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : LinearInfoAlgorithm E F n) (f : E) : F :=
  A.phi (fun i ↦ A.info i f)

@[simp, grind =] theorem LinearInfoAlgorithm.eval_apply {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (A : LinearInfoAlgorithm E F n) (f : E) :
    A.eval f = A.phi (fun i ↦ A.info i f) := rfl

/-- Worst-case error of a single algorithm $A_n$ over the closed unit ball $\|f\|_E \le 1$, valued
in $\mathbb{R}_{\ge 0}^\infty$ so that unbounded reconstruction maps $\phi$ receive value $\infty$
rather than a totalized `sSup` default. -/
noncomputable def algoWorstCaseErrorENNReal {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (T : E →L[ℝ] F)
    (A : LinearInfoAlgorithm E F n) : ℝ≥0∞ :=
  ⨆ f : {f : E // ‖f‖ ≤ 1}, ‖T f - A.eval f‖ₑ

/-- Definitional formula for `algoWorstCaseErrorENNReal`. -/
theorem algoWorstCaseErrorENNReal_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (T : E →L[ℝ] F)
    (A : LinearInfoAlgorithm E F n) :
    algoWorstCaseErrorENNReal T A = ⨆ f : {f : E // ‖f‖ ≤ 1}, ‖T f - A.eval f‖ₑ := rfl

/-- The $n$-th minimal worst-case error $e(n, T) = \inf_{A_n} \sup_{\|f\| \le 1} \|T f - A_n(f)\|$
over all algorithms using $n$ evaluations from $\Lambda^{\mathrm{all}}$. -/
noncomputable def worstCaseError {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (n : ℕ) : ℝ :=
  (⨅ A : LinearInfoAlgorithm E F n, algoWorstCaseErrorENNReal T A).toReal

/-- Definitional formula for `worstCaseError`. -/
theorem worstCaseError_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (n : ℕ) :
    worstCaseError T n =
      (⨅ A : LinearInfoAlgorithm E F n, algoWorstCaseErrorENNReal T A).toReal := rfl

/-- Initial error $e(0, T) = e(0)$ with zero information evaluations. -/
noncomputable def initialError {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : ℝ :=
  worstCaseError T 0

/-- Definitional formula for `initialError`. -/
theorem initialError_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    initialError T = worstCaseError T 0 := rfl

/-- Nonnegativity of `worstCaseError`. -/
theorem worstCaseError_nonneg {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (n : ℕ) :
    0 ≤ worstCaseError T n :=
  ENNReal.toReal_nonneg

private theorem iSup_unitBall_enorm_eq {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    (⨆ f : {f : E // ‖f‖ ≤ 1}, ‖L f‖ₑ) = ‖L‖ₑ := by
  refine le_antisymm (iSup_le fun f ↦ ?_) ?_
  · rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using L.le_opNorm_of_le f.2
  · rw [eNorm_eq_nnNorm]
    refine ENNReal.coe_le_iff.mpr fun r hr ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    refine L.opNorm_le_bound r.coe_nonneg fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · have : ‖L x‖ = 0 := by
        have := L.le_opNorm_of_le hx0.symm.le
        linarith [norm_nonneg (L x)]
      rw [this, ← hx0, mul_zero]
    · let u : E := ‖x‖⁻¹ • x
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
      have hle : ‖L u‖ₑ ≤ (r : ℝ≥0∞) :=
        (le_iSup (fun v : {v : E // ‖v‖ ≤ 1} ↦ ‖L v‖ₑ) ⟨u, hu⟩).trans_eq hr
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, map_smul,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_le_iff₀ hx_pos, mul_comm] at hle
      exact hle

/-- **Hilbert-space worst-case error theorem.** For any bounded linear operator $T : E \to F$ from
a real Hilbert space $E$ into a real inner product space $F$, the $n$-th minimal worst-case error
$e(n, T)$ over all (possibly nonlinear and adaptive-free) algorithms using $n$ continuous linear
functionals from $\Lambda^{\mathrm{all}}$ equals the $n$-th approximation / Gelfand / singular
number $a_n(T)$. -/
theorem worstCaseError_eq_singularValue {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →L[ℝ] F) (n : ℕ) :
    worstCaseError T n = (T.singularValue n : ℝ) := by
  have h_inf_lt_top : (⨅ A : LinearInfoAlgorithm E F n, algoWorstCaseErrorENNReal T A) < ⊤ := by
    let A₀ : LinearInfoAlgorithm E F n := ⟨fun _ ↦ 0, fun _ ↦ 0⟩
    refine (iInf_le _ A₀).trans_lt ?_
    have h0 : algoWorstCaseErrorENNReal T A₀ = ‖T‖ₑ := by
      simpa [algoWorstCaseErrorENNReal, A₀, LinearInfoAlgorithm.eval] using iSup_unitBall_enorm_eq T
    rw [h0, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_top
  refine le_antisymm ?_ ?_
  · rw [worstCaseError_def]
    refine ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg _) ?_
    rw [ENNReal.ofReal_coe_nnreal]
    have hle_R : ∀ R : E →L[ℝ] F, R.rank ≤ n →
        (⨅ A : LinearInfoAlgorithm E F n, algoWorstCaseErrorENNReal T A) ≤ ‖T - R‖ₑ := by
      intro R hR
      let V : Submodule ℝ F := LinearMap.range (R : E →ₗ[ℝ] F)
      have hV_fin : Module.Finite ℝ V :=
        Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
      have hV_fd : FiniteDimensional ℝ V := hV_fin
      have hm_le : Module.finrank ℝ V ≤ n := by
        have h1 : (Module.finrank ℝ V : Cardinal) = R.rank := Module.finrank_eq_rank ℝ V
        exact Nat.cast_le.mp (h1.trans_le hR)
      let bV := stdOrthonormalBasis ℝ V
      let info : Fin n → (E →L[ℝ] ℝ) := fun k ↦
        if hk : (k : ℕ) < Module.finrank ℝ V then
          (innerSL ℝ ((bV ⟨k, hk⟩ : V) : F)).comp R
        else 0
      let phi : (Fin n → ℝ) → F := fun y ↦
        ∑ j : Fin (Module.finrank ℝ V), y ⟨j.1, j.2.trans_le hm_le⟩ • ((bV j : V) : F)
      let A : LinearInfoAlgorithm E F n := ⟨info, phi⟩
      have hA_eval : ∀ f : E, A.eval f = R f := fun f ↦ by
        simp only [A, LinearInfoAlgorithm.eval, phi, info]
        have h_coe : ∀ j : Fin (Module.finrank ℝ V),
            (if hk : (j : ℕ) < Module.finrank ℝ V then
              (innerSL ℝ ((bV ⟨j, hk⟩ : V) : F)).comp R else 0) f =
              ⟪(bV j : V), (⟨R f, LinearMap.mem_range_self _ f⟩ : V)⟫_ℝ := fun j ↦ by
          simp only [dite_eq_left j.2]; rfl
        simp_rw [h_coe]
        have hrepr := bV.sum_repr (⟨R f, LinearMap.mem_range_self _ f⟩ : V)
        have hval := congrArg Subtype.val hrepr
        simpa [bV.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul] using hval
      refine (iInf_le _ A).trans ?_
      have heq : algoWorstCaseErrorENNReal T A = ‖T - R‖ₑ := by
        simp_rw [algoWorstCaseErrorENNReal_def, hA_eval, ← sub_apply]
        exact iSup_unitBall_enorm_eq (T - R)
      exact heq.le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨R, hR, hlt⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt
      (lt_add_of_pos_right (T.singularValue n) hε)
    calc (⨅ A : LinearInfoAlgorithm E F n, algoWorstCaseErrorENNReal T A)
        ≤ ‖T - R‖ₑ := hle_R R hR
      _ = (‖T - R‖₊ : ℝ≥0∞) := eNorm_eq_nnNorm _
      _ ≤ ((T.singularValue n + ε : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hlt.le
      _ = ↑(T.singularValue n) + ↑ε := ENNReal.coe_add _ _
  · have h_gelf : (T.singularValue n : ℝ≥0∞) = (T.gelfandNumber n : ℝ≥0∞) := by
      rw [T.gelfandNumber_eq_singularValue]
    suffices hle : (T.gelfandNumber n : ℝ≥0∞) ≤
        ⨅ A : LinearInfoAlgorithm E F n, algoWorstCaseErrorENNReal T A by
      rw [worstCaseError_def, ← ENNReal.ofReal_le_iff_le_toReal h_inf_lt_top.ne,
        ENNReal.ofReal_coe_nnreal, h_gelf]
      exact hle
    refine le_iInf fun A ↦ ?_
    let L : E →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i ↦ (A.info i).toLinearMap
    let K : Submodule ℝ E := LinearMap.ker L
    have hK_fin : Module.Finite ℝ (E ⧸ K) :=
      Module.Finite.equiv L.quotKerEquivRange.symm
    have hK_fd : FiniteDimensional ℝ (E ⧸ K) := hK_fin
    have hK_codim : Module.rank ℝ (E ⧸ K) ≤ n := by
      rw [← Module.finrank_eq_rank ℝ (E ⧸ K), Nat.cast_le]
      calc Module.finrank ℝ (E ⧸ K) = Module.finrank ℝ (LinearMap.range L) :=
            L.quotKerEquivRange.finrank_eq
        _ ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
        _ = n := Module.finrank_fin_fun ℝ
    have hgelf_le : T.gelfandNumber n ≤ ‖T.comp K.subtypeL‖₊ :=
      T.gelfandNumber_le hK_codim
    refine (ENNReal.coe_le_coe.mpr hgelf_le).trans ?_
    rw [← eNorm_eq_nnNorm, ← iSup_unitBall_enorm_eq (T.comp K.subtypeL)]
    refine iSup_le fun ⟨g, hg⟩ ↦ ?_
    have hgE : ‖(g : E)‖ ≤ 1 := hg
    have hngE : ‖-(g : E)‖ ≤ 1 := by rwa [norm_neg]
    have hAg : A.eval (g : E) = A.eval 0 := by
      have hgK : (g : E) ∈ K := g.2
      have hLg : L (g : E) = 0 := LinearMap.mem_ker.mp hgK
      have hi : (fun i ↦ A.info i (g : E)) = fun i ↦ A.info i 0 := by
        ext i; rw [map_zero]; exact congr_fun hLg i
      simp only [LinearInfoAlgorithm.eval]; rw [hi]
    have hAng : A.eval (-(g : E)) = A.eval 0 := by
      have hngK : -(g : E) ∈ K := K.neg_mem g.2
      have hLng : L (-(g : E)) = 0 := LinearMap.mem_ker.mp hngK
      have hi : (fun i ↦ A.info i (-(g : E))) = fun i ↦ A.info i 0 := by
        ext i; rw [map_zero]; exact congr_fun hLng i
      simp only [LinearInfoAlgorithm.eval]; rw [hi]
    have htri : 2 * ‖T (g : E)‖ ≤ ‖T (g : E) - A.eval 0‖ + ‖T (-(g : E)) - A.eval 0‖ := by
      have hsum : (T (g : E) - A.eval 0) - (T (-(g : E)) - A.eval 0) = (2 : ℝ) • T (g : E) := by
        rw [map_neg, two_smul ℝ]; abel
      calc 2 * ‖T (g : E)‖ = ‖(2 : ℝ) • T (g : E)‖ := by
            rw [norm_smul, Real.norm_ofNat]
        _ = ‖(T (g : E) - A.eval 0) - (T (-(g : E)) - A.eval 0)‖ := by rw [← hsum]
        _ ≤ ‖T (g : E) - A.eval 0‖ + ‖T (-(g : E)) - A.eval 0‖ := norm_sub_le _ _
    have hmax : ‖T (g : E)‖ ≤ max ‖T (g : E) - A.eval 0‖ ‖T (-(g : E)) - A.eval 0‖ := by
      rcases le_total ‖T (g : E) - A.eval 0‖ ‖T (-(g : E)) - A.eval 0‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    rcases le_total ‖T (g : E) - A.eval 0‖ ‖T (-(g : E)) - A.eval 0‖ with h | h
    · rw [max_eq_right h] at hmax
      have he : ‖(T.comp K.subtypeL) g‖ₑ ≤ ‖T (-(g : E)) - A.eval (-(g : E))‖ₑ := by
        rw [hAng, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        exact hmax
      exact he.trans
        (le_iSup (fun f : {f : E // ‖f‖ ≤ 1} ↦ ‖T f - A.eval f‖ₑ) ⟨-(g : E), hngE⟩)
    · rw [max_eq_left h] at hmax
      have he : ‖(T.comp K.subtypeL) g‖ₑ ≤ ‖T (g : E) - A.eval (g : E)‖ₑ := by
        rw [hAg, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        exact hmax
      exact he.trans
        (le_iSup (fun f : {f : E // ‖f‖ ≤ 1} ↦ ‖T f - A.eval f‖ₑ) ⟨(g : E), hgE⟩)

/-- Initial error on Hilbert spaces equals the operator norm: $e(0, T) = \|T\|$. -/
theorem initialError_eq_norm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) :
    initialError T = ‖T‖ := by
  rw [initialError_def, worstCaseError_eq_singularValue, ContinuousLinearMap.singularValue_zero,
    coe_nnNorm]

/-- For the $d$-fold tensor operator $S_d = S_1^{\widehat{\otimes} d}$ on Hilbert spaces,
$e(n, S_d) = \sqrt{\lambda_{d, n+1}}$. -/
theorem worstCaseError_tensorOp_eq_sqrt {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) (n : ℕ) :
    worstCaseError (tensorOp S₁ d) n = Real.sqrt (tensorEigenvalue S₁ d n.succPNat) := by
  rw [worstCaseError_eq_singularValue, tensorEigenvalue_def, Nat.natPred_succPNat,
    Real.sqrt_sq (NNReal.coe_nonneg _)]

/-- For the $d$-fold tensor operator $S_d = S_1^{\widehat{\otimes} d}$ on Hilbert spaces, the
initial error satisfies $e(0, S_d) = \sqrt{\lambda_{d, 1}} = \lambda_1^{d/2}$. -/
theorem initialError_tensorOp_eq {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) :
    initialError (tensorOp S₁ d) = Real.sqrt (tensorEigenvalue S₁ d 1) ∧
      initialError (tensorOp S₁ d) = (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2) := by
  have h1 : initialError (tensorOp S₁ d) = Real.sqrt (tensorEigenvalue S₁ d 1) :=
    worstCaseError_tensorOp_eq_sqrt S₁ d 0
  refine ⟨h1, ?_⟩
  rw [initialError_eq_norm, norm_tensorOp, univariateEigenvalue_one, ← Real.rpow_natCast ‖S₁‖,
    ← Real.rpow_natCast ‖S₁‖, ← Real.rpow_mul (norm_nonneg S₁)]
  congr 1; ring

/-- Error criterion $X \in \{\mathrm{ABS}, \mathrm{NOR}\}$ in information-based complexity. -/
inductive ErrorCriterion : Type
  /-- Absolute error criterion ($\mathrm{CRI}_d = 1$). -/
  | abs : ErrorCriterion
  /-- Normalized error criterion ($\mathrm{CRI}_d = e(0, d)$). -/
  | nor : ErrorCriterion
  deriving DecidableEq

/-- The error-criterion scaling factor $\mathrm{CRI}(T)$: $1$ for `ErrorCriterion.abs` and
`initialError T` for `ErrorCriterion.nor`. -/
noncomputable def critFactor {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (X : ErrorCriterion) (T : E →L[ℝ] F) : ℝ :=
  match X with
  | .abs => 1
  | .nor => initialError T

@[simp, grind =] theorem critFactor_abs {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : critFactor .abs T = 1 := rfl

@[simp, grind =] theorem critFactor_nor {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    critFactor .nor T = initialError T := rfl

/-- The information complexity
$n^X(\varepsilon, T) = \min \{n \in \mathbb{N} \mid e(n, T) \le \varepsilon \cdot \mathrm{CRI}(T)\}$
for error criterion $X \in \{\mathrm{ABS}, \mathrm{NOR}\}$. -/
noncomputable def infoComplexity {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (X : ErrorCriterion) (ε : ℝ)
    (T : E →L[ℝ] F) : ℕ :=
  sInf {n : ℕ | worstCaseError T n ≤ ε * critFactor X T}

/-- Definitional formula for `infoComplexity`. -/
theorem infoComplexity_def {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (X : ErrorCriterion) (ε : ℝ)
    (T : E →L[ℝ] F) :
    infoComplexity X ε T = sInf {n : ℕ | worstCaseError T n ≤ ε * critFactor X T} := rfl

/-- When $\|T\| = 1$ on Hilbert spaces, absolute and normalized information complexities coincide:
$n^{\mathrm{ABS}}(\varepsilon, T) = n^{\mathrm{NOR}}(\varepsilon, T)$. -/
theorem infoComplexity_abs_eq_nor {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : E →L[ℝ] F}
    (hT : ‖T‖ = 1) (ε : ℝ) :
    infoComplexity .abs ε T = infoComplexity .nor ε T := by
  simp [infoComplexity_def, initialError_eq_norm, hT]

/-- Relation between absolute and normalized complexity:
$n^{\mathrm{ABS}}(\varepsilon \cdot e(0, T), T) = n^{\mathrm{NOR}}(\varepsilon, T)$. -/
theorem infoComplexity_abs_mul_initialError {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (ε : ℝ) (T : E →L[ℝ] F) :
    infoComplexity .abs (ε * initialError T) T = infoComplexity .nor ε T := by
  simp [infoComplexity_def]

/-- Positive scalar invariance of normalized information complexity on Hilbert spaces:
$n^{\mathrm{NOR}}(\varepsilon, c T) = n^{\mathrm{NOR}}(\varepsilon, T)$ for $c > 0$. -/
theorem infoComplexity_nor_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {c : ℝ} (hc : 0 < c)
    (ε : ℝ) (T : E →L[ℝ] F) :
    infoComplexity .nor ε (c • T) = infoComplexity .nor ε T := by
  simp only [infoComplexity_def, critFactor_nor, initialError_eq_norm,
    worstCaseError_eq_singularValue, ContinuousLinearMap.singularValue_smul, NNReal.coe_mul,
    coe_nnNorm, norm_smul, Real.norm_of_nonneg hc.le]
  congr 1; ext n; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Rescaling formula for absolute information complexity on Hilbert spaces:
$n^{\mathrm{ABS}}(\varepsilon, T) = n^{\mathrm{ABS}}(\varepsilon / c, c^{-1} T)$ for $c > 0$. -/
theorem infoComplexity_abs_div_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {c : ℝ} (hc : 0 < c)
    (ε : ℝ) (T : E →L[ℝ] F) :
    infoComplexity .abs ε T = infoComplexity .abs (ε / c) (c⁻¹ • T) := by
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  simp only [infoComplexity_def, critFactor_abs, mul_one, worstCaseError_eq_singularValue,
    ContinuousLinearMap.singularValue_smul, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg hcinv.le, div_eq_inv_mul, mul_le_mul_iff_right₀ hcinv]

/-- Eigenvalue characterization of information complexity for $S_d$: for $\varepsilon \ge 0$,
$n^X(\varepsilon, S_d) = \min \{n \in \mathbb{N} \mid \lambda_{d, n+1} \le \varepsilon^2
\mathrm{CRI}_d^2\}$. -/
theorem infoComplexity_eq_sInf_eigenvalue {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (X : ErrorCriterion) {ε : ℝ} (hε : 0 ≤ ε) (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) :
    infoComplexity X ε (tensorOp S₁ d) =
      sInf {n : ℕ | tensorEigenvalue S₁ d n.succPNat ≤
        ε ^ 2 * (critFactor X (tensorOp S₁ d)) ^ 2} := by
  have hcri : 0 ≤ critFactor X (tensorOp S₁ d) := by
    cases X with
    | abs => exact zero_le_one
    | nor => exact worstCaseError_nonneg _ 0
  have hrhs : 0 ≤ ε * critFactor X (tensorOp S₁ d) := mul_nonneg hε hcri
  rw [infoComplexity_def]
  congr 1; ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, worstCaseError_tensorOp_eq_sqrt, ← mul_pow,
    Real.sqrt_le_left hrhs]

/-- **Superlevel-cardinality formula (`\label{1.1}`).** For a compact operator $S_1 : H_1 \to G_1$
on a real Hilbert space $H_1$, whenever $\varepsilon > 0$ and $\mathrm{CRI}_d > 0$, the information
complexity $n^X(\varepsilon, S_d)$ equals both the number of ordered eigenvalues
$\lambda_{d, n+1} > \varepsilon^2 \mathrm{CRI}_d^2$ and the number of multi-indices
$\mathbf{j} \in \mathbb{N}_+^d$ with $\lambda_{j_1} \cdots \lambda_{j_d} > \varepsilon^2
\mathrm{CRI}_d^2$. -/
theorem infoComplexity_eq_ncard {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (X : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) (d : ℕ+)
    (hcri : 0 < critFactor X (tensorOp S₁ d)) :
    infoComplexity X ε (tensorOp S₁ d) =
      {bsj : Fin d → ℕ+ |
        ε ^ 2 * (critFactor X (tensorOp S₁ d)) ^ 2 < tensorProductEigenvalue S₁ d bsj}.ncard := by
  set τ : ℝ := ε ^ 2 * (critFactor X (tensorOp S₁ d)) ^ 2
  have hτ : 0 < τ := mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hcri)
  rw [infoComplexity_eq_sInf_eigenvalue X hε.le S₁ d]
  set k : ℕ := {bsj : Fin d → ℕ+ | τ < tensorProductEigenvalue S₁ d bsj}.ncard
  have hset := setOf_lt_tensorEigenvalue hS₁ d hτ
  have hcompl : {n : ℕ | tensorEigenvalue S₁ d n.succPNat ≤ τ} = Set.Ici k := by
    ext n
    have hmem := Set.ext_iff.mp hset n
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hmem
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← not_lt, hmem, k]
  rw [hcompl]
  exact csInf_Ici

/-- Under normalized error with $\lambda_1 > 0$ and $\varepsilon \ge 1$, the information complexity
$n^{\mathrm{NOR}}(\varepsilon, S_d)$ vanishes. -/
theorem infoComplexity_nor_eq_zero_of_one_le {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (S₁ : H₁ →L[ℝ] G₁) (d : ℕ+) {ε : ℝ} (hε : 1 ≤ ε) :
    infoComplexity .nor ε (tensorOp S₁ d) = 0 := by
  rw [infoComplexity_def, Nat.sInf_eq_zero]
  left
  rw [Set.mem_ofPred_eq, critFactor_nor, ← initialError_def]
  exact le_mul_of_one_le_left (worstCaseError_nonneg _ 0) hε

end WorstCaseAndComplexity

/-! ### Joint tractability filter $\varepsilon^{-1} + d \to \infty$ and $(s, t)$-weak tractability
-/

section Tractability

/-- The IBC domain $(0, 1) \times \mathbb{N}_+$ of pairs $(\varepsilon, d)$ with
$\varepsilon \in (0, 1)$ and dimension $d \in \mathbb{N}_+$. -/
abbrev IBCDomain : Type := Set.Ioo (0 : ℝ) 1 × ℕ+

/-- The joint IBC tractability filter $\varepsilon^{-1} + d \to \infty$ on
$(0, 1) \times \mathbb{N}_+$. -/
noncomputable def tractabilityFilter : Filter IBCDomain :=
  Filter.comap (fun p : IBCDomain ↦ (p.1 : ℝ)⁻¹ + (p.2 : ℝ)) atTop

/-- Definitional formula for `tractabilityFilter`. -/
theorem tractabilityFilter_def :
    tractabilityFilter = Filter.comap (fun p : IBCDomain ↦ (p.1 : ℝ)⁻¹ + (p.2 : ℝ)) atTop := rfl

/-- The joint filter `tractabilityFilter` is nontrivial (`NeBot`), since for any threshold $R$ one
can take $\varepsilon = 1/2$ and a sufficiently large dimension $d \in \mathbb{N}_+$. -/
instance instNeBotTractabilityFilter : Filter.NeBot tractabilityFilter := by
  rw [tractabilityFilter_def, Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨R, hR⟩ := mem_atTop_sets.mp ht
  let d : ℕ+ := (Nat.ceil (max 0 R) + 1).succPNat
  have heps : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨(⟨1 / 2, heps⟩, d), hR _ ?_⟩
  have h1 : R ≤ (Nat.ceil (max 0 R) : ℝ) := (le_max_right 0 R).trans (Nat.le_ceil _)
  have h2 : ((Nat.ceil (max 0 R) : ℝ) + 2) = (d : ℝ) := by
    change (Nat.ceil (max 0 R) : ℝ) + 2 = ((Nat.ceil (max 0 R) + 1 + 1 : ℕ) : ℝ)
    push_cast; ring
  have h3 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  change R ≤ ((1 / 2 : ℝ))⁻¹ + (d : ℝ)
  linarith

/-- Epsilon-delta characterization of convergence to $0$ along `tractabilityFilter`. -/
theorem tendsto_tractabilityFilter_nhds_zero_iff {f : IBCDomain → ℝ} :
    Tendsto f tractabilityFilter (𝓝 0) ↔
      ∀ δ > 0, ∃ R : ℝ, ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ+),
        R ≤ ε⁻¹ + (d : ℝ) → |f (⟨ε, hε⟩, d)| < δ := by
  rw [Metric.tendsto_nhds]
  simp only [tractabilityFilter_def, eventually_comap, eventually_atTop, Prod.forall,
    Subtype.forall, Real.dist_eq, sub_zero]
  constructor
  · intro h δ hδ
    obtain ⟨R, hR⟩ := h δ hδ
    exact ⟨R, fun ε hε d hle ↦ hR (ε⁻¹ + (d : ℝ)) hle ε hε d rfl⟩
  · intro h δ hδ
    obtain ⟨R, hR⟩ := h δ hδ
    exact ⟨R, fun b hb ε hε d heq ↦ hR ε hε d (heq ▸ hb)⟩

/-- Restricting a limit along `tractabilityFilter` to a fixed tolerance $\varepsilon \in (0, 1)$
gives convergence as $d \to \infty$. -/
theorem Tendsto.comp_fixed_eps {α : Type*} {f : IBCDomain → α} {l : Filter α}
    (hf : Tendsto f tractabilityFilter l) (ε : Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun d : ℕ+ ↦ f (ε, d)) atTop l := by
  refine hf.comp ?_
  rw [tractabilityFilter_def, tendsto_comap_iff]
  have hcast : Tendsto (fun d : ℕ+ ↦ (d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
      eventually_atTop.mpr ⟨N.succPNat, fun d hd ↦ le_trans (Nat.le_succ N) hd⟩)
  exact tendsto_atTop_add_const_left _ (ε : ℝ)⁻¹ hcast

/-- Restricting a limit along `tractabilityFilter` to a fixed dimension $d \in \mathbb{N}_+$ gives
convergence as $\varepsilon \to 0^+$. -/
theorem Tendsto.comp_fixed_dim {α : Type*} {f : IBCDomain → α} {l : Filter α}
    (hf : Tendsto f tractabilityFilter l) (d : ℕ+) :
    Tendsto (fun ε : Set.Ioo (0 : ℝ) 1 ↦ f (ε, d))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) l := by
  refine hf.comp ?_
  rw [tractabilityFilter_def, tendsto_comap_iff]
  have hinv : Tendsto (fun ε : Set.Ioo (0 : ℝ) 1 ↦ (ε : ℝ)⁻¹)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_comap
  exact tendsto_atTop_add_const_right _ (d : ℝ) hinv

/-- For every natural number $n \in \mathbb{N}$, the truncated positive logarithm
`Real.posLog (n : ℝ) = max 0 (Real.log n)` coincides with `Real.log (n : ℝ)`, since `Real.log 0 = 0`
and `Real.log n ≥ 0` for $n \ge 1$. -/
theorem posLog_natCast_eq_log (n : ℕ) : Real.posLog (n : ℝ) = Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.posLog]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact max_eq_right (Real.log_nonneg h1)

/-- **Algebraic $(s, t)$-weak tractability** (`ALG-(s, t)-WT`) of the linear tensor product problem
$S = (S_d)_{d \in \mathbb{N}_+}$ under error criterion $X \in \{\mathrm{ABS}, \mathrm{NOR}\}$ and
information class $\Lambda^{\mathrm{all}}$:
$$\lim_{\varepsilon^{-1} + d \to \infty} \frac{\ln^+ n^X(\varepsilon, S_d)}{\varepsilon^{-s} + d^t}
  = 0.$$ -/
def IsAlgWeaklyTractable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (X : ErrorCriterion) (s t : ℝ)
    (S₁ : H₁ →L[ℝ] G₁) : Prop :=
  Tendsto
    (fun p : IBCDomain ↦
      Real.posLog (infoComplexity X (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
        (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
    tractabilityFilter (𝓝 0)

/-- Definitional characterization of `IsAlgWeaklyTractable`, also showing equivalence with
`Real.log` in the numerator via `posLog_natCast_eq_log`. -/
theorem isAlgWeaklyTractable_iff {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (X : ErrorCriterion) (s t : ℝ)
    (S₁ : H₁ →L[ℝ] G₁) :
    IsAlgWeaklyTractable X s t S₁ ↔
      Tendsto
        (fun p : IBCDomain ↦
          Real.log (infoComplexity X (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
            (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
  simp only [IsAlgWeaklyTractable, posLog_natCast_eq_log]

/-- **Exponential $(s, t)$-weak tractability** (`EXP-(s, t)-WT`) of the linear tensor product
problem $S = (S_d)_{d \in \mathbb{N}_+}$ under error criterion
$X \in \{\mathrm{ABS}, \mathrm{NOR}\}$ and information class $\Lambda^{\mathrm{all}}$:
$$\lim_{\varepsilon^{-1} + d \to \infty}
  \frac{\ln^+ n^X(\varepsilon, S_d)}{(1 + \ln \varepsilon^{-1})^s + d^t} = 0.$$ -/
def IsExpWeaklyTractable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (X : ErrorCriterion) (s t : ℝ)
    (S₁ : H₁ →L[ℝ] G₁) : Prop :=
  Tendsto
    (fun p : IBCDomain ↦
      Real.posLog (infoComplexity X (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
        ((1 + Real.log ((p.1 : ℝ)⁻¹)) ^ s + (p.2 : ℝ) ^ t))
    tractabilityFilter (𝓝 0)

/-- Definitional characterization of `IsExpWeaklyTractable`, also showing equivalence with
`Real.log` in the numerator via `posLog_natCast_eq_log`. -/
theorem isExpWeaklyTractable_iff {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] (X : ErrorCriterion) (s t : ℝ)
    (S₁ : H₁ →L[ℝ] G₁) :
    IsExpWeaklyTractable X s t S₁ ↔
      Tendsto
        (fun p : IBCDomain ↦
          Real.log (infoComplexity X (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
            ((1 + Real.log ((p.1 : ℝ)⁻¹)) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
  simp only [IsExpWeaklyTractable, posLog_natCast_eq_log]

end Tractability

end Papers.arxiv_2606_13339
