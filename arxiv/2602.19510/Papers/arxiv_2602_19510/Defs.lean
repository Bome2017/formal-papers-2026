module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.StdSimplex
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Problem Formulation, Unrolled Data-Mixing Algorithms, and Standing Assumptions

This module formalizes the bilevel data-mixing problem formulation, the three unrolled algorithms,
the isotropic Hessian approximation, and the regularity and stochastic-oracle assumptions of
Das, Patel, Razaviyayn, and Mirrokni, `arXiv:2602.19510v1`.

## Main declarations

* `Papers.arxiv_2602_19510.simplexSet`, `trainLoss`, `thetaStar`, `domainOpt`, `outerObj`,
  `outerOptVal`, `coordGrad` — bilevel data-mixing objective (Eq. `(1)` and hypergradient).
* `Papers.arxiv_2602_19510.innerTraj`, `unrolledHypergrad`, `mirrorStep`, `uniformWeights`,
  `ergodicWeights`, `alg1Round`, `alg1Iter`, `alg1Theta`, `alg1Weights` — Algorithm 1.
* `Papers.arxiv_2602_19510.approxSensitivity`, `approxHypergrad`, `alg2Round`, `alg2Iter`,
  `alg2Theta`, `alg2Weights`, `isotropicHessianApprox` — Algorithm 2 and Appendix E.
* `Papers.arxiv_2602_19510.roundMeasure`, `stocInnerTraj`, `stocSensitivity`, `stocHypergrad`,
  `alg3Round`, `alg3Iter`, `alg3Theta`, `alg3Weights` — Algorithm 3.
* `Papers.arxiv_2602_19510.IsLiteralDomainLoss`, `HasDomainCurvature`, `HasGradNormBoundOn`,
  `trajectoryTube`, `HasValLossSmoothness`, `IsHessianApproximator`,
  `IsUnbiasedBoundedVarOracle`, `HasAlmostSureNoiseBound` — Assumptions 6.1, 6.2, 6.3, and 6.6.

## Source correspondence

* Problem formulation Eq. `(1)`: `simplexSet`, `trainLoss`, `thetaStar`, `outerObj`, `outerOptVal`.
* Algorithm 1: `innerTraj`, `unrolledHypergrad`, `mirrorStep`, `alg1Iter`.
* Section 6.1 Eqs. `(6)`–`(8)` and Algorithm 2: `approxSensitivity`, `approxHypergrad`, `alg2Iter`.
* Assumptions 6.1–6.3: `IsLiteralDomainLoss`, `HasDomainCurvature`, `HasGradNormBoundOn`,
  `HasValLossSmoothness`, `IsHessianApproximator`.
* Algorithm 3 and Assumption 6.6: `stocInnerTraj`, `stocSensitivity`, `stocHypergrad`, `alg3Iter`,
  `IsUnbiasedBoundedVarOracle`, `HasAlmostSureNoiseBound`.
* Appendix E: `isotropicHessianApprox`, `approxSensitivity_isotropicHessianApprox_succ`.

## Formalization notes

Assumption 6.1 (`main.tex:419-422`) combines global $\mu$-strong convexity on $\mathbb{R}^d$ with
a global gradient bound $\sup_{\theta} \|\nabla \ell_j(\theta)\|_2 \le G$ (`main.tex:180`), which
has no solutions on nontrivial inner product spaces when $\mu > 0$. We provide both the literal
global predicate `IsLiteralDomainLoss` (for the disproof in `ErrataAndNonVacuity.lean`) and the
separated curvature and bounded-tube Lipschitz predicates `HasDomainCurvature` and
`HasGradNormBoundOn` used in the repaired convergence theorems; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory Convexity
open scoped Gradient BigOperators InnerProductSpace

/-! ### Bilevel Data-Mixing Objective and Simplex Primitives -/

/-- The standard probability simplex $\Delta^m \subseteq \mathbb{R}^m$ realized as the
weight-vector image of `Convexity.StdSimplex ℝ (Fin m)`. -/
def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  range fun t : StdSimplex ℝ (Fin m) ↦ ⇑t.weights

lemma simplexSet_def (m : ℕ) :
    simplexSet m = range fun t : StdSimplex ℝ (Fin m) ↦ ⇑t.weights := by rfl

/-- Membership in `simplexSet m` holds iff all coordinates are nonnegative and sum to `1`. -/
@[simp]
theorem mem_simplexSet_iff {m : ℕ} {w : Fin m → ℝ} :
    w ∈ simplexSet m ↔ (∀ i : Fin m, 0 ≤ w i) ∧ ∑ i : Fin m, w i = 1 :=
  StdSimplex.mem_range_toFun_comp_weights_iff

/-- `simplexSet m` is convex. -/
theorem convex_simplexSet (m : ℕ) : Convex ℝ (simplexSet m) :=
  StdSimplex.convex_range_toFun_comp_weights ℝ (Fin m)

/-- `simplexSet m` is compact. -/
theorem isCompact_simplexSet (m : ℕ) : IsCompact (simplexSet m) := by
  rw [simplexSet_def]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).continuous

/-- Weighted training loss $\mathcal{L}_{\mathrm{T}}(\theta, w) =
\sum_{i=1}^m w^{(i)} \ell_i(\theta)$ over $m$ domains. -/
def trainLoss {E : Type*} {m : ℕ} (ℓ : Fin m → E → ℝ) (w : Fin m → ℝ) (θ : E) : ℝ :=
  ∑ i : Fin m, w i * ℓ i θ

lemma trainLoss_def {E : Type*} {m : ℕ} (ℓ : Fin m → E → ℝ) (w : Fin m → ℝ) (θ : E) :
    trainLoss ℓ w θ = ∑ i : Fin m, w i * ℓ i θ := by rfl

@[simp]
lemma trainLoss_apply {E : Type*} {m : ℕ} (ℓ : Fin m → E → ℝ) (w : Fin m → ℝ) (θ : E) :
    trainLoss ℓ w θ = ∑ i : Fin m, w i * ℓ i θ := by rfl

/-- Canonical global minimizer $\theta^*(w) \in \arg\min_\theta \mathcal{L}_{\mathrm{T}}(\theta, w)$
when a global minimizer exists (unique under strong convexity), defaulting to `0` otherwise. -/
noncomputable def thetaStar {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (w : Fin m → ℝ) : E :=
  @dite _ (∃ θ : E, IsMinOn (trainLoss ℓ w) univ θ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma thetaStar_eq_of_isMinOn_of_unique {E : Type*} [Zero E] {m : ℕ} {ℓ : Fin m → E → ℝ}
    {w : Fin m → ℝ} {θ : E} (hmin : IsMinOn (trainLoss ℓ w) univ θ)
    (huniq : ∀ θ', IsMinOn (trainLoss ℓ w) univ θ' → θ' = θ) :
    thetaStar ℓ w = θ := by
  classical
  have hex : ∃ θ' : E, IsMinOn (trainLoss ℓ w) univ θ' := ⟨θ, hmin⟩
  have hd : thetaStar ℓ w = Classical.choose hex := by
    simp [thetaStar, hex]
  rw [hd]
  exact huniq _ (Classical.choose_spec hex)

/-- Global minimizer $\theta^*_{(j)} \in \arg\min_\theta \ell_j(\theta)$ of domain $j$,
defaulting to `0` if none exists. -/
noncomputable def domainOpt {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ) (j : Fin m) : E :=
  @dite _ (∃ θ : E, IsMinOn (ℓ j) univ θ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma domainOpt_eq_of_isMinOn_of_unique {E : Type*} [Zero E] {m : ℕ} {ℓ : Fin m → E → ℝ}
    {j : Fin m} {θ : E} (hmin : IsMinOn (ℓ j) univ θ)
    (huniq : ∀ θ', IsMinOn (ℓ j) univ θ' → θ' = θ) :
    domainOpt ℓ j = θ := by
  classical
  have hex : ∃ θ' : E, IsMinOn (ℓ j) univ θ' := ⟨θ, hmin⟩
  have hd : domainOpt ℓ j = Classical.choose hex := by
    simp [domainOpt, hex]
  rw [hd]
  exact huniq _ (Classical.choose_spec hex)

/-- Bilevel outer objective $F(w) = \mathcal{L}_{\mathrm{V}}(\theta^*(w))$. -/
noncomputable def outerObj {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (valLoss : E → ℝ) (w : Fin m → ℝ) : ℝ :=
  valLoss (thetaStar ℓ w)

lemma outerObj_def {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (valLoss : E → ℝ) (w : Fin m → ℝ) :
    outerObj ℓ valLoss w = valLoss (thetaStar ℓ w) := by rfl

@[simp]
lemma outerObj_apply {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (valLoss : E → ℝ) (w : Fin m → ℝ) :
    outerObj ℓ valLoss w = valLoss (thetaStar ℓ w) := by rfl

/-- Optimal outer value $F^* = \inf_{w \in \Delta^m} F(w)$ over the standard simplex. -/
noncomputable def outerOptVal {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (valLoss : E → ℝ) : ℝ :=
  sInf (outerObj ℓ valLoss '' simplexSet m)

lemma outerOptVal_def {E : Type*} [Zero E] {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) :
    outerOptVal ℓ valLoss = sInf (outerObj ℓ valLoss '' simplexSet m) := by rfl

/-- Coordinate partial derivative $\nabla F(w)^{(j)} = \frac{\partial F(w)}{\partial w^{(j)}}$
of a scalar function $F : (\mathrm{Fin}\,m \to \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def coordGrad {m : ℕ} (F : (Fin m → ℝ) → ℝ) (w : Fin m → ℝ) (j : Fin m) : ℝ :=
  fderiv ℝ F w (Pi.single j 1)

lemma coordGrad_def {m : ℕ} (F : (Fin m → ℝ) → ℝ) (w : Fin m → ℝ) (j : Fin m) :
    coordGrad F w j = fderiv ℝ F w (Pi.single j 1) := by rfl

@[simp]
lemma coordGrad_apply {m : ℕ} (F : (Fin m → ℝ) → ℝ) (w : Fin m → ℝ) (j : Fin m) :
    coordGrad F w j = fderiv ℝ F w (Pi.single j 1) := by rfl

/-- Uniform mixture weight vector $w_0 = \frac{1}{m}\mathbf{1}_m$ on $m$ domains. -/
noncomputable def uniformWeights (m : ℕ) : Fin m → ℝ :=
  fun _ ↦ (m : ℝ)⁻¹

lemma uniformWeights_def (m : ℕ) : uniformWeights m = fun _ ↦ (m : ℝ)⁻¹ := by rfl

@[simp]
lemma uniformWeights_apply (m : ℕ) (j : Fin m) : uniformWeights m j = (m : ℝ)⁻¹ := by rfl

/-- For $m > 0$, `uniformWeights m` belongs to the standard simplex $\Delta^m$. -/
lemma uniformWeights_mem_simplexSet {m : ℕ} (hm : 0 < m) :
    uniformWeights m ∈ simplexSet m := by
  rw [mem_simplexSet_iff]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun _ ↦ by simp [inv_nonneg.mpr hm_pos.le], ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']

/-- Entropic mirror-descent (multiplicative weights) update on $\Delta^m$:
$w_{k+1}^{(j)} =
\frac{w_k^{(j)} \exp(-\alpha g^{(j)})}{\sum_{s=1}^m w_k^{(s)} \exp(-\alpha g^{(s)})}$. -/
noncomputable def mirrorStep {m : ℕ} (α : ℝ) (w g : Fin m → ℝ) (j : Fin m) : ℝ :=
  w j * Real.exp (-α * g j) / ∑ s : Fin m, w s * Real.exp (-α * g s)

lemma mirrorStep_def {m : ℕ} (α : ℝ) (w g : Fin m → ℝ) :
    mirrorStep α w g =
      fun j ↦ w j * Real.exp (-α * g j) / ∑ s : Fin m, w s * Real.exp (-α * g s) := by rfl

@[simp]
lemma mirrorStep_apply {m : ℕ} (α : ℝ) (w g : Fin m → ℝ) (j : Fin m) :
    mirrorStep α w g j =
      w j * Real.exp (-α * g j) / ∑ s : Fin m, w s * Real.exp (-α * g s) := by rfl

/-- `mirrorStep` preserves membership in the standard simplex $\Delta^m$. -/
lemma mirrorStep_mem_simplexSet {m : ℕ} (α : ℝ) {w : Fin m → ℝ} (hw : w ∈ simplexSet m)
    (g : Fin m → ℝ) : mirrorStep α w g ∈ simplexSet m := by
  rw [mem_simplexSet_iff] at hw ⊢
  have hex : ∃ s : Fin m, 0 < w s := by
    by_contra! hall
    have hzero : ∑ s : Fin m, w s = 0 :=
      Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall s) (hw.1 s)
    linarith [hw.2]
  obtain ⟨s₀, hs₀⟩ := hex
  have hZ : 0 < ∑ s : Fin m, w s * Real.exp (-α * g s) :=
    Finset.sum_pos' (fun s _ ↦ mul_nonneg (hw.1 s) (Real.exp_pos _).le)
      ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ (Real.exp_pos _)⟩
  refine ⟨fun j ↦ div_nonneg (mul_nonneg (hw.1 j) (Real.exp_pos _).le) hZ.le, ?_⟩
  simp only [mirrorStep_apply, ← Finset.sum_div]
  exact div_self hZ.ne'

/-- Ergodic average $\overline{w}_K = \frac{1}{K} \sum_{k=0}^{K-1} w_k$ of the first $K$ outer
weight iterates. -/
noncomputable def ergodicWeights {m : ℕ} (wSeq : ℕ → Fin m → ℝ) (K : ℕ) : Fin m → ℝ :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, wSeq k

lemma ergodicWeights_def {m : ℕ} (wSeq : ℕ → Fin m → ℝ) (K : ℕ) :
    ergodicWeights wSeq K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, wSeq k := by rfl

@[simp]
lemma ergodicWeights_apply {m : ℕ} (wSeq : ℕ → Fin m → ℝ) (K : ℕ) (j : Fin m) :
    ergodicWeights wSeq K j = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, wSeq k j := by
  simp [ergodicWeights]

/-- For $K > 0$, the ergodic average of simplex iterates lies in $\Delta^m$. -/
lemma ergodicWeights_mem_simplexSet {m K : ℕ} (hK : 0 < K) {wSeq : ℕ → Fin m → ℝ}
    (hw : ∀ k < K, wSeq k ∈ simplexSet m) :
    ergodicWeights wSeq K ∈ simplexSet m := by
  rw [mem_simplexSet_iff]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [ergodicWeights_apply]
    exact mul_nonneg (inv_nonneg.mpr hK_pos.le)
      (Finset.sum_nonneg fun k hk ↦
        (mem_simplexSet_iff.mp (hw k (Finset.mem_range.mp hk))).1 j)
  · simp only [ergodicWeights_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : (∑ x ∈ Finset.range K, ∑ i : Fin m, wSeq x i) = (K : ℝ) := by
      calc
        (∑ x ∈ Finset.range K, ∑ i : Fin m, wSeq x i) = ∑ _x ∈ Finset.range K, (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦
            (mem_simplexSet_iff.mp (hw k (Finset.mem_range.mp hk))).2
        _ = K := by simp
    rw [hsum, inv_mul_cancel₀ hK_pos.ne']

/-! ### Algorithms 1 & 2: Exact and Approximate-Hessian Data Mixing -/

section DeterministicAlgorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner gradient-descent trajectory $\theta_{k,t}$ over $t$ steps starting at $\theta_0$ under
fixed domain weights $w$:
$\theta_{k,t+1} = \theta_{k,t} - \eta \nabla_\theta \mathcal{L}_{\mathrm{T}}(\theta_{k,t}, w)$. -/
noncomputable def innerTraj {m : ℕ} (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) :
    ℕ → E
  | 0 => θ₀
  | t + 1 => innerTraj ℓ η θ₀ w t - η • ∇ (trainLoss ℓ w) (innerTraj ℓ η θ₀ w t)

@[simp]
lemma innerTraj_zero {m : ℕ} (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) :
    innerTraj ℓ η θ₀ w 0 = θ₀ := by rfl

@[simp]
lemma innerTraj_succ {m : ℕ} (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) (t : ℕ) :
    innerTraj ℓ η θ₀ w (t + 1) =
      innerTraj ℓ η θ₀ w t - η • ∇ (trainLoss ℓ w) (innerTraj ℓ η θ₀ w t) := by rfl

/-- Exact unrolled hypergradient $\bar{g}_{k,T}^{(j)} = \frac{\partial}{\partial w^{(j)}}
\mathcal{L}_{\mathrm{V}}(\theta_{k,T}(w))$ of Algorithm 1. -/
noncomputable def unrolledHypergrad {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ)
    (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ) : Fin m → ℝ :=
  coordGrad (fun w' ↦ valLoss (innerTraj ℓ η θ₀ w' T)) w

lemma unrolledHypergrad_def {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ)
    (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ) :
    unrolledHypergrad ℓ valLoss η T θ₀ w =
      coordGrad (fun w' ↦ valLoss (innerTraj ℓ η θ₀ w' T)) w := by rfl

@[simp]
lemma unrolledHypergrad_apply {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ)
    (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ) (j : Fin m) :
    unrolledHypergrad ℓ valLoss η T θ₀ w j =
      fderiv ℝ (fun w' ↦ valLoss (innerTraj ℓ η θ₀ w' T)) w (Pi.single j 1) := by rfl

/-- One outer round of Algorithm 1. -/
noncomputable def alg1Round {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (st : E × (Fin m → ℝ)) : E × (Fin m → ℝ) :=
  (innerTraj ℓ η st.1 st.2 T, mirrorStep α st.2 (unrolledHypergrad ℓ valLoss η T st.1 st.2))

/-- Coupled outer-round state sequence $(\theta_{k,0}, w_k)_{k \ge 0}$ of Algorithm 1. -/
noncomputable def alg1Iter {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) : ℕ → E × (Fin m → ℝ)
  | 0 => (θ₀, w₀)
  | k + 1 => alg1Round ℓ valLoss η α T (alg1Iter ℓ valLoss η α T θ₀ w₀ k)

/-- Parameter iterate $\theta_{k,t}$ at round $k$ and inner step $t$ of Algorithm 1. -/
noncomputable def alg1Theta {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k t : ℕ) : E :=
  let st := alg1Iter ℓ valLoss η α T θ₀ w₀ k
  innerTraj ℓ η st.1 st.2 t

/-- Mixture weight iterate $w_k$ at round $k$ of Algorithm 1. -/
noncomputable def alg1Weights {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  (alg1Iter ℓ valLoss η α T θ₀ w₀ k).2

@[simp]
lemma alg1Iter_zero {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) : alg1Iter ℓ valLoss η α T θ₀ w₀ 0 = (θ₀, w₀) := by rfl

@[simp]
lemma alg1Iter_succ {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) :
    alg1Iter ℓ valLoss η α T θ₀ w₀ (k + 1) =
      alg1Round ℓ valLoss η α T (alg1Iter ℓ valLoss η α T θ₀ w₀ k) := by rfl

@[simp]
lemma alg1Theta_zero_zero {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) : alg1Theta ℓ valLoss η α T θ₀ w₀ 0 0 = θ₀ := by rfl

@[simp]
lemma alg1Weights_zero {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) : alg1Weights ℓ valLoss η α T θ₀ w₀ 0 = w₀ := by rfl

@[simp]
lemma alg1Theta_succ_zero {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) :
    alg1Theta ℓ valLoss η α T θ₀ w₀ (k + 1) 0 = alg1Theta ℓ valLoss η α T θ₀ w₀ k T := by rfl

lemma alg1Theta_eq_innerTraj {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k t : ℕ) :
    alg1Theta ℓ valLoss η α T θ₀ w₀ k t =
      innerTraj ℓ η (alg1Theta ℓ valLoss η α T θ₀ w₀ k 0)
        (alg1Weights ℓ valLoss η α T θ₀ w₀ k) t := by rfl

@[simp]
lemma alg1Weights_succ {m : ℕ} (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) :
    alg1Weights ℓ valLoss η α T θ₀ w₀ (k + 1) =
      mirrorStep α (alg1Weights ℓ valLoss η α T θ₀ w₀ k)
        (unrolledHypergrad ℓ valLoss η T (alg1Theta ℓ valLoss η α T θ₀ w₀ k 0)
          (alg1Weights ℓ valLoss η α T θ₀ w₀ k)) := by rfl

/-- Recursive approximate sensitivity vector $u_{k,t}^{(j)}$ of Eq. `(6)`:
$u_{k,0}^{(j)} = 0$ and
$u_{k,t+1}^{(j)} = (I - \eta H_k) u_{k,t}^{(j)} + \nabla \ell_j(\theta_{k,t})$. -/
noncomputable def approxSensitivity {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) : ℕ → Fin m → E
  | 0, _ => 0
  | t + 1, j =>
      (ContinuousLinearMap.id ℝ E - η • H_approx w)
        (approxSensitivity H_approx ℓ η θ₀ w t j) +
        ∇ (ℓ j) (innerTraj ℓ η θ₀ w t)

@[simp]
lemma approxSensitivity_zero {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) (j : Fin m) :
    approxSensitivity H_approx ℓ η θ₀ w 0 j = 0 := by rfl

@[simp]
lemma approxSensitivity_succ {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) (t : ℕ) (j : Fin m) :
    approxSensitivity H_approx ℓ η θ₀ w (t + 1) j =
      (ContinuousLinearMap.id ℝ E - η • H_approx w)
        (approxSensitivity H_approx ℓ η θ₀ w t j) +
        ∇ (ℓ j) (innerTraj ℓ η θ₀ w t) := by rfl

/-- Closed-form unfolding Eq. `(7)`:
$u_{k,T}^{(j)} = \sum_{i=0}^{T-1} (I - \eta H_k)^{T-1-i} \nabla \ell_j(\theta_{k,i})$. -/
theorem approxSensitivity_eq_sum {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) (T : ℕ) (j : Fin m) :
    approxSensitivity H_approx ℓ η θ₀ w T j =
      ∑ i ∈ Finset.range T,
        ((ContinuousLinearMap.id ℝ E - η • H_approx w) ^ (T - 1 - i))
          (∇ (ℓ j) (innerTraj ℓ η θ₀ w i)) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [approxSensitivity_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel,
      tsub_self, pow_zero, one_apply_eq_self, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < t := Finset.mem_range.mp hi
    have hexp : t - i = (t - 1 - i) + 1 := by omega
    rw [hexp, pow_succ']
    rfl

/-- Approximate hypergradient $g_{k,T}^{(j)} = -\eta \langle \nabla \mathcal{L}_{\mathrm{V}}
(\theta_{k,T}), u_{k,T}^{(j)} \rangle$ of Algorithm 2. -/
noncomputable def approxHypergrad {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (j : Fin m) : ℝ :=
  -η * ⟪∇ valLoss (innerTraj ℓ η θ₀ w T), approxSensitivity H_approx ℓ η θ₀ w T j⟫_ℝ

lemma approxHypergrad_def {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (j : Fin m) :
    approxHypergrad H_approx ℓ valLoss η T θ₀ w j =
      -η * ⟪∇ valLoss (innerTraj ℓ η θ₀ w T), approxSensitivity H_approx ℓ η θ₀ w T j⟫_ℝ := by rfl

@[simp]
lemma approxHypergrad_apply {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (j : Fin m) :
    approxHypergrad H_approx ℓ valLoss η T θ₀ w j =
      -η * ⟪∇ valLoss (innerTraj ℓ η θ₀ w T), approxSensitivity H_approx ℓ η θ₀ w T j⟫_ℝ := by rfl

/-- Eq. `(8)`: sum expansion of `approxHypergrad`. -/
theorem approxHypergrad_eq_sum {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (j : Fin m) :
    approxHypergrad H_approx ℓ valLoss η T θ₀ w j =
      -η * ∑ i ∈ Finset.range T,
        ⟪∇ valLoss (innerTraj ℓ η θ₀ w T),
          ((ContinuousLinearMap.id ℝ E - η • H_approx w) ^ (T - 1 - i))
            (∇ (ℓ j) (innerTraj ℓ η θ₀ w i))⟫_ℝ := by
  rw [approxHypergrad_apply, approxSensitivity_eq_sum, inner_sum]

/-- One outer round of Algorithm 2. -/
noncomputable def alg2Round {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (st : E × (Fin m → ℝ)) : E × (Fin m → ℝ) :=
  (innerTraj ℓ η st.1 st.2 T,
    mirrorStep α st.2 (approxHypergrad H_approx ℓ valLoss η T st.1 st.2))

/-- Outer-round state sequence $(\theta_{k,0}, w_k)_{k \ge 0}$ of Algorithm 2. -/
noncomputable def alg2Iter {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) : ℕ → E × (Fin m → ℝ)
  | 0 => (θ₀, w₀)
  | k + 1 => alg2Round H_approx ℓ valLoss η α T (alg2Iter H_approx ℓ valLoss η α T θ₀ w₀ k)

/-- Parameter iterate $\theta_{k,t}$ of Algorithm 2 at round $k$ and inner step $t$. -/
noncomputable def alg2Theta {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k t : ℕ) : E :=
  let st := alg2Iter H_approx ℓ valLoss η α T θ₀ w₀ k
  innerTraj ℓ η st.1 st.2 t

/-- Mixture weight iterate $w_k$ of Algorithm 2 at round $k$. -/
noncomputable def alg2Weights {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  (alg2Iter H_approx ℓ valLoss η α T θ₀ w₀ k).2

@[simp]
lemma alg2Iter_zero {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) :
    alg2Iter H_approx ℓ valLoss η α T θ₀ w₀ 0 = (θ₀, w₀) := by rfl

@[simp]
lemma alg2Iter_succ {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) :
    alg2Iter H_approx ℓ valLoss η α T θ₀ w₀ (k + 1) =
      alg2Round H_approx ℓ valLoss η α T (alg2Iter H_approx ℓ valLoss η α T θ₀ w₀ k) := by rfl

@[simp]
lemma alg2Theta_zero_zero {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) :
    alg2Theta H_approx ℓ valLoss η α T θ₀ w₀ 0 0 = θ₀ := by rfl

@[simp]
lemma alg2Weights_zero {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) :
    alg2Weights H_approx ℓ valLoss η α T θ₀ w₀ 0 = w₀ := by rfl

@[simp]
lemma alg2Theta_succ_zero {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) :
    alg2Theta H_approx ℓ valLoss η α T θ₀ w₀ (k + 1) 0 =
      alg2Theta H_approx ℓ valLoss η α T θ₀ w₀ k T := by rfl

lemma alg2Theta_eq_innerTraj {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k t : ℕ) :
    alg2Theta H_approx ℓ valLoss η α T θ₀ w₀ k t =
      innerTraj ℓ η (alg2Theta H_approx ℓ valLoss η α T θ₀ w₀ k 0)
        (alg2Weights H_approx ℓ valLoss η α T θ₀ w₀ k) t := by rfl

@[simp]
lemma alg2Weights_succ {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (k : ℕ) :
    alg2Weights H_approx ℓ valLoss η α T θ₀ w₀ (k + 1) =
      mirrorStep α (alg2Weights H_approx ℓ valLoss η α T θ₀ w₀ k)
        (approxHypergrad H_approx ℓ valLoss η T
          (alg2Theta H_approx ℓ valLoss η α T θ₀ w₀ k 0)
          (alg2Weights H_approx ℓ valLoss η α T θ₀ w₀ k)) := by rfl

/-- Algorithm 2 preserves simplex membership $w_k \in \Delta^m$ for all rounds $k \ge 0$. -/
lemma alg2Weights_mem_simplexSet {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (ℓ : Fin m → E → ℝ) (valLoss : E → ℝ) (η α : ℝ) (T : ℕ)
    (θ₀ : E) {w₀ : Fin m → ℝ} (hw₀ : w₀ ∈ simplexSet m) (k : ℕ) :
    alg2Weights H_approx ℓ valLoss η α T θ₀ w₀ k ∈ simplexSet m := by
  induction k with
  | zero => exact hw₀
  | succ k ih =>
    rw [alg2Weights_succ]
    exact mirrorStep_mem_simplexSet α ih _

end DeterministicAlgorithms

/-- Isotropic Hessian approximator $\mathcal{H}(w) = \gamma(w) I$ of Appendix E. -/
def isotropicHessianApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (γ : (Fin m → ℝ) → ℝ) (w : Fin m → ℝ) : E →L[ℝ] E :=
  γ w • ContinuousLinearMap.id ℝ E

lemma isotropicHessianApprox_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (γ : (Fin m → ℝ) → ℝ) (w : Fin m → ℝ) :
    isotropicHessianApprox (E := E) γ w = γ w • ContinuousLinearMap.id ℝ E := by rfl

@[simp]
lemma isotropicHessianApprox_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (γ : (Fin m → ℝ) → ℝ) (w : Fin m → ℝ) (v : E) :
    isotropicHessianApprox (E := E) γ w v = γ w • v := by rfl

/-- Appendix E (`main.tex:1793`): under the isotropic Hessian approximation
$H_k = \gamma_k I$, the sensitivity recursion reduces to the scalar momentum update
$u_{k,t+1}^{(j)} = (1 - \eta \gamma_k) u_{k,t}^{(j)} + \nabla \ell_j(\theta_{k,t})$. -/
theorem approxSensitivity_isotropicHessianApprox_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} (γ : (Fin m → ℝ) → ℝ)
    (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ) (t : ℕ) (j : Fin m) :
    approxSensitivity (isotropicHessianApprox (E := E) γ) ℓ η θ₀ w (t + 1) j =
      (1 - η * γ w) • approxSensitivity (isotropicHessianApprox (E := E) γ) ℓ η θ₀ w t j +
        ∇ (ℓ j) (innerTraj ℓ η θ₀ w t) := by
  simp [sub_smul, one_smul, mul_smul]

/-! ### Algorithm 3: Stochastic Data Mixing with Approximate Hessian -/

section Algorithm3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product probability measure for one round of Algorithm 3 (`T` inner gradient draws followed by
one validation gradient draw). -/
noncomputable def roundMeasure {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (T : ℕ) :
    Measure ((Fin T → Z) × Z) :=
  (Measure.pi fun _ : Fin T ↦ ν).prod ν

lemma roundMeasure_def {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (T : ℕ) :
    roundMeasure ν T = (Measure.pi fun _ : Fin T ↦ ν).prod ν := by rfl

instance instIsProbabilityMeasureRoundMeasure {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (T : ℕ) : IsProbabilityMeasure (roundMeasure ν T) := by
  rw [roundMeasure_def]
  infer_instance

/-- Stochastic inner trajectory $\theta_{k,t}$ for $t \le T$ driven by round sample
`ζ : Fin T → Z`. -/
noncomputable def stocInnerTraj {m : ℕ} {Z : Type*} (gradEst : Fin m → E → Z → E)
    (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ) (ζ : Fin T → Z) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
      let θt := stocInnerTraj gradEst η T θ₀ w ζ t
      if ht : t < T then
        θt - η • ∑ j : Fin m, w j • gradEst j θt (ζ ⟨t, ht⟩)
      else θt

@[simp]
lemma stocInnerTraj_zero {m : ℕ} {Z : Type*} (gradEst : Fin m → E → Z → E)
    (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ) (ζ : Fin T → Z) :
    stocInnerTraj gradEst η T θ₀ w ζ 0 = θ₀ := by rfl

lemma stocInnerTraj_succ_of_lt {m : ℕ} {Z : Type*} (gradEst : Fin m → E → Z → E)
    (η : ℝ) {T : ℕ} (θ₀ : E) (w : Fin m → ℝ) (ζ : Fin T → Z) {t : ℕ} (ht : t < T) :
    stocInnerTraj gradEst η T θ₀ w ζ (t + 1) =
      stocInnerTraj gradEst η T θ₀ w ζ t -
        η • ∑ j : Fin m, w j • gradEst j (stocInnerTraj gradEst η T θ₀ w ζ t) (ζ ⟨t, ht⟩) := by
  simp [stocInnerTraj, ht]

/-- Stochastic sensitivity vector $\widetilde{u}_{k,t}^{(j)}$ of Algorithm 3. -/
noncomputable def stocSensitivity {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (ζ : Fin T → Z) : ℕ → Fin m → E
  | 0, _ => 0
  | t + 1, j =>
      if ht : t < T then
        (ContinuousLinearMap.id ℝ E - η • H_approx w)
          (stocSensitivity H_approx gradEst η T θ₀ w ζ t j) +
          gradEst j (stocInnerTraj gradEst η T θ₀ w ζ t) (ζ ⟨t, ht⟩)
      else stocSensitivity H_approx gradEst η T θ₀ w ζ t j

@[simp]
lemma stocSensitivity_zero {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (ζ : Fin T → Z) (j : Fin m) :
    stocSensitivity H_approx gradEst η T θ₀ w ζ 0 j = 0 := by rfl

lemma stocSensitivity_succ_of_lt {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (η : ℝ) {T : ℕ} (θ₀ : E) (w : Fin m → ℝ)
    (ζ : Fin T → Z) {t : ℕ} (ht : t < T) (j : Fin m) :
    stocSensitivity H_approx gradEst η T θ₀ w ζ (t + 1) j =
      (ContinuousLinearMap.id ℝ E - η • H_approx w)
        (stocSensitivity H_approx gradEst η T θ₀ w ζ t j) +
        gradEst j (stocInnerTraj gradEst η T θ₀ w ζ t) (ζ ⟨t, ht⟩) := by
  simp [stocSensitivity, ht]

/-- Closed-form sum for $\widetilde{u}_{k,t}^{(j)}$ for any $t \le T$. -/
theorem stocSensitivity_eq_sum {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (η : ℝ) {T : ℕ} (θ₀ : E) (w : Fin m → ℝ)
    (ζ : Fin T → Z) {t : ℕ} (ht : t ≤ T) (j : Fin m) :
    stocSensitivity H_approx gradEst η T θ₀ w ζ t j =
      ∑ i : Fin t,
        ((ContinuousLinearMap.id ℝ E - η • H_approx w) ^ (t - 1 - (i : ℕ)))
          (gradEst j (stocInnerTraj gradEst η T θ₀ w ζ i) (ζ ⟨i, lt_of_lt_of_le i.isLt ht⟩)) := by
  induction t with
  | zero => simp
  | succ s ih =>
    have hs_lt : s < T := Nat.lt_of_succ_le ht
    rw [stocSensitivity_succ_of_lt H_approx gradEst η θ₀ w ζ hs_lt j, ih hs_lt.le,
      Fin.sum_univ_castSucc, map_sum]
    simp only [Fin.val_last, Nat.add_sub_cancel, tsub_self, pow_zero,
      one_apply_eq_self, Fin.val_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : s - (i : ℕ) = (s - 1 - (i : ℕ)) + 1 := by omega
    rw [hexp, pow_succ']
    rfl

/-- Stochastic hypergradient $\widetilde{g}_{k,T}^{(j)} = -\eta \langle \widetilde{\nabla}
\mathcal{L}_{\mathrm{V}}(\theta_{k,T}), \widetilde{u}_{k,T}^{(j)} \rangle$ of Algorithm 3. -/
noncomputable def stocHypergrad {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η : ℝ) (T : ℕ)
    (θ₀ : E) (w : Fin m → ℝ) (s : (Fin T → Z) × Z) (j : Fin m) : ℝ :=
  -η * ⟪valGradEst (stocInnerTraj gradEst η T θ₀ w s.1 T) s.2,
    stocSensitivity H_approx gradEst η T θ₀ w s.1 T j⟫_ℝ

lemma stocHypergrad_def {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η : ℝ) (T : ℕ)
    (θ₀ : E) (w : Fin m → ℝ) (s : (Fin T → Z) × Z) (j : Fin m) :
    stocHypergrad H_approx gradEst valGradEst η T θ₀ w s j =
      -η * ⟪valGradEst (stocInnerTraj gradEst η T θ₀ w s.1 T) s.2,
        stocSensitivity H_approx gradEst η T θ₀ w s.1 T j⟫_ℝ := by rfl

@[simp]
lemma stocHypergrad_apply {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η : ℝ) (T : ℕ)
    (θ₀ : E) (w : Fin m → ℝ) (s : (Fin T → Z) × Z) (j : Fin m) :
    stocHypergrad H_approx gradEst valGradEst η T θ₀ w s j =
      -η * ⟪valGradEst (stocInnerTraj gradEst η T θ₀ w s.1 T) s.2,
        stocSensitivity H_approx gradEst η T θ₀ w s.1 T j⟫_ℝ := by rfl

/-- One outer round of Algorithm 3 given round sample `s : (Fin T → Z) × Z`. -/
noncomputable def alg3Round {m : ℕ} {Z : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (st : E × (Fin m → ℝ)) (s : (Fin T → Z) × Z) : E × (Fin m → ℝ) :=
  (stocInnerTraj gradEst η T st.1 st.2 s.1 T,
    mirrorStep α st.2 (stocHypergrad H_approx gradEst valGradEst η T st.1 st.2 s))

/-- Sample-path outer-round sequence $(\theta_{k,0}(\omega), w_k(\omega))_{k \ge 0}$ of
Algorithm 3 driven by round samples `ξ : ℕ → Ω → (Fin T → Z) × Z`. -/
noncomputable def alg3Iter {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) :
    ℕ → Ω → E × (Fin m → ℝ)
  | 0, _ => (θ₀, w₀)
  | k + 1, ω =>
      alg3Round H_approx gradEst valGradEst η α T
        (alg3Iter H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω) (ξ k ω)

/-- Parameter iterate $\theta_{k,t}(\omega)$ of Algorithm 3 at round $k$ and inner step $t$. -/
noncomputable def alg3Theta {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k t : ℕ) (ω : Ω) : E :=
  let st := alg3Iter H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω
  stocInnerTraj gradEst η T st.1 st.2 (ξ k ω).1 t

/-- Mixture weight iterate $w_k(\omega)$ of Algorithm 3 at round $k$. -/
noncomputable def alg3Weights {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) : Fin m → ℝ :=
  (alg3Iter H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω).2

@[simp]
lemma alg3Iter_zero {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (ω : Ω) :
    alg3Iter H_approx gradEst valGradEst η α T θ₀ w₀ ξ 0 ω = (θ₀, w₀) := by rfl

@[simp]
lemma alg3Iter_succ {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) :
    alg3Iter H_approx gradEst valGradEst η α T θ₀ w₀ ξ (k + 1) ω =
      alg3Round H_approx gradEst valGradEst η α T
        (alg3Iter H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω) (ξ k ω) := by rfl

@[simp]
lemma alg3Theta_zero_zero {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (ω : Ω) :
    alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ 0 0 ω = θ₀ := by rfl

@[simp]
lemma alg3Weights_zero {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (ω : Ω) :
    alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ 0 ω = w₀ := by rfl

@[simp]
lemma alg3Theta_succ_zero {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) :
    alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ (k + 1) 0 ω =
      alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ k T ω := by rfl

lemma alg3Theta_eq_stocInnerTraj {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k t : ℕ) (ω : Ω) :
    alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ k t ω =
      stocInnerTraj gradEst η T (alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ k 0 ω)
        (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω) (ξ k ω).1 t := by rfl

@[simp]
lemma alg3Weights_succ {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : Fin m → ℝ) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) :
    alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ (k + 1) ω =
      mirrorStep α (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω)
        (stocHypergrad H_approx gradEst valGradEst η T
          (alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ k 0 ω)
          (alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω) (ξ k ω)) := by rfl

/-- Algorithm 3 preserves simplex membership $w_k(\omega) \in \Delta^m$ along every sample path. -/
lemma alg3Weights_mem_simplexSet {m : ℕ} {Z Ω : Type*} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) {w₀ : Fin m → ℝ} (hw₀ : w₀ ∈ simplexSet m)
    (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) :
    alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω ∈ simplexSet m := by
  induction k with
  | zero => exact hw₀
  | succ k ih =>
    rw [alg3Weights_succ]
    exact mirrorStep_mem_simplexSet α ih _

end Algorithm3

/-! ### Regularity, Hessian-Approximation, and Stochastic-Oracle Assumptions -/

/-- Bounded tube $\{\theta \in E \mid \exists w \in \Delta^m,\; \|\theta - \theta^*(w)\| \le R\}$
around the simplex optima $\theta^*(w)$. -/
def trajectoryTube {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (R : ℝ) : Set E :=
  {θ : E | ∃ w ∈ simplexSet m, ‖θ - thetaStar ℓ w‖ ≤ R}

lemma trajectoryTube_def {E : Type*} [NormedAddCommGroup E] {m : ℕ} (ℓ : Fin m → E → ℝ)
    (R : ℝ) :
    trajectoryTube ℓ R = {θ : E | ∃ w ∈ simplexSet m, ‖θ - thetaStar ℓ w‖ ≤ R} := by rfl

@[simp]
lemma mem_trajectoryTube_iff {E : Type*} [NormedAddCommGroup E] {m : ℕ} {ℓ : Fin m → E → ℝ}
    {R : ℝ} {θ : E} :
    θ ∈ trajectoryTube ℓ R ↔ ∃ w ∈ simplexSet m, ‖θ - thetaStar ℓ w‖ ≤ R := Iff.rfl

section Assumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Literal global formulation of Assumption 6.1 (`main.tex:180`, `main.tex:419-422`):
global $\mu$-strong convexity, $L$-smoothness, and global gradient norm bound $\|\nabla f(\theta)\|
\le G$ on all of $E$. Shown in `ErrataAndNonVacuity.lean` to have no inhabitants when $E$ is
nontrivial and $\mu > 0$. -/
def IsLiteralDomainLoss (G L μ : ℝ) (f : E → ℝ) : Prop :=
  0 < μ ∧ 0 ≤ G ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧
    ∀ θ : E, ‖∇ f θ‖ ≤ G

lemma isLiteralDomainLoss_def (G L μ : ℝ) (f : E → ℝ) :
    IsLiteralDomainLoss G L μ f =
      (0 < μ ∧ 0 ≤ G ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧
        ∀ θ : E, ‖∇ f θ‖ ≤ G) := by rfl

@[simp]
lemma isLiteralDomainLoss_iff {G L μ : ℝ} {f : E → ℝ} :
    IsLiteralDomainLoss G L μ f ↔
      0 < μ ∧ 0 ≤ G ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f (∇ f) ∧
        ∀ θ : E, ‖∇ f θ‖ ≤ G := Iff.rfl

/-- Twice-differentiable $\mu$-strong convexity and $L$-smoothness for the $m$ domain losses
$\ell_j$ ($j \in [m]$) in Assumption 6.1. -/
def HasDomainCurvature {m : ℕ} (μ L : ℝ) (ℓ : Fin m → E → ℝ) : Prop :=
  0 < μ ∧ 0 < L ∧ ∀ j : Fin m,
    ContDiff ℝ 2 (ℓ j) ∧ StrongConvexOn univ μ (ℓ j) ∧ TauCeti.HasLipschitzGrad L (ℓ j) (∇ (ℓ j))

lemma hasDomainCurvature_def {m : ℕ} (μ L : ℝ) (ℓ : Fin m → E → ℝ) :
    HasDomainCurvature μ L ℓ =
      (0 < μ ∧ 0 < L ∧ ∀ j : Fin m,
        ContDiff ℝ 2 (ℓ j) ∧ StrongConvexOn univ μ (ℓ j) ∧
          TauCeti.HasLipschitzGrad L (ℓ j) (∇ (ℓ j))) := by rfl

@[simp]
lemma hasDomainCurvature_iff {m : ℕ} {μ L : ℝ} {ℓ : Fin m → E → ℝ} :
    HasDomainCurvature μ L ℓ ↔
      0 < μ ∧ 0 < L ∧ ∀ j : Fin m,
        ContDiff ℝ 2 (ℓ j) ∧ StrongConvexOn univ μ (ℓ j) ∧
          TauCeti.HasLipschitzGrad L (ℓ j) (∇ (ℓ j)) := Iff.rfl

/-- Gradient norm bound $\|\nabla f(\theta)\| \le G$ on a subset $S \subseteq E$. -/
def HasGradNormBoundOn (S : Set E) (G : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ G ∧ ∀ θ ∈ S, ‖∇ f θ‖ ≤ G

lemma hasGradNormBoundOn_def (S : Set E) (G : ℝ) (f : E → ℝ) :
    HasGradNormBoundOn S G f = (0 ≤ G ∧ ∀ θ ∈ S, ‖∇ f θ‖ ≤ G) := by rfl

@[simp]
lemma hasGradNormBoundOn_iff {S : Set E} {G : ℝ} {f : E → ℝ} :
    HasGradNormBoundOn S G f ↔ 0 ≤ G ∧ ∀ θ ∈ S, ‖∇ f θ‖ ≤ G := Iff.rfl

/-- Validation-loss $L_{\mathrm{V}}$-smoothness in Assumption 6.2. -/
def HasValLossSmoothness (L_V : ℝ) (valLoss : E → ℝ) : Prop :=
  0 ≤ L_V ∧ ContDiff ℝ 1 valLoss ∧ TauCeti.HasLipschitzGrad L_V valLoss (∇ valLoss)

lemma hasValLossSmoothness_def (L_V : ℝ) (valLoss : E → ℝ) :
    HasValLossSmoothness L_V valLoss =
      (0 ≤ L_V ∧ ContDiff ℝ 1 valLoss ∧ TauCeti.HasLipschitzGrad L_V valLoss (∇ valLoss)) := by rfl

@[simp]
lemma hasValLossSmoothness_iff {L_V : ℝ} {valLoss : E → ℝ} :
    HasValLossSmoothness L_V valLoss ↔
      0 ≤ L_V ∧ ContDiff ℝ 1 valLoss ∧ TauCeti.HasLipschitzGrad L_V valLoss (∇ valLoss) := Iff.rfl

/-- Exact inner Hessian $H^*(w) = \nabla_\theta^2 \mathcal{L}_{\mathrm{T}}(\theta^*(w), w)$ at the
simplex optimum $\theta^*(w)$. -/
noncomputable def exactOptHessian {m : ℕ} (ℓ : Fin m → E → ℝ) (w : Fin m → ℝ) : E →L[ℝ] E :=
  fderiv ℝ (∇ (trainLoss ℓ w)) (thetaStar ℓ w)

lemma exactOptHessian_def {m : ℕ} (ℓ : Fin m → E → ℝ) (w : Fin m → ℝ) :
    exactOptHessian ℓ w = fderiv ℝ (∇ (trainLoss ℓ w)) (thetaStar ℓ w) := by rfl

/-- Assumption 6.3: for all $w \in \Delta^m$, the approximate Hessian
$\mathcal{H}(w)$ satisfies $\widehat{\mu} I \preceq \mathcal{H}(w) \preceq \widehat{L} I$ in the
Loewner order and $\|\mathcal{H}(w) - H^*(w)\|_{\mathrm{op}} \le \delta$. -/
def IsHessianApproximator {m : ℕ} (ℓ : Fin m → E → ℝ) (μ_hat L_hat δ : ℝ)
    (H_approx : (Fin m → ℝ) → E →L[ℝ] E) : Prop :=
  0 < μ_hat ∧ 0 < L_hat ∧ 0 ≤ δ ∧ ∀ w ∈ simplexSet m,
    μ_hat • (1 : E →L[ℝ] E) ≤ H_approx w ∧
      H_approx w ≤ L_hat • (1 : E →L[ℝ] E) ∧
      ‖H_approx w - exactOptHessian ℓ w‖ ≤ δ

lemma isHessianApproximator_def {m : ℕ} (ℓ : Fin m → E → ℝ) (μ_hat L_hat δ : ℝ)
    (H_approx : (Fin m → ℝ) → E →L[ℝ] E) :
    IsHessianApproximator ℓ μ_hat L_hat δ H_approx =
      (0 < μ_hat ∧ 0 < L_hat ∧ 0 ≤ δ ∧ ∀ w ∈ simplexSet m,
        μ_hat • (1 : E →L[ℝ] E) ≤ H_approx w ∧
          H_approx w ≤ L_hat • (1 : E →L[ℝ] E) ∧
          ‖H_approx w - exactOptHessian ℓ w‖ ≤ δ) := by rfl

@[simp]
lemma isHessianApproximator_iff {m : ℕ} {ℓ : Fin m → E → ℝ} {μ_hat L_hat δ : ℝ}
    {H_approx : (Fin m → ℝ) → E →L[ℝ] E} :
    IsHessianApproximator ℓ μ_hat L_hat δ H_approx ↔
      0 < μ_hat ∧ 0 < L_hat ∧ 0 ≤ δ ∧ ∀ w ∈ simplexSet m,
        μ_hat • (1 : E →L[ℝ] E) ≤ H_approx w ∧
          H_approx w ≤ L_hat • (1 : E →L[ℝ] E) ∧
          ‖H_approx w - exactOptHessian ℓ w‖ ≤ δ := Iff.rfl

/-- Assumption 6.6: joint strong measurability, unbiasedness
$\mathbb{E}_\zeta[\widetilde{\nabla} f(\theta, \zeta)] = \nabla f(\theta)$, and bounded variance
$\mathbb{E}_\zeta[\|\widetilde{\nabla} f(\theta, \zeta) - \nabla f(\theta)\|_2^2] \le \sigma^2$. -/
def IsUnbiasedBoundedVarOracle {Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (ν : Measure Z) (σ : ℝ) (f : E → ℝ) (gradEst : E → Z → E) : Prop :=
  0 ≤ σ ∧ StronglyMeasurable (Function.uncurry gradEst) ∧
    (∀ θ : E, Integrable (gradEst θ) ν) ∧
    (∀ θ : E, ∫ ζ, gradEst θ ζ ∂ν = ∇ f θ) ∧
    (∀ θ : E, Integrable (fun ζ ↦ ‖gradEst θ ζ - ∇ f θ‖ ^ 2) ν) ∧
    (∀ θ : E, ∫ ζ, ‖gradEst θ ζ - ∇ f θ‖ ^ 2 ∂ν ≤ σ ^ 2)

lemma isUnbiasedBoundedVarOracle_def {Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (ν : Measure Z) (σ : ℝ) (f : E → ℝ) (gradEst : E → Z → E) :
    IsUnbiasedBoundedVarOracle ν σ f gradEst =
      (0 ≤ σ ∧ StronglyMeasurable (Function.uncurry gradEst) ∧
        (∀ θ : E, Integrable (gradEst θ) ν) ∧
        (∀ θ : E, ∫ ζ, gradEst θ ζ ∂ν = ∇ f θ) ∧
        (∀ θ : E, Integrable (fun ζ ↦ ‖gradEst θ ζ - ∇ f θ‖ ^ 2) ν) ∧
        (∀ θ : E, ∫ ζ, ‖gradEst θ ζ - ∇ f θ‖ ^ 2 ∂ν ≤ σ ^ 2)) := by rfl

/-- Almost-sure $\sigma$-bounded gradient noise $\|\widetilde{\nabla} f(\theta, \zeta) -
\nabla f(\theta)\|_2 \le \sigma$, ensuring bounded sample-path trajectories and finite second
moments of $\|\widetilde{g}_{k,T}\|_\infty$. -/
def HasAlmostSureNoiseBound {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (σ : ℝ) (f : E → ℝ) (gradEst : E → Z → E) : Prop :=
  0 ≤ σ ∧ ∀ θ : E, ∀ᵐ ζ ∂ν, ‖gradEst θ ζ - ∇ f θ‖ ≤ σ

lemma hasAlmostSureNoiseBound_def {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (σ : ℝ) (f : E → ℝ) (gradEst : E → Z → E) :
    HasAlmostSureNoiseBound ν σ f gradEst =
      (0 ≤ σ ∧ ∀ θ : E, ∀ᵐ ζ ∂ν, ‖gradEst θ ζ - ∇ f θ‖ ≤ σ) := by rfl

@[simp]
lemma hasAlmostSureNoiseBound_iff {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {gradEst : E → Z → E} :
    HasAlmostSureNoiseBound ν σ f gradEst ↔
      0 ≤ σ ∧ ∀ θ : E, ∀ᵐ ζ ∂ν, ‖gradEst θ ζ - ∇ f θ‖ ≤ σ := Iff.rfl

end Assumptions

end Papers.arxiv_2602_19510
