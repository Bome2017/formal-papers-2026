module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aruzhan Tleubek, Salah A Faroughi, "Neural
   Discovery of Memory and Nonlocal Kernels in Integro-Differential Equations with Constrained
   Kolmogorov--Arnold Networks", arXiv:2607.11110 (v1), https://arxiv.org/abs/2607.11110v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2607_11110.MCKAN
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Soft-Constrained Chebyshev KAN Baseline and Shape-Penalty Training Losses

Formalizes the soft-constrained Chebyshev Kolmogorov--Arnold Network (Cheb-KAN) baseline, its
affine $[-1, 1]$ lag normalization and $\tanh$-activated multi-layer composition, the data
mismatch and soft positivity, monotonicity, and convexity penalty losses, and the
hard-versus-soft architectural comparison theorems for `arXiv:2607.11110v1` under standard Lean
axioms.

## Main declarations

- `chebScalarNormalize`, `chebNormalize`, `mapsTo_chebScalarNormalize`, `tanh_mem_Ioo`,
  `tanh_mem_Icc`: affine $[-1, 1]$ lag normalization and `Real.tanh` range bounds.
- `chebEdgePoly`, `chebEdge`, `chebyshev_T_zero_eval`, `chebyshev_T_one_eval`,
  `chebyshev_T_succ_eval`, `chebKANLayer`, `chebKANHiddenState`, `chebKANKernel`,
  `chebKANHiddenState_mem_Icc`, `contDiff_chebKANKernel`: Chebyshev edge basis and recurrence,
  unnormalized layer sum, $\tanh$-stabilized state propagation, $[-1, 1]$ invariance, and
  $C^\infty$ regularity.
- `dataMSELoss`, `positivityPenalty`, `monotonicityPenalty`, `convexityPenalty`,
  `chebKANTotalLoss`, nonnegativity and zero-characterization theorems,
  `mckan_soft_penalties_eq_zero`, `exists_chebKANKernel_positive_penalties`.

## Source correspondence

- Chebyshev KAN parameterization (`\label{eq:cheb-kernel}`,
  `main_arxiv_v1.tex:296-325`).
- Data loss and soft constraint penalties (`\label{eq:loss-method}`,
  `main_arxiv_v1.tex:398-483`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11110

open scoped ContDiff Polynomial

/-! ### Affine Lag Normalization and Hyperbolic Tangent Range -/

/-- Scalar affine lag normalization $\chi(\tau) = 2 (\tau - \tau^{\min}) / (\tau^{\max} -
\tau^{\min}) - 1$ mapping $[\tau^{\min}, \tau^{\max}]$ onto $[-1, 1]$. -/
noncomputable def chebScalarNormalize (τMin τMax τ : ℝ) : ℝ :=
  2 * ((τ - τMin) / (τMax - τMin)) - 1

/-- Unapplied definitional equation for `chebScalarNormalize`. -/
theorem chebScalarNormalize_def (τMin τMax : ℝ) :
    chebScalarNormalize τMin τMax = fun τ ↦ 2 * ((τ - τMin) / (τMax - τMin)) - 1 := by rfl

/-- Pointwise evaluation of `chebScalarNormalize`. -/
@[simp, grind =]
theorem chebScalarNormalize_apply (τMin τMax τ : ℝ) :
    chebScalarNormalize τMin τMax τ = 2 * ((τ - τMin) / (τMax - τMin)) - 1 := by rfl

/-- Coordinate-wise affine lag normalization onto $[-1, 1]^d$. -/
noncomputable def chebNormalize {d : ℕ} (τMin τMax τ : Fin d → ℝ) (i : Fin d) : ℝ :=
  chebScalarNormalize (τMin i) (τMax i) (τ i)

/-- Unapplied definitional equation for `chebNormalize`. -/
theorem chebNormalize_def {d : ℕ} (τMin τMax : Fin d → ℝ) :
    chebNormalize τMin τMax = fun τ i ↦ chebScalarNormalize (τMin i) (τMax i) (τ i) := by rfl

/-- Coordinate evaluation of `chebNormalize`. -/
@[simp, grind =]
theorem chebNormalize_apply {d : ℕ} (τMin τMax τ : Fin d → ℝ) (i : Fin d) :
    chebNormalize τMin τMax τ i = chebScalarNormalize (τMin i) (τMax i) (τ i) := by rfl

/-- Left-endpoint value $\chi(\tau^{\min}) = -1$ of `chebScalarNormalize`. -/
theorem chebScalarNormalize_left (τMin τMax : ℝ) :
    chebScalarNormalize τMin τMax τMin = -1 := by simp

/-- Right-endpoint value $\chi(\tau^{\max}) = 1$ of `chebScalarNormalize` for
$\tau^{\min} < \tau^{\max}$. -/
theorem chebScalarNormalize_right {τMin τMax : ℝ} (hτ : τMin < τMax) :
    chebScalarNormalize τMin τMax τMax = 1 := by
  rw [chebScalarNormalize_apply, div_self (sub_ne_zero.mpr hτ.ne')]; norm_num

/-- Strict monotonicity of `chebScalarNormalize` when $\tau^{\min} < \tau^{\max}$. -/
theorem strictMono_chebScalarNormalize {τMin τMax : ℝ} (hτ : τMin < τMax) :
    StrictMono (chebScalarNormalize τMin τMax) := fun _ _ hxy ↦ by
  simp only [chebScalarNormalize_apply]
  linarith [div_lt_div_of_pos_right (sub_lt_sub_right hxy τMin) (sub_pos.mpr hτ)]

/-- `chebScalarNormalize` maps $[\tau^{\min}, \tau^{\max}]$ into $[-1, 1]$ for
$\tau^{\min} < \tau^{\max}$. -/
theorem mapsTo_chebScalarNormalize {τMin τMax : ℝ} (hτ : τMin < τMax) :
    Set.MapsTo (chebScalarNormalize τMin τMax) (Set.Icc τMin τMax) (Set.Icc (-1) 1) := by
  intro τ hmem
  have hd : 0 < τMax - τMin := sub_pos.mpr hτ
  have h0 : 0 ≤ (τ - τMin) / (τMax - τMin) := div_nonneg (sub_nonneg.mpr hmem.1) hd.le
  have h1 : (τ - τMin) / (τMax - τMin) ≤ 1 :=
    (div_le_one hd).mpr (sub_le_sub_right hmem.2 τMin)
  rw [Set.mem_Icc, chebScalarNormalize_apply]
  exact ⟨by linarith, by linarith⟩

/-- Every real input is mapped strictly into $(-1, 1)$ by `Real.tanh`. -/
theorem tanh_mem_Ioo (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : 0 < 1 + Real.tanh x := by
    rw [Real.one_add_tanh]; exact div_pos (Real.exp_pos x) (Real.cosh_pos x)
  have h2 : 0 < 1 - Real.tanh x := by
    rw [Real.one_sub_tanh]; exact div_pos (Real.exp_pos (-x)) (Real.cosh_pos x)
  exact ⟨by linarith, by linarith⟩

/-- Every real input is mapped into $[-1, 1]$ by `Real.tanh`. -/
theorem tanh_mem_Icc (x : ℝ) : Real.tanh x ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (tanh_mem_Ioo x)

/-! ### Chebyshev Edge Polynomials and Multi-Layer Cheb-KAN Parameterization -/

/-- Univariate Chebyshev edge polynomial $\sum_{k=0}^{M} a_k T_k(X) \in \mathbb{R}[X]$ of
maximum degree $M$ in the Chebyshev basis of the first kind. -/
noncomputable def chebEdgePoly (M : ℕ) (a : Fin (M + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (M + 1), Polynomial.C (a k) * Polynomial.Chebyshev.T ℝ (k : ℤ)

/-- Explicit sum definition of `chebEdgePoly`. -/
theorem chebEdgePoly_def (M : ℕ) (a : Fin (M + 1) → ℝ) :
    chebEdgePoly M a =
      ∑ k : Fin (M + 1), Polynomial.C (a k) * Polynomial.Chebyshev.T ℝ (k : ℤ) := by rfl

/-- Scalar Chebyshev edge function $\phi(z) = \sum_{k=0}^{M} a_k T_k(z)$. -/
noncomputable def chebEdge (M : ℕ) (a : Fin (M + 1) → ℝ) (z : ℝ) : ℝ :=
  (chebEdgePoly M a).eval z

/-- Polynomial evaluation representation of `chebEdge`. -/
theorem chebEdge_def (M : ℕ) (a : Fin (M + 1) → ℝ) (z : ℝ) :
    chebEdge M a z = (chebEdgePoly M a).eval z := by rfl

/-- Pointwise basis expansion of `chebEdge`. -/
@[simp, grind =]
theorem chebEdge_apply (M : ℕ) (a : Fin (M + 1) → ℝ) (z : ℝ) :
    chebEdge M a z = ∑ k : Fin (M + 1), a k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval z := by
  rw [chebEdge_def, chebEdgePoly_def, ← Polynomial.coe_evalRingHom, map_sum]; simp

/-- Smoothness ($C^\infty$) of `chebEdge M a` on $\mathbb{R}$. -/
theorem contDiff_chebEdge (M : ℕ) (a : Fin (M + 1) → ℝ) : ContDiff ℝ ∞ (chebEdge M a) := by
  have heq : chebEdge M a = fun z : ℝ ↦ Polynomial.aeval z (chebEdgePoly M a) := by
    ext z; rw [chebEdge_def]; simp
  rw [heq]; exact (chebEdgePoly M a).contDiff_aeval ∞

/-- Base identity $T_0(z) = 1$ for the zeroth Chebyshev polynomial of the first kind. -/
theorem chebyshev_T_zero_eval (z : ℝ) : (Polynomial.Chebyshev.T ℝ 0).eval z = 1 := by simp

/-- Base identity $T_1(z) = z$ for the first Chebyshev polynomial of the first kind. -/
theorem chebyshev_T_one_eval (z : ℝ) : (Polynomial.Chebyshev.T ℝ 1).eval z = z := by simp

/-- Three-term Chebyshev recurrence $T_{k+1}(z) = 2 z T_k(z) - T_{k-1}(z)$ for all $k \ge 1$. -/
theorem chebyshev_T_succ_eval {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval z =
      2 * z * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval z -
        (Polynomial.Chebyshev.T ℝ ((k - 1 : ℕ) : ℤ)).eval z := by
  have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  have hk0 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1, hk0, Polynomial.Chebyshev.T_add_one]; simp

/-- Single Cheb-KAN layer computing the unnormalized sum $\sum_q \phi_{p,q}(z_q)$ of incoming
Chebyshev edge evaluations. -/
noncomputable def chebKANLayer (M : ℕ) {hIn hOut : ℕ}
    (a : Fin hOut → Fin hIn → Fin (M + 1) → ℝ) (z : Fin hIn → ℝ) (p : Fin hOut) : ℝ :=
  ∑ q : Fin hIn, chebEdge M (a p q) (z q)

/-- Unapplied definitional equation for `chebKANLayer`. -/
theorem chebKANLayer_def (M : ℕ) {hIn hOut : ℕ} (a : Fin hOut → Fin hIn → Fin (M + 1) → ℝ) :
    chebKANLayer M a = fun z p ↦ ∑ q : Fin hIn, chebEdge M (a p q) (z q) := by rfl

/-- Pointwise evaluation of `chebKANLayer`. -/
@[simp, grind =]
theorem chebKANLayer_apply (M : ℕ) {hIn hOut : ℕ}
    (a : Fin hOut → Fin hIn → Fin (M + 1) → ℝ) (z : Fin hIn → ℝ) (p : Fin hOut) :
    chebKANLayer M a z p = ∑ q : Fin hIn, chebEdge M (a p q) (z q) := by rfl

/-- Hidden-layer state propagation for a Cheb-KAN with architecture $[d, h_1, \dots, h_K, 1]$,
applying componentwise `Real.tanh` after each hidden layer $\boldsymbol{\Phi}_1, \dots,
\boldsymbol{\Phi}_K$. -/
noncomputable def chebKANHiddenState {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax τ : Fin d → ℝ) : ∀ l : Fin (K + 1), Fin (kanWidth d h l.castSucc) → ℝ :=
  Fin.induction (motive := fun l ↦ Fin (kanWidth d h l.castSucc) → ℝ)
    (chebNormalize τMin τMax τ)
    (fun l prev p ↦ Real.tanh (chebKANLayer M (a l.castSucc) prev p))

/-- Unapplied definitional equation for `chebKANHiddenState`. -/
theorem chebKANHiddenState_def {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax τ : Fin d → ℝ) :
    chebKANHiddenState h M a τMin τMax τ =
      Fin.induction (motive := fun l ↦ Fin (kanWidth d h l.castSucc) → ℝ)
        (chebNormalize τMin τMax τ)
        (fun l prev p ↦ Real.tanh (chebKANLayer M (a l.castSucc) prev p)) := by rfl

/-- Initial normalized lag vector at layer $0$ of `chebKANHiddenState`. -/
@[simp]
theorem chebKANHiddenState_zero {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax τ : Fin d → ℝ) :
    chebKANHiddenState h M a τMin τMax τ 0 = chebNormalize τMin τMax τ := by rfl

/-- Hidden-layer $\tanh$ transition of `chebKANHiddenState`. -/
@[simp]
theorem chebKANHiddenState_succ {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax τ : Fin d → ℝ) (l : Fin K) :
    chebKANHiddenState h M a τMin τMax τ l.succ = fun p ↦
      Real.tanh (chebKANLayer M (a l.castSucc)
        (chebKANHiddenState h M a τMin τMax τ l.castSucc) p) := by rfl

/-- Scalar Cheb-KAN kernel $(\boldsymbol{\Phi}_{K+1} \circ \tanh \circ \boldsymbol{\Phi}_K \circ
\dots \circ \tanh \circ \boldsymbol{\Phi}_1)(\boldsymbol{\chi}(\boldsymbol{\tau}))$ applying
the final Chebyshev layer without a trailing $\tanh$. -/
noncomputable def chebKANKernel {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax τ : Fin d → ℝ) : ℝ :=
  chebKANLayer M (a (Fin.last K)) (chebKANHiddenState h M a τMin τMax τ (Fin.last K))
    (0 : Fin (kanWidth d h (Fin.last (K + 1))))

/-- Unapplied definitional equation for `chebKANKernel`. -/
theorem chebKANKernel_def {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax : Fin d → ℝ) :
    chebKANKernel h M a τMin τMax = fun τ ↦
      chebKANLayer M (a (Fin.last K)) (chebKANHiddenState h M a τMin τMax τ (Fin.last K))
        (0 : Fin (kanWidth d h (Fin.last (K + 1)))) := by rfl

/-- Pointwise evaluation of `chebKANKernel`. -/
@[simp, grind =]
theorem chebKANKernel_apply {d K : ℕ} (h : Fin K → ℕ) (M : ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax τ : Fin d → ℝ) :
    chebKANKernel h M a τMin τMax τ =
      chebKANLayer M (a (Fin.last K)) (chebKANHiddenState h M a τMin τMax τ (Fin.last K))
        (0 : Fin (kanWidth d h (Fin.last (K + 1)))) := by rfl

/-- Every intermediate vector of `chebKANHiddenState` has entries in $[-1, 1]$ whenever
$\boldsymbol{\tau} \in \mathrm{lagDomain}(\boldsymbol{\tau}^{\min}, \boldsymbol{\tau}^{\max})$
and $\tau_i^{\min} < \tau_i^{\max}$. -/
theorem chebKANHiddenState_mem_Icc {d K M : ℕ} {h : Fin K → ℕ}
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    {τMin τMax τ : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hmem : τ ∈ lagDomain τMin τMax) (l : Fin (K + 1))
    (p : Fin (kanWidth d h l.castSucc)) :
    chebKANHiddenState h M a τMin τMax τ l p ∈ Set.Icc (-1 : ℝ) 1 := by
  refine Fin.induction (fun q ↦ ?_) (fun _ _ _ ↦ ?_) l p
  · let q' : Fin d := q
    change chebNormalize τMin τMax τ q' ∈ Set.Icc (-1 : ℝ) 1
    rw [chebNormalize_apply]
    exact mapsTo_chebScalarNormalize (hτ q') (mem_lagDomain_iff.mp hmem q')
  · rw [chebKANHiddenState_succ]; exact tanh_mem_Icc _

/-- Global smoothness ($C^\infty$) of `chebKANKernel` on $\mathbb{R}^d$. -/
theorem contDiff_chebKANKernel {d K M : ℕ} (h : Fin K → ℕ)
    (a : ∀ l : Fin (K + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (M + 1) → ℝ)
    (τMin τMax : Fin d → ℝ) :
    ContDiff ℝ ∞ (chebKANKernel h M a τMin τMax) := by
  have hst : ∀ (l : Fin (K + 1)) (p : Fin (kanWidth d h l.castSucc)),
      ContDiff ℝ ∞ (fun τ ↦ chebKANHiddenState h M a τMin τMax τ l p) := by
    refine Fin.induction (fun p ↦ ?_) (fun l ih p ↦ ?_)
    · let p' : Fin d := p
      change ContDiff ℝ ∞ (fun τ : Fin d → ℝ ↦ chebNormalize τMin τMax τ p')
      simp_rw [chebNormalize_apply, chebScalarNormalize_apply]
      have hcoord : ContDiff ℝ ∞ (fun τ : Fin d → ℝ ↦ τ p') :=
        contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) p'
      exact (contDiff_const.mul ((hcoord.sub contDiff_const).div_const _)).sub contDiff_const
    · simp_rw [chebKANHiddenState_succ, chebKANLayer_apply]
      exact Real.contDiff_tanh.comp
        (ContDiff.sum fun q _ ↦ (contDiff_chebEdge M (a l.castSucc p q)).comp (ih q))
  rw [chebKANKernel_def]
  simp_rw [chebKANLayer_apply]
  exact ContDiff.sum fun q _ ↦
    (contDiff_chebEdge M (a (Fin.last K) (0 : Fin (kanWidth d h (Fin.last (K + 1)))) q)).comp
      (hst (Fin.last K) q)

/-! ### Mean-Squared Data Mismatch and Soft Shape-Penalty Objectives -/

/-- Mean-squared observation mismatch loss
$(1 / N_{\mathrm{obs}}) \sum_k (\hat{u}_k - u_k)^2$. -/
noncomputable def dataMSELoss {Nobs : ℕ} (uPred uObs : Fin Nobs → ℝ) : ℝ :=
  (1 / (Nobs : ℝ)) * ∑ k : Fin Nobs, (uPred k - uObs k) ^ 2

/-- Unapplied definitional equation for `dataMSELoss`. -/
theorem dataMSELoss_def {Nobs : ℕ} :
    dataMSELoss (Nobs := Nobs) =
      fun uPred uObs ↦ (1 / (Nobs : ℝ)) * ∑ k : Fin Nobs, (uPred k - uObs k) ^ 2 := by rfl

/-- Pointwise evaluation of `dataMSELoss`. -/
@[simp, grind =]
theorem dataMSELoss_apply {Nobs : ℕ} (uPred uObs : Fin Nobs → ℝ) :
    dataMSELoss uPred uObs = (1 / (Nobs : ℝ)) * ∑ k : Fin Nobs, (uPred k - uObs k) ^ 2 := by rfl

/-- Soft positivity penalty $(1 / N_g) \sum_j (\max(0, -K(\boldsymbol{\tau}_j)))^2$. -/
noncomputable def positivityPenalty {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) : ℝ :=
  (1 / (Ng : ℝ)) * ∑ j : Fin Ng, (max 0 (-K (pts j))) ^ 2

/-- Unapplied definitional equation for `positivityPenalty`. -/
theorem positivityPenalty_def {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ) :
    positivityPenalty (Ng := Ng) K =
      fun pts ↦ (1 / (Ng : ℝ)) * ∑ j : Fin Ng, (max 0 (-K (pts j))) ^ 2 := by rfl

/-- Pointwise evaluation of `positivityPenalty`. -/
@[simp, grind =]
theorem positivityPenalty_apply {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ) (pts : Fin Ng → Fin d → ℝ) :
    positivityPenalty K pts = (1 / (Ng : ℝ)) * ∑ j : Fin Ng, (max 0 (-K (pts j))) ^ 2 := by rfl

/-- Soft monotone-decrease penalty
$(1 / (N_g d)) \sum_j \sum_i (\max(0, (\partial K / \partial \tau_i)(\boldsymbol{\tau}_j)))^2$.
-/
noncomputable def monotonicityPenalty {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) : ℝ :=
  (1 / ((Ng : ℝ) * (d : ℝ))) *
    ∑ j : Fin Ng, ∑ i : Fin d, (max 0 (partialDerivLag K (pts j) i)) ^ 2

/-- Unapplied definitional equation for `monotonicityPenalty`. -/
theorem monotonicityPenalty_def {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ) :
    monotonicityPenalty (Ng := Ng) K = fun pts ↦
      (1 / ((Ng : ℝ) * (d : ℝ))) *
        ∑ j : Fin Ng, ∑ i : Fin d, (max 0 (partialDerivLag K (pts j) i)) ^ 2 := by rfl

/-- Pointwise evaluation of `monotonicityPenalty`. -/
@[simp, grind =]
theorem monotonicityPenalty_apply {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) :
    monotonicityPenalty K pts =
      (1 / ((Ng : ℝ) * (d : ℝ))) *
        ∑ j : Fin Ng, ∑ i : Fin d, (max 0 (partialDerivLag K (pts j) i)) ^ 2 := by rfl

/-- Soft axis-wise convexity penalty $(1 / (N_g d)) \sum_j \sum_i
(\max(0, -(\partial^2 K / \partial \tau_i^2)(\boldsymbol{\tau}_j)))^2$. -/
noncomputable def convexityPenalty {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) : ℝ :=
  (1 / ((Ng : ℝ) * (d : ℝ))) *
    ∑ j : Fin Ng, ∑ i : Fin d, (max 0 (-partialDeriv2Lag K (pts j) i)) ^ 2

/-- Unapplied definitional equation for `convexityPenalty`. -/
theorem convexityPenalty_def {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ) :
    convexityPenalty (Ng := Ng) K = fun pts ↦
      (1 / ((Ng : ℝ) * (d : ℝ))) *
        ∑ j : Fin Ng, ∑ i : Fin d, (max 0 (-partialDeriv2Lag K (pts j) i)) ^ 2 := by rfl

/-- Pointwise evaluation of `convexityPenalty`. -/
@[simp, grind =]
theorem convexityPenalty_apply {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) :
    convexityPenalty K pts =
      (1 / ((Ng : ℝ) * (d : ℝ))) *
        ∑ j : Fin Ng, ∑ i : Fin d, (max 0 (-partialDeriv2Lag K (pts j) i)) ^ 2 := by rfl

/-- Combined Cheb-KAN training objective adding weighted positivity, monotonicity, and convexity
penalties to `dataMSELoss`. -/
noncomputable def chebKANTotalLoss {Nobs Ng d : ℕ} (uPred uObs : Fin Nobs → ℝ)
    (lam wPos wMono wConv : ℝ) (K : (Fin d → ℝ) → ℝ) (pts : Fin Ng → Fin d → ℝ) : ℝ :=
  dataMSELoss uPred uObs +
    lam * (wPos * positivityPenalty K pts + wMono * monotonicityPenalty K pts +
      wConv * convexityPenalty K pts)

/-- Unapplied definitional equation for `chebKANTotalLoss`. -/
theorem chebKANTotalLoss_def {Nobs Ng d : ℕ} (uPred uObs : Fin Nobs → ℝ)
    (lam wPos wMono wConv : ℝ) (K : (Fin d → ℝ) → ℝ) :
    chebKANTotalLoss (Ng := Ng) uPred uObs lam wPos wMono wConv K = fun pts ↦
      dataMSELoss uPred uObs +
        lam * (wPos * positivityPenalty K pts + wMono * monotonicityPenalty K pts +
          wConv * convexityPenalty K pts) := by rfl

/-- Pointwise evaluation of `chebKANTotalLoss`. -/
@[simp, grind =]
theorem chebKANTotalLoss_apply {Nobs Ng d : ℕ} (uPred uObs : Fin Nobs → ℝ)
    (lam wPos wMono wConv : ℝ) (K : (Fin d → ℝ) → ℝ) (pts : Fin Ng → Fin d → ℝ) :
    chebKANTotalLoss uPred uObs lam wPos wMono wConv K pts =
      dataMSELoss uPred uObs +
        lam * (wPos * positivityPenalty K pts + wMono * monotonicityPenalty K pts +
          wConv * convexityPenalty K pts) := by rfl

/-- Nonnegativity of `dataMSELoss`. -/
theorem dataMSELoss_nonneg {Nobs : ℕ} (uPred uObs : Fin Nobs → ℝ) :
    0 ≤ dataMSELoss uPred uObs :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `positivityPenalty`. -/
theorem positivityPenalty_nonneg {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) : 0 ≤ positivityPenalty K pts :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `monotonicityPenalty`. -/
theorem monotonicityPenalty_nonneg {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) : 0 ≤ monotonicityPenalty K pts :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `convexityPenalty`. -/
theorem convexityPenalty_nonneg {Ng d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) : 0 ≤ convexityPenalty K pts :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For $N_g > 0$, `positivityPenalty K pts = 0` iff $K(\boldsymbol{\tau}_j) \ge 0$ at every
sample point. -/
theorem positivityPenalty_eq_zero_iff {Ng d : ℕ} (hNg : 0 < Ng) (K : (Fin d → ℝ) → ℝ)
    (pts : Fin Ng → Fin d → ℝ) :
    positivityPenalty K pts = 0 ↔ ∀ j, 0 ≤ K (pts j) := by
  have hc : (1 / (Ng : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_pos.mpr hNg).ne'
  rw [positivityPenalty_apply, mul_eq_zero, or_iff_right hc,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- For $N_g > 0$ and $d > 0$, `monotonicityPenalty K pts = 0` iff
$\partial K / \partial \tau_i (\boldsymbol{\tau}_j) \le 0$ at every sample point and axis. -/
theorem monotonicityPenalty_eq_zero_iff {Ng d : ℕ} (hNg : 0 < Ng) (hd : 0 < d)
    (K : (Fin d → ℝ) → ℝ) (pts : Fin Ng → Fin d → ℝ) :
    monotonicityPenalty K pts = 0 ↔ ∀ j i, partialDerivLag K (pts j) i ≤ 0 := by
  have hc : (1 / ((Ng : ℝ) * (d : ℝ))) ≠ 0 :=
    one_div_ne_zero (mul_pos (Nat.cast_pos.mpr hNg) (Nat.cast_pos.mpr hd)).ne'
  rw [monotonicityPenalty_apply, mul_eq_zero, or_iff_right hc,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]

/-- For $N_g > 0$ and $d > 0$, `convexityPenalty K pts = 0` iff
$(\partial^2 K / \partial \tau_i^2)(\boldsymbol{\tau}_j) \ge 0$ everywhere on the grid. -/
theorem convexityPenalty_eq_zero_iff {Ng d : ℕ} (hNg : 0 < Ng) (hd : 0 < d)
    (K : (Fin d → ℝ) → ℝ) (pts : Fin Ng → Fin d → ℝ) :
    convexityPenalty K pts = 0 ↔ ∀ j i, 0 ≤ partialDeriv2Lag K (pts j) i := by
  have hc : (1 / ((Ng : ℝ) * (d : ℝ))) ≠ 0 :=
    one_div_ne_zero (mul_pos (Nat.cast_pos.mpr hNg) (Nat.cast_pos.mpr hd)).ne'
  rw [convexityPenalty_apply, mul_eq_zero, or_iff_right hc,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]

/-! ### Architectural Comparison: Hard MC-KAN Guarantees vs. Soft Cheb-KAN Penalties -/

/-- Every admissible MC-KAN kernel incurs identically zero positivity, monotonicity, and
convexity penalties on any interior sample grid, reducing `chebKANTotalLoss` to
`dataMSELoss`. -/
theorem mckan_soft_penalties_eq_zero {d M N Nobs Ng : ℕ} {h : Fin M → ℕ}
    (hd : 0 < d) (hh : ∀ k : Fin M, 0 < h k)
    {c : ∀ l : Fin (M + 1),
      Fin (kanWidth d h l.succ) → Fin (kanWidth d h l.castSucc) → Fin (N + 1) → ℝ}
    (hc : IsAdmissibleMCKANCoeff c)
    {τMin τMax α : Fin d → ℝ} (hτ : ∀ i, τMin i < τMax i)
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1)
    {pts : Fin Ng → Fin d → ℝ} (hpts : ∀ j, pts j ∈ interiorLagDomain τMin τMax)
    (uPred uObs : Fin Nobs → ℝ) (lam wPos wMono wConv : ℝ) :
    let K := mckanKernel h N c τMin τMax α
    positivityPenalty K pts = 0 ∧
      monotonicityPenalty K pts = 0 ∧
      convexityPenalty K pts = 0 ∧
      chebKANTotalLoss uPred uObs lam wPos wMono wConv K pts = dataMSELoss uPred uObs := by
  dsimp only
  set K := mckanKernel h N c τMin τMax α
  have hpos : positivityPenalty K pts = 0 := by
    rw [positivityPenalty_apply, Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
    have hk := (mckan_interior_deriv_constraints hd hh hc hτ hα (hpts j) ⟨0, hd⟩).2.1
    rw [max_eq_left (neg_nonpos.mpr hk.le), zero_pow (by decide)]
  have hmono : monotonicityPenalty K pts = 0 := by
    rw [monotonicityPenalty_apply,
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    have hd1 := (mckan_interior_deriv_constraints hd hh hc hτ hα (hpts j) i).2.2.1
    rw [max_eq_left hd1, zero_pow (by decide)]
  have hconv : convexityPenalty K pts = 0 := by
    rw [convexityPenalty_apply,
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    have hd2 := (mckan_interior_deriv_constraints hd hh hc hτ hα (hpts j) i).2.2.2
    rw [max_eq_left (neg_nonpos.mpr hd2), zero_pow (by decide)]
  refine ⟨hpos, hmono, hconv, ?_⟩
  rw [chebKANTotalLoss_apply, hpos, hmono, hconv]
  ring

/-- Concrete multi-layer `[1, 1, 1]` Cheb-KAN witness of degree $M = 2$ on $[1, 3]$ with
interior sample point $\tau = 2$ for which positivity, monotonicity, and convexity penalties are
all strictly positive simultaneously, confirming that unconstrained Cheb-KAN weights do not
enforce physical shape constraints by construction. -/
theorem exists_chebKANKernel_positive_penalties :
    let τMin : Fin 1 → ℝ := ![1]
    let τMax : Fin 1 → ℝ := ![3]
    let pts : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![2]
    (∀ i, 0 < τMin i ∧ τMin i < τMax i) ∧
      (∀ j, pts j ∈ interiorLagDomain τMin τMax) ∧
      ∃ a : ∀ l : Fin 2,
          Fin (kanWidth 1 ![1] l.succ) → Fin (kanWidth 1 ![1] l.castSucc) → Fin 3 → ℝ,
        0 < positivityPenalty (chebKANKernel ![1] 2 a τMin τMax) pts ∧
          0 < monotonicityPenalty (chebKANKernel ![1] 2 a τMin τMax) pts ∧
          0 < convexityPenalty (chebKANKernel ![1] 2 a τMin τMax) pts := by
  dsimp only
  set τMin : Fin 1 → ℝ := ![1]
  set τMax : Fin 1 → ℝ := ![3]
  set pts : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![2]
  refine ⟨fun i ↦ by fin_cases i; norm_num [τMin, τMax],
    fun _ ↦ mem_interiorLagDomain_iff.mpr fun i ↦ by
      fin_cases i; norm_num [pts, τMin, τMax], ?_⟩
  let a : ∀ l : Fin 2,
      Fin (kanWidth 1 ![1] l.succ) → Fin (kanWidth 1 ![1] l.castSucc) → Fin 3 → ℝ :=
    fun l _ _ ↦ if l.1 = 0 then ![0, 1, 0] else ![-2, 1, -1]
  refine ⟨a, ?_⟩
  let g : ℝ → ℝ := fun x ↦ -1 + Real.tanh (x - 2) - 2 * Real.tanh (x - 2) ^ 2
  have hslice : coordSlice (chebKANKernel ![1] 2 a τMin τMax) (pts 0) 0 = g := by
    ext x
    have hupd : Function.update (pts 0) 0 x = ![x] := by ext i; fin_cases i; simp
    rw [coordSlice_apply, hupd, chebKANKernel_apply]
    change chebKANLayer 2 (a (0 : Fin 1).succ)
      (chebKANHiddenState ![1] 2 a τMin τMax ![x] (0 : Fin 1).succ)
      (0 : Fin (kanWidth 1 ![1] (Fin.last 2))) = g x
    rw [chebKANHiddenState_succ, chebKANLayer_apply]
    have hu1 : (Finset.univ : Finset (Fin (kanWidth 1 ![1] (0 : Fin 1).succ.castSucc))) =
        {⟨0, by decide⟩} := by decide
    have hu0 : (Finset.univ : Finset (Fin (kanWidth 1 ![1] (0 : Fin 1).castSucc.castSucc))) =
        {⟨0, by decide⟩} := by decide
    rw [hu1, Finset.sum_singleton, chebKANLayer_apply, hu0, Finset.sum_singleton]
    have hz0 : chebKANHiddenState ![1] 2 a τMin τMax ![x] (0 : Fin 1).castSucc ⟨0, by decide⟩ =
        x - 2 := by
      change chebNormalize τMin τMax ![x] 0 = x - 2
      simp [chebNormalize_apply, chebScalarNormalize_apply, τMin, τMax]; ring
    have he0 : chebEdge 2 (a (0 : Fin 1).castSucc ⟨0, by decide⟩ ⟨0, by decide⟩) (x - 2) =
        x - 2 := by
      rw [chebEdge_apply, Fin.sum_univ_three]; simp [a, Polynomial.Chebyshev.T_two]
    have he1 : ∀ u : ℝ,
        chebEdge 2 (a (0 : Fin 1).succ (0 : Fin (kanWidth 1 ![1] (Fin.last 2))) ⟨0, by decide⟩)
          u = -1 + u - 2 * u ^ 2 := fun u ↦ by
      rw [chebEdge_apply, Fin.sum_univ_three]; simp [a, Polynomial.Chebyshev.T_two]; ring
    rw [hz0, he0, he1]
  have hk2 : chebKANKernel ![1] 2 a τMin τMax (pts 0) = -1 := by
    have hself : coordSlice (chebKANKernel ![1] 2 a τMin τMax) (pts 0) 0 2 =
        chebKANKernel ![1] 2 a τMin τMax (pts 0) := by
      rw [coordSlice_apply]; congr 1; ext i; fin_cases i; simp [pts]
    rw [← hself, hslice]; simp [g]
  have ht_all : ∀ x : ℝ,
      HasDerivAt (fun y ↦ Real.tanh (y - 2)) (1 / Real.cosh (x - 2) ^ 2) x := fun x ↦ by
    have hc := (Real.hasDerivAt_tanh (x - 2)).comp x ((hasDerivAt_id' x).sub_const 2)
    rw [mul_one] at hc
    exact hc
  have hc_all : ∀ x : ℝ, HasDerivAt (fun y ↦ (Real.cosh (y - 2))⁻¹)
      (-Real.tanh (x - 2) * (Real.cosh (x - 2))⁻¹) x := fun x ↦ by
    have hc := (Real.hasDerivAt_inv_cosh (x - 2)).comp x ((hasDerivAt_id' x).sub_const 2)
    rw [mul_one] at hc
    exact hc
  have hd1_fun : ∀ x : ℝ, HasDerivAt g
      ((1 - 4 * Real.tanh (x - 2)) * (Real.cosh (x - 2))⁻¹ ^ 2) x := fun x ↦ by
    have hg := ((hasDerivAt_const x (-1 : ℝ)).add (ht_all x)).sub
      (((ht_all x).pow 2).const_mul 2)
    convert hg using 1; simp [inv_pow]; ring
  have hd1_at : deriv g 2 = 1 := by rw [(hd1_fun 2).deriv]; simp
  have hd2_at : deriv (deriv g) 2 = -4 := by
    have hdeq : deriv g = fun x ↦ (1 - 4 * Real.tanh (x - 2)) * (Real.cosh (x - 2))⁻¹ ^ 2 :=
      funext fun x ↦ (hd1_fun x).deriv
    rw [hdeq]
    have ht := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).sub ((ht_all 2).const_mul 4)
    have hprod : HasDerivAt (fun x ↦ (1 - 4 * Real.tanh (x - 2)) * (Real.cosh (x - 2))⁻¹ ^ 2)
        _ 2 := ht.mul ((hc_all 2).pow 2)
    rw [hprod.deriv]; norm_num
  have hp0 : pts 0 0 = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [positivityPenalty_apply]; simp only [Fin.sum_univ_one, hk2]; norm_num
  · rw [monotonicityPenalty_apply]
    simp only [Fin.sum_univ_one, partialDerivLag_apply, hslice, hp0, hd1_at]; norm_num
  · rw [convexityPenalty_apply]
    simp only [Fin.sum_univ_one, partialDeriv2Lag_apply, hslice, hp0, hd2_at]; norm_num

end Papers.arxiv_2607_11110

end
