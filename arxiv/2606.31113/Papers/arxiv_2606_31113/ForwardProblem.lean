module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.RiemannLiouvilleL2
public import PaperLib.Analysis.Spectral.CompactInverse

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Forward Problem and Spectral Remainder Estimates for Fractional Evolution Equations

Develops the $L^2(0, T; X)$ forward theory and spectral eigenfunction decomposition for the
time-fractional abstract evolution equation
$\partial_t^\alpha u(t) = -A u(t) + p(t) f$, $u \in H_\alpha(0, T; X)$, for $0 < \alpha < 2$ and
a positive-definite self-adjoint operator $A : X \to_{\ell.[\mathbb{k}]} X$ with compact inverse
on an $\mathbb{k}$-Hilbert space $X$ (`RCLike 𝕜`).

## Main declarations

- `Papers.«arxiv-2606.31113».MemL2Domain`, `Papers.«arxiv-2606.31113».memL2Domain_def`,
  `Papers.«arxiv-2606.31113».memL2Domain_iff`: domain-valued $L^2(0, T; \mathcal{D}(A))$
  predicate.
- `Papers.«arxiv-2606.31113».IsFractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».isFractionalEvolutionSol_def`,
  `Papers.«arxiv-2606.31113».isFractionalEvolutionSol_iff`: forward problem predicate for
  $\partial_t^\alpha u = -A u + p f$ in $H_\alpha(0, T; X) \cap L^2(0, T; \mathcal{D}(A))$.
- `Papers.«arxiv-2606.31113».fractionalEvolutionKernel`,
  `Papers.«arxiv-2606.31113».fractionalEvolutionKernel_def`,
  `Papers.«arxiv-2606.31113».fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».fractionalEvolutionSol_def`,
  `Papers.«arxiv-2606.31113».fractionalEvolutionSol_zero`: explicit Mittag-Leffler eigenseries
  solution.
- `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_causalConv_ae`,
  `Papers.«arxiv-2606.31113».eq_causalConv_of_riemannLiouvilleIntegral_eq_causalConv_ae`:
  $L^1$ convolution fractional integration and inversion identities (complementing
  `rlDeriv_causalConv_ae`).
- `Papers.«arxiv-2606.31113».lem1_1_false_of_time_varying`,
  `Papers.«arxiv-2606.31113».memRLSobolev_inner`, `Papers.«arxiv-2606.31113».rlDeriv_inner_ae`:
  counterexample disproving time-varying scalar-product commutation with $\partial_t^\gamma$, and
  repaired commutation for constant test vectors.
- `Papers.«arxiv-2606.31113».eq_ae_of_isFractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».hasSum_fractionalEvolutionSol_of_bound`,
  `Papers.«arxiv-2606.31113».hasSum_fractionalEvolutionSol_of_memLp_top`,
  `Papers.«arxiv-2606.31113».ae_hasSum_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».continuousOn_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».tendsto_partialSum_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».isFractionalEvolutionSol_fractionalEvolutionSol`: uniqueness via
  fractional Gronwall and Parseval, pointwise/uniform/$L^2$-a.e. convergence, and
  $L^2 / \mathcal{D}(A) / H_\alpha$ well-posedness.
- `Papers.«arxiv-2606.31113».integrableOn_rpow_mul_mittagLeffler`,
  `Papers.«arxiv-2606.31113».exists_abs_mittagLeffler_neg_le_and_integral_le`,
  `Papers.«arxiv-2606.31113».norm_causalConv_le_integral_abs_mul_ae`,
  `Papers.«arxiv-2606.31113».ae_integrableOn_causalConv_of_integrableOn`,
  `Papers.«arxiv-2606.31113».causalConv_sub_left_ae`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_finset_sum_ae`: shared Mittag-Leffler
  kernel, causal-convolution, and fractional-integral helpers for spectral remainder estimates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31113`, `\eqref{sol}`,
Section `\ref{sec2}`):
- `\eqref{sol}`: `Papers.«arxiv-2606.31113».MemL2Domain`,
  `Papers.«arxiv-2606.31113».IsFractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».eq_ae_of_isFractionalEvolutionSol`.
- `\ref{lem1}` (lines 504--506): `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_causalConv_ae`,
  `Papers.«arxiv-2606.31113».eq_causalConv_of_riemannLiouvilleIntegral_eq_causalConv_ae`,
  `MeasureTheory.rlDeriv_causalConv_ae`.
- `\ref{lem1.1}` (lines 530--532): `Papers.«arxiv-2606.31113».lem1_1_false_of_time_varying`,
  `Papers.«arxiv-2606.31113».memRLSobolev_inner`, `Papers.«arxiv-2606.31113».rlDeriv_inner_ae`.
- `\ref{lem2}`, `\eqref{eq2.3}` (lines 536--542):
  `Papers.«arxiv-2606.31113».fractionalEvolutionKernel`,
  `Papers.«arxiv-2606.31113».fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».tendsto_partialSum_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».isFractionalEvolutionSol_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».hasSum_fractionalEvolutionSol_of_bound`,
  `Papers.«arxiv-2606.31113».hasSum_fractionalEvolutionSol_of_memLp_top`,
  `Papers.«arxiv-2606.31113».ae_hasSum_fractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».continuousOn_fractionalEvolutionSol`.

## Formalization notes

- Lemma `\ref{lem1.1}` (`main.tex`, lines 530--532): stated for
  time-varying `g, h ∈ L²(0, T; X)`, which fails already for `X = ℝ`, `γ = 1`, `T = 1`, `G = 1`,
  `g(t) = t`, `h(t) = t` since `(t²)' = 2t ≠ t = t · 1` (witnessed by
  `Papers.«arxiv-2606.31113».lem1_1_false_of_time_varying`). Repaired in
  `Papers.«arxiv-2606.31113».memRLSobolev_inner` and
  `Papers.«arxiv-2606.31113».rlDeriv_inner_ae` by fixing a constant vector `h : X`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Forward Problem and Eigenfunction Series Solution -/

section ForwardProblemDefs

/-- Membership in $L^2(0, T; \mathcal{D}(A))$: almost everywhere on $(0, T)$, $u(t) \in
\mathcal{D}(A)$ and $t \mapsto A(u(t))$ agrees with an $L^2(0, T; X)$ function. -/
def MemL2Domain {𝕜 X : Type*} [Ring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
    (A : X →ₗ.[𝕜] X) (T : ℝ) (u : ℝ → X) : Prop :=
  ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».MemL2Domain`. -/
lemma memL2Domain_def {𝕜 X : Type*} [Ring 𝕜] [NormedAddCommGroup X] [Module 𝕜 X]
    (A : X →ₗ.[𝕜] X) (T : ℝ) (u : ℝ → X) :
    MemL2Domain A T u ↔ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».MemL2Domain`. -/
@[simp, grind =] theorem memL2Domain_iff {𝕜 X : Type*} [Ring 𝕜] [NormedAddCommGroup X]
    [Module 𝕜 X] {A : X →ₗ.[𝕜] X} {T : ℝ} {u : ℝ → X} :
    MemL2Domain A T u ↔ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t :=
  Iff.rfl

/-- Solution predicate for the fractional evolution equation
$\partial_t^\alpha u(t) = -A u(t) + p(t) f$ with $u \in H_\alpha(0, T; X) \cap
L^2(0, T; \mathcal{D}(A))$. -/
def IsFractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (A : X →ₗ.[𝕜] X) (α T : ℝ) (f : X) (p : ℝ → 𝕜)
    (u : ℝ → X) : Prop :=
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  MemRLSobolev α T u ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
    rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsFractionalEvolutionSol`. -/
lemma isFractionalEvolutionSol_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (A : X →ₗ.[𝕜] X) (α T : ℝ) (f : X) (p : ℝ → 𝕜) (u : ℝ → X) :
    IsFractionalEvolutionSol A α T f p u ↔
      let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      MemRLSobolev α T u ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
        rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsFractionalEvolutionSol`. -/
@[simp, grind =] theorem isFractionalEvolutionSol_iff {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] {A : X →ₗ.[𝕜] X} {α T : ℝ} {f : X}
    {p : ℝ → 𝕜} {u : ℝ → X} :
    IsFractionalEvolutionSol A α T f p u ↔
      let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      MemRLSobolev α T u ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
        rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsFractionalEvolutionSol` with an explicit
compatible `[NormedSpace ℝ X]` instance. -/
theorem isFractionalEvolutionSol_iff_of_normedSpace {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {A : X →ₗ.[𝕜] X} {α T : ℝ} {f : X} {p : ℝ → 𝕜} {u : ℝ → X} :
    IsFractionalEvolutionSol A α T f p u ↔
      MemRLSobolev α T u ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
        rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f := by
  rw [isFractionalEvolutionSol_def]
  simp +instances only [NormedSpace.restrictScalars_eq]

/-- The $n$-th spectral Mittag-Leffler evolution kernel
$t^{\alpha - 1} E_{\alpha, \alpha}(-\lambda_n t^\alpha)$. -/
noncomputable def fractionalEvolutionKernel {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (n : ℕ)
    (t : ℝ) : ℝ :=
  t ^ (α - 1) *
    Real.mittagLeffler α α (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * t ^ α)

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».fractionalEvolutionKernel`. -/
lemma fractionalEvolutionKernel_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (n : ℕ) (t : ℝ) :
    fractionalEvolutionKernel A hA hpos hinv α n t =
      t ^ (α - 1) *
        Real.mittagLeffler α α
          (-(LinearPMap.compactInverseEigval A hA hpos hinv n) * t ^ α) :=
  rfl

/-- Explicit eigenfunction series solution $u_{p, \alpha}(t) =
\sum_{n=0}^\infty (K_n * p)(t)\,P_n f$. -/
noncomputable def fractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (f : X)
    (p : ℝ → 𝕜) (t : ℝ) : X :=
  ∑' n : ℕ,
    causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
      LinearPMap.compactInverseEigProj A hA hpos hinv n f

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».fractionalEvolutionSol`. -/
lemma fractionalEvolutionSol_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) (α : ℝ) (f : X)
    (p : ℝ → 𝕜) (t : ℝ) :
    fractionalEvolutionSol A hA hpos hinv α f p t =
      ∑' n : ℕ,
        causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f :=
  rfl

/-- At $t = 0$, the eigenfunction series solution vanishes identically. -/
@[simp, grind =] theorem fractionalEvolutionSol_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X)
    (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse)
    (α : ℝ) (f : X) (p : ℝ → 𝕜) :
    fractionalEvolutionSol A hA hpos hinv α f p 0 = 0 := by
  simp [fractionalEvolutionSol_def]

end ForwardProblemDefs

/-! ### 2. Fractional Convolution Inversion and Scalar-Product Commutation -/

section ConvolutionAndInner

private lemma integrableOn_rlKernel {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (γ - 1) / Real.Gamma γ) (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const (Real.Gamma γ)

/-- Fractional integration commutes a.e. on $(0, T)$ with causal convolution:
$I_{0^+}^\gamma (G * h) = (I_{0^+}^\gamma G) * h$ a.e. on $(0, T)$ for $\gamma > 0$ and
$G \in L^1(0, T)$, $h \in L^1(0, T; E)$. -/
theorem riemannLiouvilleIntegral_causalConv_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {γ T : ℝ} {G : ℝ → ℝ} {h : ℝ → E}
    (hγ : 0 < γ) (hG : IntegrableOn G (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    riemannLiouvilleIntegral γ 0 (causalConv G h) =ᵐ[volume.restrict (Ioo 0 T)]
      causalConv (riemannLiouvilleIntegral γ 0 G) h := by
  rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral,
    ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
  exact causalConv_assoc_ae (integrableOn_rlKernel hγ T) hG hh

/-- $L^1(0, T; E)$ fractional convolution inversion: if $\gamma > 0$, $G \in L^1(0, T)$,
$g = I_{0^+}^\gamma G$ a.e. on $(0, T)$, $h, v \in L^1(0, T; E)$, and
$I_{0^+}^\gamma v = g * h$ a.e. on $(0, T)$, then $v = G * h$ a.e. on $(0, T)$. -/
theorem eq_causalConv_of_riemannLiouvilleIntegral_eq_causalConv_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ T : ℝ} {g G : ℝ → ℝ} {h v : ℝ → E}
    (hγ : 0 < γ) (hG : IntegrableOn G (Ioo 0 T))
    (hg : g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 G)
    (hh : IntegrableOn h (Ioo 0 T)) (hv : IntegrableOn v (Ioo 0 T))
    (hvg : riemannLiouvilleIntegral γ 0 v =ᵐ[volume.restrict (Ioo 0 T)] causalConv g h) :
    v =ᵐ[volume.restrict (Ioo 0 T)] causalConv G h := by
  have hconv_ae : causalConv g h =ᵐ[volume.restrict (Ioo 0 T)]
      causalConv (riemannLiouvilleIntegral γ 0 G) h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact causalConv_congr_ae ht.2.le hg EventuallyEq.rfl
  have heq : riemannLiouvilleIntegral γ 0 v =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral γ 0 (causalConv G h) :=
    hvg.trans (hconv_ae.trans (riemannLiouvilleIntegral_causalConv_ae hγ hG hh).symm)
  exact riemannLiouvilleIntegral_inj_ae hγ hv (hG.causalConv hh) heq

/-- Disproof of the literal time-varying statement of Lemma `\ref{lem1.1}`: for $X = \mathbb{R}$,
$\gamma = 1$, $T = 1$, $G \equiv 1$, $g(t) = t$, and $h(t) = t$, all $L^2$ hypotheses hold yet
$\partial_t^1 \langle h, g \rangle \neq \langle h, \partial_t^1 g \rangle$ on $(0, 1)$. -/
theorem lem1_1_false_of_time_varying :
    let γ : ℝ := 1
    let T : ℝ := 1
    let G : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := id
    let h : ℝ → ℝ := id
    0 < γ ∧ MemLp G 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp g 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp h 2 (volume.restrict (Ioo 0 T)) ∧
      g =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral γ 0 G ∧
      ¬ (rlDeriv γ T (fun t ↦ ⟪h t, g t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ ⟪h t, rlDeriv γ T g t⟫_ℝ) := by
  have hvol : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hG : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 1)) := memLp_const 1
  have hg_mem : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Ioo 0 1)) := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [id_eq, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.le
  have hg_eq : (id : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      riemannLiouvilleIntegral 1 0 (fun _ ↦ 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [id_eq, riemannLiouvilleIntegral_const zero_lt_one ht.1.le (1 : ℝ), sub_zero,
      one_add_one_eq_two, show Real.Gamma 2 = 1 by
        rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one],
      div_one, Real.rpow_one, smul_eq_mul, mul_one]
  refine ⟨zero_lt_one, hG, hg_mem, hg_mem, hg_eq, fun hbad ↦ ?_⟩
  have hg_sob : MemRLSobolev 1 1 (id : ℝ → ℝ) := ⟨fun _ ↦ 1, hG, hg_eq⟩
  have hdg : rlDeriv 1 1 (id : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] fun _ ↦ 1 :=
    (rlDeriv_eq_iff_ae zero_lt_one hg_sob hG).mpr hg_eq
  have htwo_mem : MemLp (fun s : ℝ ↦ 2 * s) 2 (volume.restrict (Ioo 0 1)) := hg_mem.const_mul 2
  have hhg_eq : (fun t : ℝ ↦ ⟪id t, id t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      riemannLiouvilleIntegral 1 0 (fun s ↦ 2 * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_const_mul]
    have hid := integral_id (a := (0 : ℝ)) (b := t)
    rw [zero_pow two_ne_zero, sub_zero] at hid
    rw [hid, Real.inner_apply, id_eq]
    ring
  have hdhg : rlDeriv 1 1 (fun t : ℝ ↦ ⟪id t, id t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t : ℝ ↦ 2 * t :=
    (rlDeriv_eq_iff_ae zero_lt_one ⟨fun s ↦ 2 * s, htwo_mem, hhg_eq⟩ htwo_mem).mpr hhg_eq
  have hcongr : (fun t : ℝ ↦ 2 * t) =ᵐ[volume.restrict (Ioo 0 1)] fun t : ℝ ↦ t := by
    filter_upwards [hdhg, hbad, hdg] with t h1 h2 h3
    rw [← h1, h2, h3, id_eq, Real.inner_apply, mul_one]
  have hnull : (volume.restrict (Ioo (0 : ℝ) 1)) {t : ℝ | 2 * t ≠ t} = 0 :=
    ae_iff.mp hcongr
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | 2 * t ≠ t} := fun t ht hEq ↦ by
    have : t = 0 := by linarith
    linarith [ht.1]
  have hmeas0 : volume (Ioo (0 : ℝ) 1) = 0 := by
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub hnull
    rwa [Measure.restrict_apply measurableSet_Ioo, Set.inter_self] at h1
  simp [Real.volume_Ioo] at hmeas0

/-- Repaired Lemma `\ref{lem1.1}` (membership): for a constant test vector `h : X`, pairing with
`h` preserves $H_\gamma(0, T)$. -/
theorem memRLSobolev_inner {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {γ T : ℝ} (hγ : 0 < γ) (h : X) {g : ℝ → X} (hg : MemRLSobolev γ T g) :
    MemRLSobolev γ T (fun t ↦ ⟪h, g t⟫_𝕜) :=
  hg.clm_comp hγ ((innerSL 𝕜 h).restrictScalars ℝ)

/-- Repaired Lemma `\ref{lem1.1}` (commutation): for $\gamma > 0$, a constant test vector
`h : X`, and $g \in H_\gamma(0, T; X)$,
$\partial_t^\gamma \langle h, g \rangle_{\mathbb{k}} =
\langle h, \partial_t^\gamma g \rangle_{\mathbb{k}}$ a.e. on $(0, T)$. -/
theorem rlDeriv_inner_ae {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    {γ T : ℝ} (hγ : 0 < γ) (h : X) {g : ℝ → X} (hg : MemRLSobolev γ T g) :
    rlDeriv γ T (fun t ↦ ⟪h, g t⟫_𝕜) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ⟪h, rlDeriv γ T g t⟫_𝕜 :=
  rlDeriv_clm_comp_ae hγ ((innerSL 𝕜 h).restrictScalars ℝ) hg

end ConvolutionAndInner

/-! ### 3. Forward Uniqueness, Eigenseries Convergence, and Well-Posedness (`\ref{lem2}`) -/

section ForwardTheory

/-- Integrability of the two-parameter Mittag-Leffler power kernel
$u \mapsto u^{\beta - 1} E_{\alpha, \beta}(-\lambda u^\alpha)$ on $(0, T)$ for
$\alpha, \beta > 0$. -/
theorem integrableOn_rpow_mul_mittagLeffler {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam T : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (β - 1) * Real.mittagLeffler α β (-lam * u ^ α))
      (Ioo 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  · have hcont : Continuous fun u : ℝ ↦ Real.mittagLeffler α β (-lam * u ^ α) :=
      (Real.contDiff_mittagLeffler hα β).continuous.comp
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (β - 1)) (Ioo 0 T) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hrpow.const_mul B).mono'
      (((measurable_id.pow_const (β - 1)).mul hcont.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h1 := hB u (Ioo_subset_Icc_self hu)
    rw [Real.norm_eq_abs] at h1 ⊢
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _), mul_comm B]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu.1.le _)

/-- Uniform negative-axis Mittag-Leffler bound and induced $L^1(0, T)$ kernel bound for
$0 < \alpha < 2$ and $\beta > 0$. -/
theorem exists_abs_mittagLeffler_neg_le_and_integral_le {α β : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hβ : 0 < β) :
    ∃ C > 0, (∀ ξ : ℝ, 0 ≤ ξ → |Real.mittagLeffler α β (-ξ)| ≤ C) ∧
      ∀ (lam T : ℝ), 0 ≤ lam → 0 ≤ T →
        ∫ u in Ioo 0 T, |u ^ (β - 1) * Real.mittagLeffler α β (-lam * u ^ α)| ≤
          (C / β) * T ^ β := by
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα hα2 β
  refine ⟨C, hC, fun ξ hξ ↦ (hbd ξ hξ).trans (div_le_self hC.le (by linarith)), ?_⟩
  intro lam T hlam hT
  rcases hT.eq_or_lt with rfl | hTpos
  · simp [Real.zero_rpow hβ.ne']
  · have hdom : IntegrableOn (fun u : ℝ ↦ C * u ^ (β - 1)) (Ioo 0 T) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul C
    have hle : ∫ u in Ioo 0 T, |u ^ (β - 1) * Real.mittagLeffler α β (-lam * u ^ α)| ≤
        ∫ u in Ioo 0 T, C * u ^ (β - 1) := by
      refine setIntegral_mono_on
        (integrableOn_rpow_mul_mittagLeffler hα hβ lam T).abs hdom measurableSet_Ioo
        fun u hu ↦ ?_
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _), mul_comm C]
      have hξ : 0 ≤ lam * u ^ α := mul_nonneg hlam (Real.rpow_nonneg hu.1.le _)
      have hml := (hbd (lam * u ^ α) hξ).trans (div_le_self hC.le (by linarith))
      rw [show -(lam * u ^ α) = -lam * u ^ α by ring] at hml
      exact mul_le_mul_of_nonneg_left hml (Real.rpow_nonneg hu.1.le _)
    have hval : ∫ u in Ioo 0 T, C * u ^ (β - 1) = (C / β) * T ^ β := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]
      ring
    exact hle.trans_eq hval

private lemma memLp_two_integrableOn_Ioo {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {w : ℝ → E} (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) : IntegrableOn w (Ioo 0 T) := by
  have : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  exact hw.integrable one_le_two

private lemma eLpNorm_two_sq_eq_ofReal_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun t ↦ ‖f t‖ ^ (2 : ℕ)) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hlint : ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, hlint]

private lemma integral_sq_norm_le_of_eLpNorm_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} {C : ℝ} (hC : 0 ≤ C) (hf : MemLp f 2 μ)
    (hle : eLpNorm f 2 μ ≤ ENNReal.ofReal C) :
    ∫ t, ‖f t‖ ^ 2 ∂μ ≤ C ^ 2 := by
  have hpow : ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) ≤ ENNReal.ofReal (C ^ 2) := by
    calc ENNReal.ofReal (∫ t, ‖f t‖ ^ 2 ∂μ) = eLpNorm f 2 μ ^ (2 : ℝ) :=
          (eLpNorm_two_sq_eq_ofReal_integral hf).symm
      _ ≤ ENNReal.ofReal C ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle zero_le_two
      _ = ENNReal.ofReal (C ^ 2) := by
          rw [ENNReal.rpow_two, ENNReal.ofReal_pow hC]
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hpow

private lemma eLpNorm_two_le_of_integral_sq_norm_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} {M : ℝ} (hM : 0 ≤ M) (hf : MemLp f 2 μ)
    (hle : ∫ t, ‖f t‖ ^ 2 ∂μ ≤ M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  have hpow : eLpNorm f 2 μ ^ (2 : ℝ) ≤ ENNReal.ofReal M :=
    (eLpNorm_two_sq_eq_ofReal_integral hf).trans_le (ENNReal.ofReal_le_ofReal hle)
  have hhalf := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one] at hhalf
  exact hhalf.trans_eq (by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hM (by positivity), one_div])

/-- Quantitative causal-convolution bound under an almost-everywhere essential bound on `(0, t)`. -/
theorem norm_causalConv_le_integral_abs_mul_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ} {h : ℝ → E} {t M : ℝ} (ht : 0 ≤ t)
    (hg : IntegrableOn g (Ioo 0 t)) (hhM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖h s‖ ≤ M) :
    ‖causalConv g h t‖ ≤ (∫ s in Ioo 0 t, |g s|) * M := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · have hpre : (fun s ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
      ext s; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving (fun s ↦ t - s)
        (volume.restrict (Ioo 0 t)) (volume.restrict (Ioo 0 t)) := by
      simpa only [hpre] using
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
          (s := Ioo 0 t) measurableSet_Ioo
    have hg_rev : IntegrableOn (fun s ↦ g (t - s)) (Ioo 0 t) :=
      hmp.integrable_comp_of_integrable hg
    have hle : ‖causalConv g h t‖ ≤ ∫ s in Ioo 0 t, |g (t - s)| * M := by
      rw [causalConv_def]
      refine norm_integral_le_of_norm_le (hg_rev.abs.mul_const M) ?_
      filter_upwards [hhM] with s hs
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    have hcomp : (∫ s in Ioo 0 t, |g (t - s)|) = ∫ s in Ioo 0 t, |g s| := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht]
      simpa only [sub_zero, sub_self] using
        intervalIntegral.integral_comp_sub_left (fun u ↦ |g u|) t (a := 0) (b := t)
    rwa [integral_mul_const, hcomp] at hle

private lemma summable_of_pairwise_inner_eq_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] {u : ℕ → X}
    (horth : ∀ m n, m ≠ n → ⟪u m, u n⟫_𝕜 = 0) (hsq : Summable (fun n ↦ ‖u n‖ ^ 2)) :
    Summable u := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hnn : 0 ≤ ∑ n ∈ s, ‖u n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlt : ∑ n ∈ s, ‖u n‖ ^ 2 < ε ^ 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hs₀ s hs
  have hnorm_sq : ‖∑ n ∈ s, u n‖ ^ 2 = ∑ n ∈ s, ‖u n‖ ^ 2 :=
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (fun _ _ _ _ hmn ↦ horth _ _ hmn)
  rw [← hnorm_sq] at hlt
  exact (abs_lt_of_sq_lt_sq' hlt hε.le).2

private lemma l2_orthogonal_series_conv {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {T : ℝ} {v : ℕ → ℝ → X}
    (hv_mem : ∀ n, MemLp (v n) 2 (volume.restrict (Ioo 0 T)))
    (hv_orth : ∀ m n, m ≠ n → ∀ t, ⟪v m t, v n t⟫_𝕜 = 0)
    {b : ℕ → ℝ} (hb_nn : ∀ n, 0 ≤ b n) (hb_sum : Summable b)
    (hv_bd : ∀ n, ∫ t in Ioo 0 T, ‖v n t‖ ^ 2 ≤ b n) :
    let μ := volume.restrict (Ioo 0 T)
    let V : ℝ → X := fun t ↦ ∑' n : ℕ, v n t
    let S : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N, v n t
    MemLp V 2 μ ∧ (∀ᵐ t ∂μ, HasSum (fun n ↦ v n t) (V t)) ∧
      Tendsto (fun N ↦ eLpNorm (S N - V) 2 μ) atTop (𝓝 0) := by
  intro μ V S
  let f_lp : ℕ → Lp X 2 μ := fun n ↦ (hv_mem n).toLp (v n)
  have hsum_norm_sq : ∀ s : Finset ℕ, ‖∑ n ∈ s, f_lp n‖ ^ 2 ≤ ∑ n ∈ s, b n := by
    intro s
    have hmem_s : MemLp (∑ n ∈ s, v n) 2 μ :=
      memLp_finsetSum' s fun n _ ↦ hv_mem n
    have hae_s : (⇑(∑ n ∈ s, f_lp n) : ℝ → X) =ᵐ[μ] ∑ n ∈ s, v n := by
      have hcoe := Lp.coeFn_finsetSum s f_lp
      have hterm : ∀ n ∈ s, (⇑(f_lp n) : ℝ → X) =ᵐ[μ] v n := fun n _ ↦
        (hv_mem n).coeFn_toLp
      filter_upwards [hcoe, (ae_ball_iff s.countable_toSet).mpr hterm] with t ht1 ht2
      simp only [Finset.sum_apply] at ht1 ⊢
      rw [ht1]
      exact Finset.sum_congr rfl fun n hn ↦ ht2 n hn
    have hnorm_lp : ‖∑ n ∈ s, f_lp n‖ = (eLpNorm (∑ n ∈ s, v n) 2 μ).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae_s]
    have h_int_eq : ∫ t, ‖(∑ n ∈ s, v n) t‖ ^ 2 ∂μ = ∑ n ∈ s, ∫ t, ‖v n t‖ ^ 2 ∂μ := by
      have hint_n : ∀ n ∈ s, Integrable (fun t ↦ ‖v n t‖ ^ 2) μ := fun n _ ↦
        (memLp_two_iff_integrable_sq_norm (hv_mem n).aestronglyMeasurable).mp (hv_mem n)
      rw [← integral_finsetSum s hint_n]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [Finset.sum_apply]
      exact TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
        (fun _ _ _ _ hmn ↦ hv_orth _ _ hmn t)
    have h_int_le : ∫ t, ‖(∑ n ∈ s, v n) t‖ ^ 2 ∂μ ≤ ∑ n ∈ s, b n :=
      h_int_eq ▸ Finset.sum_le_sum fun n _ ↦ hv_bd n
    have hel := eLpNorm_two_le_of_integral_sq_norm_le
      (Finset.sum_nonneg fun n _ ↦ hb_nn n) hmem_s h_int_le
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hel
    rw [← hnorm_lp, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htoReal
    calc ‖∑ n ∈ s, f_lp n‖ ^ 2 ≤ (Real.sqrt (∑ n ∈ s, b n)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htoReal 2
      _ = ∑ n ∈ s, b n := Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦ hb_nn n)
  have hf_sum : Summable f_lp := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hb_sum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hnn : 0 ≤ ∑ n ∈ s, b n := Finset.sum_nonneg fun n _ ↦ hb_nn n
    have hlt : ∑ n ∈ s, b n < ε ^ 2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hs₀ s hs
    have h1 := (hsum_norm_sq s).trans_lt hlt
    exact (abs_lt_of_sq_lt_sq' (by linarith [norm_nonneg (∑ n ∈ s, f_lp n)]) hε.le).2
  let U_lp : Lp X 2 μ := ∑' n : ℕ, f_lp n
  have hU_hasSum : HasSum f_lp U_lp := hf_sum.hasSum
  have hae_tsum : ∀ᵐ t ∂μ, ∑' n : ℕ, ‖v n t‖ₑ ^ (2 : ℝ) < ⊤ := by
    have hm : ∀ n : ℕ, AEMeasurable (fun t ↦ ‖v n t‖ₑ ^ (2 : ℝ)) μ := fun n ↦
      (hv_mem n).aestronglyMeasurable.eNorm.pow_const 2
    have htsum : ∫⁻ t, ∑' n : ℕ, ‖v n t‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (∑' n : ℕ, b n) := by
      rw [lintegral_tsum hm]
      calc ∑' n : ℕ, ∫⁻ t, ‖v n t‖ₑ ^ (2 : ℝ) ∂μ
          = ∑' n : ℕ, ENNReal.ofReal (∫ t, ‖v n t‖ ^ 2 ∂μ) := by
            congr 1 with n
            have hint := (memLp_two_iff_integrable_sq_norm
              (hv_mem n).aestronglyMeasurable).mp (hv_mem n)
            rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (b n) := tsum_le_tsum fun n ↦
            ENNReal.ofReal_le_ofReal (hv_bd n)
        _ = ENNReal.ofReal (∑' n : ℕ, b n) :=
            (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm
    exact ae_lt_top' (AEMeasurable.tsum hm) (htsum.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_hasSum_v : ∀ᵐ t ∂μ, HasSum (fun n ↦ v n t) (V t) := by
    filter_upwards [hae_tsum] with t ht
    have hsq_sum : Summable (fun n : ℕ ↦ ‖v n t‖ ^ 2) := by
      have hC : 0 ≤ (∑' n : ℕ, ENNReal.ofReal (‖v n t‖ ^ 2)).toReal := ENNReal.toReal_nonneg
      refine summable_of_sum_le (c := (∑' n : ℕ, ENNReal.ofReal (‖v n t‖ ^ 2)).toReal)
        (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      have hs_le : ENNReal.ofReal (∑ n ∈ s, ‖v n t‖ ^ 2) ≤
          ∑' n : ℕ, ENNReal.ofReal (‖v n t‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        exact sum_le_tsum s
      have hne : ∑' n : ℕ, ENNReal.ofReal (‖v n t‖ ^ 2) ≠ ⊤ := by
        refine ne_of_lt (lt_of_eq_of_lt ?_ ht)
        congr 1 with n
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
      exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hs_le.trans_eq (ENNReal.ofReal_toReal hne).symm)
    have hsum_v : Summable (fun n ↦ v n t) :=
      summable_of_pairwise_inner_eq_zero (fun m n hmn ↦ hv_orth m n hmn t) hsq_sum
    exact hsum_v.hasSum
  have hae_hasSum_lp : ∀ᵐ t ∂μ, HasSum (fun n ↦ f_lp n t) (V t) := by
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, (⇑(f_lp n) : ℝ → X) t = v n t :=
      ae_all_iff.mpr fun n ↦ (hv_mem n).coeFn_toLp
    filter_upwards [hall, hae_hasSum_v] with t ht1 ht2
    exact ht2.congr_fun fun n ↦ ht1 n
  have hUV : (U_lp : ℝ → X) =ᵐ[μ] V :=
    MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum hU_hasSum hae_hasSum_lp
  have hV_mem : MemLp V 2 μ := (Lp.memLp U_lp).ae_eq hUV
  refine ⟨hV_mem, hae_hasSum_v, ?_⟩
  have h_eLp_eq : ∀ N : ℕ, eLpNorm (S N - V) 2 μ =
      ENNReal.ofReal ‖∑ n ∈ Finset.range N, f_lp n - U_lp‖ := fun N ↦ by
    have hcoe_sub : (⇑(∑ n ∈ Finset.range N, f_lp n - U_lp) : ℝ → X) =ᵐ[μ] S N - V := by
      have h1 := Lp.coeFn_sub (∑ n ∈ Finset.range N, f_lp n) U_lp
      have h2 := Lp.coeFn_finsetSum (Finset.range N) f_lp
      have h3 : ∀ᵐ t ∂μ, ∀ n : ℕ, (⇑(f_lp n) : ℝ → X) t = v n t :=
        ae_all_iff.mpr fun n ↦ (hv_mem n).coeFn_toLp
      filter_upwards [h1, h2, h3, hUV] with t ht1 ht2 ht3 ht4
      simp only [Pi.sub_apply, Finset.sum_apply, S] at ht1 ht2 ⊢
      rw [ht1, ht2, ht4]
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ ht3 n
    rw [← eLpNorm_congr_ae hcoe_sub, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  simp_rw [h_eLp_eq]
  have htend_lp : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, f_lp n - U_lp‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hU_hasSum.tendsto_sum_nat
  have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_lp
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp

/-- For $g, h \in L^1(0, T)$, the causal convolution integrand $s \mapsto g(t - s) \bullet h(s)$ is
integrable on $(0, t)$ for almost every $t \in (0, T)$. -/
theorem ae_integrableOn_causalConv_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {g : ℝ → ℝ} {h : ℝ → E}
    (hg : IntegrableOn g (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), IntegrableOn (fun s ↦ g (t - s) • h s) (Ioo 0 t) := by
  have hconv := Integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
    ((integrable_indicator_iff measurableSet_Ioo).mpr hg)
    ((integrable_indicator_iff measurableSet_Ioo).mpr hh)
  filter_upwards [ae_restrict_of_ae hconv, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have ht_comp := ht.comp_sub_left t
  simp only [ContinuousLinearMap.lsmul_apply, sub_sub_cancel] at ht_comp
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine ht_comp.congr (Eventually.of_forall fun s ↦ ?_); dsimp only
  by_cases hs : s ∈ Ioo 0 t
  · rw [indicator_of_mem hs,
      indicator_of_mem (s := Ioo 0 T) ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht_mem.2⟩,
      indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans ht_mem.2⟩]
  · rw [indicator_of_notMem hs]; simp only [mem_Ioo, not_and_or, not_lt] at hs
    rcases hs with hs0 | hts
    · rw [indicator_of_notMem (fun h : s ∈ Ioo 0 T ↦ hs0.not_gt h.1), smul_zero]
    · rw [indicator_of_notMem (fun h : t - s ∈ Ioo 0 T ↦ (sub_nonpos.mpr hts).not_gt h.1),
        zero_smul]

/-- Almost-everywhere left-linearity under subtraction for `causalConv` on $L^1(0, T)$. -/
theorem causalConv_sub_left_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {g₁ g₂ : ℝ → ℝ} {h : ℝ → E} (hg₁ : IntegrableOn g₁ (Ioo 0 T))
    (hg₂ : IntegrableOn g₂ (Ioo 0 T)) (hh : IntegrableOn h (Ioo 0 T)) :
    causalConv (g₁ - g₂) h =ᵐ[volume.restrict (Ioo 0 T)] causalConv g₁ h - causalConv g₂ h := by
  filter_upwards [ae_integrableOn_causalConv_of_integrableOn hg₁ hh,
    ae_integrableOn_causalConv_of_integrableOn hg₂ hh] with t ht₁ ht₂
  exact causalConv_sub_left ht₁ ht₂

/-- Almost-everywhere finite-sum linearity of `riemannLiouvilleIntegral α 0` on $L^1(0, T; E)$ for
$\alpha > 0$. -/
theorem riemannLiouvilleIntegral_finset_sum_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α T : ℝ} (hα : 0 < α) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioo 0 T)) :
    riemannLiouvilleIntegral α 0 (∑ i ∈ s, f i) =ᵐ[volume.restrict (Ioo 0 T)]
      ∑ i ∈ s, riemannLiouvilleIntegral α 0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards with t; simp
  | @insert a s has ih =>
    have hsum_int : IntegrableOn (∑ i ∈ s, f i) (Ioo 0 T) :=
      integrable_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := riemannLiouvilleIntegral_add_ae hα (hf a (Finset.mem_insert_self a s)) hsum_int
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have h_ins : ∑ i ∈ insert a s, f i = f a + ∑ i ∈ s, f i := Finset.sum_insert has
    filter_upwards [hadd, ih'] with t ht1 ht2
    rw [h_ins, ht1, Finset.sum_insert has]
    simp only [Pi.add_apply, Finset.sum_apply] at ht2 ⊢
    rw [ht2]

/-- **Uniqueness for the forward problem `\eqref{sol}`**: for $\alpha > 0$, any two solutions in
$H_\alpha(0, T; X) \cap L^2(0, T; \mathcal{D}(A))$ coincide a.e. on $(0, T)$. -/
theorem eq_ae_of_isFractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] {A : X →ₗ.[𝕜] X} (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    {f : X} {p : ℝ → 𝕜} {u₁ u₂ : ℝ → X}
    (hu₁ : IsFractionalEvolutionSol A α T f p u₁)
    (hu₂ : IsFractionalEvolutionSol A α T f p u₂) :
    u₁ =ᵐ[volume.restrict (Ioo 0 T)] u₂ := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  rw [isFractionalEvolutionSol_def] at hu₁ hu₂
  obtain ⟨hu₁_sob, w₁, hw₁_mem, hw₁_dom, hw₁_eq⟩ := hu₁
  obtain ⟨hu₂_sob, w₂, hw₂_mem, hw₂_dom, hw₂_eq⟩ := hu₂
  let u : ℝ → X := u₁ - u₂
  let w : ℝ → X := w₁ - w₂
  have hu_sob : MemRLSobolev α T u := hu₁_sob.sub hα hu₂_sob
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 T)) := hw₁_mem.sub hw₂_mem
  have hw_dom : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t := by
    filter_upwards [hw₁_dom, hw₂_dom] with t ⟨ht₁, hA₁⟩ ⟨ht₂, hA₂⟩
    refine ⟨A.domain.sub_mem ht₁ ht₂, ?_⟩
    have hsub : (⟨u t, A.domain.sub_mem ht₁ ht₂⟩ : A.domain) = ⟨u₁ t, ht₁⟩ - ⟨u₂ t, ht₂⟩ := rfl
    rw [hsub, A.map_sub, hA₁, hA₂]
    rfl
  have hrl_eq : rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] -w := by
    filter_upwards [rlDeriv_sub_ae hα hu₁_sob hu₂_sob, hw₁_eq, hw₂_eq] with t ht1 ht2 ht3
    simp only [u, w, Pi.sub_apply, Pi.neg_apply] at ht1 ht2 ht3 ⊢
    rw [ht1, ht2, ht3]
    abel
  have hu_rl : u =ᵐ[volume.restrict (Ioo 0 T)] riemannLiouvilleIntegral α 0 (-w) :=
    (riemannLiouvilleIntegral_rlDeriv_ae hu_sob).symm.trans
      (riemannLiouvilleIntegral_congr_ae hrl_eq)
  have hPn_zero : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      LinearPMap.compactInverseEigProj A hA hpos hinv n (u t) = 0 := by
    intro n
    let P := LinearPMap.compactInverseEigProj A hA hpos hinv n
    let L : X →L[ℝ] X := P.restrictScalars ℝ
    let lam : ℝ := LinearPMap.compactInverseEigval A hA hpos hinv n
    have hlam : 0 < lam := LinearPMap.compactInverseEigval_pos A hA hpos hinv n
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hPu_mem : MemLp (fun t ↦ P (u t)) 2 (volume.restrict (Ioo 0 T)) :=
      L.comp_memLp' (hu_sob.memLp hα)
    have hPu_int : IntegrableOn (fun t ↦ P (u t)) (Ioo 0 T) :=
      memLp_two_integrableOn_Ioo hPu_mem
    have hPu_ae : (fun t ↦ P (u t)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t ↦ -(lam / Real.Gamma α) • ∫ s in Ioo 0 t, (t - s) ^ (α - 1) • P (u s) := by
      have hcomm := causalConv_clm_comp_ae L (integrableOn_rlKernel hα T)
        (memLp_two_integrableOn_Ioo hw_mem.neg)
      have hcongr : riemannLiouvilleIntegral α 0 (fun s ↦ L (-w s)) =ᵐ[volume.restrict (Ioo 0 T)]
          riemannLiouvilleIntegral α 0 (fun s ↦ -(lam : ℝ) • P (u s)) := by
        refine riemannLiouvilleIntegral_congr_ae ?_
        filter_upwards [hw_dom] with s ⟨hs, hAs⟩
        change P (-w s) = -(lam : ℝ) • P (u s)
        rw [P.map_neg, ← hAs]
        dsimp only [P, lam]
        rw [LinearPMap.compactInverseEigProj_apply, ← neg_smul, ← RCLike.ofReal_neg,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      filter_upwards [hu_rl, hcomm, hcongr] with t ht1 ht2 ht3
      rw [ht1]
      change L (riemannLiouvilleIntegral α 0 (-w) t) = _
      rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral, ← ht2,
        causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
      change riemannLiouvilleIntegral α 0 (fun s ↦ L (-w s)) t = _
      rw [ht3, riemannLiouvilleIntegral_def, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      field_simp [hG.ne']
    let φ : ℝ → ℝ := fun t ↦ ‖P (u t)‖
    let φ' : ℝ → ℝ := (Ioo 0 T).indicator φ
    have hφ_int : IntegrableOn φ (Ioo 0 T) := hPu_int.norm
    have hφ'_int : Integrable φ' volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hφ_int
    have hφ'_loc : LocallyIntegrableOn φ' (Ico 0 T) volume :=
      hφ'_int.locallyIntegrable.locallyIntegrableOn _
    have hφ'_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] φ' := by
      filter_upwards with t
      by_cases ht : t ∈ Ioo 0 T <;> simp [φ', φ, ht, norm_nonneg]
    have hint_s : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • P (u s)) (Ioo 0 t) := by
      have hk : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioo 0 T) :=
        IntegrableOn.congr_fun ((integrableOn_rlKernel hα T).const_mul (Real.Gamma α))
          (fun u _ ↦ mul_div_cancel₀ _ hG.ne') measurableSet_Ioo
      exact ae_integrableOn_causalConv_of_integrableOn hk hPu_int
    have hstep : ∀ᵐ t ∂volume.restrict (Ico 0 T),
        φ' t ≤ (0 : ℝ) + (lam / Real.Gamma α) * ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * φ' s := by
      rw [← restrict_Ioo_eq_restrict_Ico]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hPu_ae, hint_s] with t ht hPt hst
      rw [zero_add]
      have hnorm : ‖P (u t)‖ ≤ (lam / Real.Gamma α) * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * φ s := by
        rw [hPt, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hlam.le hG.le)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlam.le hG.le)
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)]
      have hint_eq : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * φ s =
          ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * φ' s := by
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [φ']
        rw [indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans ht.2⟩]
      dsimp only [φ']
      rw [indicator_of_mem ht, ← hint_eq]
      exact hnorm
    have hgron := ae_fractional_gronwall_Ico hα
      ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn (Ico 0 T))
      hφ'_loc (Eventually.of_forall fun _ ↦ le_rfl) hφ'_nn (fun _ _ ↦ div_nonneg hlam.le hG.le)
      (fun _ _ _ _ _ ↦ le_rfl) hstep
    rw [← restrict_Ioo_eq_restrict_Ico] at hgron
    filter_upwards [hgron, ae_restrict_mem measurableSet_Ioo] with t ht htmem
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero, φ', φ,
      indicator_of_mem htmem] at ht
    exact norm_le_zero_iff.mp ht
  filter_upwards [ae_all_iff.mpr hPn_zero] with t ht
  have hut : u t = 0 := by
    rw [← LinearPMap.tsum_compactInverseEigProj A hA hpos hinv (u t)]
    simp [ht]
  exact sub_eq_zero.mp hut

private lemma hasSum_fractionalEvolutionSol_of_ae_bound {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X)
    (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse)
    {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (f : X) {p : ℝ → 𝕜} {M : ℝ}
    (hp : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖p s‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f)
      (fractionalEvolutionSol A hA hpos hinv α f p t) := by
  obtain ⟨C, hC, _, hint_bd⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  have horth : Pairwise fun m n : ℕ ↦
      ⟪causalConv (fractionalEvolutionKernel A hA hpos hinv α m) p t •
          LinearPMap.compactInverseEigProj A hA hpos hinv m f,
        causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
          LinearPMap.compactInverseEigProj A hA hpos hinv n f⟫_𝕜 = 0 := by
    intro m n hmn
    rw [inner_smul_left, inner_smul_right,
      LinearPMap.inner_compactInverseEigProj_apply_of_ne A hA hpos hinv hmn,
      mul_zero, mul_zero]
  have hsq : Summable (fun n : ℕ ↦
      ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f‖ ^ 2) := by
    let B : ℝ := (C / α) * t ^ α * max M 0
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((LinearPMap.summable_norm_sq_compactInverseEigProj A hA hpos hinv f).mul_left (B ^ 2))
    have hc_le : ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t‖ ≤ B := by
      have hp_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖p s‖ ≤ max M 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hp]
          with s hs
        exact hs.trans (le_max_left M 0)
      have hbd_t := norm_causalConv_le_integral_abs_mul_ae ht.1
        (integrableOn_rpow_mul_mittagLeffler hα hα
          (LinearPMap.compactInverseEigval A hA hpos hinv n) t) hp_t
      have hint_n := hint_bd (LinearPMap.compactInverseEigval A hA hpos hinv n) t
        (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le ht.1
      exact hbd_t.trans (mul_le_mul_of_nonneg_right hint_n (le_max_right M 0))
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) (sq_nonneg _)
  have hsum := summable_of_pairwise_inner_eq_zero (fun m n hmn ↦ horth hmn) hsq
  exact hsum.hasSum

/-- Everywhere pointwise convergence of the eigenseries solution on $[0, T]$ when $p$ is
bounded on $(0, T)$. -/
theorem hasSum_fractionalEvolutionSol_of_bound {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (f : X) {p : ℝ → 𝕜} {M : ℝ} (hp : ∀ s ∈ Ioo 0 T, ‖p s‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f)
      (fractionalEvolutionSol A hA hpos hinv α f p t) :=
  hasSum_fractionalEvolutionSol_of_ae_bound A hA hpos hinv hα hα2 f
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hp s hs) ht

/-- Everywhere pointwise convergence of the eigenseries solution on $[0, T]$ for
$p \in L^\infty(0, T; \mathbb{k})$. -/
theorem hasSum_fractionalEvolutionSol_of_memLp_top {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X)
    (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse)
    {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (f : X) {p : ℝ → 𝕜}
    (hp : MemLp p ⊤ (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f)
      (fractionalEvolutionSol A hA hpos hinv α f p t) := by
  have hp_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖p s‖ ≤ (eLpNorm p ⊤ (volume.restrict (Ioo 0 T))).toReal := by
    have h_ess := eNorm_ae_le_eLpNormEssSup p (volume.restrict (Ioo 0 T))
    rw [← eLpNorm_exponent_top hp.aestronglyMeasurable] at h_ess
    filter_upwards [h_ess] with s hs
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hp.eLpNorm_lt_top.ne hs
  exact hasSum_fractionalEvolutionSol_of_ae_bound A hA hpos hinv hα hα2 f hp_ae ht

/-- Continuity on $[0, T]$ of the eigenseries solution when $p \in C([0, T]; \mathbb{k})$. -/
theorem continuousOn_fractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (hT : 0 ≤ T) (f : X) {p : ℝ → 𝕜} (hp : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (fractionalEvolutionSol A hA hpos hinv α f p) (Icc 0 T) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  obtain ⟨C, hC, _, hint_bd⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  let M' : ℝ := max M 0
  let B : ℝ := (C / α) * T ^ α * M'
  let S : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N,
    causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
      LinearPMap.compactInverseEigProj A hA hpos hinv n f
  have hS_cont : ∀ N : ℕ, ContinuousOn (S N) (Icc 0 T) := fun N ↦ by
    refine continuousOn_finsetSum (Finset.range N) fun n _ ↦ ?_
    have hc_cont : ContinuousOn
        (causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p) (Icc 0 T) :=
      continuousOn_causalConv_of_continuousOn hT
        (integrableOn_rpow_mul_mittagLeffler hα hα _ T) hp
    exact hc_cont.smul continuousOn_const
  have h_unif : TendstoUniformlyOn S (fractionalEvolutionSol A hA hpos hinv α f p) atTop
      (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let tail : ℕ → ℝ := fun N ↦ ‖f‖ ^ 2 - ∑ n ∈ Finset.range N,
      ‖LinearPMap.compactInverseEigProj A hA hpos hinv n f‖ ^ 2
    have htail_lim : Tendsto tail atTop (𝓝 0) := by
      have hs := (LinearPMap.hasSum_norm_sq_compactInverseEigProj A hA hpos hinv f).tendsto_sum_nat
      have hsub := (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hs
      rwa [sub_self] at hsub
    have hB_nn : 0 ≤ B := by positivity
    let δ : ℝ := (ε / (B + 1)) ^ 2
    have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_lim) δ hδ
    refine eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
    have hsum_t := hasSum_fractionalEvolutionSol_of_bound A hA hpos hinv hα hα2 f
      (fun s hs ↦ hM s (Ioo_subset_Icc_self hs)) ht
    have hdiff_hasSum : HasSum (fun k : ℕ ↦
        causalConv (fractionalEvolutionKernel A hA hpos hinv α (k + N)) p t •
          LinearPMap.compactInverseEigProj A hA hpos hinv (k + N) f)
        (fractionalEvolutionSol A hA hpos hinv α f p t - S N t) :=
      (hasSum_nat_add_iff' N).mpr hsum_t
    have horth : Pairwise fun j k : ℕ ↦
        ⟪causalConv (fractionalEvolutionKernel A hA hpos hinv α (j + N)) p t •
            LinearPMap.compactInverseEigProj A hA hpos hinv (j + N) f,
          causalConv (fractionalEvolutionKernel A hA hpos hinv α (k + N)) p t •
            LinearPMap.compactInverseEigProj A hA hpos hinv (k + N) f⟫_𝕜 = 0 := by
      intro j k hjk
      rw [inner_smul_left, inner_smul_right,
        LinearPMap.inner_compactInverseEigProj_apply_of_ne A hA hpos hinv (by omega),
        mul_zero, mul_zero]
    have hpyth := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hdiff_hasSum
    have htail_hasSum : HasSum (fun k : ℕ ↦
        ‖LinearPMap.compactInverseEigProj A hA hpos hinv (k + N) f‖ ^ 2) (tail N) := by
      have h1 := (hasSum_nat_add_iff' N).mpr
        (LinearPMap.hasSum_norm_sq_compactInverseEigProj A hA hpos hinv f)
      simpa only [tail] using h1
    have hle_terms : ∀ k : ℕ,
        ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α (k + N)) p t •
          LinearPMap.compactInverseEigProj A hA hpos hinv (k + N) f‖ ^ 2 ≤
        B ^ 2 * ‖LinearPMap.compactInverseEigProj A hA hpos hinv (k + N) f‖ ^ 2 := by
      intro k
      have hc_le : ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α (k + N)) p t‖ ≤ B := by
        have hbd_t := norm_causalConv_le_integral_abs_mul ht.1
          (integrableOn_rpow_mul_mittagLeffler hα hα
            (LinearPMap.compactInverseEigval A hA hpos hinv (k + N)) t)
          (fun s hs ↦ (hM s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).trans (le_max_left M 0))
        have hint_n := hint_bd (LinearPMap.compactInverseEigval A hA hpos hinv (k + N)) t
          (LinearPMap.compactInverseEigval_pos A hA hpos hinv (k + N)).le ht.1
        have ht_pow : t ^ α ≤ T ^ α := Real.rpow_le_rpow ht.1 ht.2 hα.le
        calc ‖causalConv (fractionalEvolutionKernel A hA hpos hinv α (k + N)) p t‖
            ≤ (C / α * t ^ α) * M' :=
              hbd_t.trans (mul_le_mul_of_nonneg_right hint_n (by positivity))
          _ ≤ B := by dsimp only [B]; gcongr
      rw [norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) (sq_nonneg _)
    have hnorm_sq : ‖fractionalEvolutionSol A hA hpos hinv α f p t - S N t‖ ^ 2 ≤ B ^ 2 * tail N :=
      hasSum_le hle_terms hpyth (htail_hasSum.mul_left (B ^ 2))
    have htail_lt : tail N < δ := by
      have hdist := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_hasSum.nonneg fun _ ↦ sq_nonneg _)] at hdist
      exact hdist
    have hdist_sq : dist (fractionalEvolutionSol A hA hpos hinv α f p t) (S N t) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm]
      calc ‖fractionalEvolutionSol A hA hpos hinv α f p t - S N t‖ ^ 2
          ≤ B ^ 2 * tail N := hnorm_sq
        _ ≤ (B + 1) ^ 2 * tail N := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hB_nn (by linarith) 2) (htail_hasSum.nonneg fun _ ↦ sq_nonneg _)
        _ < (B + 1) ^ 2 * δ := mul_lt_mul_of_pos_left htail_lt (by positivity)
        _ = ε ^ 2 := by dsimp only [δ]; field_simp [show B + 1 ≠ 0 by positivity]
    have hdn : 0 ≤ dist (fractionalEvolutionSol A hA hpos hinv α f p t) (S N t) := dist_nonneg
    exact (abs_lt_of_sq_lt_sq' (by linarith) hε.le).2
  exact h_unif.continuousOn (Eventually.of_forall hS_cont).frequently



private lemma fractionalEvolutionSol_l2_core {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let u := fractionalEvolutionSol A hA hpos hinv α f p
    let S : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N,
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f
    MemRLSobolev α T u ∧
    (∀ N, MemRLSobolev α T (S N)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f) (u t)) ∧
    ∃ (hS : ∀ N t, S N t ∈ A.domain) (w : ℝ → X),
      MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
      rlDeriv α T u =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ -w t + (p t) • f) ∧
      Tendsto (fun N ↦ eLpNorm (S N - u) 2 (volume.restrict (Ioo 0 T))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ eLpNorm (fun t ↦ A ⟨S N t, hS N t⟩ - w t) 2
        (volume.restrict (Ioo 0 T))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ eLpNorm (rlDeriv α T (S N) - rlDeriv α T u) 2
        (volume.restrict (Ioo 0 T))) atTop (𝓝 0) := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have _ : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let μ := volume.restrict (Ioo 0 T)
  let P := LinearPMap.compactInverseEigProj A hA hpos hinv
  let lam := LinearPMap.compactInverseEigval A hA hpos hinv
  let K := fractionalEvolutionKernel A hA hpos hinv α
  let c : ℕ → ℝ → 𝕜 := fun n t ↦ causalConv (K n) p t
  let u_n : ℕ → ℝ → X := fun n t ↦ c n t • P n f
  let w_n : ℕ → ℝ → X := fun n t ↦ (lam n : 𝕜) • (c n t • P n f)
  let v_n : ℕ → ℝ → X := fun n t ↦ -w_n n t + (p t) • P n f
  have hS_dom : ∀ N t, (∑ n ∈ Finset.range N, u_n n t) ∈ A.domain := fun N t ↦
    A.domain.sum_mem fun n _ ↦
      A.domain.smul_mem (c n t) (LinearPMap.compactInverseEigProj_mem_domain A hA hpos hinv n f)
  have hAS_eq : ∀ N t, A ⟨∑ n ∈ Finset.range N, u_n n t, hS_dom N t⟩ =
      ∑ n ∈ Finset.range N, w_n n t := by
    intro N t
    induction N with
    | zero =>
      have h0 : (⟨∑ n ∈ Finset.range 0, u_n n t, hS_dom 0 t⟩ : A.domain) = 0 := by
        ext1; simp
      rw [h0, A.map_zero, Finset.sum_range_zero]
    | succ N ih =>
      have hdomN : (∑ n ∈ Finset.range N, u_n n t) ∈ A.domain := hS_dom N t
      have hdom_last : u_n N t ∈ A.domain :=
        A.domain.smul_mem (c N t) (LinearPMap.compactInverseEigProj_mem_domain A hA hpos hinv N f)
      have hsub : (⟨∑ n ∈ Finset.range (N + 1), u_n n t, hS_dom (N + 1) t⟩ : A.domain) =
          ⟨∑ n ∈ Finset.range N, u_n n t, hdomN⟩ + ⟨u_n N t, hdom_last⟩ := by
        ext1; exact Finset.sum_range_succ _ N
      have hsub2 : (⟨u_n N t, hdom_last⟩ : A.domain) =
          c N t • ⟨P N f, LinearPMap.compactInverseEigProj_mem_domain A hA hpos hinv N f⟩ := rfl
      rw [hsub, A.map_add, ih, hsub2, A.map_smul, LinearPMap.apply_compactInverseEigProj,
        Finset.sum_range_succ, smul_comm]
  obtain ⟨C_K, hCK, _, hK_int_bd⟩ := exists_abs_mittagLeffler_neg_le_and_integral_le hα hα2 hα
  obtain ⟨M₀, hM₀, hlamK_int_bd⟩ := Real.exists_integral_rpow_mul_abs_mittagLeffler_le hα hα2
  have hc_mem : ∀ n : ℕ, MemLp (c n) 2 μ := fun n ↦
    MemLp.causalConv one_le_two (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T) hp
  have hu_mem : ∀ n : ℕ, MemLp (u_n n) 2 μ := fun n ↦ by
    let L : 𝕜 →L[ℝ] X := ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (P n f)).restrictScalars ℝ
    exact L.comp_memLp' (hc_mem n)
  have hw_mem : ∀ n : ℕ, MemLp (w_n n) 2 μ := fun n ↦ by
    let L : 𝕜 →L[ℝ] X :=
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight ((lam n : 𝕜) • P n f)).restrictScalars ℝ
    have hw_eq : w_n n = L ∘ c n := by
      ext t; dsimp only [w_n]; rw [Function.comp_apply]; exact smul_comm _ _ _
    rw [hw_eq]
    exact L.comp_memLp' (hc_mem n)
  have hv_mem : ∀ n : ℕ, MemLp (v_n n) 2 μ := fun n ↦ by
    let L : 𝕜 →L[ℝ] X := ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (P n f)).restrictScalars ℝ
    exact (hw_mem n).neg.add (L.comp_memLp' hp)
  have hu_orth : ∀ m n, m ≠ n → ∀ t, ⟪u_n m t, u_n n t⟫_𝕜 = 0 := fun m n hmn t ↦ by
    dsimp only [u_n]
    rw [inner_smul_left, inner_smul_right,
      LinearPMap.inner_compactInverseEigProj_apply_of_ne A hA hpos hinv hmn, mul_zero, mul_zero]
  have hw_orth : ∀ m n, m ≠ n → ∀ t, ⟪w_n m t, w_n n t⟫_𝕜 = 0 := fun m n hmn t ↦ by
    dsimp only [w_n]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      LinearPMap.inner_compactInverseEigProj_apply_of_ne A hA hpos hinv hmn]
    simp
  let Ip : ℝ := ∫ t, ‖p t‖ ^ 2 ∂μ
  have hIp_nn : 0 ≤ Ip := integral_nonneg fun _ ↦ sq_nonneg _
  have hp_toReal_sq : (eLpNorm p 2 μ).toReal ^ 2 = Ip := by
    have h1 := eLpNorm_two_sq_eq_ofReal_integral hp
    have hto : (eLpNorm p 2 μ ^ (2 : ℝ)).toReal = Ip := by
      rw [h1, ENNReal.toReal_ofReal hIp_nn]
    rw [← ENNReal.toReal_rpow, Real.rpow_two] at hto
    exact hto
  have hu_bd : ∀ n : ℕ, ∫ t in Ioo 0 T, ‖u_n n t‖ ^ 2 ≤
      ((C_K / α * T ^ α) ^ 2 * Ip) * ‖P n f‖ ^ 2 := by
    intro n
    have h_eq : ∫ t, ‖u_n n t‖ ^ 2 ∂μ = (∫ t, ‖c n t‖ ^ 2 ∂μ) * ‖P n f‖ ^ 2 := by
      have hterm : (fun t ↦ ‖u_n n t‖ ^ 2) = fun t ↦ ‖c n t‖ ^ 2 * ‖P n f‖ ^ 2 := by
        ext t; dsimp only [u_n]; rw [norm_smul, mul_pow]
      rw [hterm, integral_mul_const]
    have hc_eLp : eLpNorm (c n) 2 μ ≤
        ENNReal.ofReal (C_K / α * T ^ α) * eLpNorm p 2 μ := by
      refine (eLpNorm_causalConv_le one_le_two
        (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T) hp).trans ?_
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hK_int_bd (lam n) T
          (LinearPMap.compactInverseEigval_pos A hA hpos hinv n).le hT))
        zero_le
    have hc_eLp' : eLpNorm (c n) 2 μ ≤
        ENNReal.ofReal ((C_K / α * T ^ α) * (eLpNorm p 2 μ).toReal) := by
      refine hc_eLp.trans_eq ?_
      calc ENNReal.ofReal (C_K / α * T ^ α) * eLpNorm p 2 μ
          = ENNReal.ofReal (C_K / α * T ^ α) * ENNReal.ofReal (eLpNorm p 2 μ).toReal := by
            rw [ENNReal.ofReal_toReal hp.eLpNorm_lt_top.ne]
        _ = ENNReal.ofReal ((C_K / α * T ^ α) * (eLpNorm p 2 μ).toReal) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hc_int_le : ∫ t, ‖c n t‖ ^ 2 ∂μ ≤ ((C_K / α * T ^ α) * (eLpNorm p 2 μ).toReal) ^ 2 :=
      integral_sq_norm_le_of_eLpNorm_le (by positivity) (hc_mem n) hc_eLp'
    rw [h_eq]
    calc (∫ t, ‖c n t‖ ^ 2 ∂μ) * ‖P n f‖ ^ 2
        ≤ ((C_K / α * T ^ α) * (eLpNorm p 2 μ).toReal) ^ 2 * ‖P n f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc_int_le (sq_nonneg _)
      _ = ((C_K / α * T ^ α) ^ 2 * Ip) * ‖P n f‖ ^ 2 := by
          rw [mul_pow, hp_toReal_sq]
  have hw_bd : ∀ n : ℕ, ∫ t in Ioo 0 T, ‖w_n n t‖ ^ 2 ≤ (M₀ ^ 2 * Ip) * ‖P n f‖ ^ 2 := by
    intro n
    let Kn_scaled : ℝ → ℝ := fun u ↦ lam n * K n u
    have hc_scaled : ∀ t, (lam n : 𝕜) * c n t = causalConv Kn_scaled p t := fun t ↦ by
      dsimp only [c, Kn_scaled]
      rw [causalConv_const_mul_left (lam n) (K n) p t, RCLike.real_smul_eq_coe_mul]
    have hKn_int : IntegrableOn Kn_scaled (Ioo 0 T) :=
      (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T).const_mul (lam n)
    have hcs_mem : MemLp (fun t ↦ (lam n : 𝕜) * c n t) 2 μ := by
      simpa only [hc_scaled] using MemLp.causalConv one_le_two hKn_int hp
    have h_eq : ∫ t, ‖w_n n t‖ ^ 2 ∂μ = (∫ t, ‖(lam n : 𝕜) * c n t‖ ^ 2 ∂μ) * ‖P n f‖ ^ 2 := by
      have hterm : (fun t ↦ ‖w_n n t‖ ^ 2) = fun t ↦ ‖(lam n : 𝕜) * c n t‖ ^ 2 * ‖P n f‖ ^ 2 := by
        ext t; dsimp only [w_n]; rw [smul_smul, norm_smul, mul_pow]
      rw [hterm, integral_mul_const]
    have hcs_eLp : eLpNorm (fun t ↦ (lam n : 𝕜) * c n t) 2 μ ≤
        ENNReal.ofReal (M₀ * (eLpNorm p 2 μ).toReal) := by
      have h1 : eLpNorm (causalConv Kn_scaled p) 2 μ ≤
          ENNReal.ofReal (∫ s in Ioo 0 T, |Kn_scaled s|) * eLpNorm p 2 μ :=
        eLpNorm_causalConv_le one_le_two hKn_int hp
      have h2 : ∫ s in Ioo 0 T, |Kn_scaled s| ≤ M₀ := by
        have hpos_lam := LinearPMap.compactInverseEigval_pos A hA hpos hinv n
        have hcongr : ∫ s in Ioo 0 T, |Kn_scaled s| =
            ∫ s in Ioo 0 T, lam n * s ^ (α - 1) * |Real.mittagLeffler α α (-lam n * s ^ α)| := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          dsimp only [Kn_scaled, K, fractionalEvolutionKernel_def]
          rw [abs_mul, abs_mul, abs_of_pos hpos_lam, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
          ring
        rw [hcongr]
        exact hlamK_int_bd (lam n) hpos_lam T hT
      have h3 : (fun t ↦ (lam n : 𝕜) * c n t) = causalConv Kn_scaled p := by
        ext t; exact hc_scaled t
      rw [h3]
      calc eLpNorm (causalConv Kn_scaled p) 2 μ
          ≤ ENNReal.ofReal (∫ s in Ioo 0 T, |Kn_scaled s|) * eLpNorm p 2 μ := h1
        _ ≤ ENNReal.ofReal M₀ * ENNReal.ofReal (eLpNorm p 2 μ).toReal := by
            rw [ENNReal.ofReal_toReal hp.eLpNorm_lt_top.ne]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h2) zero_le
        _ = ENNReal.ofReal (M₀ * (eLpNorm p 2 μ).toReal) := (ENNReal.ofReal_mul hM₀.le).symm
    have hcs_int_le : ∫ t, ‖(lam n : 𝕜) * c n t‖ ^ 2 ∂μ ≤ (M₀ * (eLpNorm p 2 μ).toReal) ^ 2 :=
      integral_sq_norm_le_of_eLpNorm_le (by positivity) hcs_mem hcs_eLp
    have hp_toReal_sq : (eLpNorm p 2 μ).toReal ^ 2 = Ip := by
      have h1 := eLpNorm_two_sq_eq_ofReal_integral hp
      have hto : (eLpNorm p 2 μ ^ (2 : ℝ)).toReal = Ip := by
        rw [h1, ENNReal.toReal_ofReal hIp_nn]
      rw [← ENNReal.toReal_rpow, Real.rpow_two] at hto
      exact hto
    rw [h_eq]
    calc (∫ t, ‖(lam n : 𝕜) * c n t‖ ^ 2 ∂μ) * ‖P n f‖ ^ 2
        ≤ (M₀ * (eLpNorm p 2 μ).toReal) ^ 2 * ‖P n f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcs_int_le (sq_nonneg _)
      _ = (M₀ ^ 2 * Ip) * ‖P n f‖ ^ 2 := by rw [mul_pow, hp_toReal_sq]
  have hP_sum := LinearPMap.summable_norm_sq_compactInverseEigProj A hA hpos hinv f
  obtain ⟨hu_mem_tot, hu_hasSum, hu_tend⟩ := l2_orthogonal_series_conv hu_mem hu_orth
    (fun n ↦ mul_nonneg (by positivity) (sq_nonneg _)) (hP_sum.mul_left _) hu_bd
  obtain ⟨hw_mem_tot, hw_hasSum, hw_tend⟩ := l2_orthogonal_series_conv hw_mem hw_orth
    (fun n ↦ mul_nonneg (by positivity) (sq_nonneg _)) (hP_sum.mul_left _) hw_bd
  let u : ℝ → X := fun t ↦ ∑' n : ℕ, u_n n t
  let w : ℝ → X := fun t ↦ ∑' n : ℕ, w_n n t
  have hu_dom_ae : ∀ᵐ t ∂μ, ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t := by
    filter_upwards [hu_hasSum, hw_hasSum] with t htu htw
    have hPu : ∀ n : ℕ, P n (u t) = u_n n t := fun n ↦ by
      have h1 := (P n).hasSum htu
      have h2 : HasSum (fun m : ℕ ↦ P n (u_n m t)) (u_n n t) := by
        have hself : P n (u_n n t) = u_n n t := by
          dsimp only [u_n]
          rw [(P n).map_smul, LinearPMap.compactInverseEigProj_apply_compactInverseEigProj]
        rw [← hself]
        refine hasSum_single n fun m hm ↦ ?_
        dsimp only [u_n]
        rw [(P n).map_smul, LinearPMap.compactInverseEigProj_apply_of_ne A hA hpos hinv hm.symm,
          smul_zero]
      exact h1.unique h2
    have h_dom_sum : Summable (fun n : ℕ ↦ lam n ^ 2 * ‖P n (u t)‖ ^ 2) := by
      have hsq_w : Summable (fun n : ℕ ↦ ‖w_n n t‖ ^ 2) := by
        have hpyth := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
          (fun m n hmn ↦ hw_orth m n hmn t) htw
        exact hpyth.summable
      refine hsq_w.congr fun n ↦ ?_
      rw [hPu n]
      dsimp only [w_n]
      rw [norm_smul, RCLike.norm_ofReal,
        abs_of_pos (LinearPMap.compactInverseEigval_pos A hA hpos hinv n), mul_pow]
    have ht_dom : u t ∈ A.domain :=
      (LinearPMap.mem_domain_iff_summable_eigval_sq_mul_norm_sq A hA hpos hinv (u t)).mpr
        h_dom_sum
    refine ⟨ht_dom, ?_⟩
    have hAu_sum := LinearPMap.hasSum_smul_compactInverseEigProj_apply A hA hpos hinv ⟨u t, ht_dom⟩
    have h_eq_term : (fun n : ℕ ↦ (lam n : 𝕜) • P n (u t)) = fun n : ℕ ↦ w_n n t := by
      ext n; exact hPu n ▸ rfl
    rw [h_eq_term] at hAu_sum
    exact hAu_sum.unique htw
  have hun_rl : ∀ n : ℕ, u_n n =ᵐ[μ] riemannLiouvilleIntegral α 0 (v_n n) := by
    intro n
    let L : 𝕜 →L[ℝ] X := ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (P n f)).restrictScalars ℝ
    have hL_p : L ∘ p = fun t ↦ (p t) • P n f := by ext t; rfl
    have hL_c : L ∘ (fun t ↦ (lam n : 𝕜) * c n t) = w_n n := by
      ext t; change ((lam n : 𝕜) * c n t) • P n f = (lam n : 𝕜) • (c n t • P n f); rw [smul_smul]
    have hrl_p : riemannLiouvilleIntegral α 0 (fun t ↦ (p t) • P n f) =ᵐ[μ]
        fun t ↦ riemannLiouvilleIntegral α 0 p t • P n f := by
      rw [← hL_p, ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
      exact causalConv_clm_comp_ae L (integrableOn_rlKernel hα T) (memLp_two_integrableOn_Ioo hp)
    let Kn_scaled : ℝ → ℝ := fun u ↦ lam n * K n u
    have hc_scaled : (fun t ↦ (lam n : 𝕜) * c n t) = causalConv Kn_scaled p := by
      ext t; dsimp only [c, Kn_scaled]
      rw [causalConv_const_mul_left (lam n) (K n) p t, RCLike.real_smul_eq_coe_mul]
    have hKn_int : IntegrableOn Kn_scaled (Ioo 0 T) :=
      (integrableOn_rpow_mul_mittagLeffler hα hα (lam n) T).const_mul (lam n)
    have hrl_Kn_int : IntegrableOn (riemannLiouvilleIntegral α 0 Kn_scaled) (Ioo 0 T) :=
      hKn_int.riemannLiouvilleIntegral hα
    have hrl_w : riemannLiouvilleIntegral α 0 (w_n n) =ᵐ[μ]
        fun t ↦ causalConv (riemannLiouvilleIntegral α 0 Kn_scaled) p t • P n f := by
      have hcs_mem : MemLp (causalConv Kn_scaled p) 2 μ :=
        MemLp.causalConv one_le_two hKn_int hp
      have h1 : riemannLiouvilleIntegral α 0 (w_n n) =ᵐ[μ]
          fun t ↦ riemannLiouvilleIntegral α 0 (causalConv Kn_scaled p) t • P n f := by
        rw [← hL_c, hc_scaled, ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
        exact causalConv_clm_comp_ae L (integrableOn_rlKernel hα T)
          (memLp_two_integrableOn_Ioo hcs_mem)
      have h2 := riemannLiouvilleIntegral_causalConv_ae hα hKn_int (memLp_two_integrableOn_Ioo hp)
      filter_upwards [h1, h2] with t ht1 ht2
      rw [ht1, ht2]
    have hrl_sub := riemannLiouvilleIntegral_sub_ae hα
      (memLp_two_integrableOn_Ioo (L.comp_memLp' hp))
      (memLp_two_integrableOn_Ioo (hw_mem n))
    have hconv_sub := causalConv_sub_left_ae (integrableOn_rlKernel hα T) hrl_Kn_int
      (memLp_two_integrableOn_Ioo hp)
    have hv_eq : v_n n = (L ∘ p) - w_n n := by
      ext t; dsimp only [v_n, Pi.sub_apply]
      change -w_n n t + p t • P n f = L (p t) - w_n n t
      rw [show L (p t) = p t • P n f from rfl]
      abel
    rw [hv_eq]
    filter_upwards [hrl_sub, hrl_p, hrl_w, hconv_sub, ae_restrict_mem measurableSet_Ioo] with
      t ht1 ht2 ht3 ht4 _
    rw [ht1, Pi.sub_apply, show riemannLiouvilleIntegral α 0 (L ∘ p) t =
      riemannLiouvilleIntegral α 0 (fun t ↦ p t • P n f) t by rw [hL_p], ht2, ht3, ← sub_smul]
    dsimp only [u_n, c]
    congr 1
    rw [← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral, ← Pi.sub_apply, ← ht4]
    refine causalConv_congr (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    have hs_pos : 0 < s := hs.1
    have hpull : riemannLiouvilleIntegral α 0 Kn_scaled s =
        lam n * riemannLiouvilleIntegral α 0 (K n) s := by
      have hK_smul : Kn_scaled = lam n • K n := rfl
      rw [hK_smul, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    have hK_eq : K n = fun u : ℝ ↦
        u ^ (α - 1) * Real.mittagLeffler α α (-lam n * u ^ α) :=
      funext fun u ↦ fractionalEvolutionKernel_def A hA hpos hinv α n u
    rw [Pi.sub_apply, hpull, hK_eq,
      Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα hα hα (-lam n) hs_pos,
      show α + α - 1 = 2 * α - 1 by ring, show α + α = 2 * α by ring]
    simpa only [mul_assoc] using Real.rpow_mul_mittagLeffler_self_decomp hα hs_pos (lam n)
  let S : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N, u_n n t
  let W : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N, w_n n t
  let V : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N, v_n n t
  let v_tot : ℝ → X := fun t ↦ -w t + (p t) • f
  have hv_tot_mem : MemLp v_tot 2 μ := by
    let L : 𝕜 →L[ℝ] X := ((ContinuousLinearMap.id 𝕜 𝕜).smulRight f).restrictScalars ℝ
    exact hw_mem_tot.neg.add (L.comp_memLp' hp)
  have hV_mem : ∀ N : ℕ, MemLp (V N) 2 μ := fun N ↦ by
    have hsum_fun : V N = ∑ n ∈ Finset.range N, v_n n := by ext t; simp [V]
    rw [hsum_fun]
    exact memLp_finsetSum' (Finset.range N) fun n _ ↦ hv_mem n
  have hS_rl : ∀ N : ℕ, S N =ᵐ[μ] riemannLiouvilleIntegral α 0 (V N) := fun N ↦ by
    have hsum_int : ∀ n ∈ Finset.range N, IntegrableOn (v_n n) (Ioo 0 T) := fun n _ ↦
      memLp_two_integrableOn_Ioo (hv_mem n)
    have hsum_rl := riemannLiouvilleIntegral_finset_sum_ae hα (Finset.range N) hsum_int
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, u_n n t = riemannLiouvilleIntegral α 0 (v_n n) t :=
      ae_all_iff.mpr hun_rl
    have hsum_fun : (∑ n ∈ Finset.range N, v_n n) = V N := by ext t; simp [V]
    filter_upwards [hsum_rl, hall] with t ht1 ht2
    dsimp only [S]
    rw [← hsum_fun, ht1]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ ht2 n
  have hS_sob : ∀ N : ℕ, MemRLSobolev α T (S N) := fun N ↦ ⟨V N, hV_mem N, hS_rl N⟩
  have hS_deriv : ∀ N : ℕ, rlDeriv α T (S N) =ᵐ[μ] V N := fun N ↦
    (rlDeriv_eq_iff_ae hα (hS_sob N) (hV_mem N)).mpr (hS_rl N)
  have hV_tend : Tendsto (fun N ↦ eLpNorm (V N - v_tot) 2 μ) atTop (𝓝 0) := by
    let P_sum : ℕ → X := fun N ↦ ∑ n ∈ Finset.range N, P n f
    have hP_lim : Tendsto P_sum atTop (𝓝 f) :=
      (LinearPMap.hasSum_compactInverseEigProj A hA hpos hinv f).tendsto_sum_nat
    have hP_norm_lim : Tendsto (fun N ↦ ‖P_sum N - f‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hP_lim
    have h_p_tend : Tendsto (fun N ↦ eLpNorm (fun t ↦ (p t) • (P_sum N - f)) 2 μ)
        atTop (𝓝 0) := by
      have h_le : ∀ N : ℕ, eLpNorm (fun t ↦ (p t) • (P_sum N - f)) 2 μ ≤
          ENNReal.ofReal ‖P_sum N - f‖ * eLpNorm p 2 μ := fun N ↦ by
        let L : 𝕜 →L[ℝ] X :=
          ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (P_sum N - f)).restrictScalars ℝ
        have h_meas : AEStronglyMeasurable (fun t ↦ (p t) • (P_sum N - f)) μ :=
          (L.comp_memLp' hp).aestronglyMeasurable
        have h_mono := eLpNorm_mono_eNorm (p := 2) (μ := μ)
          (g := ‖P_sum N - f‖ • p) h_meas fun t ↦ by
          dsimp only [Pi.smul_apply]
          rw [eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm, mul_comm]
        refine h_mono.trans_eq ?_
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg _)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ zero_le) h_le
      have h0 : Tendsto (fun N ↦ ENNReal.ofReal ‖P_sum N - f‖) atTop (𝓝 0) := by
        have h0' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hP_norm_lim
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using h0'
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hp.eLpNorm_lt_top.ne)
    have h_tri : ∀ N : ℕ, eLpNorm (V N - v_tot) 2 μ ≤
        eLpNorm (W N - w) 2 μ + eLpNorm (fun t ↦ (p t) • (P_sum N - f)) 2 μ := fun N ↦ by
      have hV_eq : V N - v_tot = -(W N - w) + fun t ↦ (p t) • (P_sum N - f) := by
        ext t
        simp only [V, W, v_tot, P_sum, v_n, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
          Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [← Finset.smul_sum, smul_sub]
        abel
      rw [hV_eq]
      refine (eLpNorm_add_le one_le_two).trans_eq ?_
      rw [eLpNorm_neg]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) h_tri
    simpa only [add_zero] using hw_tend.add h_p_tend
  have hS_rl_tot : Tendsto (fun N ↦
      eLpNorm (S N - riemannLiouvilleIntegral α 0 v_tot) 2 μ) atTop (𝓝 0) := by
    have h_le : ∀ N : ℕ, eLpNorm (S N - riemannLiouvilleIntegral α 0 v_tot) 2 μ ≤
        ENNReal.ofReal (T ^ α / Real.Gamma (α + 1)) * eLpNorm (V N - v_tot) 2 μ := by
      intro N
      have hdiff_ae : S N - riemannLiouvilleIntegral α 0 v_tot =ᵐ[μ]
          riemannLiouvilleIntegral α 0 (V N - v_tot) := by
        have hsub := riemannLiouvilleIntegral_sub_ae hα (memLp_two_integrableOn_Ioo (hV_mem N))
          (memLp_two_integrableOn_Ioo hv_tot_mem)
        filter_upwards [hS_rl N, hsub] with t ht1 ht2
        simp only [Pi.sub_apply] at ht1 ht2 ⊢
        rw [ht1, ht2]
      rw [eLpNorm_congr_ae hdiff_ae]
      exact eLpNorm_riemannLiouvilleIntegral_le hα hT ((hV_mem N).sub hv_tot_mem)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) h_le
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hV_tend (Or.inr ENNReal.ofReal_ne_top)
  have hu_eq_rl : u =ᵐ[μ] riemannLiouvilleIntegral α 0 v_tot := by
    have h0 : eLpNorm (u - riemannLiouvilleIntegral α 0 v_tot) 2 μ = 0 := by
      have h_le : ∀ N : ℕ, eLpNorm (u - riemannLiouvilleIntegral α 0 v_tot) 2 μ ≤
          eLpNorm (S N - u) 2 μ + eLpNorm (S N - riemannLiouvilleIntegral α 0 v_tot) 2 μ := by
        intro N
        have heq : u - riemannLiouvilleIntegral α 0 v_tot =
            -(S N - u) + (S N - riemannLiouvilleIntegral α 0 v_tot) := by
          ext t; simp
        rw [heq]
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_neg]
      have hlim : Tendsto (fun N ↦ eLpNorm (S N - u) 2 μ +
          eLpNorm (S N - riemannLiouvilleIntegral α 0 v_tot) 2 μ) atTop (𝓝 0) := by
        simpa only [add_zero] using hu_tend.add hS_rl_tot
      exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall h_le)) zero_le
    have h_ae := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
    filter_upwards [h_ae] with t ht
    exact sub_eq_zero.mp ht
  have hu_sob : MemRLSobolev α T u := ⟨v_tot, hv_tot_mem, hu_eq_rl⟩
  have hu_deriv : rlDeriv α T u =ᵐ[μ] v_tot :=
    (rlDeriv_eq_iff_ae hα hu_sob hv_tot_mem).mpr hu_eq_rl
  refine ⟨hu_sob, hS_sob, hu_hasSum, hS_dom, w, hw_mem_tot, hu_dom_ae, hu_deriv, hu_tend, ?_, ?_⟩
  · refine hw_tend.congr fun N ↦ ?_
    congr 1; ext t
    change W N t - w t = A ⟨S N t, hS_dom N t⟩ - w t
    rw [hAS_eq N t]
  · refine hV_tend.congr fun N ↦ ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hS_deriv N, hu_deriv] with t ht1 ht2
    change V N t - v_tot t = rlDeriv α T (S N) t - rlDeriv α T u t
    rw [ht1, ht2]

/-- Almost-everywhere convergence of the eigenseries solution on $(0, T)$ for
$p \in L^2(0, T; \mathbb{k})$. -/
theorem ae_hasSum_fractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] [CompleteSpace X] (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A)
    (hpos : A.IsPositiveDefinite) (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α)
    (hα2 : α < 2) (hT : 0 ≤ T) (f : X) {p : ℝ → 𝕜}
    (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasSum (fun n : ℕ ↦
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f)
      (fractionalEvolutionSol A hA hpos hinv α f p t) :=
  (fractionalEvolutionSol_l2_core A hA hpos hinv hα hα2 hT f hp).2.2.1

/-- Partial-sum convergence in $L^2(0, T; X)$, in $A$-graph $L^2$, and in $H_\alpha(0, T; X)$ for
the eigenseries solution `\eqref{eq2.3}` ($0 < \alpha < 2$, $0 \le T$,
$p \in L^2(0, T; \mathbb{k})$). -/
theorem tendsto_partialSum_fractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let u := fractionalEvolutionSol A hA hpos hinv α f p
    let S : ℕ → ℝ → X := fun N t ↦ ∑ n ∈ Finset.range N,
      causalConv (fractionalEvolutionKernel A hA hpos hinv α n) p t •
        LinearPMap.compactInverseEigProj A hA hpos hinv n f
    (∀ N t, S N t ∈ A.domain) ∧
    MemRLSobolev α T u ∧
    (∀ N, MemRLSobolev α T (S N)) ∧
    ∃ (hS : ∀ N t, S N t ∈ A.domain) (w : ℝ → X),
      MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
      Tendsto (fun N ↦ eLpNorm (S N - u) 2 (volume.restrict (Ioo 0 T))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ eLpNorm (fun t ↦ A ⟨S N t, hS N t⟩ - w t) 2
        (volume.restrict (Ioo 0 T))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ eLpNorm (rlDeriv α T (S N) - rlDeriv α T u) 2
        (volume.restrict (Ioo 0 T))) atTop (𝓝 0) := by
  obtain ⟨hu_sob, hS_sob, _, hS_dom, w, hw_mem, hu_dom, _, h1, h2, h3⟩ :=
    fractionalEvolutionSol_l2_core A hA hpos hinv hα hα2 hT f hp
  exact ⟨hS_dom, hu_sob, hS_sob, hS_dom, w, hw_mem, hu_dom, h1, h2, h3⟩

/-- **Existence for the forward problem `\eqref{sol}`** (Lemma `\ref{lem2}`): for $0 < \alpha < 2$,
$0 \le T$, $f \in X$, and $p \in L^2(0, T; \mathbb{k})$, the eigenfunction series
`fractionalEvolutionSol` solves `IsFractionalEvolutionSol A α T f p`. -/
theorem isFractionalEvolutionSol_fractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
    (A : X →ₗ.[𝕜] X) (hA : IsSelfAdjoint A) (hpos : A.IsPositiveDefinite)
    (hinv : A.HasCompactInverse) {α T : ℝ} (hα : 0 < α) (hα2 : α < 2) (hT : 0 ≤ T)
    (f : X) {p : ℝ → 𝕜} (hp : MemLp p 2 (volume.restrict (Ioo 0 T))) :
    IsFractionalEvolutionSol A α T f p (fractionalEvolutionSol A hA hpos hinv α f p) := by
  obtain ⟨hu_sob, _, _, _, w, hw_mem, hu_dom, hderiv, _⟩ :=
    fractionalEvolutionSol_l2_core A hA hpos hinv hα hα2 hT f hp
  exact ⟨hu_sob, w, hw_mem, hu_dom, hderiv⟩

end ForwardTheory

end Papers.arxiv_2606_31113
