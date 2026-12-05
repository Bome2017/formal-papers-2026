module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Hay, Nir Sharon, "Anchor-Based Function
   Extrapolation with Proven Bounds and Projection Guarantees", arXiv:2603.09937 (v1),
   https://arxiv.org/abs/2603.09937v1. Original paper copyright (c) 2026 Guy Hay, Nir Sharon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Papers.arxiv_2603_09937.ProbabilisticBounds
public import Papers.arxiv_2603_09937.ProjectionGuarantee

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Analytical Realizations of Section 4 Applications and Intended-Domain Joint Non-Vacuity

Formalizes the analytical components of Section 4 of Guy Hay and Nir Sharon, *Anchor-Based
Function Extrapolation with Proven Bounds and Projection Guarantees* (`arXiv:2603.09937v1`), and
instantiates all main theorems from Sections 3.1--3.6 simultaneously on a non-degenerate Legendre
polynomial extrapolation problem:

1. **Affine-reparameterized Legendre polynomial basis on $\Omega = [-1, c]$ and $\Xi = [c, 1]$**
   (Section 4 preamble, lines 1176--1185): defines
   $\tilde{\varphi}_k(t) = \sqrt{\frac{2k + 1}{c + 1}}\,
   P_k\!\left(\frac{2t - (c - 1)}{c + 1}\right)$
   for any cutoff $c \in (-1, 1)$, proves $L^2([-1, c])$-orthonormality in arbitrary dimension
   $d \ge 1$, proves polynomial representation in `Polynomial ℝ`, and proves strict positive
   definiteness of both $\|\cdot\|_{[-1, c]}$ and $\|\cdot\|_{[c, 1]}$ on
   $\mathcal{F} = \mathrm{span}\{\tilde{\varphi}_k\}_{k=0}^{d-1}$.
2. **Explicit condition-number benchmarks** (Section 4.2, lines 1350--1395): computes the exact
   $\Xi$-Gram matrix $\tilde{G} = \begin{pmatrix} 1 & 2\sqrt{3} \\ 2\sqrt{3} & 13 \end{pmatrix}$ at
   cutoff $c = 0$, $d = 2$, proving strict dominance $\kappa_{\mathrm{spec}} \le 14 < 26 = \kappa$,
   and verifies the strict inner-domain condition $\hat{M}_\Xi = 61 / 250 < 1 / 2$ at cutoff
   $c = 4 / 5$, $d = 2$ with $\kappa_r = 61 / 64 < 1$.
3. **Range-envelope ($L^\infty$-to-$L^2$) anchor certification and $S^2$ spherical harmonics**
   (Sections 4.1.1, 4.2 & 4.3.1, lines 1195--1233, 1417--1418, 1458--1514): proves that pointwise
   bounds $m \le f(x) \le M$ on $\Xi$ certify the midpoint anchor $a_0 = (m + M) / 2$ with
   $L^2(\Xi)$ radius $\delta = \sqrt{\mu(\Xi)} \cdot (M - m) / 2$, proves the $(2\ell + 1)$ mode
   dimension and $(L + 1)^2$ cumulative basis count on $S^2 \subset \mathbb{R}^3$ ($9$ quadratic
   modes for $L = 2$ with $L^2(S^2)$ orthonormality; $16$ modes up to degree $L = 3$), and
   certifies midpoint anchors for finite spherical-harmonic expansions on $S^2$.
4. **Two-dimensional Dirichlet Poisson sine eigenmodes on $[0, 1]^2$** (Section 4.3.2, lines
   1552--1567): defines $\phi_{k_x, k_y}(x, y) = \sin(\pi k_x x)\sin(\pi k_y y)$, proves homogeneous
   Dirichlet vanishing on $\partial([0, 1]^2)$, and proves $-\Delta f = s$ pointwise for modal
   coefficients $c^{(s)}_{k_x, k_y} = \pi^2 (k_x^2 + k_y^2) c^{(f)}_{k_x, k_y}$.
5. **Master joint intended-domain non-vacuity (`legendre_extrapolation_joint_nonvacuity`)**:
   simultaneously instantiates the $2 \min_i \delta_i$ search-space diameter bound (Lemma 3.3),
   single-ball and Hilbert convex multi-anchor projection guarantees (Theorems 3.5--3.6),
   classical/spectral/dominance/inner-domain extrapolation bounds and spectral tightness
   (Theorems 3.8, 3.10, 3.11, 3.12), high-confidence probabilistic spectral bounds (Proposition
   3.19), low-rank Beta projection law (Proposition 3.21), and exact-certification singleton
   collapse (Theorem 3.23) on the concrete Legendre extrapolation setting.

## Main declarations

* `Papers.arxiv_2603_09937.reparamLegendre`,
  `Papers.arxiv_2603_09937.reparamLegendrePoly`,
  `Papers.arxiv_2603_09937.isDomainOrthonormal_reparamLegendre`,
  `Papers.arxiv_2603_09937.domainNorm_posDef_reparamLegendre`: affine-reparameterized Legendre
  basis, orthonormality on $[-1, c]$, and strict norm definiteness on $[a, b]$.
* `Papers.arxiv_2603_09937.gramMatrix_reparamLegendre_zero_two`,
  `Papers.arxiv_2603_09937.spectralKappa_lt_classicalKappa_reparamLegendre_zero_two`,
  `Papers.arxiv_2603_09937.innerKappa_legendre_cutoff_four_fifths`: explicit spectral vs.
  classical dominance and inner-domain bound realization.
* `Papers.arxiv_2603_09937.domainRootError_midpoint_le_of_mem_Icc`,
  `Papers.arxiv_2603_09937.sphere_midpoint_anchor_certificate`,
  `Papers.arxiv_2603_09937.finrank_sphericalHarmonicSubmodule_fin_three`,
  `Papers.arxiv_2603_09937.sum_finrank_sphericalHarmonicSubmodule_fin_three`,
  `Papers.arxiv_2603_09937.quadraticRealSphericalHarmonics_orthonormal`,
  `Papers.arxiv_2603_09937.sphericalHarmonic_midpoint_anchor_certificate`,
  `Papers.arxiv_2603_09937.degreeThreeSphericalHarmonic_midpoint_anchor_certificate`,
  `Papers.arxiv_2603_09937.sphericalHarmonic_midpoint_anchor_nonvacuity`: range-based midpoint
  anchor certificates on general finite-measure domains and on $S^2$ spherical harmonic expansions.
* `Papers.arxiv_2603_09937.dirichletSineMode`,
  `Papers.arxiv_2603_09937.dirichletSineMode_eq_zero_of_mem_boundary`,
  `Papers.arxiv_2603_09937.neg_laplacian_sum_dirichletSineMode`: 2D Dirichlet Poisson eigenmode
  model.
* `Papers.arxiv_2603_09937.legendre_extrapolation_joint_nonvacuity`: master joint non-vacuity
  witness across Sections 3.1--3.6.

## Source correspondence

* `arXiv_main.tex`:
  - Section 4 preamble (lines 1176--1185): `Papers.arxiv_2603_09937.reparamLegendre`,
    `Papers.arxiv_2603_09937.isDomainOrthonormal_reparamLegendre`,
    `Papers.arxiv_2603_09937.domainNorm_posDef_reparamLegendre`.
  - Sections 4.1.1, 4.2 & 4.3.1 (lines 1195--1233, 1417--1418, 1458--1514):
    `Papers.arxiv_2603_09937.domainRootError_midpoint_le_of_mem_Icc`,
    `Papers.arxiv_2603_09937.sphere_midpoint_anchor_certificate`,
    `Papers.arxiv_2603_09937.finrank_sphericalHarmonicSubmodule_fin_three`,
    `Papers.arxiv_2603_09937.sum_finrank_sphericalHarmonicSubmodule_fin_three`,
    `Papers.arxiv_2603_09937.quadraticRealSphericalHarmonics_orthonormal`,
    `Papers.arxiv_2603_09937.sphericalHarmonic_midpoint_anchor_certificate`,
    `Papers.arxiv_2603_09937.degreeThreeSphericalHarmonic_midpoint_anchor_certificate`,
    `Papers.arxiv_2603_09937.sphericalHarmonic_midpoint_anchor_nonvacuity`.
  - Section 4.2 (lines 1350--1395):
    `Papers.arxiv_2603_09937.gramMatrix_reparamLegendre_zero_two`,
    `Papers.arxiv_2603_09937.spectralKappa_lt_classicalKappa_reparamLegendre_zero_two`,
    `Papers.arxiv_2603_09937.innerKappa_legendre_cutoff_four_fifths`.
  - Section 4.3.2 (lines 1552--1567):
    `Papers.arxiv_2603_09937.dirichletSineMode`,
    `Papers.arxiv_2603_09937.dirichletSineMode_eq_zero_of_mem_boundary`,
    `Papers.arxiv_2603_09937.neg_laplacian_sum_dirichletSineMode`.

## Formalization Notes

None in the analytical formulas formalized here. (In Section 4.3.1, line 1511, the experimental
parameter display writes $\delta := \sqrt{|\Xi|\,(\max f - a_0)} = 7.495540$ omitting the exponent
$2$ on $(\max f - a_0)$ in typeset notation while computing the numerical value from
$\sqrt{|\Xi|\,(\max f - a_0)^2} = \sqrt{|\Xi|}\,(\max f - a_0)$; the mathematically exact formula is
proved in `domainRootError_midpoint_le_of_mem_Icc`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09937

open MeasureTheory Metric NormedSpace Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

/-! ### 1. Affine-Reparameterized Legendre Basis on $\Omega = [-1, c]$ and $\Xi = [c, 1]$ -/

section ReparamLegendre

/-- Affine-reparameterized Legendre basis function
$\tilde{\varphi}_k(t) = \sqrt{\frac{2k + 1}{c + 1}}\,P_k\!\left(\frac{2t - (c - 1)}{c + 1}\right)$,
orthonormal on $\Omega = [-1, c]$ for $c > -1$. -/
def reparamLegendre (c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 * (k : ℝ) + 1) / (c + 1)) *
    (Polynomial.legendre k).eval ((2 * t - (c - 1)) / (c + 1))

/-- Definitional expansion of `Papers.arxiv_2603_09937.reparamLegendre`. -/
theorem reparamLegendre_def (c : ℝ) (k : ℕ) (t : ℝ) :
    reparamLegendre c k t =
      Real.sqrt ((2 * (k : ℝ) + 1) / (c + 1)) *
        (Polynomial.legendre k).eval ((2 * t - (c - 1)) / (c + 1)) := by rfl

/-- Polynomial in `ℝ[X]` representing `reparamLegendre c k`. -/
def reparamLegendrePoly (c : ℝ) (k : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / (c + 1))) *
    (Polynomial.legendre k).comp
      (Polynomial.C (2 / (c + 1)) * Polynomial.X + Polynomial.C ((1 - c) / (c + 1)))

/-- Definitional expansion of `Papers.arxiv_2603_09937.reparamLegendrePoly`. -/
theorem reparamLegendrePoly_def (c : ℝ) (k : ℕ) :
    reparamLegendrePoly c k =
      Polynomial.C (Real.sqrt ((2 * (k : ℝ) + 1) / (c + 1))) *
        (Polynomial.legendre k).comp
          (Polynomial.C (2 / (c + 1)) * Polynomial.X + Polynomial.C ((1 - c) / (c + 1))) := by rfl

/-- Pointwise evaluation of `reparamLegendrePoly c k` agrees with `reparamLegendre c k`. -/
@[simp, grind =]
theorem eval_reparamLegendrePoly (c : ℝ) (k : ℕ) (t : ℝ) :
    (reparamLegendrePoly c k).eval t = reparamLegendre c k t := by
  rw [reparamLegendrePoly_def, reparamLegendre_def, eval_mul, eval_C, eval_comp, eval_add,
    eval_mul, eval_C, eval_X, eval_C]
  congr 2
  ring

/-- Continuity of `reparamLegendre c k`. -/
@[fun_prop]
theorem continuous_reparamLegendre (c : ℝ) (k : ℕ) : Continuous (reparamLegendre c k) := by
  have heq : reparamLegendre c k = fun t ↦ (reparamLegendrePoly c k).eval t := by
    ext t
    exact (eval_reparamLegendrePoly c k t).symm
  rw [heq]
  exact (reparamLegendrePoly c k).continuous

/-- Square-integrability of `reparamLegendre c k` on any compact interval `Icc a b`. -/
theorem memLp_reparamLegendre_Icc (c : ℝ) (k : ℕ) (a b : ℝ) :
    MemLp (reparamLegendre c k) 2 (volume.restrict (Icc a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_reparamLegendre c k).continuousOn
  exact MemLp.of_bound (continuous_reparamLegendre c k).aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hM x hx)

/-- For every cutoff $c > -1$ and dimension $d$, `(fun k : Fin d ↦ reparamLegendre c k.1)` is
orthonormal on $\Omega = [-1, c]$ with respect to Lebesgue measure. -/
theorem isDomainOrthonormal_reparamLegendre {c : ℝ} (hc : -1 < c) (d : ℕ) :
    IsDomainOrthonormal volume (Icc (-1) c) (fun k : Fin d ↦ reparamLegendre c k.1) := by
  have hc1 : 0 < c + 1 := by linarith
  have ha_ne : (2 / (c + 1) : ℝ) ≠ 0 := div_ne_zero two_ne_zero hc1.ne'
  have dinner (i j : Fin d) :
      domainInner volume (Icc (-1) c) (reparamLegendre c i.1) (reparamLegendre c j.1) =
        if i.1 = j.1 then 1 else 0 := by
    rw [domainInner_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc.le]
    set s₁ := Real.sqrt ((2 * (i.1 : ℝ) + 1) / (c + 1))
    set s₂ := Real.sqrt ((2 * (j.1 : ℝ) + 1) / (c + 1))
    have hfun : (fun t : ℝ ↦ reparamLegendre c i.1 t * reparamLegendre c j.1 t) =
        fun t ↦ (s₁ * s₂) * ((Polynomial.legendre i.1).eval
          ((2 / (c + 1)) * t + (1 - c) / (c + 1)) *
          (Polynomial.legendre j.1).eval ((2 / (c + 1)) * t + (1 - c) / (c + 1))) := by
      ext t
      simp only [reparamLegendre_def, s₁, s₂]
      have harg : (2 * t - (c - 1)) / (c + 1) = (2 / (c + 1)) * t + (1 - c) / (c + 1) := by
        field_simp [hc1.ne']
        ring
      rw [harg]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := c)
      (fun u ↦ (Polynomial.legendre i.1).eval u * (Polynomial.legendre j.1).eval u)
      ha_ne ((1 - c) / (c + 1))
    have hend1 : (2 / (c + 1)) * (-1 : ℝ) + (1 - c) / (c + 1) = -1 := by
      field_simp [hc1.ne']
      ring
    have hend2 : (2 / (c + 1)) * c + (1 - c) / (c + 1) = 1 := by
      field_simp [hc1.ne']
      ring
    rw [hend1, hend2, smul_eq_mul] at hcomp
    rw [hcomp, Polynomial.integral_legendre_mul_legendre]
    split_ifs with hij
    · rw [hij]
      have h2j : (0 : ℝ) < 2 * (j.1 : ℝ) + 1 := by positivity
      have hs_sq : s₂ * s₂ = (2 * (j.1 : ℝ) + 1) / (c + 1) :=
        Real.mul_self_sqrt (div_nonneg h2j.le hc1.le)
      have hs_eq : s₁ = s₂ := by simp [s₁, s₂, hij]
      rw [hs_eq, ← mul_assoc, hs_sq]
      field_simp [hc1.ne', h2j.ne']
    · simp
  refine (isDomainOrthonormal_iff volume (Icc (-1) c)).mpr
    ⟨fun i ↦ by rw [dinner i i, ite_eq_left rfl],
      (isDomainOrthogonal_iff volume (Icc (-1) c)).mpr fun i j hij ↦ ?_⟩
  have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  rw [dinner i j, ite_eq_right hval]

/-- Every function in the span of `reparamLegendre c` is given globally by evaluating a polynomial
in `ℝ[X]`. -/
theorem exists_polynomial_of_mem_span_reparamLegendre (c : ℝ) {d : ℕ} {u : ℝ → ℝ}
    (hu : u ∈ Submodule.span ℝ (Set.range (fun k : Fin d ↦ reparamLegendre c k.1))) :
    ∃ p : ℝ[X], u = fun t ↦ p.eval t := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact ⟨reparamLegendrePoly c k.1, funext fun t ↦ (eval_reparamLegendrePoly c k.1 t).symm⟩
  | zero =>
      exact ⟨0, by ext t; simp⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
      obtain ⟨p₁, rfl⟩ := ih₁
      obtain ⟨p₂, rfl⟩ := ih₂
      exact ⟨p₁ + p₂, by ext t; simp⟩
  | smul r f _ ih =>
      obtain ⟨p, rfl⟩ := ih
      exact ⟨Polynomial.C r * p, by ext t; simp⟩

/-- Strict positive definiteness of `domainNorm volume (Icc a b)` ($a < b$) on the finite-degree
reparameterized Legendre polynomial space `Submodule.span ℝ (Set.range (reparamLegendre c ·))`. -/
theorem domainNorm_posDef_reparamLegendre (c : ℝ) {a b : ℝ} (hab : a < b) (d : ℕ) :
    ∀ u ∈ Submodule.span ℝ (Set.range (fun k : Fin d ↦ reparamLegendre c k.1)),
      domainNorm volume (Icc a b) u = 0 → u = 0 := by
  intro u hu hnorm
  obtain ⟨p, rfl⟩ := exists_polynomial_of_mem_span_reparamLegendre c hu
  have hsq : ∫ t in Icc a b, (p.eval t) ^ 2 = 0 := by
    rw [← domainSqNorm_def, ← sq_domainNorm, hnorm, zero_pow two_ne_zero]
  have hint : IntegrableOn (fun t : ℝ ↦ (p.eval t) ^ 2) (Icc a b) volume :=
    (p.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), (p.eval t) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint).mp hsq
  by_cases hp : p = 0
  · subst hp
    ext t
    simp
  exfalso
  have hfin : {t : ℝ | p.eval t = 0}.Finite := by
    have hsub : {t : ℝ | p.eval t = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
      intro t ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
      exact ht
    exact (Finset.finite_toSet _).subset hsub
  have hnull_roots : volume {t : ℝ | p.eval t = 0} = 0 := hfin.measure_zero volume
  have hnull_diff : volume (Icc a b \ {t : ℝ | p.eval t = 0}) = 0 := by
    have hae' : ∀ᵐ t ∂volume.restrict (Icc a b), p.eval t = 0 :=
      hae.mono fun t ht ↦ sq_eq_zero_iff.mp ht
    rw [ae_restrict_iff' measurableSet_Icc] at hae'
    have hnot : ∀ᵐ t ∂volume, t ∉ Icc a b \ {t : ℝ | p.eval t = 0} :=
      hae'.mono fun t ht hmem ↦ hmem.2 (ht hmem.1)
    exact measure_mono_null (fun t ht ↦ not_not.mpr ht) (ae_iff.mp hnot)
  have hvol_pos : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hvol_le : volume (Icc a b) ≤
      volume (Icc a b \ {t : ℝ | p.eval t = 0}) + volume {t : ℝ | p.eval t = 0} :=
    measure_mono (fun t ht ↦ if h : p.eval t = 0 then Or.inr h else Or.inl ⟨ht, h⟩)
      |>.trans (measure_union_le _ _)
  rw [hnull_diff, hnull_roots, add_zero] at hvol_le
  exact not_lt_of_ge hvol_le hvol_pos

end ReparamLegendre

/-! ### 2. Explicit Spectral vs. Classical and Inner-Domain Condition Benchmarks (Section 4.2) -/

section ConditionBenchmarks

private lemma setIntegral_Icc_poly2 {a b : ℝ} (hab : a ≤ b) (c₀ c₁ c₂ : ℝ) :
    (∫ x in Icc a b, (c₀ + c₁ * x + c₂ * x ^ 2)) =
      c₀ * (b - a) + c₁ * ((b ^ 2 - a ^ 2) / 2) + c₂ * ((b ^ 3 - a ^ 3) / 3) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hi₀ : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b := intervalIntegrable_const
  have hi₁ : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hi₂ : IntervalIntegrable (fun x : ℝ ↦ c₂ * x ^ 2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add (hi₀.add hi₁) hi₂, intervalIntegral.integral_add hi₀ hi₁,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) c₀,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

/-- Closed-form $\Xi$-Gram matrix $\tilde{G} = \begin{pmatrix} 1 & 2\sqrt{3} \\ 2\sqrt{3} & 13
\end{pmatrix}$ of the $[-1, 0]$-orthonormal Legendre basis on $\Xi = [0, 1]$ ($c = 0, d = 2$). -/
theorem gramMatrix_reparamLegendre_zero_two :
    let φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 0 k.1
    gramMatrix volume (Icc 0 1) φ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 2 * Real.sqrt 3)
        else (if j = 0 then 2 * Real.sqrt 3 else 13) := by
  dsimp only
  set φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 0 k.1
  have hφ0 : ∀ t, φ 0 t = 1 := fun t ↦ by simp [φ, reparamLegendre_def]
  have hφ1 : ∀ t, φ 1 t = Real.sqrt 3 * (2 * t + 1) := fun t ↦ by
    simp only [φ, Fin.val_one, reparamLegendre_def, Nat.cast_one, legendre_one, eval_X]
    norm_num
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  rw [gramMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte]
    rw [domainInner_def]
    have hfun : (fun t : ℝ ↦ φ 0 t * φ 0 t) = fun t ↦ (1 : ℝ) + 0 * t + 0 * t ^ 2 := by
      ext t; rw [hφ0]; ring
    rw [hfun, setIntegral_Icc_poly2 zero_le_one]; norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h10]
    rw [domainInner_def]
    have hfun : (fun t : ℝ ↦ φ 0 t * φ 1 t) =
        fun t ↦ Real.sqrt 3 + (2 * Real.sqrt 3) * t + 0 * t ^ 2 := by
      ext t; rw [hφ0, hφ1]; ring
    rw [hfun, setIntegral_Icc_poly2 zero_le_one]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, h10]
    rw [domainInner_def]
    have hfun : (fun t : ℝ ↦ φ 1 t * φ 0 t) =
        fun t ↦ Real.sqrt 3 + (2 * Real.sqrt 3) * t + 0 * t ^ 2 := by
      ext t; rw [hφ0, hφ1]; ring
    rw [hfun, setIntegral_Icc_poly2 zero_le_one]; ring
  · simp only [Fin.mk_one, ↓reduceIte, h10]
    rw [domainInner_def]
    have hfun : (fun t : ℝ ↦ φ 1 t * φ 1 t) =
        fun t ↦ (3 : ℝ) + 12 * t + 12 * t ^ 2 := by
      ext t
      rw [hφ1]
      calc Real.sqrt 3 * (2 * t + 1) * (Real.sqrt 3 * (2 * t + 1))
          = (Real.sqrt 3 * Real.sqrt 3) * (2 * t + 1) ^ 2 := by ring
        _ = (3 : ℝ) + 12 * t + 12 * t ^ 2 := by
            rw [Real.mul_self_sqrt (by norm_num)]; ring
    rw [hfun, setIntegral_Icc_poly2 zero_le_one]; norm_num

/-- Strict dominance $\kappa_{\mathrm{spec}} \le 14 < 26 = \kappa$ between the spectral and
classical extrapolation condition numbers on the Legendre benchmark $\Omega = [-1, 0]$,
$\Xi = [0, 1]$, $d = 2$. -/
theorem spectralKappa_lt_classicalKappa_reparamLegendre_zero_two :
    let φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 0 k.1
    spectralKappa volume (Icc 0 1) φ ≤ 14 ∧
      classicalKappa volume (Icc (-1) 0) (Icc 0 1) φ = 26 ∧
      spectralKappa volume (Icc 0 1) φ < classicalKappa volume (Icc (-1) 0) (Icc 0 1) φ := by
  dsimp only
  set φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 0 k.1
  have hmemΞ : ∀ k, MemLp (φ k) 2 (volume.restrict (Icc 0 1)) :=
    fun k ↦ memLp_reparamLegendre_Icc 0 k.1 0 1
  have horth : IsDomainOrthonormal volume (Icc (-1) 0) φ :=
    isDomainOrthonormal_reparamLegendre (by norm_num) 2
  have hG := gramMatrix_reparamLegendre_zero_two
  have hspec_le : spectralKappa volume (Icc 0 1) φ ≤ 14 := by
    have hpsd := posSemidef_gramMatrix volume (Icc 0 1) hmemΞ
    have htr_le := hpsd.eigenvalues₀_zero_le_trace
    have htr : (gramMatrix volume (Icc 0 1) φ).trace = 14 := by
      rw [Matrix.trace, Fin.sum_univ_two, hG]
      norm_num
    simpa [spectralKappa_def, htr] using htr_le
  have hM : maxDomainNormSq volume (Icc 0 1) φ = 13 := by
    have h0 : domainSqNorm volume (Icc 0 1) (φ 0) = 1 := by
      rw [domainSqNorm_eq_domainInner_self, ← gramMatrix_apply, hG]; simp
    have h1 : domainSqNorm volume (Icc 0 1) (φ 1) = 13 := by
      rw [domainSqNorm_eq_domainInner_self, ← gramMatrix_apply, hG]; simp
    apply le_antisymm
    · rw [maxDomainNormSq_def, Finset.sup'_le_iff]
      intro k _; fin_cases k <;> simp [h0, h1]
    · simpa [h1] using domainSqNorm_le_maxDomainNormSq volume (Icc 0 1) φ 1
  have hm : minDomainNormSq volume (Icc (-1) 0) φ = 1 := by
    apply le_antisymm
    · simpa [horth.domainSqNorm_eq_one 0] using
        minDomainNormSq_le_domainSqNorm volume (Icc (-1) 0) φ 0
    · rw [minDomainNormSq_def, Finset.le_inf'_iff]
      intro k _; rw [horth.domainSqNorm_eq_one k]
  have hclass : classicalKappa volume (Icc (-1) 0) (Icc 0 1) φ = 26 := by
    rw [classicalKappa_def, hM, hm]; norm_num
  exact ⟨hspec_le, hclass, by linarith⟩

/-- Inner-domain Legendre benchmark at cutoff $c = 4 / 5$, $d = 2$ ($\Omega = [-1, 4 / 5]$,
$\Xi = [4 / 5, 1]$, $A = [-1, 1]$): the $L^2([-1, 1])$-orthonormal Legendre basis satisfies the
strict inner-domain condition $\hat{M}_\Xi = 61 / 250 < 1 / 2$ with condition ratio
$\kappa_r = 61 / 64 < 1$, yielding
$\mathcal{E}_\Xi(f, g) \le \sqrt{61 / 64}\,\mathcal{E}_\Omega(f, g)$ for all degree-$\le 1$
polynomials. -/
theorem innerKappa_legendre_cutoff_four_fifths :
    let Ω : Set ℝ := Icc (-1) (4 / 5)
    let Ξ : Set ℝ := Icc (4 / 5) 1
    let φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 1 k.1
    IsDomainOrthonormal volume (Ω ∪ Ξ) φ ∧
      maxDomainNormSq volume Ξ φ = 61 / 250 ∧
      maxDomainNormSq volume Ξ φ < 1 / (2 : ℝ) ∧
      innerKappa 2 (maxDomainNormSq volume Ξ φ) = 61 / 64 ∧
      (∀ f ∈ Submodule.span ℝ (Set.range φ), ∀ g ∈ Submodule.span ℝ (Set.range φ),
        domainRootError volume Ξ f g ≤ Real.sqrt (61 / 64) * domainRootError volume Ω f g) := by
  dsimp only
  set Ω : Set ℝ := Icc (-1) (4 / 5)
  set Ξ : Set ℝ := Icc (4 / 5) 1
  set φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 1 k.1
  have hunion : Ω ∪ Ξ = Icc (-1) 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have horth : IsDomainOrthonormal volume (Ω ∪ Ξ) φ := by
    rw [hunion]
    exact isDomainOrthonormal_reparamLegendre (by norm_num) 2
  have hmemA : ∀ k, MemLp (φ k) 2 (volume.restrict (Ω ∪ Ξ)) := by
    rw [hunion]
    exact fun k ↦ memLp_reparamLegendre_Icc 1 k.1 (-1) 1
  have hφ0 : ∀ t, φ 0 t = 1 / Real.sqrt 2 := fun t ↦ by
    simp only [φ, Fin.val_zero, reparamLegendre_def, Nat.cast_zero, legendre_zero, eval_one,
      mul_one]
    norm_num
  have hφ1 : ∀ t, φ 1 t = Real.sqrt (3 / 2) * t := fun t ↦ by
    simp only [φ, Fin.val_one, reparamLegendre_def, Nat.cast_one, legendre_one, eval_X]
    congr 1 <;> linarith
  have hsq0 : domainSqNorm volume Ξ (φ 0) = 1 / 10 := by
    rw [domainSqNorm_def]
    have hfun : (fun t : ℝ ↦ φ 0 t ^ 2) = fun t ↦ (1 / 2 : ℝ) + 0 * t + 0 * t ^ 2 := by
      ext t; rw [hφ0, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hfun, setIntegral_Icc_poly2 (by norm_num)]; norm_num
  have hsq1 : domainSqNorm volume Ξ (φ 1) = 61 / 250 := by
    rw [domainSqNorm_def]
    have hfun : (fun t : ℝ ↦ φ 1 t ^ 2) = fun t ↦ (0 : ℝ) + 0 * t + (3 / 2) * t ^ 2 := by
      ext t; rw [hφ1, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hfun, setIntegral_Icc_poly2 (by norm_num)]; norm_num
  have hM : maxDomainNormSq volume Ξ φ = 61 / 250 := by
    apply le_antisymm
    · rw [maxDomainNormSq_def, Finset.sup'_le_iff]
      intro k _
      fin_cases k
      · simp [hsq0]; norm_num
      · simp [hsq1]
    · simpa [hsq1] using domainSqNorm_le_maxDomainNormSq volume Ξ φ 1
  have hM_lt : maxDomainNormSq volume Ξ φ < 1 / (2 : ℝ) := by rw [hM]; norm_num
  have hkr : innerKappa 2 (maxDomainNormSq volume Ξ φ) = 61 / 64 := by
    rw [innerKappa_def, hM]; norm_num
  refine ⟨horth, hM, hM_lt, hkr, fun f hf g hg ↦ ?_⟩
  have hbound := domainRootError_le_sqrt_innerKappa_mul volume Ω Ξ hmemA horth hM_lt hf hg
  rwa [hkr] at hbound

end ConditionBenchmarks

/-! ### 3. Range-Envelope ($L^\infty$-to-$L^2$) Anchor Certificates and $S^2$ Specialization -/

section RangeAnchor

/-- Range-midpoint $L^\infty$-to-$L^2$ anchor certification: on any domain $\Xi$ of finite measure
(`μ Ξ ≠ ⊤`), if $m \le f(x) \le M$ ($m \le M$) for all $x \in \Xi$, then the constant midpoint
anchor $a_0(x) = (m + M) / 2$ satisfies
$\mathcal{E}_\Xi(f, a_0) \le \sqrt{\mu(\Xi)} \cdot \frac{M - m}{2}$. -/
theorem domainRootError_midpoint_le_of_mem_Icc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Ξ : Set X} (hΞ_meas : MeasurableSet Ξ) (hΞ_fin : μ Ξ ≠ ⊤)
    {f : X → ℝ} (hf : MemLp f 2 (μ.restrict Ξ)) {m M : ℝ} (hmM : m ≤ M)
    (hbound : ∀ x ∈ Ξ, f x ∈ Icc m M) :
    domainRootError μ Ξ f (fun _ ↦ (m + M) / 2) ≤
      Real.sqrt (μ.real Ξ) * ((M - m) / 2) := by
  have hfin : IsFiniteMeasure (μ.restrict Ξ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΞ_fin.lt_top⟩
  have ha₀ : MemLp (fun _ : X ↦ (m + M) / 2) 2 (μ.restrict Ξ) := memLp_const _
  have hint : IntegrableOn (fun x ↦ (f x - (m + M) / 2) ^ 2) Ξ μ := (hf.sub ha₀).integrable_sq
  have hconst_int : IntegrableOn (fun _ : X ↦ ((M - m) / 2) ^ 2) Ξ μ := integrableOn_const hΞ_fin
  have hpt : ∀ᵐ x ∂μ.restrict Ξ, (f x - (m + M) / 2) ^ 2 ≤ ((M - m) / 2) ^ 2 := by
    filter_upwards [ae_restrict_mem hΞ_meas] with x hx
    obtain ⟨hlo, hhi⟩ := hbound x hx
    nlinarith
  have hsq : domainSqError μ Ξ f (fun _ ↦ (m + M) / 2) ≤
      (Real.sqrt (μ.real Ξ) * ((M - m) / 2)) ^ 2 := by
    calc domainSqError μ Ξ f (fun _ ↦ (m + M) / 2)
        = ∫ x in Ξ, (f x - (m + M) / 2) ^ 2 ∂μ := domainSqError_def μ Ξ _ _
      _ ≤ ∫ _x in Ξ, ((M - m) / 2) ^ 2 ∂μ := integral_mono_ae hint hconst_int hpt
      _ = μ.real Ξ * ((M - m) / 2) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ = (Real.sqrt (μ.real Ξ) * ((M - m) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  rw [← sqrt_domainSqError]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))

/-- Every continuous real-valued function on $S^2$ is square-integrable with respect to
`(uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).restrict Ξ`. -/
theorem memLp_uniformSphereMeasure_of_continuous
    (Ξ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hf_cont : Continuous f) :
    MemLp f 2 ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).restrict Ξ) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  exact MemLp.of_bound hf_cont.aestronglyMeasurable B (.of_forall fun x ↦ hB x (mem_univ x))

/-- Spherical range-midpoint anchor certificate on $S^2 \subset \mathbb{R}^3$: for any continuous
field $f : S^2 \to \mathbb{R}$ (in particular any finite spherical-harmonic expansion) bounded by
$m \le f(x) \le M$ ($m < M$) on a measurable cap/region $\Xi \subseteq S^2$ with positive
normalized surface measure, $a_0 = (m + M) / 2$ defines a certified `IsAnchor` in
`Lp ℝ 2 ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).restrict Ξ)`. -/
theorem sphere_midpoint_anchor_certificate
    {Ξ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hΞ : MeasurableSet Ξ)
    (hΞ_pos : 0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Ξ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hf_cont : Continuous f)
    {m M : ℝ} (hmM : m < M) (hbound : ∀ x ∈ Ξ, f x ∈ Icc m M) :
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    let hf : MemLp f 2 (σ.restrict Ξ) := memLp_uniformSphereMeasure_of_continuous Ξ hf_cont
    let ha₀ : MemLp (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (m + M) / 2)
        2 (σ.restrict Ξ) := memLp_const _
    let δ : ℝ := Real.sqrt (σ.real Ξ) * ((M - m) / 2)
    IsAnchor (hf.toLp f) (ha₀.toLp _) δ := by
  dsimp only
  set σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  have hf : MemLp f 2 (σ.restrict Ξ) := memLp_uniformSphereMeasure_of_continuous Ξ hf_cont
  let ha₀ : MemLp (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (m + M) / 2)
      2 (σ.restrict Ξ) := memLp_const _
  set δ : ℝ := Real.sqrt (σ.real Ξ) * ((M - m) / 2)
  have hδ_pos : 0 < δ := mul_pos (Real.sqrt_pos.mpr hΞ_pos) (by linarith)
  refine isAnchor_iff.mpr ⟨hδ_pos, ?_⟩
  rw [← rootError_def, ← domainRootError_eq_lp_rootError σ Ξ hf ha₀]
  exact domainRootError_midpoint_le_of_mem_Icc σ hΞ (measure_ne_top σ Ξ) hf hmM.le hbound

/-- Dimension $2\ell + 1$ of the degree-$\ell$ spherical harmonic subspace on
$S^2 \subset \mathbb{R}^3$. -/
theorem finrank_sphericalHarmonicSubmodule_fin_three (ℓ : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) = 2 * ℓ + 1 := by
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule]
  rcases ℓ with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by decide)]
    simp only [Fintype.card_fin, Nat.multichoose_eq]
    decide
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by decide)]
    simp only [Fintype.card_fin, Nat.multichoose_eq]
    decide
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two]
    simp only [Fintype.card_fin, Nat.multichoose_eq]
    rw [show 3 + (e + 2) - 1 = e + 4 by omega, show 3 + e - 1 = e + 2 by omega]
    have h1 : (e + 4).choose (e + 2) = (e + 4) * (e + 3) / 2 := by
      conv_lhs =>
        rw [show e + 2 = e + 4 - 2 by omega, Nat.choose_symm (by omega : 2 ≤ e + 4),
          Nat.choose_two_right]
      rfl
    have h2 : (e + 2).choose e = (e + 2) * (e + 1) / 2 := by
      have hsymm : (e + 2).choose e = (e + 2).choose 2 := by
        simpa [show e + 2 - 2 = e by omega] using Nat.choose_symm (by omega : 2 ≤ e + 2)
      rw [hsymm, Nat.choose_two_right]
      rfl
    rw [h1, h2, show (e + 4) * (e + 3) = (e + 2) * (e + 1) + (2 * (e + 2) + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ zero_lt_two]
    omega

/-- Total spherical harmonic basis count $\sum_{\ell=0}^L (2\ell + 1) = (L + 1)^2$ on
$S^2 \subset \mathbb{R}^3$ (yielding $9$ modes for quadratic harmonics $L = 2$ in Section 4.2
and $16$ modes up to degree $L = 3$ in Section 4.3.1). -/
theorem sum_finrank_sphericalHarmonicSubmodule_fin_three (L : ℕ) :
    (∑ ℓ ∈ Finset.range (L + 1),
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ)) = (L + 1) ^ 2 := by
  simp_rw [finrank_sphericalHarmonicSubmodule_fin_three]
  exact SphericalHarmonic.sum_two_mul_add_one_eq_sq L

/-- Orthonormality of the $9$-element real quadratic spherical harmonic basis on $S^2$
(`SphericalHarmonic.normalizedRealBasisN2`, Section 4.2). -/
theorem quadraticRealSphericalHarmonics_orthonormal (i j : Fin 9) :
    SphericalHarmonic.sphericalInnerReal
      (SphericalHarmonic.normalizedRealBasisN2 i)
      (SphericalHarmonic.normalizedRealBasisN2 j) = if i = j then 1 else 0 :=
  SphericalHarmonic.sphericalInnerReal_normalizedRealBasisN2 i j

/-- Spherical-harmonic range-midpoint anchor certificate on $S^2 \subset \mathbb{R}^3$
(Section 4.3.1): for any degree cutoff `L : ℕ` (in particular $L = 3$, spanning the $16$
harmonics $0 \le \ell \le 3$) and any finite spherical harmonic expansion
$f \in \bigsqcup_{\ell \le L} \mathcal{Y}_\ell(S^2)$ bounded by $m \le f(x) \le M$ ($m < M$) on a
measurable region $\Xi \subseteq S^2$ with positive uniform surface measure, $a_0 = (m + M) / 2$
defines a certified `IsAnchor` in
`Lp ℝ 2 ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).restrict Ξ)`. -/
theorem sphericalHarmonic_midpoint_anchor_certificate (L : ℕ)
    {Ξ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hΞ : MeasurableSet Ξ)
    (hΞ_pos : 0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Ξ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hf_harm : ∃ Y ∈ ⨆ (ℓ : ℕ) (_ : ℓ ≤ L), MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ,
      (Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) = f)
    {m M : ℝ} (hmM : m < M) (hbound : ∀ x ∈ Ξ, f x ∈ Icc m M) :
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    let hf : MemLp f 2 (σ.restrict Ξ) := memLp_uniformSphereMeasure_of_continuous Ξ <| by
      obtain ⟨Y, -, rfl⟩ := hf_harm
      exact Y.continuous
    let ha₀ : MemLp (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (m + M) / 2)
        2 (σ.restrict Ξ) := memLp_const _
    let δ : ℝ := Real.sqrt (σ.real Ξ) * ((M - m) / 2)
    IsAnchor (hf.toLp f) (ha₀.toLp _) δ := by
  dsimp only
  obtain ⟨Y, -, rfl⟩ := hf_harm
  exact sphere_midpoint_anchor_certificate hΞ hΞ_pos Y.continuous hmM hbound

/-- Degree-$\le 3$ spherical-harmonic expansion midpoint anchor certificate on
$S^2 \subset \mathbb{R}^3$ (Section 4.3.1): any $16$-mode expansion
$f(x) = \sum_{\ell=0}^3 Y_\ell(x)$ with $Y_\ell \in \mathcal{Y}_\ell(S^2)$ bounded by
$m \le f(x) \le M$ ($m < M$) on a measurable region $\Xi \subseteq S^2$ with positive uniform
surface measure certifies the midpoint anchor $a_0 = (m + M) / 2$. -/
theorem degreeThreeSphericalHarmonic_midpoint_anchor_certificate
    {Ξ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hΞ : MeasurableSet Ξ)
    (hΞ_pos : 0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Ξ)
    (Y : ∀ ℓ : Fin 4, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ.1)
    {m M : ℝ} (hmM : m < M)
    (hbound : ∀ x ∈ Ξ, (∑ ℓ : Fin 4, (Y ℓ : C(_, ℝ)) x) ∈ Icc m M) :
    let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    let f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun x ↦ ∑ ℓ : Fin 4, (Y ℓ : C(_, ℝ)) x
    let hf : MemLp f 2 (σ.restrict Ξ) := by
      let Ysum : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
        ∑ ℓ : Fin 4, (Y ℓ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
      have hcoe : (Ysum : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) = f := by
        ext x; simp [Ysum, f]
      exact memLp_uniformSphereMeasure_of_continuous Ξ (hcoe ▸ Ysum.continuous)
    let ha₀ : MemLp (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (m + M) / 2)
        2 (σ.restrict Ξ) := memLp_const _
    let δ : ℝ := Real.sqrt (σ.real Ξ) * ((M - m) / 2)
    IsAnchor (hf.toLp f) (ha₀.toLp _) δ := by
  dsimp only
  let Ysum : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
    ∑ ℓ : Fin 4, (Y ℓ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
  have hmem : Ysum ∈ ⨆ (ℓ : ℕ) (_ : ℓ ≤ 3), MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ :=
    Submodule.sum_mem _ fun ℓ _ ↦
      Submodule.mem_iSup_of_mem ℓ.1
        (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp ℓ.2) (Y ℓ).2)
  have hcoe : (Ysum : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) =
      fun x ↦ ∑ ℓ : Fin 4, (Y ℓ : C(_, ℝ)) x := by
    ext x
    simp [Ysum]
  exact sphericalHarmonic_midpoint_anchor_certificate 3 hΞ hΞ_pos ⟨Ysum, hmem, hcoe⟩ hmM
    (by simpa [hcoe] using hbound)

/-- Non-vacuity witness for `sphericalHarmonic_midpoint_anchor_certificate`: on the open northern
hemisphere $\Xi = \{x \in S^2 : x_0 > 0\}$, the degree-$\le 3$ spherical harmonic
$f(x) = 1 + x_0$ satisfies $f(x) \in [1, 2]$ and certifies the midpoint anchor $a_0 = 3 / 2$. -/
theorem sphericalHarmonic_midpoint_anchor_nonvacuity :
    ∃ (Ξ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ),
      MeasurableSet Ξ ∧
      0 < (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Ξ ∧
      (∃ Y ∈ ⨆ (ℓ : ℕ) (_ : ℓ ≤ 3), MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ,
        (Y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) = f) ∧
      (∀ x ∈ Ξ, f x ∈ Icc (1 : ℝ) 2) ∧
      (∃ (hf : MemLp f 2 ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).restrict Ξ))
          (ha₀ : MemLp (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ((1 + 2 : ℝ) / 2))
            2 ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).restrict Ξ)),
        IsAnchor (hf.toLp f) (ha₀.toLp _)
          (Real.sqrt ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real Ξ) *
            ((2 - 1 : ℝ) / 2))) := by
  let _ := MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure (σ := Fin 3)
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  let Ξ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {x | (0 : ℝ) < (x : EuclideanSpace ℝ (Fin 3)) 0}
  have hcoord : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 3)) 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
  have hΞ_open : IsOpen Ξ := isOpen_lt continuous_const hcoord
  have hΞ_meas : MeasurableSet Ξ := hΞ_open.measurableSet
  have hΞ_ne : Ξ.Nonempty := by
    refine ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · simp
    · simp [Ξ]
  have hΞ_pos : 0 < σ.real Ξ :=
    ENNReal.toReal_pos (hΞ_open.measure_pos σ hΞ_ne).ne' (measure_ne_top σ Ξ)
  let Y₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
    MvPolynomial.sphereEval (1 : MvPolynomial (Fin 3) ℝ)
  let Y₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) :=
    MvPolynomial.sphereEval (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)
  have hY₀ : Y₀ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 0 :=
    MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero
  have hY₁ : Y₁ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 := by
    refine MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule ?_
    rw [MvPolynomial.harmonicSubmodule_eq_of_le_one le_rfl]
    exact MvPolynomial.isHomogeneous_X ℝ 0
  let Y : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) := Y₀ + Y₁
  have hY_mem : Y ∈ ⨆ (ℓ : ℕ) (_ : ℓ ≤ 3), MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ :=
    Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide) hY₀))
      (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) hY₁))
  have hY_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      Y x = 1 + (x : EuclideanSpace ℝ (Fin 3)) 0 := by
    simp [Y, Y₀, Y₁, MvPolynomial.sphereEval_apply]
  have hbound : ∀ x ∈ Ξ, Y x ∈ Icc (1 : ℝ) 2 := by
    intro x hx
    rw [hY_apply x, mem_Icc]
    have hx_le : (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 := by
      have h1 := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 3)) 0
      rw [norm_eq_of_mem_sphere x, Real.norm_eq_abs] at h1
      exact (abs_le.mp h1).2
    have hx_pos : (0 : ℝ) < (x : EuclideanSpace ℝ (Fin 3)) 0 := hx
    exact ⟨by linarith, by linarith⟩
  have hcert := sphericalHarmonic_midpoint_anchor_certificate 3 hΞ_meas hΞ_pos
    ⟨Y, hY_mem, rfl⟩ (by norm_num : (1 : ℝ) < 2) hbound
  exact ⟨Ξ, Y, hΞ_meas, hΞ_pos, ⟨Y, hY_mem, rfl⟩, hbound, ⟨_, _, hcert⟩⟩

end RangeAnchor

/-! ### 4. Two-Dimensional Dirichlet Poisson Sine Eigenmodes on $[0, 1]^2$ (Section 4.3.2) -/

section PoissonEigenmodes

/-- Two-dimensional Dirichlet sine eigenmode
$\phi_{k_x, k_y}(x, y) = \sin(\pi k_x x)\sin(\pi k_y y)$ on $D = [0, 1]^2$. -/
def dirichletSineMode (kx ky : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * (kx : ℝ) * p.1) * Real.sin (Real.pi * (ky : ℝ) * p.2)

/-- Definitional expansion of `Papers.arxiv_2603_09937.dirichletSineMode`. -/
theorem dirichletSineMode_def (kx ky : ℕ) (p : ℝ × ℝ) :
    dirichletSineMode kx ky p =
      Real.sin (Real.pi * (kx : ℝ) * p.1) * Real.sin (Real.pi * (ky : ℝ) * p.2) := by rfl

/-- Homogeneous Dirichlet boundary condition: `dirichletSineMode kx ky (x, y) = 0` whenever
$x \in \{0, 1\}$ or $y \in \{0, 1\}$. -/
theorem dirichletSineMode_eq_zero_of_mem_boundary (kx ky : ℕ) {x y : ℝ}
    (hb : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    dirichletSineMode kx ky (x, y) = 0 := by
  rw [dirichletSineMode_def]
  rcases hb with rfl | rfl | rfl | rfl
  · simp
  · simp only [mul_one, mul_comm Real.pi (kx : ℝ), Real.sin_nat_mul_pi, zero_mul]
  · simp
  · simp only [mul_one, mul_comm Real.pi (ky : ℝ), Real.sin_nat_mul_pi, mul_zero]

private lemma deriv_twice_sin_linear (a y : ℝ) :
    Differentiable ℝ (fun x ↦ Real.sin (a * x)) ∧
      Differentiable ℝ (fun x ↦ deriv (fun x' ↦ Real.sin (a * x')) x) ∧
      deriv (fun x ↦ deriv (fun x' ↦ Real.sin (a * x')) x) y = -(a ^ 2) * Real.sin (a * y) := by
  have hlin : ∀ x, HasDerivAt (fun x' : ℝ ↦ a * x') a x :=
    fun x ↦ by simpa using (hasDerivAt_id x).const_mul a
  have hd1 : ∀ x, HasDerivAt (fun x' : ℝ ↦ Real.sin (a * x')) (a * Real.cos (a * x)) x := fun x ↦
    ((Real.hasDerivAt_sin (a * x)).scomp x (hlin x)).congr_deriv (by simp)
  have hfun1 : (fun x ↦ deriv (fun x' ↦ Real.sin (a * x')) x) =
      fun x ↦ a * Real.cos (a * x) := funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x, HasDerivAt (fun x' : ℝ ↦ a * Real.cos (a * x'))
      (-(a ^ 2) * Real.sin (a * x)) x := fun x ↦ by
    have hc := ((Real.hasDerivAt_cos (a * x)).scomp x (hlin x)).const_mul a
    exact hc.congr_deriv (by simp; ring)
  refine ⟨fun x ↦ (hd1 x).differentiableAt, ?_, ?_⟩
  · rw [hfun1]; exact fun x ↦ (hd2 x).differentiableAt
  · rw [hfun1, (hd2 y).deriv]

/-- Pointwise Dirichlet Poisson eigenvalue identity $-\Delta f = s$ for any finite modal expansion
$f(x, y) = \sum_{m \in T} c_m \phi_{k_x(m), k_y(m)}(x, y)$ with source coefficients
$c^{(s)}_m = \pi^2 (k_x(m)^2 + k_y(m)^2) c_m$. -/
theorem neg_laplacian_sum_dirichletSineMode {ι : Type*} (T : Finset ι) (kx ky : ι → ℕ)
    (c : ι → ℝ) (x y : ℝ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ ∑ m ∈ T, c m * dirichletSineMode (kx m) (ky m) p
    let s : ℝ × ℝ → ℝ := fun p ↦
      ∑ m ∈ T, Real.pi ^ 2 * ((kx m : ℝ) ^ 2 + (ky m : ℝ) ^ 2) * c m *
        dirichletSineMode (kx m) (ky m) p
    (-(deriv (fun x' ↦ deriv (fun x'' ↦ f (x'', y)) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ f (x, y'')) y') y) = s (x, y)) ∧
      ((x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) → f (x, y) = 0) := by
  classical
  dsimp only
  refine ⟨?_, fun hb ↦ Finset.sum_eq_zero fun m _ ↦ by
    rw [dirichletSineMode_eq_zero_of_mem_boundary (kx m) (ky m) hb, mul_zero]⟩
  induction T using Finset.induction with
  | empty =>
      simp
  | @insert m₀ S hm₀ ih =>
      set ax : ℝ := Real.pi * (kx m₀ : ℝ)
      set ay : ℝ := Real.pi * (ky m₀ : ℝ)
      set g₀x : ℝ → ℝ := fun x' ↦ c m₀ * Real.sin (ay * y) * Real.sin (ax * x')
      set gSx : ℝ → ℝ := fun x' ↦ ∑ m ∈ S, c m * dirichletSineMode (kx m) (ky m) (x', y)
      set g₀y : ℝ → ℝ := fun y' ↦ c m₀ * Real.sin (ax * x) * Real.sin (ay * y')
      set gSy : ℝ → ℝ := fun y' ↦ ∑ m ∈ S, c m * dirichletSineMode (kx m) (ky m) (x, y')
      obtain ⟨hsin_ax1, hsin_ax2, hsin_ax_d2⟩ := deriv_twice_sin_linear ax x
      obtain ⟨hsin_ay1, hsin_ay2, hsin_ay_d2⟩ := deriv_twice_sin_linear ay y
      have hg₀x_d1 : Differentiable ℝ g₀x := hsin_ax1.const_mul _
      have hgSx_d1 : Differentiable ℝ gSx := by
        refine Differentiable.fun_sum fun m _ ↦ ?_
        have heq : (fun x' ↦ c m * dirichletSineMode (kx m) (ky m) (x', y)) =
            fun x' ↦ (c m * Real.sin (Real.pi * (ky m : ℝ) * y)) *
              Real.sin ((Real.pi * (kx m : ℝ)) * x') := by
          ext x'; simp [dirichletSineMode_def]; ring
        rw [heq]
        exact (deriv_twice_sin_linear (Real.pi * (kx m : ℝ)) x).1.const_mul _
      have hfx_eq : (fun x'' ↦ ∑ m ∈ insert m₀ S,
          c m * dirichletSineMode (kx m) (ky m) (x'', y)) = fun x'' ↦ g₀x x'' + gSx x'' := by
        ext x''
        rw [Finset.sum_insert hm₀]
        simp only [g₀x, gSx, dirichletSineMode_def, ax, ay]
        ring
      have hfx_d1 : (fun x' ↦ deriv (fun x'' ↦ g₀x x'' + gSx x'') x') =
          fun x' ↦ deriv g₀x x' + deriv gSx x' :=
        funext fun x' ↦ deriv_fun_add (hg₀x_d1 x') (hgSx_d1 x')
      have hg₀x_d2_eq : deriv (fun x' ↦ deriv g₀x x') x =
          c m₀ * Real.sin (ay * y) * (-(ax ^ 2) * Real.sin (ax * x)) := by
        have hd1_eq : (fun x' ↦ deriv g₀x x') =
            fun x' ↦ (c m₀ * Real.sin (ay * y)) *
              deriv (fun x'' ↦ Real.sin (ax * x'')) x' :=
          funext fun x' ↦ deriv_const_mul _ (hsin_ax1 x')
        rw [hd1_eq, deriv_const_mul _ (hsin_ax2 x), hsin_ax_d2]
      have hg₀x_diff2 : DifferentiableAt ℝ (fun x' ↦ deriv g₀x x') x := by
        have hd1_eq : (fun x' ↦ deriv g₀x x') =
            fun x' ↦ (c m₀ * Real.sin (ay * y)) *
              deriv (fun x'' ↦ Real.sin (ax * x'')) x' :=
          funext fun x' ↦ deriv_const_mul _ (hsin_ax1 x')
        rw [hd1_eq]
        exact (hsin_ax2 x).const_mul _
      have hgSx_diff2 : DifferentiableAt ℝ (fun x' ↦ deriv gSx x') x := by
        have hd1_sum : (fun x' ↦ deriv gSx x') =
            fun x' ↦ ∑ m ∈ S, (c m * Real.sin (Real.pi * (ky m : ℝ) * y)) *
              deriv (fun x'' ↦ Real.sin ((Real.pi * (kx m : ℝ)) * x'')) x' := by
          ext x'
          dsimp [gSx]
          have hterm_diff : ∀ m ∈ S, DifferentiableAt ℝ
              (fun x'' ↦ c m * dirichletSineMode (kx m) (ky m) (x'', y)) x' := fun m _ ↦ by
            have heq : (fun x'' ↦ c m * dirichletSineMode (kx m) (ky m) (x'', y)) =
                fun x'' ↦ (c m * Real.sin (Real.pi * (ky m : ℝ) * y)) *
                  Real.sin ((Real.pi * (kx m : ℝ)) * x'') := by
              ext x''; simp [dirichletSineMode_def]; ring
            rw [heq]
            exact ((deriv_twice_sin_linear (Real.pi * (kx m : ℝ)) x').1 x').const_mul _
          rw [deriv_fun_sum hterm_diff]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have heq : (fun x'' ↦ c m * dirichletSineMode (kx m) (ky m) (x'', y)) =
              fun x'' ↦ (c m * Real.sin (Real.pi * (ky m : ℝ) * y)) *
                Real.sin ((Real.pi * (kx m : ℝ)) * x'') := by
            ext x''; simp [dirichletSineMode_def]; ring
          rw [heq, deriv_const_mul _ ((deriv_twice_sin_linear _ x').1 x')]
        rw [hd1_sum]
        exact DifferentiableAt.fun_sum fun m _ ↦
          ((deriv_twice_sin_linear (Real.pi * (kx m : ℝ)) x).2.1 x).const_mul _
      have hg₀y_d1 : Differentiable ℝ g₀y := hsin_ay1.const_mul _
      have hgSy_d1 : Differentiable ℝ gSy := by
        refine Differentiable.fun_sum fun m _ ↦ ?_
        have heq : (fun y' ↦ c m * dirichletSineMode (kx m) (ky m) (x, y')) =
            fun y' ↦ (c m * Real.sin (Real.pi * (kx m : ℝ) * x)) *
              Real.sin ((Real.pi * (ky m : ℝ)) * y') := by
          ext y'; simp [dirichletSineMode_def]; ring
        rw [heq]
        exact (deriv_twice_sin_linear (Real.pi * (ky m : ℝ)) y).1.const_mul _
      have hfy_eq : (fun y'' ↦ ∑ m ∈ insert m₀ S,
          c m * dirichletSineMode (kx m) (ky m) (x, y'')) = fun y'' ↦ g₀y y'' + gSy y'' := by
        ext y''
        rw [Finset.sum_insert hm₀]
        simp only [g₀y, gSy, dirichletSineMode_def, ax, ay]
        ring
      have hfy_d1 : (fun y' ↦ deriv (fun y'' ↦ g₀y y'' + gSy y'') y') =
          fun y' ↦ deriv g₀y y' + deriv gSy y' :=
        funext fun y' ↦ deriv_fun_add (hg₀y_d1 y') (hgSy_d1 y')
      have hg₀y_d2_eq : deriv (fun y' ↦ deriv g₀y y') y =
          c m₀ * Real.sin (ax * x) * (-(ay ^ 2) * Real.sin (ay * y)) := by
        have hd1_eq : (fun y' ↦ deriv g₀y y') =
            fun y' ↦ (c m₀ * Real.sin (ax * x)) *
              deriv (fun y'' ↦ Real.sin (ay * y'')) y' :=
          funext fun y' ↦ deriv_const_mul _ (hsin_ay1 y')
        rw [hd1_eq, deriv_const_mul _ (hsin_ay2 y), hsin_ay_d2]
      have hgSy_diff2 : DifferentiableAt ℝ (fun y' ↦ deriv gSy y') y := by
        have hd1_sum : (fun y' ↦ deriv gSy y') =
            fun y' ↦ ∑ m ∈ S, (c m * Real.sin (Real.pi * (kx m : ℝ) * x)) *
              deriv (fun y'' ↦ Real.sin ((Real.pi * (ky m : ℝ)) * y'')) y' := by
          ext y'
          dsimp [gSy]
          have hterm_diff : ∀ m ∈ S, DifferentiableAt ℝ
              (fun y'' ↦ c m * dirichletSineMode (kx m) (ky m) (x, y'')) y' := fun m _ ↦ by
            have heq : (fun y'' ↦ c m * dirichletSineMode (kx m) (ky m) (x, y'')) =
                fun y'' ↦ (c m * Real.sin (Real.pi * (kx m : ℝ) * x)) *
                  Real.sin ((Real.pi * (ky m : ℝ)) * y'') := by
              ext y''; simp [dirichletSineMode_def]; ring
            rw [heq]
            exact ((deriv_twice_sin_linear (Real.pi * (ky m : ℝ)) y').1 y').const_mul _
          rw [deriv_fun_sum hterm_diff]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have heq : (fun y'' ↦ c m * dirichletSineMode (kx m) (ky m) (x, y'')) =
              fun y'' ↦ (c m * Real.sin (Real.pi * (kx m : ℝ) * x)) *
                Real.sin ((Real.pi * (ky m : ℝ)) * y'') := by
            ext y''; simp [dirichletSineMode_def]; ring
          rw [heq, deriv_const_mul _ ((deriv_twice_sin_linear _ y').1 y')]
        rw [hd1_sum]
        exact DifferentiableAt.fun_sum fun m _ ↦
          ((deriv_twice_sin_linear (Real.pi * (ky m : ℝ)) y).2.1 y).const_mul _
      have hg₀y_diff2 : DifferentiableAt ℝ (fun y' ↦ deriv g₀y y') y := by
        have hd1_eq : (fun y' ↦ deriv g₀y y') =
            fun y' ↦ (c m₀ * Real.sin (ax * x)) *
              deriv (fun y'' ↦ Real.sin (ay * y'')) y' :=
          funext fun y' ↦ deriv_const_mul _ (hsin_ay1 y')
        rw [hd1_eq]
        exact (hsin_ay2 y).const_mul _
      rw [hfx_eq, hfx_d1, deriv_fun_add hg₀x_diff2 hgSx_diff2, hg₀x_d2_eq,
        hfy_eq, hfy_d1, deriv_fun_add hg₀y_diff2 hgSy_diff2, hg₀y_d2_eq,
        Finset.sum_insert hm₀]
      have hm₀_term : -(c m₀ * Real.sin (ay * y) * (-(ax ^ 2) * Real.sin (ax * x)) +
          c m₀ * Real.sin (ax * x) * (-(ay ^ 2) * Real.sin (ay * y))) =
          Real.pi ^ 2 * ((kx m₀ : ℝ) ^ 2 + (ky m₀ : ℝ) ^ 2) * c m₀ *
            dirichletSineMode (kx m₀) (ky m₀) (x, y) := by
        simp only [dirichletSineMode_def, ax, ay]
        ring
      dsimp [gSx, gSy] at ih ⊢
      linarith

end PoissonEigenmodes

/-! ### 5. Master Intended-Domain Joint Non-Vacuity Witness Across Sections 3.1--3.6 -/

section JointNonVacuity

/-- Master intended-domain joint non-vacuity theorem: on the Legendre polynomial extrapolation
problem ($\Omega = [-1, 0]$, $\Xi = [0, 1]$, $d = 2$, $\tilde{\varphi}_k = \mathrm{reparamLegendre}
\;0\;k$, together with the inner-domain cutoff $c = 4 / 5$), there exist target
$f \in \mathcal{F}$, certified anchors $a, a_2 \in \mathcal{F}$, and exterior baseline predictor
$g \in \mathcal{F} \setminus \mathcal{S}(a, \delta)$ simultaneously activating:
1. $L^2(\Omega)$-orthonormality, classical $\kappa$ bound (Theorem 3.8), spectral
   $\kappa_{\mathrm{spec}}$ bound and attainment (Theorem 3.10), universal dominance
   $\kappa_{\mathrm{spec}}(\tilde{\phi}) \le \kappa(\phi)$ and strict dominance
   $\kappa_{\mathrm{spec}} < \kappa$ (Theorem 3.11), and inner-domain $\kappa_r = 61 / 64$ bound
   (Theorem 3.12);
2. Certified anchor containment $f \in \mathcal{S}(a, \delta)$, exterior predictor
   $g \notin \mathcal{S}(a, \delta)$, single-ball metric-projection improvement sandwich
   (Theorem 3.5), multi-anchor feasible-set diameter bound $2 \min_i \delta_i$ (Lemma 3.3), and
   Hilbert convex multi-anchor projection guarantees (Theorem 3.6) in
   `Lp ℝ 2 (volume.restrict (Icc 0 1))`;
3. High-confidence probabilistic spectral bounds at $\rho = 9 / 10 \in (0, 1)$ (Proposition 3.19)
   and exact `Beta(1/2, 1/2)` leading-eigenspace energy law (Proposition 3.21);
4. Asymptotic exact-certification singleton collapse $\mathcal{S} = \{f\}$ (Theorem 3.23). -/
theorem legendre_extrapolation_joint_nonvacuity :
    let Ω : Set ℝ := Icc (-1) 0
    let Ξ : Set ℝ := Icc 0 1
    let φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 0 k.1
    let f : ℝ → ℝ := φ 0 + (1 / 10 : ℝ) • φ 1
    let a : ℝ → ℝ := φ 0
    let a₂ : ℝ → ℝ := (1 / 2 : ℝ) • φ 0
    let g : ℝ → ℝ := φ 0 + (10 : ℝ) • φ 1
    let δ : ℝ := Real.sqrt (spectralKappa volume Ξ φ) * domainRootError volume Ω f a
    let δ₂ : ℝ := Real.sqrt (spectralKappa volume Ξ φ) * domainRootError volume Ω f a₂
    let Ω' : Set ℝ := Icc (-1) (4 / 5)
    let Ξ' : Set ℝ := Icc (4 / 5) 1
    let φ' : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 1 k.1
    IsDomainOrthonormal volume Ω φ ∧
      domainRootError volume Ξ f g ≤
        Real.sqrt (classicalKappa volume Ω Ξ φ) * domainRootError volume Ω f g ∧
      domainRootError volume Ξ f g ≤
        Real.sqrt (spectralKappa volume Ξ φ) * domainRootError volume Ω f g ∧
      spectralKappa volume Ξ (normalizeBasis volume Ω φ) ≤ classicalKappa volume Ω Ξ φ ∧
      spectralKappa volume Ξ φ < classicalKappa volume Ω Ξ φ ∧
      (∃ w ∈ Submodule.span ℝ (Set.range φ),
        domainRootError volume Ω f w = 1 ∧
        domainRootError volume Ξ f w =
          Real.sqrt (spectralKappa volume Ξ φ) * domainRootError volume Ω f w) ∧
      (innerKappa 2 (maxDomainNormSq volume Ξ' φ') = 61 / 64 ∧
        ∀ u ∈ Submodule.span ℝ (Set.range φ'), ∀ v ∈ Submodule.span ℝ (Set.range φ'),
          domainRootError volume Ξ' u v ≤ Real.sqrt (61 / 64) * domainRootError volume Ω' u v) ∧
      (∃ (hfΞ : MemLp f 2 (volume.restrict Ξ)) (haΞ : MemLp a 2 (volume.restrict Ξ))
          (ha₂Ξ : MemLp a₂ 2 (volume.restrict Ξ)) (hgΞ : MemLp g 2 (volume.restrict Ξ))
          (hδ : 0 ≤ δ),
        let fL := hfΞ.toLp f
        let aL := haΞ.toLp a
        let a₂L := ha₂Ξ.toLp a₂
        let gL := hgΞ.toLp g
        let hL := chebyshevProj (isChebyshev_anchorFeasibleSet aL hδ) gL
        let aFam : Fin 2 → Lp ℝ 2 (volume.restrict Ξ) := ![aL, a₂L]
        let δFam : Fin 2 → ℝ := ![δ, δ₂]
        0 < δ ∧
          fL ∈ anchorFeasibleSet aL δ ∧
          gL ∉ anchorFeasibleSet aL δ ∧
          ‖fL - hL‖ < ‖fL - gL‖ ∧
          0 < ‖gL - hL‖ * Real.sqrt (‖gL - hL‖ / (δ + ‖gL - hL‖)) ∧
          ‖gL - hL‖ * Real.sqrt (‖gL - hL‖ / (δ + ‖gL - hL‖)) ≤ ‖fL - gL‖ - ‖fL - hL‖ ∧
          ‖fL - gL‖ - ‖fL - hL‖ ≤ ‖gL - hL‖ ∧
          IsAnchorFamily fL aFam δFam ∧
          fL ∈ minimalFeasibleSet aFam δFam ∧
          gL ∉ minimalFeasibleSet aFam δFam ∧
          (∀ u ∈ minimalFeasibleSet aFam δFam,
            ‖fL - u‖ ≤ 2 * Finset.univ.inf' Finset.univ_nonempty δFam) ∧
          (∀ hfM : fL ∈ minimalFeasibleSet aFam δFam,
            let hM := chebyshevProj (isChebyshev_minimalFeasibleSet ⟨fL, hfM⟩) gL
            ‖fL - hM‖ ^ 2 + ‖hM - gL‖ ^ 2 ≤ ‖fL - gL‖ ^ 2 ∧ ‖fL - hM‖ < ‖fL - gL‖)) ∧
      ((9 / 10 : ℝ) ≤ (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
        {s | domainRootError volume Ξ f
            (f - ∑ k : Fin 2, ((1 : ℝ) * (s : EuclideanSpace ℝ (Fin 2)) k) • φ k) ≤
          Real.sqrt (probSpectralKappaQuantile (gramMatrix volume Ξ φ) (9 / 10)) *
            domainRootError volume Ω f
              (f - ∑ k : Fin 2, ((1 : ℝ) * (s : EuclideanSpace ℝ (Fin 2)) k) • φ k)}) ∧
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map
        (fun s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ‖(leadingEigenspace (isHermitian_gramMatrix volume Ξ φ) 1).starProjection
            (s : EuclideanSpace ℝ (Fin 2))‖ ^ 2) = betaMeasure (1 / 2) (1 / 2)) ∧
      idealFeasibleSet volume Ω Ξ φ f
        (fun u : Submodule.span ℝ (Set.range φ) ↦ (u : ℝ → ℝ)) = {f} := by
  dsimp only
  set Ω : Set ℝ := Icc (-1) 0
  set Ξ : Set ℝ := Icc 0 1
  set φ : Fin 2 → ℝ → ℝ := fun k ↦ reparamLegendre 0 k.1
  set f : ℝ → ℝ := φ 0 + (1 / 10 : ℝ) • φ 1
  set a : ℝ → ℝ := φ 0
  set a₂ : ℝ → ℝ := (1 / 2 : ℝ) • φ 0
  set g : ℝ → ℝ := φ 0 + (10 : ℝ) • φ 1
  set δ : ℝ := Real.sqrt (spectralKappa volume Ξ φ) * domainRootError volume Ω f a
  set δ₂ : ℝ := Real.sqrt (spectralKappa volume Ξ φ) * domainRootError volume Ω f a₂
  have hmemΩ : ∀ k, MemLp (φ k) 2 (volume.restrict Ω) :=
    fun k ↦ memLp_reparamLegendre_Icc 0 k.1 (-1) 0
  have hmemΞ : ∀ k, MemLp (φ k) 2 (volume.restrict Ξ) :=
    fun k ↦ memLp_reparamLegendre_Icc 0 k.1 0 1
  have horth : IsDomainOrthonormal volume Ω φ :=
    isDomainOrthonormal_reparamLegendre (by norm_num) 2
  have hposΩ : ∀ k, domainNorm volume Ω (φ k) ≠ 0 := by
    intro k; rw [horth.domainNorm_eq_one k]; exact one_ne_zero
  have hdefΞ : ∀ u ∈ Submodule.span ℝ (Set.range φ), domainNorm volume Ξ u = 0 → u = 0 :=
    domainNorm_posDef_reparamLegendre 0 zero_lt_one 2
  have hφ0_mem : φ 0 ∈ Submodule.span ℝ (Set.range φ) := Submodule.subset_span ⟨0, rfl⟩
  have hφ1_mem : φ 1 ∈ Submodule.span ℝ (Set.range φ) := Submodule.subset_span ⟨1, rfl⟩
  have hf_mem : f ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.add_mem _ hφ0_mem (Submodule.smul_mem _ _ hφ1_mem)
  have ha_mem : a ∈ Submodule.span ℝ (Set.range φ) := hφ0_mem
  have ha₂_mem : a₂ ∈ Submodule.span ℝ (Set.range φ) := Submodule.smul_mem _ _ hφ0_mem
  have hg_mem : g ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.add_mem _ hφ0_mem (Submodule.smul_mem _ _ hφ1_mem)
  have hclass_bound := domainRootError_le_sqrt_classicalKappa_mul volume Ω Ξ hmemΩ hmemΞ
    horth.isDomainOrthogonal hposΩ hf_mem hg_mem
  have hspec_bound := domainRootError_le_sqrt_spectralKappa_mul volume Ω Ξ hmemΩ hmemΞ
    horth hf_mem hg_mem
  have hdom_le := spectralKappa_normalizeBasis_le_classicalKappa volume Ω Ξ hmemΞ hposΩ
  obtain ⟨hspec_le14, -, hspec_lt_class⟩ :=
    spectralKappa_lt_classicalKappa_reparamLegendre_zero_two
  have htight := exists_mem_span_domainRootError_eq_sqrt_spectralKappa_mul volume Ω Ξ
    hmemΩ hmemΞ horth hf_mem zero_le_one
  obtain ⟨-, -, -, hkr_inner, hinner_bound⟩ := innerKappa_legendre_cutoff_four_fifths
  have hfa_Ω : domainRootError volume Ω f a = 1 / 10 := by
    have hdiff : f - a = ∑ k : Fin 2, (![(0 : ℝ), 1 / 10] k) • φ k := by
      rw [Fin.sum_univ_two]; simp [f, a]
    have hsq : domainSqError volume Ω f a = (1 / 10 : ℝ) ^ 2 := by
      rw [domainSqError_eq_domainSqNorm_sub, hdiff,
        domainSqNorm_sum_smul_of_isDomainOrthonormal volume Ω hmemΩ horth, Fin.sum_univ_two]
      norm_num
    rw [← sqrt_domainSqError, hsq, Real.sqrt_sq (by norm_num)]
  have hfa₂_Ω : domainRootError volume Ω f a₂ = Real.sqrt (26 / 100) := by
    have hdiff : f - a₂ = ∑ k : Fin 2, (![(1 / 2 : ℝ), 1 / 10] k) • φ k := by
      rw [Fin.sum_univ_two]; simp only [f, a₂, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; module
    have hsq : domainSqError volume Ω f a₂ = 26 / 100 := by
      rw [domainSqError_eq_domainSqNorm_sub, hdiff,
        domainSqNorm_sum_smul_of_isDomainOrthonormal volume Ω hmemΩ horth, Fin.sum_univ_two]
      norm_num
    rw [← sqrt_domainSqError, hsq]
  have hspec_ge13 : 13 ≤ spectralKappa volume Ξ φ := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hray :=
      (isHermitian_gramMatrix volume Ξ φ).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e₁
    rw [he₁, one_pow, mul_one, ← spectralKappa_def] at hray
    have hquad : ⟪e₁, (gramMatrix volume Ξ φ).toEuclideanLin e₁⟫_ℝ = 13 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        gramMatrix_reparamLegendre_zero_two]
      simp [e₁, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Function.swap]
    linarith
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [hfa_Ω]
    exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    rw [hfa_Ω]
    have hs14 : Real.sqrt (spectralKappa volume Ξ φ) < 4 := by
      calc Real.sqrt (spectralKappa volume Ξ φ)
          ≤ Real.sqrt 14 := Real.sqrt_le_sqrt hspec_le14
        _ < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]
    rw [hfa₂_Ω]
    exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by norm_num))
  have hfΞ : MemLp f 2 (volume.restrict Ξ) := memLp_of_mem_span_range volume Ξ hmemΞ hf_mem
  have haΞ : MemLp a 2 (volume.restrict Ξ) := memLp_of_mem_span_range volume Ξ hmemΞ ha_mem
  have ha₂Ξ : MemLp a₂ 2 (volume.restrict Ξ) := memLp_of_mem_span_range volume Ξ hmemΞ ha₂_mem
  have hgΞ : MemLp g 2 (volume.restrict Ξ) := memLp_of_mem_span_range volume Ξ hmemΞ hg_mem
  set fL := hfΞ.toLp f
  set aL := haΞ.toLp a
  set a₂L := ha₂Ξ.toLp a₂
  set gL := hgΞ.toLp g
  have hfL_mem : fL ∈ anchorFeasibleSet aL δ := by
    rw [mem_anchorFeasibleSet_iff, ← rootError_def,
      ← domainRootError_eq_lp_rootError volume Ξ hfΞ haΞ]
    exact domainRootError_le_sqrt_spectralKappa_mul volume Ω Ξ hmemΩ hmemΞ horth hf_mem ha_mem
  have hfL_mem₂ : fL ∈ anchorFeasibleSet a₂L δ₂ := by
    rw [mem_anchorFeasibleSet_iff, ← rootError_def,
      ← domainRootError_eq_lp_rootError volume Ξ hfΞ ha₂Ξ]
    exact domainRootError_le_sqrt_spectralKappa_mul volume Ω Ξ hmemΩ hmemΞ horth hf_mem ha₂_mem
  have hgL_notMem : gL ∉ anchorFeasibleSet aL δ := by
    rw [mem_anchorFeasibleSet_iff, ← rootError_def,
      ← domainRootError_eq_lp_rootError volume Ξ hgΞ haΞ, not_le]
    have hga : g - a = (10 : ℝ) • φ 1 := by simp [g, a]
    have hsq1 : domainSqNorm volume Ξ (φ 1) = 13 := by
      rw [domainSqNorm_eq_domainInner_self, ← gramMatrix_apply,
        gramMatrix_reparamLegendre_zero_two]
      simp
    have hga_sq : domainSqError volume Ξ g a = 1300 := by
      rw [domainSqError_eq_domainSqNorm_sub, hga, domainSqNorm_def]
      have hfun : (fun t : ℝ ↦ (((10 : ℝ) • φ 1) t) ^ 2) = fun t ↦ 100 * (φ 1 t ^ 2) := by
        ext t; simp [Pi.smul_apply]; ring
      rw [hfun, integral_const_mul, ← domainSqNorm_def, hsq1]; norm_num
    have hga_gt : 30 < domainRootError volume Ξ g a := by
      rw [← sqrt_domainSqError, hga_sq]
      calc (30 : ℝ) = Real.sqrt (30 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 1300 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set hL := chebyshevProj (isChebyshev_anchorFeasibleSet aL hδ_pos.le) gL
  obtain ⟨-, hgar_ext⟩ := chebyshevProj_anchorFeasibleSet_guarantee hδ_pos.le hfL_mem gL
  obtain ⟨hlt_proj, hlo_proj, hhi_proj⟩ := hgar_ext hgL_notMem
  have hΔ_pos : 0 < ‖gL - hL‖ := by
    have hh_mem : hL ∈ anchorFeasibleSet aL δ :=
      (chebyshevProj_mem_metricProjSet (isChebyshev_anchorFeasibleSet aL hδ_pos.le) gL).1
    have hne : gL ≠ hL := fun heq ↦ hgL_notMem (heq ▸ hh_mem)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlo_pos : 0 < ‖gL - hL‖ * Real.sqrt (‖gL - hL‖ / (δ + ‖gL - hL‖)) :=
    mul_pos hΔ_pos (Real.sqrt_pos.mpr (div_pos hΔ_pos (by linarith)))
  set aFam : Fin 2 → Lp ℝ 2 (volume.restrict Ξ) := ![aL, a₂L]
  set δFam : Fin 2 → ℝ := ![δ, δ₂]
  have hFam : IsAnchorFamily fL aFam δFam := isAnchorFamily_iff.mpr fun i ↦ by
    fin_cases i
    · exact ⟨hδ_pos, mem_anchorFeasibleSet_iff.mp hfL_mem⟩
    · exact ⟨hδ₂_pos, mem_anchorFeasibleSet_iff.mp hfL_mem₂⟩
  have hfL_memM : fL ∈ minimalFeasibleSet aFam δFam := hFam.target_mem_minimalFeasibleSet
  have hgL_notMemM : gL ∉ minimalFeasibleSet aFam δFam := fun hmem ↦
    hgL_notMem (mem_anchorFeasibleSet_iff.mpr ((mem_minimalFeasibleSet_iff.mp hmem) 0))
  have hdiam : ∀ u ∈ minimalFeasibleSet aFam δFam,
      ‖fL - u‖ ≤ 2 * Finset.univ.inf' Finset.univ_nonempty δFam :=
    fun u hu ↦ hFam.norm_sub_le_two_mul_inf hu
  have hmulti_proj : ∀ hfM : fL ∈ minimalFeasibleSet aFam δFam,
      let hM := chebyshevProj (isChebyshev_minimalFeasibleSet ⟨fL, hfM⟩) gL
      ‖fL - hM‖ ^ 2 + ‖hM - gL‖ ^ 2 ≤ ‖fL - gL‖ ^ 2 ∧ ‖fL - hM‖ < ‖fL - gL‖ := by
    intro hfM
    obtain ⟨hpyth, _, hlt⟩ := chebyshevProj_minimalFeasibleSet_guarantee hfM gL
    exact ⟨hpyth, hlt hgL_notMemM⟩
  have hρ9 : (9 / 10 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hprob_bound := prob_domainRootError_le_sqrt_probSpectralKappaQuantile_mul
    volume Ω Ξ hmemΩ hmemΞ horth
    (f := f)
    (g := fun s ↦ f - ∑ k : Fin 2, ((1 : ℝ) * (s : EuclideanSpace ℝ (Fin 2)) k) • φ k)
    (m := 1)
    (fun s ↦ sub_sub_cancel f _)
    hρ9
  have hlow_rank := map_norm_starProjection_leadingEigenspace_sq
    (isHermitian_gramMatrix volume Ξ φ) (le_rfl : 1 ≤ 1) one_lt_two
  have hideal := idealAllAnchorsFeasibleSet_eq_singleton volume Ω Ξ hmemΩ hmemΞ
    horth.isDomainOrthogonal hposΩ hdefΞ hf_mem
  exact ⟨horth, hclass_bound, hspec_bound, hdom_le, hspec_lt_class, htight,
    ⟨hkr_inner, hinner_bound⟩,
    ⟨hfΞ, haΞ, ha₂Ξ, hgΞ, hδ_pos.le, hδ_pos, hfL_mem, hgL_notMem, hlt_proj, hlo_pos, hlo_proj,
      hhi_proj, hFam, hfL_memM, hgL_notMemM, hdiam, hmulti_proj⟩,
    hprob_bound, by simpa using hlow_rank, hideal⟩

end JointNonVacuity

end Papers.arxiv_2603_09937
