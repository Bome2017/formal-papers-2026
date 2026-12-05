module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.CompactDomains

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Duality under Compact Support and Unregularized Matrix Representation

This module formalizes Section 7 (*Duality under compact support*) and Section 8.1
(*Unregularized matrix representation*) of `arXiv:2608.25145` (*Barycentric Weak Inner-Product
Gromov–Wasserstein* by Youssef Mroueh), establishing the compact transform functional, Sion minimax
duality on compact convex hulls, the compact weak optimal transport block and outer matrix envelope,
the unregularized finite second-moment matrix representation, and singular-$B$ coercivity failure,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».compactQTransform`, `Papers.«arxiv-2608.25145».compactDualFunc`,
  `Papers.«arxiv-2608.25145».compactWOTBlock`: compact infimal convolution transform
  $Q_{A, B}^K u$, dual objective $\mathcal{D}_K(A, B, u)$, and fixed-matrix compact weak OT block
  $\mathsf{W}_{A, B}^K(\mu, \nu)$ (`\label{eq:compact-transform-functional}`,
  `\label{eq:compact-wot-block}`).
- `Papers.«arxiv-2608.25145».exists_min_compactQTransform`,
  `Papers.«arxiv-2608.25145».wigwSq_compact_dual`,
  `Papers.«arxiv-2608.25145».compactWOTBlock_duality`,
  `Papers.«arxiv-2608.25145».wigwSq_compact_wot_envelope`:
  duality under compact support (`\label{thm:compact-dual}`), three-way compact weak OT block
  identity (`\label{eq:compact-wot-block}`), and outer matrix envelope
  (`\label{eq:compact-wot-envelope}`).
- `Papers.«arxiv-2608.25145».unreg_map_matrix_representation`,
  `Papers.«arxiv-2608.25145».unregCost_not_coercive_of_singular`:
  unregularized matrix representation on $\mathcal{A}_2(\mu, \nu) \times \mathcal{B}_2(\nu)$
  (`\label{lem:unregularized-map-matrix}`, `\label{eq:unregularized-map-matrix-form}`) and failure
  of uniform quadratic coercivity along singular matrices $B \in \mathcal{B}_2(\nu)$
  (`\label{eq:section8-required-coercivity}`).

## Source correspondence

- `main.tex`: Section 7 (`\label{sec:compact-duality}`,
  `\label{eq:compact-transform-functional}`, `\label{thm:compact-dual}`,
  `\label{eq:compact-wot-block}`, `\label{eq:compact-wot-envelope}`, lines 1747–1850) and
  Section 8.1 (`\label{eq:ridge-outer-domains}`, `\label{eq:unregularized-map-matrix-data}`,
  `\label{lem:unregularized-map-matrix}`, `\label{eq:unregularized-map-matrix-form}`,
  `\label{eq:section8-required-coercivity}`, lines 1861–1967).
- `proofs_appendix_v_4.tex`: Appendix C.1 (`\label{proof:7.1}`,
  lines 654–745; `\label{proof:8.1}`, lines 746–800).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma lp_norm_sq_eq_integral_cd {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

/-! ### Section 7: Compact transform, Sion minimax duality, and compact weak OT block -/

/-- Compact infimal convolution transform
$Q_{A, B}^K u(x) = \min_{z \in \mathrm{conv}(K_Y)}
\{ u(z) + 2 z^\top B z - 4 z^\top A^\top x \}$. -/
def compactQTransform {dx dy : ℕ} (KY : Set (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) (x : Eucl dx) : ℝ :=
  sInf (Set.range fun z : convexHull ℝ KY ↦ u z + unregCost A B x z.1)

/-- Definitional formula for `compactQTransform`. -/
lemma compactQTransform_def {dx dy : ℕ} (KY : Set (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) (x : Eucl dx) :
    compactQTransform KY A B u x =
      sInf (Set.range fun z : convexHull ℝ KY ↦ u z + unregCost A B x z.1) := by rfl

/-- Compact-support dual objective
$\mathcal{D}_K(A, B, u) = 2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 - \int u \, d\nu +
\int Q_{A, B}^K u \, d\mu$. -/
def compactDualFunc {dx dy : ℕ} (KY : Set (Eucl dy))
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) : ℝ :=
  2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - (∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ

/-- Definitional formula for `compactDualFunc`. -/
lemma compactDualFunc_def {dx dy : ℕ} (KY : Set (Eucl dy))
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) :
    compactDualFunc KY μ ν A B u =
      2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - (∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ :=
  by rfl

/-- Fixed-matrix compact weak optimal transport block
$\mathsf{W}_{A, B}^K(\mu, \nu) = \inf_{\pi \in \Pi(\mu, \nu)} \int c_{A, B}^0(x, m_\pi(x)) \,
d\mu(x)$. -/
def compactWOTBlock {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) : ℝ :=
  barycentricWOTCost (unregCost A B) μ ν

/-- Definitional formula for `compactWOTBlock`. -/
lemma compactWOTBlock_def {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    compactWOTBlock μ ν A B = barycentricWOTCost (unregCost A B) μ ν := by rfl

private lemma abs_inner_toEuclideanLin_le {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    (u : Eucl d₁) (v : Eucl d₂) :
    |⟪u, M.toEuclideanLin v⟫| ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  have hexp : ⟪u, M.toEuclideanLin v⟫ = ∑ i : Fin d₁, ∑ j : Fin d₂, M i j * (u i * v j) := by
    rw [eucl_inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs1 : |∑ i : Fin d₁, ∑ j : Fin d₂, M i j * (u i * v j)| ^ 2 ≤
      (∑ i : Fin d₁, ∑ j : Fin d₂, M i j ^ 2) * ∑ i : Fin d₁, ∑ j : Fin d₂, (u i * v j) ^ 2 := by
    let p : Fin d₁ × Fin d₂ → ℝ := fun q ↦ M q.1 q.2
    let r : Fin d₁ × Fin d₂ → ℝ := fun q ↦ u q.1 * v q.2
    have h1 : (∑ i : Fin d₁, ∑ j : Fin d₂, M i j * (u i * v j)) =
        ∑ q : Fin d₁ × Fin d₂, p q * r q :=
      (Fintype.sum_prod_type fun q : Fin d₁ × Fin d₂ ↦ p q * r q).symm
    have h2 : (∑ i : Fin d₁, ∑ j : Fin d₂, M i j ^ 2) = ∑ q : Fin d₁ × Fin d₂, p q ^ 2 :=
      (Fintype.sum_prod_type fun q : Fin d₁ × Fin d₂ ↦ p q ^ 2).symm
    have h3 : (∑ i : Fin d₁, ∑ j : Fin d₂, (u i * v j) ^ 2) = ∑ q : Fin d₁ × Fin d₂, r q ^ 2 :=
      (Fintype.sum_prod_type fun q : Fin d₁ × Fin d₂ ↦ r q ^ 2).symm
    rw [h1, h2, h3, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p r
  have hprod : ∑ i : Fin d₁, ∑ j : Fin d₂, (u i * v j) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [eucl_norm_sq_eq_sum, eucl_norm_sq_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hexp, ← frobenius_norm_sq_eq_sum_sq, hprod] at hcs1
  have hsq : |⟪u, M.toEuclideanLin v⟫| ^ 2 ≤ (‖M‖ * ‖u‖ * ‖v‖) ^ 2 := by
    linarith [show (‖M‖ * ‖u‖ * ‖v‖) ^ 2 = ‖M‖ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) by ring]
  simpa only [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ ‖M‖ * ‖u‖ * ‖v‖)]
    using Real.sqrt_le_sqrt hsq

private lemma continuous_unregCost_uncurry {dx dy : ℕ}
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    Continuous (Function.uncurry (unregCost A B)) := by
  let LB : Eucl dy →L[ℝ] Eucl dy :=
    ⟨B.toEuclideanLin, B.toEuclideanLin.continuous_of_finiteDimensional⟩
  let LA : Eucl dx →L[ℝ] Eucl dy :=
    ⟨Aᵀ.toEuclideanLin, Aᵀ.toEuclideanLin.continuous_of_finiteDimensional⟩
  have heq : Function.uncurry (unregCost A B) =
      fun p : Eucl dx × Eucl dy ↦ 2 * ⟪p.2, LB p.2⟫ - 4 * ⟪p.2, LA p.1⟫ := by
    ext ⟨x, z⟩; rw [Function.uncurry_apply_pair, unregCost_def]; rfl
  rw [heq]; fun_prop

private lemma integrable_unregCost_lp {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (m : Lp (Eucl dy) 2 μ) :
    Integrable (fun x ↦ unregCost A B x (m x)) μ := by
  refine (((hμ.integrable_norm_pow two_ne_zero).fun_add
    ((Lp.memLp m).integrable_norm_pow two_ne_zero)).const_mul (2 * ‖B‖ + 2 * ‖Aᵀ‖)).mono'
    ((continuous_unregCost_uncurry A B).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable m)))
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [id_eq]
  rw [Real.norm_eq_abs, unregCost_def]
  have h1 : |⟪m x, B.toEuclideanLin (m x)⟫| ≤ ‖B‖ * ‖m x‖ ^ 2 := by
    linarith [abs_inner_toEuclideanLin_le B (m x) (m x),
      show ‖B‖ * ‖m x‖ * ‖m x‖ = ‖B‖ * ‖m x‖ ^ 2 by ring]
  have h2 : |⟪m x, Aᵀ.toEuclideanLin x⟫| ≤ ‖Aᵀ‖ * (‖x‖ ^ 2 + ‖m x‖ ^ 2) / 2 := by
    have hb := abs_inner_toEuclideanLin_le Aᵀ (m x) x
    have hnn : 0 ≤ ‖Aᵀ‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖x‖ - ‖m x‖)]
  have habs := abs_sub (2 * ⟪m x, B.toEuclideanLin (m x)⟫) (4 * ⟪m x, Aᵀ.toEuclideanLin x⟫)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at habs
  have hBnn : 0 ≤ ‖B‖ := norm_nonneg _
  nlinarith [sq_nonneg ‖x‖]

/-- Attainment, continuity, and integrability of `compactQTransform KY A B u` when $K_Y$ is
nonempty and compact. -/
theorem exists_min_compactQTransform {dx dy : ℕ} {KY : Set (Eucl dy)}
    (hKY_ne : KY.Nonempty) (hKY : IsCompact KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) :
    (∀ x : Eucl dx, ∃ zStar : convexHull ℝ KY,
      IsMinOn (fun z : convexHull ℝ KY ↦ u z + unregCost A B x z.1) Set.univ zStar ∧
      u zStar + unregCost A B x zStar.1 = compactQTransform KY A B u x) ∧
    Continuous (compactQTransform KY A B u) ∧
    ∀ {μ : Measure (Eucl dx)}, [IsProbabilityMeasure μ] → MemLp (id : Eucl dx → Eucl dx) 2 μ →
      Integrable (compactQTransform KY A B u) μ := by
  let _ : Nonempty (convexHull ℝ KY) := hKY_ne.convexHull.to_subtype
  let _ : CompactSpace (convexHull ℝ KY) :=
    isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
  have hK_comp : IsCompact (convexHull ℝ KY) := IsCompact.convexHull hKY
  have hcont_z : ∀ x : Eucl dx,
      Continuous (fun z : convexHull ℝ KY ↦ u z + unregCost A B x z.1) := fun x ↦
    u.continuous.add ((continuous_unregCost_uncurry A B).comp
      (continuous_const.prodMk continuous_subtype_val))
  have hatt : ∀ x : Eucl dx, ∃ zStar : convexHull ℝ KY,
      IsMinOn (fun z : convexHull ℝ KY ↦ u z + unregCost A B x z.1) Set.univ zStar ∧
      u zStar + unregCost A B x zStar.1 = compactQTransform KY A B u x := fun x ↦ by
    obtain ⟨zStar, _, hz_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (hcont_z x).continuousOn
    refine ⟨zStar, hz_min, ?_⟩
    rw [compactQTransform_def]
    refine le_antisymm
      (le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨z, rfl⟩; exact isMinOn_iff.mp hz_min z (mem_univ z)))
      (csInf_le ⟨u zStar + unregCost A B x zStar.1, by
        rintro _ ⟨z, rfl⟩; exact isMinOn_iff.mp hz_min z (mem_univ z)⟩ ⟨zStar, rfl⟩)
  set RY : ℝ := compactRadius (convexHull ℝ KY)
  have hlip_bd : ∀ x₁ x₂ : Eucl dx,
      |compactQTransform KY A B u x₁ - compactQTransform KY A B u x₂| ≤
        (4 * RY * ‖Aᵀ‖) * ‖x₁ - x₂‖ := by
    have hstep : ∀ x₁ x₂ : Eucl dx,
        compactQTransform KY A B u x₁ ≤
          compactQTransform KY A B u x₂ + (4 * RY * ‖Aᵀ‖) * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
      obtain ⟨z₂, _, hz₂_eq⟩ := hatt x₂
      obtain ⟨z₁, hz₁_min, hz₁_eq⟩ := hatt x₁
      have h1 : u z₁ + unregCost A B x₁ z₁.1 ≤ u z₂ + unregCost A B x₁ z₂.1 :=
        isMinOn_iff.mp hz₁_min z₂ (mem_univ z₂)
      have hdiff : unregCost A B x₁ z₂.1 - unregCost A B x₂ z₂.1 =
          -4 * ⟪z₂.1, Aᵀ.toEuclideanLin (x₁ - x₂)⟫ := by
        rw [unregCost_def, unregCost_def, map_sub, inner_sub_right]; ring
      have h2 : |⟪z₂.1, Aᵀ.toEuclideanLin (x₁ - x₂)⟫| ≤ (RY * ‖Aᵀ‖) * ‖x₁ - x₂‖ :=
        (abs_inner_toEuclideanLin_le Aᵀ z₂.1 (x₁ - x₂)).trans (by
          calc ‖Aᵀ‖ * ‖z₂.1‖ * ‖x₁ - x₂‖
              ≤ ‖Aᵀ‖ * RY * ‖x₁ - x₂‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (norm_le_compactRadius hK_comp z₂.2) (norm_nonneg _)) (norm_nonneg _)
            _ = (RY * ‖Aᵀ‖) * ‖x₁ - x₂‖ := by ring)
      calc compactQTransform KY A B u x₁
          = u z₁ + unregCost A B x₁ z₁.1 := hz₁_eq.symm
        _ ≤ u z₂ + unregCost A B x₁ z₂.1 := h1
        _ = (u z₂ + unregCost A B x₂ z₂.1) - 4 * ⟪z₂.1, Aᵀ.toEuclideanLin (x₁ - x₂)⟫ := by
            linarith [hdiff]
        _ ≤ compactQTransform KY A B u x₂ + 4 * |⟪z₂.1, Aᵀ.toEuclideanLin (x₁ - x₂)⟫| := by
            linarith [hz₂_eq, neg_abs_le ⟪z₂.1, Aᵀ.toEuclideanLin (x₁ - x₂)⟫]
        _ ≤ compactQTransform KY A B u x₂ + 4 * ((RY * ‖Aᵀ‖) * ‖x₁ - x₂‖) := by linarith
        _ = compactQTransform KY A B u x₂ + (4 * RY * ‖Aᵀ‖) * ‖x₁ - x₂‖ := by ring
    intro x₁ x₂; rw [abs_le]
    exact ⟨by have h := hstep x₂ x₁; rw [norm_sub_rev] at h; linarith,
      by have h := hstep x₁ x₂; linarith⟩
  have hcont_Q : Continuous (compactQTransform KY A B u) := by
    rw [Metric.continuous_iff]; intro x ε hε
    let L : ℝ := 4 * RY * ‖Aᵀ‖ + 1
    have hL_pos : 0 < L := by
      dsimp only [L]; have : 0 ≤ RY * ‖Aᵀ‖ := mul_nonneg (compactRadius_nonneg _) (norm_nonneg _)
      linarith
    refine ⟨ε / L, div_pos hε hL_pos, fun x' hx' ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx'
    have h1 := hlip_bd x' x
    have h2 : (4 * RY * ‖Aᵀ‖) * ‖x' - x‖ ≤ L * ‖x' - x‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
    have h3 : L * ‖x' - x‖ < L * (ε / L) := mul_lt_mul_of_pos_left hx' hL_pos
    rw [mul_div_cancel₀ _ hL_pos.ne'] at h3; linarith
  refine ⟨hatt, hcont_Q, fun {μ} _ hμ ↦ ?_⟩
  refine (((integrable_const |compactQTransform KY A B u 0|).fun_add
    ((hμ.integrable one_le_two).norm.const_mul (4 * RY * ‖Aᵀ‖)))).mono'
    hcont_Q.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  dsimp only [id_eq]
  rw [Real.norm_eq_abs]; have hd := hlip_bd x 0; rw [sub_zero] at hd
  linarith [abs_sub_abs_le_abs_sub (compactQTransform KY A B u x) (compactQTransform KY A B u 0)]

private lemma exists_compact_selector_eq_Q {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] {KY : Set (Eucl dy)} (hKY_ne : KY.Nonempty) (hKY : IsCompact KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) :
    ∃ mSel ∈ compactMapSet μ KY,
      ∀ᵐ x ∂μ, evalOnHull u (mSel x) + unregCost A B x (mSel x) =
        compactQTransform KY A B u x := by
  have hK_ne : (convexHull ℝ KY).Nonempty := hKY_ne.convexHull
  have hK_comp : IsCompact (convexHull ℝ KY) := IsCompact.convexHull hKY
  let Γ : Eucl dx → Set (Eucl dy) := fun _ ↦ convexHull ℝ KY
  have hΓ : IsContinuousCorrespondence Γ := by
    rw [isContinuousCorrespondence_iff]
    refine ⟨fun _ ↦ hK_ne, fun _ ↦ hK_comp, ?_, ?_⟩
    · rw [upperHemicontinuous_iff_forall_isOpen]
      intro _ _ _ hsub; exact Eventually.of_forall fun _ ↦ hsub
    · rw [lowerHemicontinuous_iff]; intro _; rw [lowerHemicontinuousAt_iff]
      intro _ _ hne; exact Eventually.of_forall fun _ ↦ hne
  let F : Eucl dx → Eucl dy → ℝ := fun x z ↦ -(evalOnHull u z + unregCost A B x z)
  have hF_cont : ContinuousOn (Function.uncurry F) (SetValuedMap.graph Γ) :=
    (((continuousOn_evalOnHull u).comp continuous_snd.continuousOn fun _ hp ↦ hp).add
      (continuous_unregCost_uncurry A B).continuousOn).neg
  let σ : Eucl dx → Eucl dy := measurableArgmaxSelector hΓ hF_cont
  have hσ_meas : Measurable σ := measurable_measurableArgmaxSelector hΓ hF_cont
  have hσ_mem : ∀ x, σ x ∈ convexHull ℝ KY :=
    fun x ↦ measurableArgmaxSelector_mem hΓ hF_cont x
  have hσ_lp : MemLp σ 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hσ_meas.aestronglyMeasurable).mpr <|
      (integrable_const (compactRadius (convexHull ℝ KY) ^ 2)).mono'
        (hσ_meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_compactRadius hK_comp (hσ_mem x)) 2
  refine ⟨hσ_lp.toLp σ, ?_, hσ_lp.coeFn_toLp.mono fun x hx ↦ ?_⟩
  · rw [mem_compactMapSet_iff]
    exact hσ_lp.coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact hσ_mem x
  · rw [hx]
    obtain ⟨hatt, _, _⟩ := exists_min_compactQTransform hKY_ne hKY A B u
    obtain ⟨zStar, hzStar_min, hzStar_eq⟩ := hatt x
    rw [← hzStar_eq]
    have hmax := isMaxOn_iff.mp
      (measurableArgmaxSelector_mem_argmaxCorrespondence hΓ hF_cont x).2 zStar.1 zStar.2
    have hle1 : evalOnHull u (σ x) + unregCost A B x (σ x) ≤ u zStar + unregCost A B x zStar.1 := by
      dsimp only [F] at hmax; rw [evalOnHull_of_mem u zStar.2] at hmax; linarith
    have hle2 : u zStar + unregCost A B x zStar.1 ≤
        evalOnHull u (σ x) + unregCost A B x (σ x) := by
      rw [hzStar_eq, compactQTransform_def, evalOnHull_of_mem u (hσ_mem x)]
      exact csInf_le ⟨u zStar + unregCost A B x zStar.1, by
        rintro _ ⟨z, rfl⟩; exact isMinOn_iff.mp hzStar_min z (mem_univ z)⟩ ⟨⟨σ x, hσ_mem x⟩, rfl⟩
    exact le_antisymm hle1 hle2

private lemma convexOn_unregCost_of_posSemidef {dx dy : ℕ}
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    (x : Eucl dx) :
    ConvexOn ℝ Set.univ (fun z : Eucl dy ↦ unregCost A B x z) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [unregCost_def, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  have hsymm : ⟪z₁, B.toEuclideanLin z₂⟫ = ⟪z₂, B.toEuclideanLin z₁⟫ := by
    rw [eucl_inner_eq_sum, eucl_inner_eq_sum]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) hB.isHermitian
    simp only [Matrix.conjTranspose_apply, star_trivial] at hij; rw [hij]; ring
  have hpsd : 0 ≤ ⟪z₁ - z₂, B.toEuclideanLin (z₁ - z₂)⟫ := by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (WithLp.ofLp (z₁ - z₂))
    simp only [star_trivial] at hv
    simpa [eucl_inner_eq_sum, dotProduct, Matrix.toLpLin_apply] using hv
  have hexp : ⟪z₁ - z₂, B.toEuclideanLin (z₁ - z₂)⟫ =
      ⟪z₁, B.toEuclideanLin z₁⟫ - 2 * ⟪z₁, B.toEuclideanLin z₂⟫ +
        ⟪z₂, B.toEuclideanLin z₂⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm]; ring
  have hquad : 0 ≤ a * ⟪z₁, B.toEuclideanLin z₁⟫ + b * ⟪z₂, B.toEuclideanLin z₂⟫ -
      (a * (a * ⟪z₁, B.toEuclideanLin z₁⟫ + b * ⟪z₁, B.toEuclideanLin z₂⟫) +
        b * (a * ⟪z₂, B.toEuclideanLin z₁⟫ + b * ⟪z₂, B.toEuclideanLin z₂⟫)) := by
    calc a * ⟪z₁, B.toEuclideanLin z₁⟫ + b * ⟪z₂, B.toEuclideanLin z₂⟫ -
          (a * (a * ⟪z₁, B.toEuclideanLin z₁⟫ + b * ⟪z₁, B.toEuclideanLin z₂⟫) +
            b * (a * ⟪z₂, B.toEuclideanLin z₁⟫ + b * ⟪z₂, B.toEuclideanLin z₂⟫))
        = (a + b) * (a * ⟪z₁, B.toEuclideanLin z₁⟫ + b * ⟪z₂, B.toEuclideanLin z₂⟫) -
          (a * (a * ⟪z₁, B.toEuclideanLin z₁⟫ + b * ⟪z₁, B.toEuclideanLin z₂⟫) +
            b * (a * ⟪z₁, B.toEuclideanLin z₂⟫ + b * ⟪z₂, B.toEuclideanLin z₂⟫)) := by
            rw [hab, one_mul, hsymm]
      _ = a * b * (⟪z₁, B.toEuclideanLin z₁⟫ - 2 * ⟪z₁, B.toEuclideanLin z₂⟫ +
            ⟪z₂, B.toEuclideanLin z₂⟫) := by ring
      _ = a * b * ⟪z₁ - z₂, B.toEuclideanLin (z₁ - z₂)⟫ := by rw [← hexp]
      _ ≥ 0 := mul_nonneg (mul_nonneg ha hb) hpsd
  linarith

private lemma l1_le_l2_lp {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    (f : Lp (Eucl dy) 2 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ ‖f‖ := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hsq := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
      nlinarith [show a = 1 - b by linarith]⟩
  have hsq : (∫ x, ‖f x‖ ∂μ) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral_cd f]
    exact hc.map_integral_le (by fun_prop) isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
      ((Lp.memLp f).integrable one_le_two).norm ((Lp.memLp f).integrable_norm_pow two_ne_zero)
  simpa only [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma continuousOn_compact_primal_section {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    {KY : Set (Eucl dy)} (hKY : IsCompact KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) :
    ContinuousOn (fun m : Lp (Eucl dy) 2 μ ↦
      ∫ x, (evalOnHull u (m x) + unregCost A B x (m x)) ∂μ) (compactMapSet μ KY) := by
  let _ : CompactSpace (convexHull ℝ KY) := isCompact_iff_compactSpace.mp hKY.convexHull
  have hK_comp : IsCompact (convexHull ℝ KY) := hKY.convexHull
  rw [Metric.continuousOn_iff]
  intro m₁ hm₁ ε hε
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.continuous) (ε / 4) (by linarith)
  set RY : ℝ := compactRadius (convexHull ℝ KY)
  set C1 : ℝ := 2 * ‖u‖ / δ + 4 * RY * ‖B‖ + 4 * ‖Aᵀ‖ * Real.sqrt (secondMoment μ) + 1
  have hC1_pos : 0 < C1 := by
    dsimp only [C1]
    have : 0 ≤ 2 * ‖u‖ / δ := by positivity
    have : 0 ≤ 4 * RY * ‖B‖ := mul_nonneg (mul_nonneg (by norm_num) (compactRadius_nonneg _))
      (norm_nonneg _)
    have : 0 ≤ 4 * ‖Aᵀ‖ * Real.sqrt (secondMoment μ) := by positivity
    linarith
  refine ⟨ε / (2 * C1), div_pos hε (by positivity), fun m₂ hm₂ hdist ↦ ?_⟩
  have hsub_int : ∫ x, (evalOnHull u (m₂ x) + unregCost A B x (m₂ x)) ∂μ -
      ∫ x, (evalOnHull u (m₁ x) + unregCost A B x (m₁ x)) ∂μ =
      (∫ x, (evalOnHull u (m₂ x) - evalOnHull u (m₁ x)) ∂μ) +
        (∫ x, (unregCost A B x (m₂ x) - unregCost A B x (m₁ x)) ∂μ) := by
    rw [integral_add (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₂))
        (integrable_unregCost_lp hμ A B m₂),
      integral_add (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₁))
        (integrable_unregCost_lp hμ A B m₁),
      integral_sub (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₂))
        (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₁)),
      integral_sub (integrable_unregCost_lp hμ A B m₂) (integrable_unregCost_lp hμ A B m₁)]
    ring
  rw [Real.dist_eq, hsub_int]
  have hae_u : ∀ᵐ x ∂μ, |evalOnHull u (m₂ x) - evalOnHull u (m₁ x)| ≤
      ε / 4 + (2 * ‖u‖ / δ) * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ := by
    filter_upwards [mem_compactMapSet_iff.mp hm₁, mem_compactMapSet_iff.mp hm₂,
      Lp.coeFn_sub m₂ m₁] with x hx₁ hx₂ hsub
    simp only [Pi.sub_apply] at hsub
    rw [evalOnHull_of_mem u hx₁, evalOnHull_of_mem u hx₂, hsub]
    by_cases hlt : ‖m₂ x - m₁ x‖ < δ
    · have huc := hδ_uc (a := ⟨m₂ x, hx₂⟩) (b := ⟨m₁ x, hx₁⟩)
        (by simpa [Subtype.dist_eq, dist_eq_norm] using hlt)
      rw [Real.dist_eq] at huc
      have hnn : 0 ≤ (2 * ‖u‖ / δ) * ‖m₂ x - m₁ x‖ := by positivity
      linarith
    · push Not at hlt
      have h2u : |u ⟨m₂ x, hx₂⟩ - u ⟨m₁ x, hx₁⟩| ≤ 2 * ‖u‖ := by
        simpa [Real.dist_eq] using u.dist_le_two_norm ⟨m₂ x, hx₂⟩ ⟨m₁ x, hx₁⟩
      have hdiv : 2 * ‖u‖ ≤ (2 * ‖u‖ / δ) * ‖m₂ x - m₁ x‖ := by
        have hmul := mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ 2 * ‖u‖ / δ)
        rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
      linarith
  have hdom_u : Integrable (fun x ↦
      ε / 4 + (2 * ‖u‖ / δ) * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖) μ :=
    (integrable_const (ε / 4)).fun_add
      (((Lp.memLp (m₂ - m₁)).integrable one_le_two).norm.const_mul (2 * ‖u‖ / δ))
  have hint_u := abs_integral_le_integral_abs.trans
    (integral_mono_ae ((integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₂)).sub
      (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₁))).abs hdom_u hae_u)
  rw [integral_add (integrable_const _)
    (((Lp.memLp (m₂ - m₁)).integrable one_le_two).norm.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint_u
  have hae_c : ∀ᵐ x ∂μ, |unregCost A B x (m₂ x) - unregCost A B x (m₁ x)| ≤
      4 * RY * ‖B‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ +
        4 * ‖Aᵀ‖ * (‖x‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖) := by
    filter_upwards [mem_compactMapSet_iff.mp hm₁, mem_compactMapSet_iff.mp hm₂,
      Lp.coeFn_sub m₂ m₁] with x hx₁ hx₂ hsub
    simp only [Pi.sub_apply] at hsub
    rw [unregCost_def, unregCost_def, hsub]
    have hsymm : ⟪m₁ x, B.toEuclideanLin (m₂ x - m₁ x)⟫ +
        ⟪m₂ x - m₁ x, B.toEuclideanLin (m₂ x)⟫ =
        ⟪m₂ x, B.toEuclideanLin (m₂ x)⟫ - ⟪m₁ x, B.toEuclideanLin (m₁ x)⟫ := by
      rw [map_sub, inner_sub_right, inner_sub_left]; ring
    have hdiff_eq : (2 * ⟪m₂ x, B.toEuclideanLin (m₂ x)⟫ - 4 * ⟪m₂ x, Aᵀ.toEuclideanLin x⟫) -
        (2 * ⟪m₁ x, B.toEuclideanLin (m₁ x)⟫ - 4 * ⟪m₁ x, Aᵀ.toEuclideanLin x⟫) =
        2 * (⟪m₁ x, B.toEuclideanLin (m₂ x - m₁ x)⟫ +
          ⟪m₂ x - m₁ x, B.toEuclideanLin (m₂ x)⟫) - 4 * ⟪m₂ x - m₁ x, Aᵀ.toEuclideanLin x⟫ := by
      rw [hsymm, inner_sub_left]; ring
    rw [hdiff_eq]
    have hb1 : |⟪m₁ x, B.toEuclideanLin (m₂ x - m₁ x)⟫| ≤ RY * ‖B‖ * ‖m₂ x - m₁ x‖ := by
      have h := abs_inner_toEuclideanLin_le B (m₁ x) (m₂ x - m₁ x)
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_le_compactRadius hK_comp hx₁) (norm_nonneg B))
        (norm_nonneg (m₂ x - m₁ x))
      calc |⟪m₁ x, B.toEuclideanLin (m₂ x - m₁ x)⟫|
          ≤ ‖B‖ * ‖m₁ x‖ * ‖m₂ x - m₁ x‖ := h
        _ ≤ ‖B‖ * RY * ‖m₂ x - m₁ x‖ := hm
        _ = RY * ‖B‖ * ‖m₂ x - m₁ x‖ := by ring
    have hb2 : |⟪m₂ x - m₁ x, B.toEuclideanLin (m₂ x)⟫| ≤ RY * ‖B‖ * ‖m₂ x - m₁ x‖ := by
      have h := abs_inner_toEuclideanLin_le B (m₂ x - m₁ x) (m₂ x)
      have hm := mul_le_mul_of_nonneg_left (norm_le_compactRadius hK_comp hx₂)
        (mul_nonneg (norm_nonneg B) (norm_nonneg (m₂ x - m₁ x)))
      calc |⟪m₂ x - m₁ x, B.toEuclideanLin (m₂ x)⟫|
          ≤ ‖B‖ * ‖m₂ x - m₁ x‖ * ‖m₂ x‖ := h
        _ ≤ ‖B‖ * ‖m₂ x - m₁ x‖ * RY := hm
        _ = RY * ‖B‖ * ‖m₂ x - m₁ x‖ := by ring
    have ha1 : |⟪m₂ x - m₁ x, Aᵀ.toEuclideanLin x⟫| ≤ ‖Aᵀ‖ * (‖x‖ * ‖m₂ x - m₁ x‖) := by
      calc |⟪m₂ x - m₁ x, Aᵀ.toEuclideanLin x⟫|
          ≤ ‖Aᵀ‖ * ‖m₂ x - m₁ x‖ * ‖x‖ := abs_inner_toEuclideanLin_le Aᵀ (m₂ x - m₁ x) x
        _ = ‖Aᵀ‖ * (‖x‖ * ‖m₂ x - m₁ x‖) := by ring
    have h1 : |2 * (⟪m₁ x, B.toEuclideanLin (m₂ x - m₁ x)⟫ +
        ⟪m₂ x - m₁ x, B.toEuclideanLin (m₂ x)⟫)| ≤
        2 * (RY * ‖B‖ * ‖m₂ x - m₁ x‖ + RY * ‖B‖ * ‖m₂ x - m₁ x‖) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2)) (by norm_num)
    have h2 : |4 * ⟪m₂ x - m₁ x, Aᵀ.toEuclideanLin x⟫| ≤
        4 * (‖Aᵀ‖ * (‖x‖ * ‖m₂ x - m₁ x‖)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left ha1 (by norm_num)
    have habs := (abs_sub _ _).trans (add_le_add h1 h2)
    calc |2 * (⟪m₁ x, B.toEuclideanLin (m₂ x - m₁ x)⟫ + ⟪m₂ x - m₁ x, B.toEuclideanLin (m₂ x)⟫) -
          4 * ⟪m₂ x - m₁ x, Aᵀ.toEuclideanLin x⟫|
        ≤ 2 * (RY * ‖B‖ * ‖m₂ x - m₁ x‖ + RY * ‖B‖ * ‖m₂ x - m₁ x‖) +
            4 * (‖Aᵀ‖ * (‖x‖ * ‖m₂ x - m₁ x‖)) := habs
      _ = 4 * RY * ‖B‖ * ‖m₂ x - m₁ x‖ + 4 * ‖Aᵀ‖ * (‖x‖ * ‖m₂ x - m₁ x‖) := by ring
  have hx_norm_lp : MemLp (fun x : Eucl dx ↦ ‖x‖) 2 μ := hμ.norm
  have hd_norm_lp : MemLp (fun x : Eucl dx ↦ ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖) 2 μ :=
    (Lp.memLp (m₂ - m₁)).norm
  have hprod_int : Integrable (fun x : Eucl dx ↦ ‖x‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖) μ :=
    hx_norm_lp.integrable_mul hd_norm_lp
  have hcs_x : ∫ x, ‖x‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ ∂μ ≤
      Real.sqrt (secondMoment μ) * ‖m₂ - m₁‖ := by
    let fx : Lp ℝ 2 μ := hx_norm_lp.toLp (fun x ↦ ‖x‖)
    let fd : Lp ℝ 2 μ := hd_norm_lp.toLp (fun x ↦ ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖)
    have hinner_eq : ⟪fx, fd⟫ = ∫ x, ‖x‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx_norm_lp.coeFn_toLp, hd_norm_lp.coeFn_toLp] with x h1 h2
      dsimp only [fx, fd]; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hfx_norm : ‖fx‖ = Real.sqrt (secondMoment μ) := by
      have hsq : ‖fx‖ ^ 2 = secondMoment μ := by
        rw [← @real_inner_self_eq_norm_sq (Lp ℝ 2 μ) _ _ fx, L2.inner_def, secondMoment_def]
        exact integral_congr_ae (hx_norm_lp.coeFn_toLp.mono fun x hx ↦ by
          dsimp only [fx]; rw [hx, RCLike.inner_apply, conj_trivial, sq])
      rw [← hsq, Real.sqrt_sq (norm_nonneg fx)]
    have hfd_norm : ‖fd‖ = ‖m₂ - m₁‖ := by
      have hsq : ‖fd‖ ^ 2 = ‖m₂ - m₁‖ ^ 2 := by
        rw [← @real_inner_self_eq_norm_sq (Lp ℝ 2 μ) _ _ fd, L2.inner_def,
          lp_norm_sq_eq_integral_cd (m₂ - m₁)]
        exact integral_congr_ae (hd_norm_lp.coeFn_toLp.mono fun x hx ↦ by
          dsimp only [fd]; rw [hx, RCLike.inner_apply, conj_trivial, sq])
      simpa only [Real.sqrt_sq (norm_nonneg fd),
        Real.sqrt_sq (norm_nonneg (m₂ - m₁))] using congrArg Real.sqrt hsq
    calc ∫ x, ‖x‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ ∂μ
        = ⟪fx, fd⟫ := hinner_eq.symm
      _ ≤ ‖fx‖ * ‖fd‖ := real_inner_le_norm fx fd
      _ = Real.sqrt (secondMoment μ) * ‖m₂ - m₁‖ := by rw [hfx_norm, hfd_norm]
  have hdom_c : Integrable (fun x ↦
      4 * RY * ‖B‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ +
        4 * ‖Aᵀ‖ * (‖x‖ * ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖)) μ :=
    (((Lp.memLp (m₂ - m₁)).integrable one_le_two).norm.const_mul (4 * RY * ‖B‖)).fun_add
      (hprod_int.const_mul (4 * ‖Aᵀ‖))
  have hint_c := abs_integral_le_integral_abs.trans
    (integral_mono_ae ((integrable_unregCost_lp hμ A B m₂).sub
      (integrable_unregCost_lp hμ A B m₁)).abs hdom_c hae_c)
  rw [integral_add (((Lp.memLp (m₂ - m₁)).integrable one_le_two).norm.const_mul _)
    (hprod_int.const_mul _), integral_const_mul, integral_const_mul] at hint_c
  simp only [Pi.sub_apply] at hint_u hint_c
  have hl1_u := mul_le_mul_of_nonneg_left (l1_le_l2_lp (m₂ - m₁)) (by positivity : 0 ≤ 2 * ‖u‖ / δ)
  have hl1_c : 4 * RY * ‖B‖ * ∫ x, ‖(m₂ - m₁ : Lp (Eucl dy) 2 μ) x‖ ∂μ ≤
      4 * RY * ‖B‖ * ‖m₂ - m₁‖ :=
    mul_le_mul_of_nonneg_left (l1_le_l2_lp (m₂ - m₁))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (compactRadius_nonneg (convexHull ℝ KY))) (norm_nonneg B))
  have hcs_mul := mul_le_mul_of_nonneg_left hcs_x
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg Aᵀ))
  rw [dist_eq_norm] at hdist
  have hlt_C1 : C1 * ‖m₂ - m₁‖ < ε / 2 := by
    have h := mul_lt_mul_of_pos_left hdist hC1_pos
    have hcancel : C1 * (ε / (2 * C1)) = ε / 2 := by field_simp [hC1_pos.ne']
    linarith
  have hle_C1 : (2 * ‖u‖ / δ + 4 * RY * ‖B‖ + 4 * ‖Aᵀ‖ * Real.sqrt (secondMoment μ)) *
      ‖m₂ - m₁‖ ≤ C1 * ‖m₂ - m₁‖ :=
    mul_le_mul_of_nonneg_right (by dsimp only [C1]; linarith) (norm_nonneg _)
  have htri := abs_add_le (∫ x, (evalOnHull u (m₂ x) - evalOnHull u (m₁ x)) ∂μ)
    (∫ x, (unregCost A B x (m₂ x) - unregCost A B x (m₁ x)) ∂μ)
  calc |∫ x, (evalOnHull u (m₂ x) - evalOnHull u (m₁ x)) ∂μ +
        ∫ x, (unregCost A B x (m₂ x) - unregCost A B x (m₁ x)) ∂μ|
      ≤ |∫ x, (evalOnHull u (m₂ x) - evalOnHull u (m₁ x)) ∂μ| +
          |∫ x, (unregCost A B x (m₂ x) - unregCost A B x (m₁ x)) ∂μ| := htri
    _ ≤ (ε / 4 + 2 * ‖u‖ / δ * ‖m₂ - m₁‖) +
          (4 * RY * ‖B‖ * ‖m₂ - m₁‖ + 4 * ‖Aᵀ‖ * (Real.sqrt (secondMoment μ) * ‖m₂ - m₁‖)) := by
          linarith [hint_u, hint_c, hl1_u, hl1_c, hcs_mul]
    _ = ε / 4 + (2 * ‖u‖ / δ + 4 * RY * ‖B‖ + 4 * ‖Aᵀ‖ * Real.sqrt (secondMoment μ)) *
          ‖m₂ - m₁‖ := by ring
    _ ≤ ε / 4 + C1 * ‖m₂ - m₁‖ := by linarith
    _ < ε / 4 + ε / 2 := by linarith
    _ < ε := by linarith

private lemma convexOn_compact_primal_section {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    {KY : Set (Eucl dy)} [IsProbabilityMeasure μ] (hKY : IsCompact KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    {u : C(convexHull ℝ KY, ℝ)} (hu : u ∈ compactConvexPotentials KY) :
    ConvexOn ℝ (compactMapSet μ KY) (fun m : Lp (Eucl dy) 2 μ ↦
      ∫ x, (evalOnHull u (m x) + unregCost A B x (m x)) ∂μ) := by
  refine ⟨convex_compactMapSet μ KY, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩
  have hi : ∀ m : Lp (Eucl dy) 2 μ,
      Integrable (fun x ↦ evalOnHull u (m x) + unregCost A B x (m x)) μ :=
    fun m ↦ (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m)).fun_add
      (integrable_unregCost_lp hμ A B m)
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi m₁).const_mul a) ((hi m₂).const_mul b)]
  refine integral_mono_ae (hi _) (((hi m₁).const_mul a).fun_add ((hi m₂).const_mul b)) ?_
  filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂,
    mem_compactMapSet_iff.mp hm₁, mem_compactMapSet_iff.mp hm₂] with x hadd h1 h2 hx₁ hx₂
  simp only [Pi.add_apply, Pi.smul_apply] at hadd h1 h2
  rw [hadd, h1, h2]
  have hu_le := (convexOn_evalOnHull_iff.mpr hu).2 hx₁ hx₂ ha hb hab
  have hc_le := (convexOn_unregCost_of_posSemidef A hB x).2 (mem_univ (m₁ x)) (mem_univ (m₂ x))
    ha hb hab
  simp only [smul_eq_mul] at hu_le hc_le
  linarith

private lemma ereal_coe_sInf_image_cd {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · exact le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  · have ⟨x₀, hx₀⟩ := hs
    have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
    obtain ⟨b, hb⟩ := hbdd
    have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe b)
        (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩))).ne'
    have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hm]
    refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g hs) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma ereal_coe_sSup_image_cd {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · have ⟨x₀, hx₀⟩ := hs
    have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hbdd
    have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩))
        (EReal.coe_lt_top B)).ne
    have hM : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hM]
    refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g hs) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm)
  · exact iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

private lemma sInf_comm_image_cd {α β : Type*} {S : Set α} {T : Set β} {g : α → β → ℝ}
    (hS : S.Nonempty) (hT : T.Nonempty) (hbdd : ∃ c : ℝ, ∀ a ∈ S, ∀ b ∈ T, c ≤ g a b) :
    sInf ((fun a ↦ sInf ((fun b ↦ g a b) '' T)) '' S) =
      sInf ((fun b ↦ sInf ((fun a ↦ g a b) '' S)) '' T) := by
  obtain ⟨c, hc⟩ := hbdd
  have hT_bdd : ∀ a ∈ S, BddBelow ((fun b ↦ g a b) '' T) :=
    fun a ha ↦ ⟨c, by rintro _ ⟨b, hb, rfl⟩; exact hc a ha b hb⟩
  have hS_bdd : ∀ b ∈ T, BddBelow ((fun a ↦ g a b) '' S) :=
    fun b hb ↦ ⟨c, by rintro _ ⟨a, ha, rfl⟩; exact hc a ha b hb⟩
  have hST_bdd : BddBelow ((fun a ↦ sInf ((fun b ↦ g a b) '' T)) '' S) :=
    ⟨c, by rintro _ ⟨a, ha, rfl⟩; exact le_csInf (hT.image _) (by
      rintro _ ⟨b, hb, rfl⟩; exact hc a ha b hb)⟩
  have hTS_bdd : BddBelow ((fun b ↦ sInf ((fun a ↦ g a b) '' S)) '' T) :=
    ⟨c, by rintro _ ⟨b, hb, rfl⟩; exact le_csInf (hS.image _) (by
      rintro _ ⟨a, ha, rfl⟩; exact hc a ha b hb)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hT.image _) ?_; rintro _ ⟨b, hb, rfl⟩
    refine le_csInf (hS.image _) ?_; rintro _ ⟨a, ha, rfl⟩
    exact (csInf_le hST_bdd ⟨a, ha, rfl⟩).trans (csInf_le (hT_bdd a ha) ⟨b, hb, rfl⟩)
  · refine le_csInf (hS.image _) ?_; rintro _ ⟨a, ha, rfl⟩
    refine le_csInf (hT.image _) ?_; rintro _ ⟨b, hb, rfl⟩
    exact (csInf_le hTS_bdd ⟨b, hb, rfl⟩).trans (csInf_le (hS_bdd b hb) ⟨a, ha, rfl⟩)

private lemma inf_compactMapSet_eq_integral_Q {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    {KY : Set (Eucl dy)} (hKY_ne : KY.Nonempty) (hKY : IsCompact KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) :
    (⨅ m ∈ compactMapSet μ KY,
      (((∫ x, (evalOnHull u (m x) + unregCost A B x (m x)) ∂μ : ℝ) : EReal))) =
      ((∫ x, compactQTransform KY A B u x ∂μ : ℝ) : EReal) := by
  obtain ⟨mSel, hmSel_mem, hmSel_ae⟩ := exists_compact_selector_eq_Q (μ := μ) hKY_ne hKY A B u
  obtain ⟨hatt, _, hQ_int_fn⟩ := exists_min_compactQTransform hKY_ne hKY A B u
  have hQ_int : Integrable (compactQTransform KY A B u) μ := hQ_int_fn hμ
  refine le_antisymm
    ((iInf₂_le mSel hmSel_mem).trans (EReal.coe_le_coe_iff.mpr (integral_congr_ae hmSel_ae).le))
    (le_iInf₂ fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_)
  refine integral_mono_ae hQ_int
    ((integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m)).fun_add
      (integrable_unregCost_lp hμ A B m))
    ((mem_compactMapSet_iff.mp hm).mono fun x hx ↦ ?_)
  obtain ⟨zStar, hzStar_min, hzStar_eq⟩ := hatt x
  dsimp only
  rw [← hzStar_eq, evalOnHull_of_mem u hx]
  exact isMinOn_iff.mp hzStar_min ⟨m x, hx⟩ (mem_univ _)

private lemma inf_compactMapSet_const_add_eq {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    {KY : Set (Eucl dy)} (hKY_ne : KY.Nonempty) (hKY : IsCompact KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (u : C(convexHull ℝ KY, ℝ)) (c0 : ℝ) :
    (⨅ w ∈ toWeakSpace ℝ _ '' compactMapSet μ KY,
      ((c0 + ∫ x, (evalOnHull u (((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) x) +
        unregCost A B x (((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) x)) ∂μ : ℝ) : EReal)) =
      ((c0 + ∫ x, compactQTransform KY A B u x ∂μ : ℝ) : EReal) := by
  have himg : (⨅ w ∈ toWeakSpace ℝ _ '' compactMapSet μ KY,
      ((c0 + ∫ x, (evalOnHull u (((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) x) +
        unregCost A B x (((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) x)) ∂μ : ℝ) : EReal)) =
      ⨅ m ∈ compactMapSet μ KY,
        ((c0 + ∫ x, (evalOnHull u (m x) + unregCost A B x (m x)) ∂μ : ℝ) : EReal) :=
    le_antisymm (le_iInf₂ fun m hm ↦ iInf₂_le _ ⟨m, hm, rfl⟩)
      (le_iInf₂ fun w ⟨m, hm, hwm⟩ ↦ by
        rw [← hwm]; simp only [LinearEquiv.symm_apply_apply]; exact iInf₂_le m hm)
  rw [himg]
  have hsel := inf_compactMapSet_eq_integral_Q hμ hKY_ne hKY A B u
  obtain ⟨mSel, hmSel, hmSel_ae⟩ := exists_compact_selector_eq_Q (μ := μ) hKY_ne hKY A B u
  refine le_antisymm ?_ ?_
  · refine (iInf₂_le mSel hmSel).trans (EReal.coe_le_coe_iff.mpr ?_)
    linarith [integral_congr_ae hmSel_ae]
  · refine le_iInf₂ fun m hm ↦ EReal.coe_le_coe_iff.mpr ?_
    linarith [EReal.coe_le_coe_iff.mp (hsel.symm.trans_le (iInf₂_le m hm))]

private lemma sup_add_evalOnHull_eq_top {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) (hsuppY : ν.support ⊆ KY)
    {m : Lp (Eucl dy) 2 μ} (hm : m ∈ compactMapSet μ KY) (hnot : m ∉ admissibleMapSet μ ν)
    (c : ℝ) :
    (⨆ u ∈ compactConvexPotentials KY,
      ((c + ((∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν) : ℝ) : EReal)) = ⊤ := by
  have htop := (compact_convexOrder_indicator hKY hsuppY hm).2.2 hnot
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  induction b with
  | bot => exact bot_le
  | top => exact absurd hb (lt_irrefl _)
  | coe r =>
    have hlt_top : ((r - c : ℝ) : EReal) < ⨆ u ∈ compactConvexPotentials KY,
        (((∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν : ℝ) : EReal) := by
      rw [htop]; exact EReal.coe_lt_top _
    obtain ⟨u, hu_mem, hu_gt⟩ := lt_biSup_iff.mp hlt_top
    refine le_iSup₂_of_le u hu_mem (EReal.coe_le_coe_iff.mpr ?_)
    linarith [EReal.coe_lt_coe_iff.mp hu_gt]

/-- Duality under compact support: for compact sets
$K_X \subset \mathbb{R}^{d_x}$ and $K_Y \subset \mathbb{R}^{d_y}$ and probability measures
$\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$, $\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$ with
$\mathrm{supp}(\mu) \subset K_X$ and $\mathrm{supp}(\nu) \subset K_Y$,
$\mathrm{wIGW}^2(\mu, \nu) = \lVert S_\mu \rVert_F^2 +
\inf_{A \in \mathcal{A}} \sup_{(B, u) \in \mathcal{B} \times \mathcal{U}_K}
\mathcal{D}_K(A, B, u)$. -/
theorem wigwSq_compact_dual {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KX : Set (Eucl dx)} {KY : Set (Eucl dy)}
    (hKX : IsCompact KX) (hKY : IsCompact KY)
    (hsuppX : μ.support ⊆ KX) (hsuppY : ν.support ⊆ KY) :
    wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
          compactDualFunc KY μ ν A p.1 p.2) ''
        (compactBallB KY ×ˢ compactConvexPotentials KY))) '' compactBallA KX KY) := by
  obtain ⟨_, _, hμ_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKX hsuppX
  obtain ⟨hKY_ne, _, hν_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKY hsuppY
  let _ : CompactSpace (convexHull ℝ KY) :=
    isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
  set Mset : Set (Lp (Eucl dy) 2 μ) := compactMapSet μ KY
  set WM : Set (WeakSpace ℝ (Lp (Eucl dy) 2 μ)) := toWeakSpace ℝ _ '' Mset
  set Yset : Set (Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ)) :=
    compactBallB KY ×ˢ compactConvexPotentials KY
  have hWM_ne : WM.Nonempty := (compactMapSet_nonempty μ hKY_ne).image _
  have hWM_conv : Convex ℝ WM := (convex_compactMapSet μ KY).linear_image
    (toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).toLinearMap
  have hWM_comp : IsCompact WM := by
    have hc := isWeaklyCompact_compactMapSet (μ := μ) hKY; rwa [isWeaklyCompact_def] at hc
  have hY_ne : Yset.Nonempty :=
    ⟨(0, 0), zero_mem_compactBallB KY, zero_mem_compactConvexPotentials KY⟩
  have hY_conv : Convex ℝ Yset := (convex_compactBallB KY).prod (convex_compactConvexPotentials KY)
  have hsub_adm : admissibleMapSet μ ν ⊆ Mset := admissibleMapSet_subset_compactMapSet hKY hsuppY
  have hfixed_A : ∀ A : Matrix (Fin dx) (Fin dy) ℝ,
      sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
          compactDualFunc KY μ ν A p.1 p.2) '' Yset) =
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦
          2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2) ''
          admissibleMapSet μ ν) := fun A ↦ by
    let LA : WeakSpace ℝ (Lp (Eucl dy) 2 μ) →
        Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) → ℝ := fun w p ↦
      let m := (toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w
      2 * ‖A‖ ^ 2 - ‖p.1‖ ^ 2 - (∫ y, evalOnHull p.2 y ∂ν) +
        ∫ x, (evalOnHull p.2 (m x) + unregCost A p.1 x (m x)) ∂μ
    have hlsc_x : ∀ p ∈ Yset, LowerSemicontinuousOn (fun w ↦ LA w p) WM := by
      rintro ⟨B, u⟩ ⟨hB, hu⟩
      set c0 : ℝ := 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - ∫ y, evalOnHull u y ∂ν
      exact isWeaklyLSCOn_of_continuousOn_of_convexOn (isClosed_compactMapSet hKY)
        (convex_compactMapSet μ KY)
        (continuousOn_const.add (continuousOn_compact_primal_section hμ_lp hKY A B u))
        ((convexOn_const c0 (convex_compactMapSet μ KY)).add
          (convexOn_compact_primal_section hμ_lp hKY A (mem_compactBallB_iff.mp hB).1 hu))
    have hqconv_x : ∀ p ∈ Yset, QuasiconvexOn ℝ WM (fun w ↦ LA w p) := by
      rintro ⟨B, u⟩ ⟨hB, hu⟩
      have hconv := (convexOn_const (2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - ∫ y, evalOnHull u y ∂ν)
        (convex_compactMapSet μ KY)).add
          (convexOn_compact_primal_section hμ_lp hKY A (mem_compactBallB_iff.mp hB).1 hu)
      refine ConvexOn.quasiconvexOn ⟨hWM_conv, ?_⟩
      rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ a b ha hb hab
      dsimp only [LA]; rw [← map_smul, ← map_smul, ← map_add]
      simp only [LinearEquiv.symm_apply_apply]; exact hconv.2 hm₁ hm₂ ha hb hab
    have hLA_eval : ∀ (m : Lp (Eucl dy) 2 μ)
        (p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ)),
        LA (toWeakSpace ℝ _ m) p =
          (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) +
            (2 * ⟪p.1, lpSecondMoment m⟫ - ‖p.1‖ ^ 2) +
            ((∫ x, evalOnHull p.2 (m x) ∂μ) - ∫ y, evalOnHull p.2 y ∂ν) := fun m p ↦ by
      dsimp only [LA]; simp only [LinearEquiv.symm_apply_apply]
      rw [integral_add (integrable_evalOnHull_comp hKY p.2 (Lp.aestronglyMeasurable m))
        (integrable_unregCost_lp hμ_lp A p.1 m),
        integral_unregCost_eq_inner_moments hμ_lp (Lp.memLp m) A p.1,
        lpCrossMoment_def, lpSecondMoment_def]; ring
    have husc_y : ∀ w ∈ WM, UpperSemicontinuousOn (fun p ↦ LA w p) Yset := by
      rintro _ ⟨m, _, rfl⟩
      have hcont_B : Continuous (fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
          (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) +
            (2 * ⟪p.1, lpSecondMoment m⟫ - ‖p.1‖ ^ 2)) := by fun_prop
      have hcont_u : Continuous (fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
          (∫ x, evalOnHull p.2 (m x) ∂μ) - ∫ y, evalOnHull p.2 y ∂ν) :=
        (lipschitz_integral_evalOnHull_diff hKY m).continuous.comp continuous_snd
      have heq_p : (fun p ↦ LA (toWeakSpace ℝ _ m) p) = fun p ↦
          ((2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + (2 * ⟪p.1, lpSecondMoment m⟫ - ‖p.1‖ ^ 2)) +
            ((∫ x, evalOnHull p.2 (m x) ∂μ) - ∫ y, evalOnHull p.2 y ∂ν) := funext (hLA_eval m)
      rw [heq_p]; exact (hcont_B.add hcont_u).upperSemicontinuous.upperSemicontinuousOn Yset
    have hqconc_y : ∀ w ∈ WM, QuasiconcaveOn ℝ Yset (fun p ↦ LA w p) := by
      rintro _ ⟨m, _, rfl⟩
      refine ConcaveOn.quasiconcaveOn ⟨hY_conv, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [hLA_eval m (a • p₁ + b • p₂), hLA_eval m p₁, hLA_eval m p₂]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      have hB_conc : a * (2 * ⟪p₁.1, lpSecondMoment m⟫ - ‖p₁.1‖ ^ 2) +
          b * (2 * ⟪p₂.1, lpSecondMoment m⟫ - ‖p₂.1‖ ^ 2) ≤
          2 * ⟪a • p₁.1 + b • p₂.1, lpSecondMoment m⟫ - ‖a • p₁.1 + b • p₂.1‖ ^ 2 := by
        rw [two_mul_inner_sub_norm_sq p₁.1, two_mul_inner_sub_norm_sq p₂.1,
          two_mul_inner_sub_norm_sq (a • p₁.1 + b • p₂.1)]
        have hsub : (a • p₁.1 + b • p₂.1) - lpSecondMoment m =
            a • (p₁.1 - lpSecondMoment m) + b • (p₂.1 - lpSecondMoment m) := by
          calc (a • p₁.1 + b • p₂.1) - lpSecondMoment m
              = (a • p₁.1 + b • p₂.1) - (a + b) • lpSecondMoment m := by rw [hab, one_smul]
            _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
        have htri : ‖a • (p₁.1 - lpSecondMoment m) + b • (p₂.1 - lpSecondMoment m)‖ ≤
            a * ‖p₁.1 - lpSecondMoment m‖ + b * ‖p₂.1 - lpSecondMoment m‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hdiff : a * ‖p₁.1 - lpSecondMoment m‖ ^ 2 + b * ‖p₂.1 - lpSecondMoment m‖ ^ 2 -
            (a * ‖p₁.1 - lpSecondMoment m‖ + b * ‖p₂.1 - lpSecondMoment m‖) ^ 2 =
            a * b * (‖p₁.1 - lpSecondMoment m‖ - ‖p₂.1 - lpSecondMoment m‖) ^ 2 := by
          calc a * ‖p₁.1 - lpSecondMoment m‖ ^ 2 + b * ‖p₂.1 - lpSecondMoment m‖ ^ 2 -
                (a * ‖p₁.1 - lpSecondMoment m‖ + b * ‖p₂.1 - lpSecondMoment m‖) ^ 2
              = (a + b) * (a * ‖p₁.1 - lpSecondMoment m‖ ^ 2 +
                  b * ‖p₂.1 - lpSecondMoment m‖ ^ 2) -
                (a * ‖p₁.1 - lpSecondMoment m‖ + b * ‖p₂.1 - lpSecondMoment m‖) ^ 2 := by
                  rw [hab, one_mul]
            _ = _ := by ring
        rw [hsub]
        nlinarith [mul_nonneg (mul_nonneg ha hb)
          (sq_nonneg (‖p₁.1 - lpSecondMoment m‖ - ‖p₂.1 - lpSecondMoment m‖)),
          show a * ‖lpSecondMoment m‖ ^ 2 + b * ‖lpSecondMoment m‖ ^ 2 =
            ‖lpSecondMoment m‖ ^ 2 by rw [← add_mul, hab, one_mul]]
      have hu1 : ∫ x, evalOnHull (a • p₁.2 + b • p₂.2) (m x) ∂μ =
          a * (∫ x, evalOnHull p₁.2 (m x) ∂μ) + b * ∫ x, evalOnHull p₂.2 (m x) ∂μ := by
        simp_rw [evalOnHull_add, evalOnHull_smul]
        rw [integral_add
          ((integrable_evalOnHull_comp hKY p₁.2 (Lp.aestronglyMeasurable m)).const_mul a)
          ((integrable_evalOnHull_comp hKY p₂.2 (Lp.aestronglyMeasurable m)).const_mul b),
          integral_const_mul, integral_const_mul]
      have hu2 : ∫ y, evalOnHull (a • p₁.2 + b • p₂.2) y ∂ν =
          a * (∫ y, evalOnHull p₁.2 y ∂ν) + b * ∫ y, evalOnHull p₂.2 y ∂ν := by
        simp_rw [evalOnHull_add, evalOnHull_smul]
        rw [integral_add
          ((integrable_evalOnHull_comp hKY p₁.2 (f := fun y ↦ y)
            aestronglyMeasurable_id).const_mul a)
          ((integrable_evalOnHull_comp hKY p₂.2 (f := fun y ↦ y)
            aestronglyMeasurable_id).const_mul b),
          integral_const_mul, integral_const_mul]
      have hc0 : a * (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) +
          b * (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) =
          2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ := by rw [← add_mul, hab, one_mul]
      rw [hu1, hu2]; linarith
    obtain ⟨hminmax, _, _, _⟩ := sion_minimax_ereal hWM_ne hWM_conv hWM_comp
      hY_ne hY_conv hlsc_x hqconv_x husc_y hqconc_y
    have hrhs_p : ∀ p ∈ Yset,
        (⨅ w ∈ WM, (LA w p : EReal)) = ((compactDualFunc KY μ ν A p.1 p.2 : ℝ) : EReal) := by
      rintro ⟨B, u⟩ _
      rw [compactDualFunc_def, show 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - (∫ y, evalOnHull u y ∂ν) +
        ∫ x, compactQTransform KY A B u x ∂μ =
        (2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 - ∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ
        by ring]
      exact inf_compactMapSet_const_add_eq hμ_lp hKY_ne hKY A B u _
    classical
    have hlhs_m : ∀ m ∈ Mset,
        (⨆ p ∈ Yset, (LA (toWeakSpace ℝ _ m) p : EReal)) =
          if m ∈ admissibleMapSet μ ν then
            ((2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2 : ℝ) : EReal)
          else ⊤ := fun m hm ↦ by
      obtain ⟨hSm_mem, _⟩ := lpSecondMoment_mem_compactBallB hKY hm
      by_cases hadm : m ∈ admissibleMapSet μ ν
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadm h]
        refine le_antisymm ?_ (le_iSup₂_of_le (lpSecondMoment m, 0)
          ⟨hSm_mem, zero_mem_compactConvexPotentials KY⟩ (EReal.coe_le_coe_iff.mpr (by
            rw [hLA_eval m (lpSecondMoment m, 0), two_mul_inner_sub_norm_sq]
            simp [evalOnHull_zero])))
        refine iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr ?_
        rw [hLA_eval m p]
        have hB_le : 2 * ⟪p.1, lpSecondMoment m⟫ - ‖p.1‖ ^ 2 ≤ ‖lpSecondMoment m‖ ^ 2 := by
          rw [two_mul_inner_sub_norm_sq p.1 (lpSecondMoment m)]
          nlinarith [sq_nonneg ‖p.1 - lpSecondMoment m‖]
        linarith [((compact_convexOrder_indicator hKY hsuppY hm).1.mp hadm) p.2 hp.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadm]
        set c := 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2
        have htop := sup_add_evalOnHull_eq_top hKY hsuppY hm hadm c
        refine eq_top_iff.mpr (htop.symm.trans_le (iSup₂_le fun u hu ↦ ?_))
        refine le_iSup₂_of_le (lpSecondMoment m, u) ⟨hSm_mem, hu⟩ (EReal.coe_le_coe_iff.mpr ?_)
        rw [hLA_eval m (lpSecondMoment m, u), two_mul_inner_sub_norm_sq]
        simp only [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero, c]; linarith
    have hlhs_eq : (⨅ w ∈ WM, ⨆ p ∈ Yset, (LA w p : EReal)) =
        ⨅ m ∈ admissibleMapSet μ ν,
          ((2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2 : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun m hm_adm ↦ (iInf₂_le _ ⟨m, hsub_adm hm_adm, rfl⟩).trans ?_
        rw [hlhs_m m (hsub_adm hm_adm), ite_eq_left_iff.mpr fun h ↦ absurd hm_adm h]
      · refine le_iInf₂ fun w ⟨m, hm, hwm⟩ ↦ ?_
        rw [← hwm, hlhs_m m hm]
        by_cases hadm : m ∈ admissibleMapSet μ ν
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadm h]; exact iInf₂_le m hadm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadm]; exact le_top
    have hrhs_eq : (⨆ p ∈ Yset, ⨅ w ∈ WM, (LA w p : EReal)) =
        ⨆ p ∈ Yset, ((compactDualFunc KY μ ν A p.1 p.2 : ℝ) : EReal) :=
      iSup_congr fun p ↦ iSup_congr fun hp ↦ hrhs_p p hp
    have heq_ereal : (⨆ p ∈ Yset, ((compactDualFunc KY μ ν A p.1 p.2 : ℝ) : EReal)) =
        ⨅ m ∈ admissibleMapSet μ ν,
          ((2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2 : ℝ) : EReal) :=
      hrhs_eq.symm.trans (hminmax.symm.trans hlhs_eq)
    have hadm_ne : (admissibleMapSet μ ν).Nonempty := admissibleMapSet_nonempty hν_lp
    have hadm_bdd : BddBelow ((fun m : Lp (Eucl dy) 2 μ ↦
        2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2) ''
          admissibleMapSet μ ν) := by
      refine ⟨-2 * (compactRadius KX * compactRadius (convexHull ℝ KY)) ^ 2, ?_⟩
      rintro _ ⟨m, hm_adm, rfl⟩
      have hM_mem := (lpCrossMoment_mem_compactBallA hKX hKY hsuppX (hsub_adm hm_adm)).1
      rw [mem_compactBallA_iff] at hM_mem
      have hsq_M := pow_le_pow_left₀ (norm_nonneg _) hM_mem 2
      dsimp only; rw [two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
      nlinarith [sq_nonneg ‖A - lpCrossMoment m‖, sq_nonneg ‖lpSecondMoment m‖]
    obtain ⟨m₀, hm₀⟩ := hadm_ne
    have hY_bdd : BddAbove ((fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
        compactDualFunc KY μ ν A p.1 p.2) '' Yset) := by
      refine ⟨2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m₀⟫ + ‖lpSecondMoment m₀‖ ^ 2, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le p hp le_rfl).trans
        (heq_ereal.trans_le (iInf₂_le m₀ hm₀)))
    exact EReal.coe_eq_coe_iff.mp ((ereal_coe_sSup_image_cd hY_ne hY_bdd).trans
      (heq_ereal.trans (ereal_coe_sInf_image_cd ⟨m₀, hm₀⟩ hadm_bdd).symm))
  have himg_A : (fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
        compactDualFunc KY μ ν A p.1 p.2) '' Yset)) '' compactBallA KX KY =
      (fun A ↦ sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2) ''
        admissibleMapSet μ ν)) '' compactBallA KX KY :=
    Set.image_congr fun A _ ↦ hfixed_A A
  rw [himg_A, sInf_comm_image_cd ⟨0, zero_mem_compactBallA KX KY⟩ (admissibleMapSet_nonempty hν_lp)
    ⟨-2 * (compactRadius KX * compactRadius (convexHull ℝ KY)) ^ 2, fun A _ m hm_adm ↦ by
      have hM_mem := (lpCrossMoment_mem_compactBallA hKX hKY hsuppX (hsub_adm hm_adm)).1
      rw [mem_compactBallA_iff] at hM_mem
      have hsq_M := pow_le_pow_left₀ (norm_nonneg _) hM_mem 2
      rw [two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
      nlinarith [sq_nonneg ‖A - lpCrossMoment m‖, sq_nonneg ‖lpSecondMoment m‖]⟩]
  have himg_m : (fun m : Lp (Eucl dy) 2 μ ↦ sInf ((fun A ↦
        2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + ‖lpSecondMoment m‖ ^ 2) ''
        compactBallA KX KY)) '' admissibleMapSet μ ν =
      (fun m : Lp (Eucl dy) 2 μ ↦ ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) ''
        admissibleMapSet μ ν := by
    refine Set.image_congr fun m hm_adm ↦ ?_
    obtain ⟨hM_mem, _⟩ := lpCrossMoment_mem_compactBallA hKX hKY hsuppX (hsub_adm hm_adm)
    set Ssq : ℝ := ‖lpSecondMoment m‖ ^ 2
    have hbdd : BddBelow ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫ + Ssq) ''
        compactBallA KX KY) := ⟨-2 * ‖lpCrossMoment m‖ ^ 2 + Ssq, by
      rintro _ ⟨A, _, rfl⟩; dsimp only
      rw [two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
      nlinarith [sq_nonneg ‖A - lpCrossMoment m‖]⟩
    refine le_antisymm ?_ (le_csInf ⟨_, lpCrossMoment m, hM_mem, rfl⟩ (by
      rintro _ ⟨A, _, rfl⟩; dsimp only
      rw [two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
      nlinarith [sq_nonneg ‖A - lpCrossMoment m‖]))
    refine (csInf_le hbdd ⟨lpCrossMoment m, hM_mem, rfl⟩).trans_eq ?_
    dsimp only; rw [two_mul_norm_sq_sub_four_inner]; simp [Ssq]; ring
  rw [himg_m, wigwSq_eq_moment_inf hμ_lp hν_lp]

/-- Three-way compact weak optimal transport block identity: for
$\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and compactly supported $\nu$ with
$\mathrm{supp}(\nu) \subset K_Y$, any $A \in \mathbb{R}^{d_x \times d_y}$, and any $B \succeq 0$,
(i) $\mathsf{W}_{A, B}^K(\mu, \nu)$ is attained by a coupling $\pi^\star \in \Pi(\mu, \nu)$,
(ii) it equals the attained minimum over $m \in \mathcal{M} \cap \mathcal{C}_\nu$, and
(iii) it equals the potential supremum
$\sup_{u \in \mathcal{U}_K} \{ - \int u \, d\nu + \int Q_{A, B}^K u \, d\mu \}$. -/
theorem compactWOTBlock_duality {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    {KY : Set (Eucl dy)} (hKY : IsCompact KY) (hsuppY : ν.support ⊆ KY)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    (∃ πStar : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling πStar μ ν ∧
      (∫ x, unregCost A B x (condMeanMap πStar x) ∂μ) = compactWOTBlock μ ν A B) ∧
    (compactWOTBlock μ ν A B =
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, unregCost A B x (m x) ∂μ) ''
          (compactMapSet μ KY ∩ admissibleMapSet μ ν)) ∧
      ∃ mStar ∈ compactMapSet μ KY ∩ admissibleMapSet μ ν,
        IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, unregCost A B x (m x) ∂μ)
          (compactMapSet μ KY ∩ admissibleMapSet μ ν) mStar ∧
        (∫ x, unregCost A B x (mStar x) ∂μ) = compactWOTBlock μ ν A B) ∧
    compactWOTBlock μ ν A B =
      sSup ((fun u : C(convexHull ℝ KY, ℝ) ↦
          -(∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ) ''
        compactConvexPotentials KY) := by
  obtain ⟨hKY_ne, _, hν_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKY hsuppY
  let _ : CompactSpace (convexHull ℝ KY) :=
    isCompact_iff_compactSpace.mp (IsCompact.convexHull hKY)
  have hsub_adm : admissibleMapSet μ ν ⊆ compactMapSet μ KY :=
    admissibleMapSet_subset_compactMapSet hKY hsuppY
  have hinter_eq : compactMapSet μ KY ∩ admissibleMapSet μ ν = admissibleMapSet μ ν :=
    Set.inter_eq_self_of_subset_right hsub_adm
  have hmap_img : (fun π : Measure (Eucl dx × Eucl dy) ↦
      ∫ x, unregCost A B x (condMeanMap π x) ∂μ) '' { π | TauCeti.IsCoupling π μ ν } =
      (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, unregCost A B x (m x) ∂μ) '' admissibleMapSet μ ν := by
    ext r; constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨_, _, hm_lp, hm_mem⟩ := condMeanMap_memLp_and_convexOrder hν_lp hπ
      exact ⟨hm_lp.toLp (condMeanMap π), hm_mem,
        integral_congr_ae (hm_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨π, hπ, hae⟩ := exists_coupling_condMeanMap_ae_eq hν_lp hm
      exact ⟨π, hπ, integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  have hprimal_eq : compactWOTBlock μ ν A B =
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, unregCost A B x (m x) ∂μ) ''
        (compactMapSet μ KY ∩ admissibleMapSet μ ν)) := by
    rw [compactWOTBlock_def, barycentricWOTCost_def, hmap_img, hinter_eq]
  set Mset : Set (Lp (Eucl dy) 2 μ) := compactMapSet μ KY
  set WM : Set (WeakSpace ℝ (Lp (Eucl dy) 2 μ)) := toWeakSpace ℝ _ '' Mset
  set Uset : Set C(convexHull ℝ KY, ℝ) := compactConvexPotentials KY
  have hWM_ne : WM.Nonempty := (compactMapSet_nonempty μ hKY_ne).image _
  have hWM_conv : Convex ℝ WM := (convex_compactMapSet μ KY).linear_image
    (toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).toLinearMap
  have hWM_comp : IsCompact WM := by
    have hc := isWeaklyCompact_compactMapSet (μ := μ) hKY; rwa [isWeaklyCompact_def] at hc
  have hU_ne : Uset.Nonempty := ⟨0, zero_mem_compactConvexPotentials KY⟩
  have hU_conv : Convex ℝ Uset := convex_compactConvexPotentials KY
  let L0 : WeakSpace ℝ (Lp (Eucl dy) 2 μ) → C(convexHull ℝ KY, ℝ) → ℝ := fun w u ↦
    -(∫ y, evalOnHull u y ∂ν) +
      ∫ x, (evalOnHull u (((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) x) +
        unregCost A B x (((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) x)) ∂μ
  have hlsc_x : ∀ u ∈ Uset, LowerSemicontinuousOn (fun w ↦ L0 w u) WM := fun u hu ↦
    isWeaklyLSCOn_of_continuousOn_of_convexOn (isClosed_compactMapSet hKY)
      (convex_compactMapSet μ KY)
      (continuousOn_const.add (continuousOn_compact_primal_section hμ hKY A B u))
      ((convexOn_const (-(∫ y, evalOnHull u y ∂ν)) (convex_compactMapSet μ KY)).add
        (convexOn_compact_primal_section hμ hKY A hB hu))
  have hqconv_x : ∀ u ∈ Uset, QuasiconvexOn ℝ WM (fun w ↦ L0 w u) := fun u hu ↦ by
    have hconv := (convexOn_const (-(∫ y, evalOnHull u y ∂ν)) (convex_compactMapSet μ KY)).add
      (convexOn_compact_primal_section hμ hKY A hB hu)
    refine ConvexOn.quasiconvexOn ⟨hWM_conv, ?_⟩
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ a b ha hb hab
    dsimp only [L0]; rw [← map_smul, ← map_smul, ← map_add]
    simp only [LinearEquiv.symm_apply_apply]; exact hconv.2 hm₁ hm₂ ha hb hab
  have hL0_eval : ∀ (m : Lp (Eucl dy) 2 μ) (u : C(convexHull ℝ KY, ℝ)),
      L0 (toWeakSpace ℝ _ m) u = (∫ x, unregCost A B x (m x) ∂μ) +
        ((∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν) := fun m u ↦ by
    dsimp only [L0]; simp only [LinearEquiv.symm_apply_apply]
    rw [integral_add (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m))
      (integrable_unregCost_lp hμ A B m)]; ring
  have husc_y : ∀ w ∈ WM, UpperSemicontinuousOn (fun u ↦ L0 w u) Uset := by
    rintro _ ⟨m, _, rfl⟩
    have hcont : Continuous (fun u : C(convexHull ℝ KY, ℝ) ↦ L0 (toWeakSpace ℝ _ m) u) := by
      have heq : (fun u : C(convexHull ℝ KY, ℝ) ↦ L0 (toWeakSpace ℝ _ m) u) =
          fun u ↦ (∫ x, unregCost A B x (m x) ∂μ) +
            ((∫ x, evalOnHull u (m x) ∂μ) - ∫ y, evalOnHull u y ∂ν) := funext (hL0_eval m)
      rw [heq]; exact continuous_const.add (lipschitz_integral_evalOnHull_diff hKY m).continuous
    exact hcont.upperSemicontinuous.upperSemicontinuousOn Uset
  have hqconc_y : ∀ w ∈ WM, QuasiconcaveOn ℝ Uset (fun u ↦ L0 w u) := by
    rintro _ ⟨m, _, rfl⟩
    refine ConcaveOn.quasiconcaveOn ⟨hU_conv, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only; rw [hL0_eval m (a • u₁ + b • u₂), hL0_eval m u₁, hL0_eval m u₂]
    simp only [smul_eq_mul]
    have h1 : ∫ x, evalOnHull (a • u₁ + b • u₂) (m x) ∂μ =
        a * (∫ x, evalOnHull u₁ (m x) ∂μ) + b * ∫ x, evalOnHull u₂ (m x) ∂μ := by
      simp_rw [evalOnHull_add, evalOnHull_smul]
      rw [integral_add
        ((integrable_evalOnHull_comp hKY u₁ (Lp.aestronglyMeasurable m)).const_mul a)
        ((integrable_evalOnHull_comp hKY u₂ (Lp.aestronglyMeasurable m)).const_mul b),
        integral_const_mul, integral_const_mul]
    have h2 : ∫ y, evalOnHull (a • u₁ + b • u₂) y ∂ν =
        a * (∫ y, evalOnHull u₁ y ∂ν) + b * ∫ y, evalOnHull u₂ y ∂ν := by
      simp_rw [evalOnHull_add, evalOnHull_smul]
      rw [integral_add
        ((integrable_evalOnHull_comp hKY u₁ (f := fun y ↦ y)
          aestronglyMeasurable_id).const_mul a)
        ((integrable_evalOnHull_comp hKY u₂ (f := fun y ↦ y)
          aestronglyMeasurable_id).const_mul b),
        integral_const_mul, integral_const_mul]
    have h3 : a * (∫ x, unregCost A B x (m x) ∂μ) + b * (∫ x, unregCost A B x (m x) ∂μ) =
        ∫ x, unregCost A B x (m x) ∂μ := by rw [← add_mul, hab, one_mul]
    rw [h1, h2]; linarith
  obtain ⟨hminmax, wStar, hwStar_WM, hwStar_eq⟩ := sion_minimax_ereal hWM_ne hWM_conv hWM_comp
    hU_ne hU_conv hlsc_x hqconv_x husc_y hqconc_y
  rcases hwStar_WM with ⟨mStar, hmStar_M, rfl⟩
  have hsup_adm : ∀ m ∈ admissibleMapSet μ ν,
      (⨆ u ∈ Uset, (L0 (toWeakSpace ℝ _ m) u : EReal)) =
        ((∫ x, unregCost A B x (m x) ∂μ : ℝ) : EReal) := fun m hm_adm ↦ by
    refine le_antisymm (iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr (by
      rw [hL0_eval m u]
      linarith [((compact_convexOrder_indicator hKY hsuppY (hsub_adm hm_adm)).1.mp hm_adm) u hu]))
      (le_iSup₂_of_le 0 (zero_mem_compactConvexPotentials KY) (by
        rw [hL0_eval m 0]; simp [evalOnHull_zero]))
  have hsup_not : ∀ m ∈ Mset, m ∉ admissibleMapSet μ ν →
      (⨆ u ∈ Uset, (L0 (toWeakSpace ℝ _ m) u : EReal)) = ⊤ := fun m hm hnot ↦ by
    have htop := sup_add_evalOnHull_eq_top hKY hsuppY hm hnot (∫ x, unregCost A B x (m x) ∂μ)
    refine eq_top_iff.mpr (htop.symm.trans_le (iSup₂_le fun u hu ↦ ?_))
    refine le_iSup₂_of_le u hu (EReal.coe_le_coe_iff.mpr ?_)
    rw [hL0_eval m u]
  have hmStar_adm : mStar ∈ admissibleMapSet μ ν := by
    by_contra hnot
    obtain ⟨m₀, hm₀⟩ := admissibleMapSet_nonempty (μ := μ) hν_lp
    have hw₀_mem : toWeakSpace ℝ _ m₀ ∈ WM := ⟨m₀, hsub_adm hm₀, rfl⟩
    have hle : (⨅ w ∈ WM, ⨆ u ∈ Uset, (L0 w u : EReal)) ≤
        ((∫ x, unregCost A B x (m₀ x) ∂μ : ℝ) : EReal) :=
      (iInf₂_le (toWeakSpace ℝ _ m₀) hw₀_mem).trans_eq (hsup_adm m₀ hm₀)
    rw [← hwStar_eq, hsup_not mStar hmStar_M hnot] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  have hmStar_min_adm : IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, unregCost A B x (m x) ∂μ)
      (admissibleMapSet μ ν) mStar := isMinOn_iff.mpr fun m hm_adm ↦ by
    have hle := hwStar_eq.trans_le (iInf₂_le (toWeakSpace ℝ _ m) ⟨m, hsub_adm hm_adm, rfl⟩)
    rwa [hsup_adm mStar hmStar_adm, hsup_adm m hm_adm, EReal.coe_le_coe_iff] at hle
  have hmStar_eq_block : (∫ x, unregCost A B x (mStar x) ∂μ) = compactWOTBlock μ ν A B := by
    rw [hprimal_eq, hinter_eq]
    exact le_antisymm
      (le_csInf ⟨_, mStar, hmStar_adm, rfl⟩
        (by rintro _ ⟨m, hm, rfl⟩; exact isMinOn_iff.mp hmStar_min_adm m hm))
      (csInf_le ⟨_, by rintro _ ⟨m, hm, rfl⟩; exact isMinOn_iff.mp hmStar_min_adm m hm⟩
        ⟨mStar, hmStar_adm, rfl⟩)
  obtain ⟨πStar, hπStar, hae_πStar⟩ := exists_coupling_condMeanMap_ae_eq hν_lp hmStar_adm
  have hπStar_eq : (∫ x, unregCost A B x (condMeanMap πStar x) ∂μ) = compactWOTBlock μ ν A B :=
    (integral_congr_ae (hae_πStar.mono fun x hx ↦ by rw [hx])).trans hmStar_eq_block
  have hrhs_u : ∀ u ∈ Uset,
      (⨅ w ∈ WM, (L0 w u : EReal)) =
        ((-(∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ : ℝ) : EReal) :=
    fun u _ ↦ inf_compactMapSet_const_add_eq hμ hKY_ne hKY A B u _
  have hdual_ereal : ((compactWOTBlock μ ν A B : ℝ) : EReal) =
      ⨆ u ∈ Uset,
        ((-(∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ : ℝ) : EReal) := by
    rw [← hmStar_eq_block, ← hsup_adm mStar hmStar_adm, hwStar_eq, hminmax]
    exact iSup_congr fun u ↦ iSup_congr fun hu ↦ hrhs_u u hu
  have hU_bdd : BddAbove ((fun u : C(convexHull ℝ KY, ℝ) ↦
      -(∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ) '' Uset) := by
    refine ⟨compactWOTBlock μ ν A B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le u hu le_rfl).trans_eq hdual_ereal.symm)
  exact ⟨⟨πStar, hπStar, hπStar_eq⟩,
    ⟨hprimal_eq, mStar, ⟨hmStar_M, hmStar_adm⟩, hinter_eq.symm ▸ hmStar_min_adm, hmStar_eq_block⟩,
    EReal.coe_eq_coe_iff.mp (hdual_ereal.trans (ereal_coe_sSup_image_cd hU_ne hU_bdd).symm)⟩

/-- Compact weak optimal transport outer matrix envelope:
under compact support $\mathrm{supp}(\mu) \subset K_X$ and $\mathrm{supp}(\nu) \subset K_Y$,
$\mathrm{wIGW}^2(\mu, \nu) = \lVert S_\mu \rVert_F^2 + \inf_{A \in \mathcal{A}}
\sup_{B \in \mathcal{B}} \{ 2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2 +
\mathsf{W}_{A, B}^K(\mu, \nu) \}$. -/
theorem wigwSq_compact_wot_envelope {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KX : Set (Eucl dx)} {KY : Set (Eucl dy)}
    (hKX : IsCompact KX) (hKY : IsCompact KY)
    (hsuppX : μ.support ⊆ KX) (hsuppY : ν.support ⊆ KY) :
    wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun A ↦ sSup ((fun B ↦
          2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + compactWOTBlock μ ν A B) '' compactBallB KY)) ''
        compactBallA KX KY) := by
  obtain ⟨_, _, hμ_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKX hsuppX
  obtain ⟨hKY_ne, _, hν_lp, _⟩ := memLp_id_two_of_support_subset_isCompact hKY hsuppY
  rw [wigwSq_compact_dual hKX hKY hsuppX hsuppY]
  congr 2
  refine Set.image_congr fun A _ ↦ ?_
  set Yset := compactBallB KY ×ˢ compactConvexPotentials KY
  have hB_dual : ∀ B ∈ compactBallB KY,
      2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + compactWOTBlock μ ν A B =
        sSup ((fun u : C(convexHull ℝ KY, ℝ) ↦ compactDualFunc KY μ ν A B u) ''
          compactConvexPotentials KY) := fun B hB ↦ by
    obtain ⟨_, ⟨_, mStar, ⟨_, hmStar_adm⟩, _, _⟩, hdual_u⟩ :=
      compactWOTBlock_duality hμ_lp hKY hsuppY A (mem_compactBallB_iff.mp hB).1
    rw [hdual_u]
    set c0 : ℝ := 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2
    set g : C(convexHull ℝ KY, ℝ) → ℝ := fun u ↦
      -(∫ y, evalOnHull u y ∂ν) + ∫ x, compactQTransform KY A B u x ∂μ
    have hg_eq : ∀ u, compactDualFunc KY μ ν A B u = c0 + g u := fun u ↦ by
      rw [compactDualFunc_def]; dsimp only [c0, g]; ring
    simp_rw [hg_eq]
    have hU_ne : (compactConvexPotentials KY).Nonempty := ⟨0, zero_mem_compactConvexPotentials KY⟩
    have hg_bdd : BddAbove (g '' compactConvexPotentials KY) := by
      refine ⟨∫ x, unregCost A B x (mStar x) ∂μ, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have hle_Q : ∫ x, compactQTransform KY A B u x ∂μ ≤
          ∫ x, (evalOnHull u (mStar x) + unregCost A B x (mStar x)) ∂μ :=
        EReal.coe_le_coe_iff.mp
          ((inf_compactMapSet_eq_integral_Q hμ_lp hKY_ne hKY A B u).symm.trans_le
            (iInf₂_le mStar (admissibleMapSet_subset_compactMapSet hKY hsuppY hmStar_adm)))
      rw [integral_add (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable mStar))
        (integrable_unregCost_lp hμ_lp A B mStar)] at hle_Q
      have hcx := ((compact_convexOrder_indicator hKY hsuppY
        (admissibleMapSet_subset_compactMapSet hKY hsuppY hmStar_adm)).1.mp hmStar_adm) u hu
      dsimp only [g]; linarith
    have hcg_bdd : BddAbove ((fun u ↦ c0 + g u) '' compactConvexPotentials KY) := by
      obtain ⟨M0, hM0⟩ := hg_bdd
      exact ⟨c0 + M0, by rintro _ ⟨u, hu, rfl⟩; dsimp only; linarith [hM0 ⟨u, hu, rfl⟩]⟩
    refine le_antisymm ?_ (csSup_le (hU_ne.image _) (by
      rintro _ ⟨u, hu, rfl⟩; dsimp only; linarith [le_csSup hg_bdd ⟨u, hu, rfl⟩]))
    have hsub : sSup (g '' compactConvexPotentials KY) ≤
        sSup ((fun u ↦ c0 + g u) '' compactConvexPotentials KY) - c0 := by
      refine csSup_le (hU_ne.image g) ?_; rintro _ ⟨u, hu, rfl⟩
      linarith [le_csSup hcg_bdd ⟨u, hu, rfl⟩]
    linarith
  obtain ⟨m₀, hm₀⟩ := admissibleMapSet_nonempty (μ := μ) hν_lp
  have hD_le_m₀ : ∀ B ∈ compactBallB KY, ∀ u ∈ compactConvexPotentials KY,
      compactDualFunc KY μ ν A B u ≤
        2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m₀⟫ + ‖lpSecondMoment m₀‖ ^ 2 := fun B _ u hu ↦ by
    have hle_Q : ∫ x, compactQTransform KY A B u x ∂μ ≤
        ∫ x, (evalOnHull u (m₀ x) + unregCost A B x (m₀ x)) ∂μ :=
      EReal.coe_le_coe_iff.mp
        ((inf_compactMapSet_eq_integral_Q hμ_lp hKY_ne hKY A B u).symm.trans_le
          (iInf₂_le m₀ (admissibleMapSet_subset_compactMapSet hKY hsuppY hm₀)))
    rw [integral_add (integrable_evalOnHull_comp hKY u (Lp.aestronglyMeasurable m₀))
      (integrable_unregCost_lp hμ_lp A B m₀),
      integral_unregCost_eq_inner_moments hμ_lp (Lp.memLp m₀) A B,
      ← lpCrossMoment_def, ← lpSecondMoment_def] at hle_Q
    have hcx := ((compact_convexOrder_indicator hKY hsuppY
      (admissibleMapSet_subset_compactMapSet hKY hsuppY hm₀)).1.mp hm₀) u hu
    have hB_le : 2 * ⟪B, lpSecondMoment m₀⟫ - ‖B‖ ^ 2 ≤ ‖lpSecondMoment m₀‖ ^ 2 := by
      rw [two_mul_inner_sub_norm_sq B (lpSecondMoment m₀)]
      nlinarith [sq_nonneg ‖B - lpSecondMoment m₀‖]
    rw [compactDualFunc_def]; linarith
  have hY_ne : Yset.Nonempty :=
    ⟨(0, 0), zero_mem_compactBallB KY, zero_mem_compactConvexPotentials KY⟩
  have hY_bdd : BddAbove ((fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
      compactDualFunc KY μ ν A p.1 p.2) '' Yset) :=
    ⟨2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m₀⟫ + ‖lpSecondMoment m₀‖ ^ 2, by
      rintro _ ⟨⟨B, u⟩, ⟨hB, hu⟩, rfl⟩; exact hD_le_m₀ B hB u hu⟩
  have hB_ne : (compactBallB KY).Nonempty := ⟨0, zero_mem_compactBallB KY⟩
  have hB_bdd : BddAbove ((fun B ↦ 2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + compactWOTBlock μ ν A B) ''
      compactBallB KY) := by
    refine ⟨2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m₀⟫ + ‖lpSecondMoment m₀‖ ^ 2, ?_⟩
    rintro _ ⟨B, hB, rfl⟩; dsimp only; rw [hB_dual B hB]
    refine csSup_le ⟨_, 0, zero_mem_compactConvexPotentials KY, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; exact hD_le_m₀ B hB u hu
  refine le_antisymm ?_ ?_
  · refine csSup_le (hY_ne.image _) ?_
    rintro _ ⟨⟨B, u⟩, ⟨hB, hu⟩, rfl⟩
    have hu_bdd : BddAbove ((fun u' ↦ compactDualFunc KY μ ν A B u') ''
        compactConvexPotentials KY) :=
      ⟨2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m₀⟫ + ‖lpSecondMoment m₀‖ ^ 2, by
        rintro _ ⟨u', hu', rfl⟩; exact hD_le_m₀ B hB u' hu'⟩
    exact (le_csSup hu_bdd ⟨u, hu, rfl⟩).trans ((hB_dual B hB).symm.trans_le
      (le_csSup hB_bdd ⟨B, hB, rfl⟩))
  · refine csSup_le (hB_ne.image _) ?_
    rintro _ ⟨B, hB, rfl⟩; dsimp only; rw [hB_dual B hB]
    refine csSup_le ⟨_, 0, zero_mem_compactConvexPotentials KY, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; exact le_csSup hY_bdd ⟨(B, u), ⟨hB, hu⟩, rfl⟩

/-! ### Section 8.1: Unregularized matrix representation and singular-$B$ coercivity failure -/

/-- Unregularized matrix representation: for $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
(i) for each feasible $m \in \mathcal{C}_\nu$, the moment matrices $M_m \in \mathcal{A}_2(\mu, \nu)$
and $S_m \in \mathcal{B}_2(\nu)$ uniquely attain the constrained Fenchel problems and give
$\inf_{A \in \mathcal{A}_2} \sup_{B \in \mathcal{B}_2} \mathcal{H}_0(m, A, B) =
\lVert S_m \rVert_F^2 - 2 \lVert M_m \rVert_F^2 = \mathcal{H}_0(m, M_m, S_m)$, and
(ii) $\mathrm{wIGW}^2(\mu, \nu) - \lVert S_\mu \rVert_F^2$ equals both commuted inf-inf-sup
programs over $m \in \mathcal{C}_\nu$ and $A \in \mathcal{A}_2(\mu, \nu)$. -/
theorem unreg_map_matrix_representation {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    (∀ m ∈ admissibleMapSet μ ν,
      lpCrossMoment m ∈ outerBallA μ ν ∧
      lpSecondMoment m ∈ outerBallB ν ∧
      (∀ A ∈ outerBallA μ ν,
        sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          unregMapMatrixFunc μ m A (lpSecondMoment m) ∧
        ∀ B ∈ outerBallB ν,
          (unregMapMatrixFunc μ m A B =
            sSup ((fun B' ↦ unregMapMatrixFunc μ m A B') '' outerBallB ν) ↔
            B = lpSecondMoment m)) ∧
      sInf ((fun A ↦ sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
          outerBallA μ ν) =
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ∧
      unregMapMatrixFunc μ m (lpCrossMoment m) (lpSecondMoment m) =
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ∧
      ∀ A ∈ outerBallA μ ν,
        (sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ↔
          A = lpCrossMoment m)) ∧
    wigwSq μ ν - ‖secondMomentMatrix μ‖ ^ 2 =
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦
          sInf ((fun A ↦ sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
            outerBallA μ ν)) ''
        admissibleMapSet μ ν) ∧
    wigwSq μ ν - ‖secondMomentMatrix μ‖ ^ 2 =
      sInf ((fun A ↦
          sInf ((fun m : Lp (Eucl dy) 2 μ ↦
              sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
            admissibleMapSet μ ν)) ''
        outerBallA μ ν) := by
  have hH0_exp : ∀ (m : Lp (Eucl dy) 2 μ) (A : Matrix (Fin dx) (Fin dy) ℝ)
      (B : Matrix (Fin dy) (Fin dy) ℝ),
      unregMapMatrixFunc μ m A B =
        (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + (2 * ⟪B, lpSecondMoment m⟫ - ‖B‖ ^ 2) :=
    fun m A B ↦ by
      rw [unregMapMatrixFunc_def, integral_unregCost_eq_inner_moments hμ (Lp.memLp m) A B,
        lpCrossMoment_def, lpSecondMoment_def]
      ring
  have hpart1 : ∀ m ∈ admissibleMapSet μ ν,
      lpCrossMoment m ∈ outerBallA μ ν ∧
      lpSecondMoment m ∈ outerBallB ν ∧
      (∀ A ∈ outerBallA μ ν,
        sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          unregMapMatrixFunc μ m A (lpSecondMoment m) ∧
        ∀ B ∈ outerBallB ν,
          (unregMapMatrixFunc μ m A B =
            sSup ((fun B' ↦ unregMapMatrixFunc μ m A B') '' outerBallB ν) ↔
            B = lpSecondMoment m)) ∧
      sInf ((fun A ↦ sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
          outerBallA μ ν) =
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ∧
      unregMapMatrixFunc μ m (lpCrossMoment m) (lpSecondMoment m) =
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ∧
      ∀ A ∈ outerBallA μ ν,
        (sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ↔
          A = lpCrossMoment m) := fun m hm ↦ by
    obtain ⟨hm_norm_eq, hm_norm_le⟩ := norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm
    have hint_le : ∫ x, ‖m x‖ ^ 2 ∂μ ≤ secondMoment ν := hm_norm_eq ▸ hm_norm_le
    have hM_mem : lpCrossMoment m ∈ outerBallA μ ν := by
      rw [mem_outerBallA_iff, lpCrossMoment_def]
      exact (frobNorm_mapCrossMoment_le hμ (Lp.memLp m)).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hint_le (secondMoment_nonneg μ)))
    have hS_mem : lpSecondMoment m ∈ outerBallB ν := by
      rw [mem_outerBallB_iff, lpSecondMoment_def]
      exact ⟨posSemidef_mapSecondMoment (Lp.memLp m),
        (frobNorm_mapSecondMoment_le_integral (Lp.memLp m)).trans hint_le⟩
    have hsup_B : ∀ A : Matrix (Fin dx) (Fin dy) ℝ,
        sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + ‖lpSecondMoment m‖ ^ 2 := fun A ↦ by
      set cA : ℝ := 2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫
      have hle : ∀ B, unregMapMatrixFunc μ m A B ≤ cA + ‖lpSecondMoment m‖ ^ 2 := fun B ↦ by
        rw [hH0_exp, two_mul_inner_sub_norm_sq B (lpSecondMoment m)]
        nlinarith [sq_nonneg ‖B - lpSecondMoment m‖]
      have hat : unregMapMatrixFunc μ m A (lpSecondMoment m) = cA + ‖lpSecondMoment m‖ ^ 2 := by
        rw [hH0_exp, two_mul_inner_sub_norm_sq]; simp [cA]
      exact le_antisymm
        (csSup_le ⟨_, lpSecondMoment m, hS_mem, rfl⟩ (by rintro _ ⟨B, _, rfl⟩; exact hle B))
        (hat.symm.trans_le (le_csSup
          ⟨cA + ‖lpSecondMoment m‖ ^ 2, by rintro _ ⟨B, _, rfl⟩; exact hle B⟩
          ⟨lpSecondMoment m, hS_mem, rfl⟩))
    have hB_opt : ∀ A ∈ outerBallA μ ν,
        sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          unregMapMatrixFunc μ m A (lpSecondMoment m) ∧
        ∀ B ∈ outerBallB ν,
          (unregMapMatrixFunc μ m A B =
            sSup ((fun B' ↦ unregMapMatrixFunc μ m A B') '' outerBallB ν) ↔
            B = lpSecondMoment m) := fun A _ ↦ by
      rw [hsup_B A]
      have hat : unregMapMatrixFunc μ m A (lpSecondMoment m) =
          (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + ‖lpSecondMoment m‖ ^ 2 := by
        rw [hH0_exp, two_mul_inner_sub_norm_sq]; simp
      refine ⟨hat.symm, fun B _ ↦ ?_⟩
      rw [hH0_exp, two_mul_inner_sub_norm_sq B (lpSecondMoment m)]
      exact ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
        by rintro rfl; simp⟩
    have hinf_A : sInf ((fun A ↦ sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
        outerBallA μ ν) = ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 := by
      simp_rw [hsup_B]
      have hge : ∀ A, ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ≤
          (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + ‖lpSecondMoment m‖ ^ 2 := fun A ↦ by
        rw [two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
        nlinarith [sq_nonneg ‖A - lpCrossMoment m‖]
      have hat : (2 * ‖lpCrossMoment m‖ ^ 2 - 4 * ⟪lpCrossMoment m, lpCrossMoment m⟫) +
          ‖lpSecondMoment m‖ ^ 2 = ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 := by
        rw [two_mul_norm_sq_sub_four_inner, sub_self, norm_zero]; ring
      have hbdd_inf : BddBelow ((fun A ↦ (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) +
          ‖lpSecondMoment m‖ ^ 2) '' outerBallA μ ν) :=
        ⟨‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2, by rintro _ ⟨A, _, rfl⟩; exact hge A⟩
      have hmem_inf : (2 * ‖lpCrossMoment m‖ ^ 2 - 4 * ⟪lpCrossMoment m, lpCrossMoment m⟫) +
          ‖lpSecondMoment m‖ ^ 2 ∈
          (fun A ↦ (2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + ‖lpSecondMoment m‖ ^ 2) ''
            outerBallA μ ν := ⟨lpCrossMoment m, hM_mem, rfl⟩
      exact le_antisymm ((csInf_le hbdd_inf hmem_inf).trans_eq hat)
        (le_csInf ⟨_, hmem_inf⟩ (by rintro _ ⟨A, _, rfl⟩; exact hge A))
    have hval_MS : unregMapMatrixFunc μ m (lpCrossMoment m) (lpSecondMoment m) =
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 := by
      rw [hH0_exp, two_mul_norm_sq_sub_four_inner, two_mul_inner_sub_norm_sq,
        sub_self, sub_self, norm_zero, norm_zero]; ring
    have hA_opt : ∀ A ∈ outerBallA μ ν,
        (sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) =
          ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 ↔
          A = lpCrossMoment m) := fun A _ ↦ by
      rw [hsup_B A, two_mul_norm_sq_sub_four_inner A (lpCrossMoment m)]
      exact ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
        by rintro rfl; rw [sub_self, norm_zero]; ring⟩
    exact ⟨hM_mem, hS_mem, hB_opt, hinf_A, hval_MS, hA_opt⟩
  have heq1 : wigwSq μ ν - ‖secondMomentMatrix μ‖ ^ 2 =
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦
          sInf ((fun A ↦ sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
            outerBallA μ ν)) '' admissibleMapSet μ ν) := by
    have hmom := wigwSq_eq_moment_inf hμ hν
    have himg : (fun m : Lp (Eucl dy) 2 μ ↦
          sInf ((fun A ↦ sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
            outerBallA μ ν)) '' admissibleMapSet μ ν =
        (fun m : Lp (Eucl dy) 2 μ ↦ ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) ''
          admissibleMapSet μ ν := Set.image_congr fun m hm ↦ (hpart1 m hm).2.2.2.1
    rw [himg]; linarith
  have heq2 : wigwSq μ ν - ‖secondMomentMatrix μ‖ ^ 2 =
      sInf ((fun A ↦ sInf ((fun m : Lp (Eucl dy) 2 μ ↦
          sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν)) ''
            admissibleMapSet μ ν)) '' outerBallA μ ν) := by
    rw [heq1]
    refine sInf_comm_image_cd (admissibleMapSet_nonempty hν) ⟨0, zero_mem_outerBallA μ ν⟩
      ⟨-2 * (secondMoment μ * secondMoment ν), fun m hm A _ ↦ ?_⟩
    have hM_mem := mem_outerBallA_iff.mp (hpart1 m hm).1
    have hsq_M : ‖lpCrossMoment m‖ ^ 2 ≤ secondMoment μ * secondMoment ν :=
      (pow_le_pow_left₀ (norm_nonneg _) hM_mem 2).trans_eq
        (Real.sq_sqrt (mul_nonneg (secondMoment_nonneg μ) (secondMoment_nonneg ν)))
    have hge_MS : unregMapMatrixFunc μ m A (lpSecondMoment m) ≤
        sSup ((fun B ↦ unregMapMatrixFunc μ m A B) '' outerBallB ν) :=
      le_csSup ⟨(2 * ‖A‖ ^ 2 - 4 * ⟪A, lpCrossMoment m⟫) + ‖lpSecondMoment m‖ ^ 2, by
        rintro _ ⟨B, _, rfl⟩; dsimp only
        rw [hH0_exp, two_mul_inner_sub_norm_sq B (lpSecondMoment m)]
        nlinarith [sq_nonneg ‖B - lpSecondMoment m‖]⟩ ⟨lpSecondMoment m, (hpart1 m hm).2.1, rfl⟩
    rw [hH0_exp, two_mul_norm_sq_sub_four_inner A (lpCrossMoment m),
      two_mul_inner_sub_norm_sq] at hge_MS
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero] at hge_MS
    nlinarith [sq_nonneg ‖A - lpCrossMoment m‖, sq_nonneg ‖lpSecondMoment m‖]
  exact ⟨hpart1, heq1, heq2⟩

/-- Failure of uniform quadratic coercivity for `unregCost A B` when $B$ is singular:
(i) any nonzero kernel vector $v \in \ker B$ satisfies
$c_{A, B}^0(0, t v) = 0$; (ii) every singular matrix ($\det B = 0$) fails coercivity; and
(iii) $0 \in \mathcal{B}_2(\nu)$, so whenever $d_y \ge 1$, $\mathcal{B}_2(\nu)$ contains a singular
matrix at which `unregCost A B` fails coercivity for every $A$. -/
theorem unregCost_not_coercive_of_singular {dx dy : ℕ} (ν : Measure (Eucl dy))
    (A : Matrix (Fin dx) (Fin dy) ℝ) :
    (∀ {B : Matrix (Fin dy) (Fin dy) ℝ} {v : Eucl dy}, v ≠ 0 → B.toEuclideanLin v = 0 →
      (∀ t : ℝ, unregCost A B 0 (t • v) = 0) ∧
        ¬ ∃ α > 0, ∃ C : ℝ, ∀ (x : Eucl dx) (z : Eucl dy),
          α * ‖z‖ ^ 2 - C * (1 + ‖x‖ ^ 2) ≤ unregCost A B x z) ∧
    (∀ {B : Matrix (Fin dy) (Fin dy) ℝ}, B.det = 0 →
      ¬ ∃ α > 0, ∃ C : ℝ, ∀ (x : Eucl dx) (z : Eucl dy),
        α * ‖z‖ ^ 2 - C * (1 + ‖x‖ ^ 2) ≤ unregCost A B x z) ∧
    ((0 : Matrix (Fin dy) (Fin dy) ℝ) ∈ outerBallB ν ∧
      (0 < dy → ∃ B ∈ outerBallB ν, B.det = 0 ∧
        ¬ ∃ α > 0, ∃ C : ℝ, ∀ (x : Eucl dx) (z : Eucl dy),
          α * ‖z‖ ^ 2 - C * (1 + ‖x‖ ^ 2) ≤ unregCost A B x z)) := by
  have hker : ∀ {B : Matrix (Fin dy) (Fin dy) ℝ} {v : Eucl dy}, v ≠ 0 → B.toEuclideanLin v = 0 →
      (∀ t : ℝ, unregCost A B 0 (t • v) = 0) ∧
        ¬ ∃ α > 0, ∃ C : ℝ, ∀ (x : Eucl dx) (z : Eucl dy),
          α * ‖z‖ ^ 2 - C * (1 + ‖x‖ ^ 2) ≤ unregCost A B x z := fun {B v} hv hBv ↦ by
    have hray : ∀ t : ℝ, unregCost A B 0 (t • v) = 0 := fun t ↦ by
      rw [unregCost_def, map_smul, hBv, smul_zero, inner_zero_right, map_zero, inner_zero_right]
      ring
    refine ⟨hray, fun ⟨α, hα, C, hcoerc⟩ ↦ ?_⟩
    have hαv : 0 < α * ‖v‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hv))
    set t : ℝ := max 1 ((|C| + 1) / (α * ‖v‖ ^ 2))
    have ht1 : 1 ≤ t := le_max_left _ _
    have hle := hcoerc 0 (t • v)
    rw [hray t, norm_zero, zero_pow two_ne_zero, add_zero, mul_one, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hle
    have ht_sq : t ≤ t ^ 2 := by nlinarith
    have h1 : |C| + 1 ≤ t * (α * ‖v‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((|C| + 1) / (α * ‖v‖ ^ 2))) hαv.le
      rwa [div_mul_cancel₀ _ hαv.ne'] at hm
    have h2 : t * (α * ‖v‖ ^ 2) ≤ α * (t ^ 2 * ‖v‖ ^ 2) := by nlinarith
    linarith [le_abs_self C]
  have hdet : ∀ {B : Matrix (Fin dy) (Fin dy) ℝ}, B.det = 0 →
      ¬ ∃ α > 0, ∃ C : ℝ, ∀ (x : Eucl dx) (z : Eucl dy),
        α * ‖z‖ ^ 2 - C * (1 + ‖x‖ ^ 2) ≤ unregCost A B x z := fun {B} hB0 ↦ by
    obtain ⟨w, hw_ne, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB0
    let v : Eucl dy := WithLp.toLp 2 w
    have hv_ne : v ≠ 0 := fun hv0 ↦ hw_ne (funext fun i ↦ congrArg (fun u : Eucl dy ↦ u i) hv0)
    have hBv : B.toEuclideanLin v = 0 := by ext i; simp [v, Matrix.toLpLin_apply, hBw]
    exact (hker hv_ne hBv).2
  refine ⟨hker, hdet, zero_mem_outerBallB ν, fun hdy ↦ ?_⟩
  let _ : Nonempty (Fin dy) := Fin.pos_iff_nonempty.mp hdy
  have hdet0 : (0 : Matrix (Fin dy) (Fin dy) ℝ).det = 0 := Matrix.det_zero
  exact ⟨0, zero_mem_outerBallB ν, hdet0, hdet hdet0⟩

end Papers.arxiv_2608_25145
end
