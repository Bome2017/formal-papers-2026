module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dilworth, Denka Kutzarova, Mikhail
   Ostrovskii, Thomas Speckhofer, "Quotients of $L_1$ by subsequences of the Haar system have
   cotype 2", arXiv:2609.31542, https://arxiv.org/abs/2609.31542v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Transform.Basic
public import Papers.arxiv_2609_31542.HaarSystem

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Weighted Orthogonal Projections and Dyadic Tree Recursion

This module formalizes the first half of Section 2 of Dilworth, Kutzarova, Ostrovskii, and
Speckhofer, *Quotients of $L_1$ by subsequences of the Haar system have cotype 2*
(`arXiv:2609.31542v1`):

1. The $w$-weighted inner product $\langle f, g \rangle_w = \int f g / w$ (`weightedHaarInner`) on
   the finite-level Haar subspace $L_1^N$ for a strictly positive weight $w \in L_1^N$, with
   symmetry, bilinearity, disjoint-support orthogonality, and positive definiteness on $L_1^N$.
2. Finite-dimensional $w$-orthogonal projections `weightedSubspaceProj` onto subspaces of $L_1^N$
   and the complementary weighted Haar projection $P_w$ (`weightedHaarProj`) onto $Y^{\perp_w}$ for
   $Y = \mathrm{span}\{h_I : I \in \mathcal{A}\}$.
3. The local Haar subspaces $Y_I$ (`localHaarSpan`), dyadic tree functions
   $b_I = \mathbf{1}_I - P_{Y_I} \mathbf{1}_I$ (`weightedTreeFunc`), orthogonalized Haar vectors
   $k_I = h_I - P_{D_I} h_I$ (`weightedOrthogHaar`), explicit downward tree recursions for
   $I \notin \mathcal{A}$ and $I \in \mathcal{A}$, strict positivity of $b_I$ on $I$ and of
   $b = P_w \mathbf{1}_{[0, 1)}$ on $[0, 1)$, and the $w$-orthogonal basis $(k_J)$ of $Y$.

## Main declarations

* `Papers.arxiv_2609_31542.weightedHaarInner`: weighted bilinear form
  $\langle f, g \rangle_w = \int f g / w$ evaluated on canonical level-$N$ step representatives.
* `Papers.arxiv_2609_31542.weightedSubspaceProj`,
  `Papers.arxiv_2609_31542.weightedHaarProj`: $w$-orthogonal projection onto a submodule of
  $L_1^N$ and complementary projection $P_w$ onto $Y^{\perp_w}$.
* `Papers.arxiv_2609_31542.localHaarSpan`, `Papers.arxiv_2609_31542.weightedTreeFunc`,
  `Papers.arxiv_2609_31542.weightedOrthogHaar`: local Haar subspaces $Y_I$, tree functions
  $b_I$, and orthogonalized Haar basis functions $k_I$.

## Source correspondence

* `main.tex` (Section 2, lines 133–217):
  - `\label{eq:inner-product}`: `Papers.arxiv_2609_31542.weightedHaarInner`,
    `Papers.arxiv_2609_31542.weightedHaarInner_eq_integral`,
    `Papers.arxiv_2609_31542.weightedHaarInner_self_eq_zero_iff`.
  - `\label{eq:P}`: `Papers.arxiv_2609_31542.weightedHaarProj`,
    `Papers.arxiv_2609_31542.weightedHaarProj_eq_zero_of_mem_haarSpan`,
    `Papers.arxiv_2609_31542.weightedHaarProj_sub_self_mem_haarSpan`,
    `Papers.arxiv_2609_31542.weightedHaarInner_weightedHaarProj_eq_zero`.
  - `\label{eq:b-A-compl}`: `Papers.arxiv_2609_31542.weightedTreeFunc_eq_add_of_notMem`.
  - `\label{eq:kI-A}`: `Papers.arxiv_2609_31542.weightedOrthogHaar_eq_sub_weightedTreeFunc`.
  - `\label{eq:b-A}`: `Papers.arxiv_2609_31542.weightedTreeFunc_eq_smul_add_of_mem`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace Papers.arxiv_2609_31542

namespace Papers.arxiv_2609_31542

/-! ### 1. Weighted Inner Product on $L_1^N$ -/

/-- Atom-average functional on level $N + 1$, giving the value of `haarLevelRep N f` on
`dyadicAtom (N + 1) j`. -/
noncomputable def atomAvgLM (N : ℕ) :
    Lp ℝ 1 unitIntervalMeasure →ₗ[ℝ] (Fin (2 ^ (N + 1)) → ℝ) where
  toFun f j := (2 : ℝ) ^ (N + 1) * ∫ t in dyadicAtom (N + 1) j, f t ∂unitIntervalMeasure
  map_add' f g := by
    ext j
    have hae := ae_restrict_of_ae (s := dyadicAtom (N + 1) j) (Lp.coeFn_add f g)
    rw [Pi.add_apply, integral_congr_ae hae, Pi.add_def,
      integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn,
      mul_add]
  map_smul' r f := by
    ext j
    have hae := ae_restrict_of_ae (s := dyadicAtom (N + 1) j) (Lp.coeFn_smul r f)
    rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, integral_congr_ae hae, Pi.smul_def]
    simp only [smul_eq_mul, integral_const_mul]; ring

/-- Evaluation of `atomAvgLM N f j` on the level-$(N + 1)$ dyadic atom `dyadicAtom (N + 1) j`. -/
@[simp, grind =]
theorem atomAvgLM_apply (N : ℕ) (f : Lp ℝ 1 unitIntervalMeasure) (j : Fin (2 ^ (N + 1))) :
    atomAvgLM N f j = (2 : ℝ) ^ (N + 1) * ∫ t in dyadicAtom (N + 1) j, f t ∂unitIntervalMeasure :=
  (rfl)

/-- For $w \in L_1^N$ almost everywhere strictly positive, every level-$(N + 1)$ atom average
`atomAvgLM N w j` is strictly positive. -/
theorem atomAvgLM_pos {N : ℕ} {w : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (j : Fin (2 ^ (N + 1))) : 0 < atomAvgLM N w j := by
  obtain ⟨x, hx⟩ := dyadicAtom_nonempty (N + 1) j
  have hpos := (ae_pos_iff_forall_haarLevelRep_pos hw_mem).mp hw_pos x
    (dyadicAtom_subset_unitIntervalIco (N + 1) j hx)
  rwa [haarLevelRep_of_mem_dyadicAtom N w hx] at hpos

/-- The weighted bilinear form $\langle f, g \rangle_w = \int_{[0, 1)} f g / w\,dt$, evaluated on
canonical level-$N$ step representatives `haarLevelRep N`. -/
noncomputable def weightedHaarInner (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) : ℝ :=
  ∫ t, haarLevelRep N f t * haarLevelRep N g t / haarLevelRep N w t ∂unitIntervalMeasure

/-- Definitional equation for `weightedHaarInner`. -/
theorem weightedHaarInner_def (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f g =
      ∫ t, haarLevelRep N f t * haarLevelRep N g t / haarLevelRep N w t ∂unitIntervalMeasure := by
  rfl

/-- Decomposition of the pointwise step-representative quotient $f g / w$ on $[0, 1)$ as a sum of
atomic indicator functions. -/
theorem stepQuotient_eq_sum_indicator (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) (t : ℝ) :
    haarLevelRep N f t * haarLevelRep N g t / haarLevelRep N w t =
      ∑ j : Fin (2 ^ (N + 1)), (dyadicAtom (N + 1) j).indicator
        (fun _ ↦ atomAvgLM N f j * atomAvgLM N g j / atomAvgLM N w j) t := by
  by_cases ht : t ∈ unitIntervalIco
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ ht)
    rw [haarLevelRep_of_mem_dyadicAtom N f hj, haarLevelRep_of_mem_dyadicAtom N g hj,
      haarLevelRep_of_mem_dyadicAtom N w hj,
      Finset.sum_eq_single j
        (fun i _ hij ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne hij.symm) hj) _)
        (fun h ↦ (h (Finset.mem_univ j)).elim),
      Set.indicator_of_mem hj]; rfl
  · rw [haarLevelRep_of_notMem_unitIntervalIco N f ht,
      haarLevelRep_of_notMem_unitIntervalIco N g ht,
      haarLevelRep_of_notMem_unitIntervalIco N w ht, zero_mul, zero_div]; symm
    exact Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun hj ↦ ht (dyadicAtom_subset_unitIntervalIco (N + 1) j hj)) _

private lemma weightedHaarInner_eq_atom_sum (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f g = ∑ j : Fin (2 ^ (N + 1)),
      ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) * (atomAvgLM N f j * atomAvgLM N g j / atomAvgLM N w j) := by
  rw [weightedHaarInner_def]
  have hfn : (fun t ↦ haarLevelRep N f t * haarLevelRep N g t / haarLevelRep N w t) =
      fun t ↦ ∑ j : Fin (2 ^ (N + 1)), (dyadicAtom (N + 1) j).indicator
        (fun _ ↦ atomAvgLM N f j * atomAvgLM N g j / atomAvgLM N w j) t :=
    funext (stepQuotient_eq_sum_indicator N w f g)
  rw [hfn, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_const _).indicator (measurableSet_dyadicAtom (N + 1) j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator (measurableSet_dyadicAtom (N + 1) j), setIntegral_const, smul_eq_mul,
    unitIntervalMeasure_real_dyadicAtom]

/-- For $w, f, g \in L_1^N$, `weightedHaarInner N w f g` equals the direct integral
$\int f(t) g(t) / w(t)\,d\mu_{[0,1)}(t)$. -/
theorem weightedHaarInner_eq_integral {N : ℕ} {w f g : Lp ℝ 1 unitIntervalMeasure}
    (hw : w ∈ haarLevelSubspace N) (hf : f ∈ haarLevelSubspace N) (hg : g ∈ haarLevelSubspace N) :
    weightedHaarInner N w f g = ∫ t, f t * g t / w t ∂unitIntervalMeasure := by
  rw [weightedHaarInner_def]
  refine integral_congr_ae ?_
  filter_upwards [haarLevelRep_ae_eq hw, haarLevelRep_ae_eq hf, haarLevelRep_ae_eq hg]
    with t hwt hft hgt
  rw [hft, hgt, hwt]

/-- Symmetry of the weighted bilinear form `weightedHaarInner`. -/
theorem weightedHaarInner_comm (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f g = weightedHaarInner N w g f := by
  simp only [weightedHaarInner_def, mul_comm (haarLevelRep N f _)]

@[simp] theorem weightedHaarInner_zero_left (N : ℕ) (w g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w 0 g = 0 := by simp [weightedHaarInner_eq_atom_sum]

@[simp] theorem weightedHaarInner_zero_right (N : ℕ) (w f : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f 0 = 0 := by simp [weightedHaarInner_eq_atom_sum]

/-- Additivity of `weightedHaarInner` in the first argument. -/
theorem weightedHaarInner_add_left (N : ℕ) (w f₁ f₂ g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w (f₁ + f₂) g =
      weightedHaarInner N w f₁ g + weightedHaarInner N w f₂ g := by
  simp only [weightedHaarInner_eq_atom_sum, map_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additivity of `weightedHaarInner` in the second argument. -/
theorem weightedHaarInner_add_right (N : ℕ) (w f g₁ g₂ : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f (g₁ + g₂) =
      weightedHaarInner N w f g₁ + weightedHaarInner N w f g₂ := by
  rw [weightedHaarInner_comm, weightedHaarInner_add_left, weightedHaarInner_comm N w g₁,
    weightedHaarInner_comm N w g₂]

/-- Scalar homogeneity of `weightedHaarInner` in the first argument. -/
theorem weightedHaarInner_smul_left (N : ℕ) (w : Lp ℝ 1 unitIntervalMeasure) (r : ℝ)
    (f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w (r • f) g = r * weightedHaarInner N w f g := by
  simp only [weightedHaarInner_eq_atom_sum, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `weightedHaarInner` in the second argument. -/
theorem weightedHaarInner_smul_right (N : ℕ) (w : Lp ℝ 1 unitIntervalMeasure) (r : ℝ)
    (f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f (r • g) = r * weightedHaarInner N w f g := by
  rw [weightedHaarInner_comm, weightedHaarInner_smul_left, weightedHaarInner_comm]

@[simp] theorem weightedHaarInner_neg_left (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w (-f) g = -weightedHaarInner N w f g := by
  simpa using weightedHaarInner_smul_left N w (-1 : ℝ) f g

@[simp] theorem weightedHaarInner_neg_right (N : ℕ) (w f g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f (-g) = -weightedHaarInner N w f g := by
  simpa using weightedHaarInner_smul_right N w (-1 : ℝ) f g

/-- Subtraction linearity of `weightedHaarInner` in the first argument. -/
theorem weightedHaarInner_sub_left (N : ℕ) (w f₁ f₂ g : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w (f₁ - f₂) g =
      weightedHaarInner N w f₁ g - weightedHaarInner N w f₂ g := by
  rw [sub_eq_add_neg, weightedHaarInner_add_left, weightedHaarInner_neg_left, ← sub_eq_add_neg]

/-- Subtraction linearity of `weightedHaarInner` in the second argument. -/
theorem weightedHaarInner_sub_right (N : ℕ) (w f g₁ g₂ : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarInner N w f (g₁ - g₂) =
      weightedHaarInner N w f g₁ - weightedHaarInner N w f g₂ := by
  rw [sub_eq_add_neg, weightedHaarInner_add_right, weightedHaarInner_neg_right, ← sub_eq_add_neg]

/-- If `haarLevelRep N f` and `haarLevelRep N g` have disjoint supports inside `[0, 1)`, then `f`
and `g` are orthogonal under `weightedHaarInner N w`. -/
theorem weightedHaarInner_eq_zero_of_disjoint_haarLevelRep {N : ℕ}
    (w : Lp ℝ 1 unitIntervalMeasure) {f g : Lp ℝ 1 unitIntervalMeasure}
    (hdisj : ∀ t ∈ unitIntervalIco, haarLevelRep N f t = 0 ∨ haarLevelRep N g t = 0) :
    weightedHaarInner N w f g = 0 := by
  rw [weightedHaarInner_eq_atom_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨x, hx⟩ := dyadicAtom_nonempty (N + 1) j
  rcases hdisj x (dyadicAtom_subset_unitIntervalIco (N + 1) j hx) with hf0 | hg0
  · rw [haarLevelRep_of_mem_dyadicAtom N f hx] at hf0
    rw [show atomAvgLM N f j = 0 from hf0, zero_mul, zero_div, mul_zero]
  · rw [haarLevelRep_of_mem_dyadicAtom N g hx] at hg0
    rw [show atomAvgLM N g j = 0 from hg0, mul_zero, zero_div, mul_zero]

/-- Nonnegativity $\langle f, f \rangle_w \ge 0$ when $w \in L_1^N$ is almost everywhere strictly
positive. -/
theorem weightedHaarInner_self_nonneg {N : ℕ} {w : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (f : Lp ℝ 1 unitIntervalMeasure) : 0 ≤ weightedHaarInner N w f f := by
  rw [weightedHaarInner_eq_atom_sum]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (div_nonneg (mul_self_nonneg _) (atomAvgLM_pos hw_mem hw_pos j).le)

/-- Positive definiteness of `weightedHaarInner N w` on $L_1^N$: for $f \in L_1^N$ and strictly
positive $w \in L_1^N$, $\langle f, f \rangle_w = 0$ iff $f = 0$. -/
theorem weightedHaarInner_self_eq_zero_iff {N : ℕ} {w f : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) : weightedHaarInner N w f f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf0 ↦ by subst hf0; simp⟩
  rw [weightedHaarInner_eq_atom_sum] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
    mul_nonneg (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (N + 1))
      (div_nonneg (mul_self_nonneg (atomAvgLM N f j)) (atomAvgLM_pos hw_mem hw_pos j).le)).mp h0
  have hc0 : (dyadicStepEquiv N).symm ⟨f, hf⟩ = 0 := by
    ext j
    have hdiv0 := (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_left (by positivity)
    exact mul_self_eq_zero.mp
      ((div_eq_zero_iff.mp hdiv0).resolve_right (atomAvgLM_pos hw_mem hw_pos j).ne')
  exact congrArg Subtype.val ((dyadicStepEquiv N).symm.injective (hc0.trans (map_zero _).symm))

/-- Strict positivity $\langle f, f \rangle_w > 0$ for every nonzero $f \in L_1^N$ when
$w \in L_1^N$ is almost everywhere strictly positive. -/
theorem weightedHaarInner_self_pos {N : ℕ} {w f : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) (hf0 : f ≠ 0) : 0 < weightedHaarInner N w f f :=
  lt_of_le_of_ne (weightedHaarInner_self_nonneg hw_mem hw_pos f)
    (Ne.symm ((weightedHaarInner_self_eq_zero_iff hw_mem hw_pos hf).not.mpr hf0))

/-! ### 2. Weighted Orthogonal Projections on $L_1^N$ -/

private noncomputable def atomPosWeight (N : ℕ) (w : Lp ℝ 1 unitIntervalMeasure)
    (j : Fin (2 ^ (N + 1))) : ℝ :=
  if 0 < atomAvgLM N w j then ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) / atomAvgLM N w j else 1

private lemma atomPosWeight_pos (N : ℕ) (w : Lp ℝ 1 unitIntervalMeasure)
    (j : Fin (2 ^ (N + 1))) : 0 < atomPosWeight N w j := by
  dsimp [atomPosWeight]; split_ifs with h
  · exact div_pos (by positivity) h
  · exact zero_lt_one

private noncomputable def weightedEuclideanEquiv (N : ℕ) (w : Lp ℝ 1 unitIntervalMeasure) :
    haarLevelSubspace N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ (N + 1))) where
  toFun f := WithLp.toLp 2 fun j ↦
    Real.sqrt (atomPosWeight N w j) * (dyadicStepEquiv N).symm f j
  map_add' f g := by ext j; simp only [map_add, Pi.add_apply, mul_add, WithLp.ofLp_add]
  map_smul' r f := by
    ext j; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, WithLp.ofLp_smul]
    ring
  invFun v := dyadicStepEquiv N fun j ↦
    (Real.sqrt (atomPosWeight N w j))⁻¹ * WithLp.ofLp v j
  left_inv f := by
    have hfun : (fun j ↦ (Real.sqrt (atomPosWeight N w j))⁻¹ *
        (Real.sqrt (atomPosWeight N w j) * (dyadicStepEquiv N).symm f j)) =
        (dyadicStepEquiv N).symm f := by
      ext j; exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (atomPosWeight_pos N w j)).ne' _
    exact (congrArg (dyadicStepEquiv N) hfun).trans ((dyadicStepEquiv N).apply_symm_apply f)
  right_inv v := by
    ext j; simp only [LinearEquiv.symm_apply_apply]
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (atomPosWeight_pos N w j)).ne' _

private lemma inner_weightedEuclideanEquiv {N : ℕ} {w : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (f g : haarLevelSubspace N) :
    ⟪weightedEuclideanEquiv N w f, weightedEuclideanEquiv N w g⟫ = weightedHaarInner N w f g := by
  rw [PiLp.inner_apply, weightedHaarInner_eq_atom_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  have hof : ∀ h : haarLevelSubspace N, WithLp.ofLp (weightedEuclideanEquiv N w h) j =
      Real.sqrt (atomPosWeight N w j) *
        atomAvgLM N (h : Lp ℝ 1 unitIntervalMeasure) j := fun _ ↦ rfl
  have hsq : Real.sqrt (atomPosWeight N w j) * Real.sqrt (atomPosWeight N w j) =
      ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) / atomAvgLM N w j := by
    rw [Real.mul_self_sqrt (atomPosWeight_pos N w j).le]
    exact ite_eq_left (atomAvgLM_pos hw_mem hw_pos j)
  rw [hof f, hof g]
  calc
    Real.sqrt (atomPosWeight N w j) * atomAvgLM N g j *
        (Real.sqrt (atomPosWeight N w j) * atomAvgLM N f j)
      = (Real.sqrt (atomPosWeight N w j) * Real.sqrt (atomPosWeight N w j)) *
          (atomAvgLM N f j * atomAvgLM N g j) := by ring
    _ = ((1 : ℝ) / (2 : ℝ) ^ (N + 1)) *
          (atomAvgLM N f j * atomAvgLM N g j / atomAvgLM N w j) := by rw [hsq]; ring

private noncomputable def stepProjLM (N : ℕ) :
    Lp ℝ 1 unitIntervalMeasure →ₗ[ℝ] haarLevelSubspace N :=
  (dyadicStepEquiv N).toLinearMap.comp (atomAvgLM N)

private lemma stepProjLM_of_mem {N : ℕ} {f : Lp ℝ 1 unitIntervalMeasure}
    (hf : f ∈ haarLevelSubspace N) : stepProjLM N f = ⟨f, hf⟩ :=
  (dyadicStepEquiv N).apply_symm_apply ⟨f, hf⟩

/-- The $w$-orthogonal projection onto $U \cap L_1^N$ as a linear map on $L_1([0, 1))$. When
$U \le L_1^N$ and $w \in L_1^N$ is almost everywhere strictly positive,
`weightedSubspaceProj N U w` maps every $f \in L_1^N$ to its unique $w$-orthogonal projection in
$U$. -/
noncomputable def weightedSubspaceProj (N : ℕ)
    (U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure)) (w : Lp ℝ 1 unitIntervalMeasure) :
    Lp ℝ 1 unitIntervalMeasure →ₗ[ℝ] Lp ℝ 1 unitIntervalMeasure :=
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (2 ^ (N + 1)))) :=
    (U.comap (haarLevelSubspace N).subtype).map (weightedEuclideanEquiv N w).toLinearMap
  (haarLevelSubspace N).subtype.comp ((weightedEuclideanEquiv N w).symm.toLinearMap.comp
    (K.starProjection.toLinearMap.comp
      ((weightedEuclideanEquiv N w).toLinearMap.comp (stepProjLM N))))

/-- Every value of `weightedSubspaceProj N U w` lies in $U$. -/
theorem weightedSubspaceProj_mem (N : ℕ) (U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure))
    (w f : Lp ℝ 1 unitIntervalMeasure) : weightedSubspaceProj N U w f ∈ U := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (2 ^ (N + 1)))) :=
    (U.comap (haarLevelSubspace N).subtype).map (weightedEuclideanEquiv N w).toLinearMap
  obtain ⟨u, huU, huEq⟩ := Submodule.mem_map.mp
    (Submodule.starProjection_apply_mem K (weightedEuclideanEquiv N w (stepProjLM N f)))
  have hsymm : (weightedEuclideanEquiv N w).symm
      (K.starProjection (weightedEuclideanEquiv N w (stepProjLM N f))) = u := by
    rw [← huEq]; exact (weightedEuclideanEquiv N w).symm_apply_apply u
  change (((weightedEuclideanEquiv N w).symm
    (K.starProjection (weightedEuclideanEquiv N w (stepProjLM N f))) : haarLevelSubspace N) :
      Lp ℝ 1 unitIntervalMeasure) ∈ U
  rwa [hsymm]

/-- Every value of `weightedSubspaceProj N U w` lies in `haarLevelSubspace N`. -/
theorem weightedSubspaceProj_mem_haarLevelSubspace (N : ℕ)
    (U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure)) (w f : Lp ℝ 1 unitIntervalMeasure) :
    weightedSubspaceProj N U w f ∈ haarLevelSubspace N := by
  dsimp [weightedSubspaceProj]; exact Subtype.prop _

@[simp] theorem weightedSubspaceProj_bot (N : ℕ) (w : Lp ℝ 1 unitIntervalMeasure) :
    weightedSubspaceProj N ⊥ w = 0 :=
  LinearMap.ext fun f ↦ (Submodule.mem_bot ℝ).mp (weightedSubspaceProj_mem N ⊥ w f)

/-- `weightedSubspaceProj N U w` fixes every element of $U \cap L_1^N$. -/
theorem weightedSubspaceProj_eq_self {N : ℕ} {U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure)}
    (w : Lp ℝ 1 unitIntervalMeasure) {u : Lp ℝ 1 unitIntervalMeasure}
    (hu : u ∈ U) (huN : u ∈ haarLevelSubspace N) : weightedSubspaceProj N U w u = u := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (2 ^ (N + 1)))) :=
    (U.comap (haarLevelSubspace N).subtype).map (weightedEuclideanEquiv N w).toLinearMap
  have hproj : K.starProjection (weightedEuclideanEquiv N w ⟨u, huN⟩) =
      weightedEuclideanEquiv N w ⟨u, huN⟩ :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_map.mpr ⟨⟨u, huN⟩, hu, rfl⟩)
  change (((weightedEuclideanEquiv N w).symm
    (K.starProjection (weightedEuclideanEquiv N w (stepProjLM N u))) : haarLevelSubspace N) :
      Lp ℝ 1 unitIntervalMeasure) = u
  rw [stepProjLM_of_mem huN, hproj, LinearEquiv.symm_apply_apply]

/-- Orthogonality of the residual $f - P_U f$ to $U \cap L_1^N$ under `weightedHaarInner N w`. -/
theorem weightedHaarInner_sub_weightedSubspaceProj_eq_zero {N : ℕ}
    {U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure)} {w f u : Lp ℝ 1 unitIntervalMeasure}
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) (hu : u ∈ U) (huN : u ∈ haarLevelSubspace N) :
    weightedHaarInner N w (f - weightedSubspaceProj N U w f) u = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin (2 ^ (N + 1)))) :=
    (U.comap (haarLevelSubspace N).subtype).map (weightedEuclideanEquiv N w).toLinearMap
  let pf : haarLevelSubspace N :=
    (weightedEuclideanEquiv N w).symm (K.starProjection (weightedEuclideanEquiv N w ⟨f, hf⟩))
  have hpf_eq : weightedSubspaceProj N U w f = (pf : Lp ℝ 1 unitIntervalMeasure) := by
    change (((weightedEuclideanEquiv N w).symm
      (K.starProjection (weightedEuclideanEquiv N w (stepProjLM N f))) : haarLevelSubspace N) :
        Lp ℝ 1 unitIntervalMeasure) = pf
    rw [stepProjLM_of_mem hf]
  rw [hpf_eq]
  change weightedHaarInner N w ((⟨f, hf⟩ - pf : haarLevelSubspace N) : Lp ℝ 1 unitIntervalMeasure)
    u = 0
  rw [← inner_weightedEuclideanEquiv hw_mem hw_pos (⟨f, hf⟩ - pf) ⟨u, huN⟩, map_sub,
    (weightedEuclideanEquiv N w).apply_symm_apply]
  exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_map.mpr ⟨⟨u, huN⟩, hu, rfl⟩)

/-- Uniqueness of the $w$-orthogonal projection onto $U \le L_1^N$: if $p \in U$ satisfies
$\langle f - p, u \rangle_w = 0$ for all $u \in U$, then
$p = \mathrm{weightedSubspaceProj}\,N\,U\,w\,f$. -/
theorem eq_weightedSubspaceProj_of_mem_of_inner_eq_zero {N : ℕ}
    {U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure)} {w f p : Lp ℝ 1 unitIntervalMeasure}
    (hU : U ≤ haarLevelSubspace N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) (hp : p ∈ U)
    (hortho : ∀ u ∈ U, weightedHaarInner N w (f - p) u = 0) :
    weightedSubspaceProj N U w f = p := by
  let d := weightedSubspaceProj N U w f - p
  have hdU : d ∈ U := U.sub_mem (weightedSubspaceProj_mem N U w f) hp
  have hdN : d ∈ haarLevelSubspace N := hU hdU
  have hinner : weightedHaarInner N w d d = 0 := by
    have hsplit : weightedSubspaceProj N U w f - p =
        (f - p) - (f - weightedSubspaceProj N U w f) := by abel
    calc
      weightedHaarInner N w d d =
          weightedHaarInner N w ((f - p) - (f - weightedSubspaceProj N U w f)) d := by
        dsimp [d]; rw [← hsplit]
      _ = weightedHaarInner N w (f - p) d -
          weightedHaarInner N w (f - weightedSubspaceProj N U w f) d :=
        weightedHaarInner_sub_left _ _ _ _ _
      _ = 0 := by
        rw [hortho d hdU, weightedHaarInner_sub_weightedSubspaceProj_eq_zero hw_mem hw_pos hf
          hdU hdN, sub_zero]
  exact sub_eq_zero.mp ((weightedHaarInner_self_eq_zero_iff hw_mem hw_pos hdN).mp hinner)

private lemma sub_weightedSubspaceProj_eq_of_sub_mem_of_ortho {N : ℕ}
    {U : Submodule ℝ (Lp ℝ 1 unitIntervalMeasure)} {w f b : Lp ℝ 1 unitIntervalMeasure}
    (hU : U ≤ haarLevelSubspace N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) (hsub : f - b ∈ U)
    (hortho : ∀ u ∈ U, weightedHaarInner N w b u = 0) :
    f - weightedSubspaceProj N U w f = b := by
  have hp : weightedSubspaceProj N U w f = f - b :=
    eq_weightedSubspaceProj_of_mem_of_inner_eq_zero hU hw_mem hw_pos hf hsub fun u hu ↦ by
      rw [sub_sub_cancel]; exact hortho u hu
  rw [hp, sub_sub_cancel]

/-- The complementary $w$-orthogonal projection $P_w = \mathrm{id} - P_Y$ onto $Y^{\perp_w}$, where
$Y = \mathrm{span}\{h_I : I \in \mathcal{A}\}$ (`haarSpan 𝒜`). -/
noncomputable def weightedHaarProj (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) :
    Lp ℝ 1 unitIntervalMeasure →ₗ[ℝ] Lp ℝ 1 unitIntervalMeasure :=
  LinearMap.id - weightedSubspaceProj N (haarSpan 𝒜) w

/-- Definitional equation for `weightedHaarProj`. -/
theorem weightedHaarProj_def (N : ℕ) (𝒜 : Set (Set ℝ)) (w : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarProj N 𝒜 w = LinearMap.id - weightedSubspaceProj N (haarSpan 𝒜) w := by rfl

/-- Evaluation formula for `weightedHaarProj N 𝒜 w`. -/
theorem weightedHaarProj_apply (N : ℕ) (𝒜 : Set (Set ℝ)) (w f : Lp ℝ 1 unitIntervalMeasure) :
    weightedHaarProj N 𝒜 w f = f - weightedSubspaceProj N (haarSpan 𝒜) w f := by rfl

/-- `weightedHaarProj N 𝒜 w` preserves the finite-level subspace $L_1^N$. -/
theorem weightedHaarProj_mem_haarLevelSubspace {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w f : Lp ℝ 1 unitIntervalMeasure} (hf : f ∈ haarLevelSubspace N) :
    weightedHaarProj N 𝒜 w f ∈ haarLevelSubspace N :=
  (haarLevelSubspace N).sub_mem hf (weightedSubspaceProj_mem_haarLevelSubspace N (haarSpan 𝒜) w f)

/-- For every $f$, $P_w f - f \in \mathrm{span}\{h_I : I \in \mathcal{A}\}$. -/
theorem weightedHaarProj_sub_self_mem_haarSpan (N : ℕ) (𝒜 : Set (Set ℝ))
    (w f : Lp ℝ 1 unitIntervalMeasure) : weightedHaarProj N 𝒜 w f - f ∈ haarSpan 𝒜 := by
  have hEq : weightedHaarProj N 𝒜 w f - f = -weightedSubspaceProj N (haarSpan 𝒜) w f := by
    rw [weightedHaarProj_apply]; abel
  rw [hEq]; exact (haarSpan 𝒜).neg_mem (weightedSubspaceProj_mem N (haarSpan 𝒜) w f)

/-- For $\mathcal{A} \subseteq \mathcal{D}_N$, $P_w y = 0$ for every
$y \in \mathrm{span}\{h_I : I \in \mathcal{A}\}$. -/
theorem weightedHaarProj_eq_zero_of_mem_haarSpan {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure)
    {y : Lp ℝ 1 unitIntervalMeasure} (hy : y ∈ haarSpan 𝒜) :
    weightedHaarProj N 𝒜 w y = 0 := by
  rw [weightedHaarProj_apply,
    weightedSubspaceProj_eq_self w hy (haarSpan_le_haarLevelSubspace h𝒜 hy), sub_self]

/-- For $\mathcal{A} \subseteq \mathcal{D}_N$ and $I \in \mathcal{A}$, $P_w h_I = 0$. -/
theorem weightedHaarProj_haarLp_eq_zero {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure) {I : Set ℝ} (hI : I ∈ 𝒜) :
    weightedHaarProj N 𝒜 w (haarLp I) = 0 :=
  weightedHaarProj_eq_zero_of_mem_haarSpan h𝒜 w (haarLp_mem_haarSpan hI)

/-- For $f \in L_1^N$ and strictly positive $w \in L_1^N$, $P_w f$ is $w$-orthogonal to every
$y \in \mathrm{span}\{h_I : I \in \mathcal{A}\}$ when $\mathcal{A} \subseteq \mathcal{D}_N$. -/
theorem weightedHaarInner_weightedHaarProj_eq_zero {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w f y : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) (hy : y ∈ haarSpan 𝒜) :
    weightedHaarInner N w (weightedHaarProj N 𝒜 w f) y = 0 :=
  weightedHaarInner_sub_weightedSubspaceProj_eq_zero hw_mem hw_pos hf hy
    (haarSpan_le_haarLevelSubspace h𝒜 hy)

/-- Uniqueness characterization of $P_w f$: if $z - f \in Y$ and $z \perp_w Y$ for $f \in L_1^N$,
then $P_w f = z$. -/
theorem eq_weightedHaarProj_of_sub_mem_of_inner_eq_zero {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w f z : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    (hf : f ∈ haarLevelSubspace N) (hz_sub : z - f ∈ haarSpan 𝒜)
    (hz_ortho : ∀ y ∈ haarSpan 𝒜, weightedHaarInner N w z y = 0) :
    weightedHaarProj N 𝒜 w f = z := by
  have hf_sub : f - z ∈ haarSpan 𝒜 := by simpa [neg_sub] using (haarSpan 𝒜).neg_mem hz_sub
  exact sub_weightedSubspaceProj_eq_of_sub_mem_of_ortho (haarSpan_le_haarLevelSubspace h𝒜)
    hw_mem hw_pos hf hf_sub hz_ortho

/-! ### 3. Dyadic Tree Recursion, Positivity of $b_I$, and Orthogonal Basis $(k_J)$ -/

/-- The left half of a dyadic interval $I \in \mathcal{D}$ is a subset of $I$. -/
theorem leftHalfSet_subset_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    leftHalfSet I ⊆ I :=
  fun _ hx ↦ leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI ▸ Or.inl hx

/-- The right half of a dyadic interval $I \in \mathcal{D}$ is a subset of $I$. -/
theorem rightHalfSet_subset_of_mem_dyadicIntervals {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    rightHalfSet I ⊆ I :=
  fun _ hx ↦ leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI ▸ Or.inr hx

private lemma subset_dyadic_filter_of_notMem {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) {I : Set ℝ} (hI : I ∈ dyadicIntervals) (hI𝒜 : I ∉ 𝒜) :
    {K ∈ 𝒜 | K ⊆ I} = {K ∈ 𝒜 | K ⊆ leftHalfSet I} ∪ {K ∈ 𝒜 | K ⊆ rightHalfSet I} := by
  ext K; simp only [Set.mem_ofPred_eq, Set.mem_union]
  refine ⟨fun ⟨hK𝒜, hKI⟩ ↦ ?_, ?_⟩
  · rcases eq_or_subset_leftHalfSet_or_subset_rightHalfSet_of_subset
      (dyadicIntervalsUpTo_subset_dyadicIntervals N (h𝒜 hK𝒜)) hI hKI with rfl | hL | hR
    · exact (hI𝒜 hK𝒜).elim
    · exact Or.inl ⟨hK𝒜, hL⟩
    · exact Or.inr ⟨hK𝒜, hR⟩
  · rintro (⟨hK𝒜, hL⟩ | ⟨hK𝒜, hR⟩)
    · exact ⟨hK𝒜, hL.trans (leftHalfSet_subset_of_mem_dyadicIntervals hI)⟩
    · exact ⟨hK𝒜, hR.trans (rightHalfSet_subset_of_mem_dyadicIntervals hI)⟩

private lemma subset_dyadic_filter_of_mem {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) {I : Set ℝ} (hI𝒜 : I ∈ 𝒜) :
    {K ∈ 𝒜 | K ⊆ I} =
      {I} ∪ ({K ∈ 𝒜 | K ⊆ leftHalfSet I} ∪ {K ∈ 𝒜 | K ⊆ rightHalfSet I}) := by
  have hI : I ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals N (h𝒜 hI𝒜)
  ext K; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨fun ⟨hK𝒜, hKI⟩ ↦ ?_, ?_⟩
  · rcases eq_or_subset_leftHalfSet_or_subset_rightHalfSet_of_subset
      (dyadicIntervalsUpTo_subset_dyadicIntervals N (h𝒜 hK𝒜)) hI hKI with rfl | hL | hR
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hK𝒜, hL⟩)
    · exact Or.inr (Or.inr ⟨hK𝒜, hR⟩)
  · rintro (rfl | ⟨hK𝒜, hL⟩ | ⟨hK𝒜, hR⟩)
    · exact ⟨hI𝒜, Subset.rfl⟩
    · exact ⟨hK𝒜, hL.trans (leftHalfSet_subset_of_mem_dyadicIntervals hI)⟩
    · exact ⟨hK𝒜, hR.trans (rightHalfSet_subset_of_mem_dyadicIntervals hI)⟩

/-- The local Haar subspace $Y_I = \mathrm{span}\{h_K : K \in \mathcal{A},\, K \subseteq I\}$
supported inside $I$. -/
noncomputable def localHaarSpan (𝒜 : Set (Set ℝ)) (I : Set ℝ) :
    Submodule ℝ (Lp ℝ 1 unitIntervalMeasure) := haarSpan {K ∈ 𝒜 | K ⊆ I}

/-- Definitional equation for `localHaarSpan`. -/
theorem localHaarSpan_def (𝒜 : Set (Set ℝ)) (I : Set ℝ) :
    localHaarSpan 𝒜 I = haarSpan {K ∈ 𝒜 | K ⊆ I} := by rfl

/-- Monotonicity of `localHaarSpan 𝒜 I` in the ambient interval $I$. -/
theorem localHaarSpan_mono_set (𝒜 : Set (Set ℝ)) {I₁ I₂ : Set ℝ} (hsub : I₁ ⊆ I₂) :
    localHaarSpan 𝒜 I₁ ≤ localHaarSpan 𝒜 I₂ := haarSpan_mono fun _ hK ↦ ⟨hK.1, hK.2.trans hsub⟩

/-- Every local Haar subspace $Y_I$ lies in $Y = \mathrm{span}\{h_K : K \in \mathcal{A}\}$. -/
theorem localHaarSpan_le_haarSpan (𝒜 : Set (Set ℝ)) (I : Set ℝ) :
    localHaarSpan 𝒜 I ≤ haarSpan 𝒜 := haarSpan_mono fun _ hK ↦ hK.1

/-- For $\mathcal{A} \subseteq \mathcal{D}_N$, every local Haar subspace $Y_I$ lies in $L_1^N$. -/
theorem localHaarSpan_le_haarLevelSubspace {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (I : Set ℝ) :
    localHaarSpan 𝒜 I ≤ haarLevelSubspace N :=
  (localHaarSpan_le_haarSpan 𝒜 I).trans (haarSpan_le_haarLevelSubspace h𝒜)

/-- On $[0, 1)$, `localHaarSpan 𝒜 unitIntervalIco` coincides with `haarSpan 𝒜` whenever
$\mathcal{A} \subseteq \mathcal{D}$. -/
theorem localHaarSpan_unitIntervalIco {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervals) :
    localHaarSpan 𝒜 unitIntervalIco = haarSpan 𝒜 := by
  rw [localHaarSpan_def]; congr 1; ext K
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, subset_unitIntervalIco_of_mem_dyadicIntervals (h𝒜 h)⟩⟩

private lemma haarLevelRep_eq_zero_of_mem_localHaarSpan {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) {I : Set ℝ} {y : Lp ℝ 1 unitIntervalMeasure}
    (hy : y ∈ localHaarSpan 𝒜 I) {x : ℝ} (hx : x ∉ I) : haarLevelRep N y x = 0 := by
  rw [localHaarSpan_def, haarSpan_def] at hy
  induction hy using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨K, ⟨hK𝒜, hKI⟩, rfl⟩ := hu
    rw [haarLevelRep_haarLp (h𝒜 hK𝒜)]
    exact haarFunc_of_notMem (dyadicIntervalsUpTo_subset_dyadicIntervals N (h𝒜 hK𝒜))
      (fun hxK ↦ hx (hKI hxK))
  | zero => simp
  | add _ _ _ _ ihu ihv => rw [haarLevelRep_add, Pi.add_apply, ihu, ihv, add_zero]
  | smul _ _ _ ihu => rw [haarLevelRep_smul, Pi.smul_apply, ihu, smul_zero]

private lemma integral_eq_zero_of_mem_haarSpan {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervals)
    {y : Lp ℝ 1 unitIntervalMeasure} (hy : y ∈ haarSpan 𝒜) :
    ∫ t, y t ∂unitIntervalMeasure = 0 := by
  rw [haarSpan_def] at hy
  induction hy using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨K, hK𝒜, rfl⟩ := hu
    have hK : K ∈ dyadicIntervals := h𝒜 hK𝒜
    rw [integral_congr_ae (coeFn_haarLp K)]
    simp_rw [haarFunc_apply]
    have hintL : Integrable ((leftHalfSet K).indicator (1 : ℝ → ℝ)) unitIntervalMeasure :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_leftHalfSet K)
    have hintR : Integrable ((rightHalfSet K).indicator (1 : ℝ → ℝ)) unitIntervalMeasure :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_rightHalfSet K)
    rw [integral_sub hintL hintR, integral_indicator_one (measurableSet_leftHalfSet K),
      integral_indicator_one (measurableSet_rightHalfSet K),
      unitIntervalMeasure_real_of_subset
        (subset_unitIntervalIco_of_mem_dyadicIntervals (leftHalfSet_mem_dyadicIntervals hK)),
      unitIntervalMeasure_real_of_subset
        (subset_unitIntervalIco_of_mem_dyadicIntervals (rightHalfSet_mem_dyadicIntervals hK)),
      volume_real_leftHalfSet_of_mem_dyadicIntervals hK,
      volume_real_rightHalfSet_of_mem_dyadicIntervals hK, sub_self]
  | zero => rw [integral_congr_ae (Lp.coeFn_zero ℝ 1 unitIntervalMeasure)]; simp
  | add u v _ _ ihu ihv =>
    rw [integral_congr_ae (Lp.coeFn_add u v), Pi.add_def,
      integral_add (L1.integrable_coeFn u) (L1.integrable_coeFn v), ihu, ihv, add_zero]
  | smul r u _ ihu =>
    rw [integral_congr_ae (Lp.coeFn_smul r u), Pi.smul_def]
    simp [smul_eq_mul, integral_const_mul, ihu]

private noncomputable def setIndLp (I : Set ℝ) : Lp ℝ 1 unitIntervalMeasure :=
  by classical exact if hI : MeasurableSet I then indLp I hI else 0

private lemma setIndLp_of_measurableSet {I : Set ℝ} (hI : MeasurableSet I) :
    setIndLp I = indLp I hI := by classical simp [setIndLp, hI]

private lemma setIndLp_mem_haarLevelSubspace {N : ℕ} {I : Set ℝ}
    (hI : I ∈ dyadicIntervalsUpTo (N + 1)) : setIndLp I ∈ haarLevelSubspace N := by
  obtain ⟨m, hm, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
  rw [setIndLp_of_measurableSet (measurableSet_dyadicAtom m j)]
  exact indLp_dyadicAtom_mem_haarLevelSubspace hm j

private lemma haarLevelRep_setIndLp {N : ℕ} {I : Set ℝ}
    (hI : I ∈ dyadicIntervalsUpTo (N + 1)) : haarLevelRep N (setIndLp I) = I.indicator 1 := by
  obtain ⟨m, hm, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
  rw [setIndLp_of_measurableSet (measurableSet_dyadicAtom m j), haarLevelRep_indLp_dyadicAtom hm j]

private lemma setIndLp_eq_add_halves {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    setIndLp I = setIndLp (leftHalfSet I) + setIndLp (rightHalfSet I) := by
  rw [setIndLp_of_measurableSet (measurableSet_of_mem_dyadicIntervals hI),
    setIndLp_of_measurableSet (measurableSet_leftHalfSet I),
    setIndLp_of_measurableSet (measurableSet_rightHalfSet I),
    indLp_congr (leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hI).symm
      (h₂ := (measurableSet_leftHalfSet I).union (measurableSet_rightHalfSet I)),
    indLp_union_of_disjoint _ _ (disjoint_leftHalfSet_rightHalfSet I)]

/-- The dyadic tree function $b_I = \mathbf{1}_I - P_{Y_I} \mathbf{1}_I$ associated with an
interval $I \subseteq \mathbb{R}$, where $P_{Y_I}$ is the $w$-orthogonal projection onto
$Y_I = \mathrm{span}\{h_K : K \in \mathcal{A},\, K \subseteq I\}$. -/
noncomputable def weightedTreeFunc (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) (I : Set ℝ) : Lp ℝ 1 unitIntervalMeasure :=
  setIndLp I - weightedSubspaceProj N (localHaarSpan 𝒜 I) w (setIndLp I)

/-- Explicit formula $b_I = \mathbf{1}_I - P_{Y_I} \mathbf{1}_I$ for any measurable set $I$. -/
theorem weightedTreeFunc_eq_sub (N : ℕ) (𝒜 : Set (Set ℝ)) (w : Lp ℝ 1 unitIntervalMeasure)
    {I : Set ℝ} (hI : MeasurableSet I) :
    weightedTreeFunc N 𝒜 w I =
      indLp I hI - weightedSubspaceProj N (localHaarSpan 𝒜 I) w (indLp I hI) := by
  simp only [weightedTreeFunc, setIndLp_of_measurableSet hI]

/-- On $[0, 1)$, $b_{[0, 1)} = P_w \mathbf{1}_{[0, 1)}$ whenever
$\mathcal{A} \subseteq \mathcal{D}_N$. -/
theorem weightedTreeFunc_unitIntervalIco {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure) :
    weightedTreeFunc N 𝒜 w unitIntervalIco = weightedHaarProj N 𝒜 w constOneLp := by
  rw [weightedTreeFunc_eq_sub N 𝒜 w measurableSet_unitIntervalIco,
    localHaarSpan_unitIntervalIco (h𝒜.trans (dyadicIntervalsUpTo_subset_dyadicIntervals N)),
    constOneLp_def, weightedHaarProj_apply]

/-- For $I \in \mathcal{D}_{N+1}$, $b_I \in L_1^N$. -/
theorem weightedTreeFunc_mem_haarLevelSubspace {N : ℕ} (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) :
    weightedTreeFunc N 𝒜 w I ∈ haarLevelSubspace N :=
  (haarLevelSubspace N).sub_mem (setIndLp_mem_haarLevelSubspace hI)
    (weightedSubspaceProj_mem_haarLevelSubspace N (localHaarSpan 𝒜 I) w _)

/-- For any measurable $I$, $\mathbf{1}_I - b_I \in Y_I$. -/
theorem indLp_sub_weightedTreeFunc_mem_localHaarSpan (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) {I : Set ℝ} (hI : MeasurableSet I) :
    indLp I hI - weightedTreeFunc N 𝒜 w I ∈ localHaarSpan 𝒜 I := by
  rw [weightedTreeFunc_eq_sub N 𝒜 w hI, sub_sub_cancel]
  exact weightedSubspaceProj_mem N (localHaarSpan 𝒜 I) w (indLp I hI)

/-- Orthogonality $\langle b_I, y \rangle_w = 0$ for $I \in \mathcal{D}_{N+1}$ and $y \in Y_I$. -/
theorem weightedHaarInner_weightedTreeFunc_eq_zero {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1))
    {y : Lp ℝ 1 unitIntervalMeasure} (hy : y ∈ localHaarSpan 𝒜 I) :
    weightedHaarInner N w (weightedTreeFunc N 𝒜 w I) y = 0 :=
  weightedHaarInner_sub_weightedSubspaceProj_eq_zero hw_mem hw_pos
    (setIndLp_mem_haarLevelSubspace hI) hy (localHaarSpan_le_haarLevelSubspace h𝒜 I hy)

/-- Outside $I$, `haarLevelRep N (weightedTreeFunc N 𝒜 w I)` vanishes identically whenever
$I \in \mathcal{D}_{N+1}$ and $\mathcal{A} \subseteq \mathcal{D}_N$. -/
theorem haarLevelRep_weightedTreeFunc_of_notMem {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) {x : ℝ} (hx : x ∉ I) :
    haarLevelRep N (weightedTreeFunc N 𝒜 w I) x = 0 := by
  rw [weightedTreeFunc, haarLevelRep_sub, Pi.sub_apply, haarLevelRep_setIndLp hI,
    Set.indicator_of_notMem hx, haarLevelRep_eq_zero_of_mem_localHaarSpan h𝒜
      (weightedSubspaceProj_mem N (localHaarSpan 𝒜 I) w _) hx, sub_zero]

private lemma weightedHaarInner_weightedTreeFunc_localHaarSpan_of_disjoint {N : ℕ}
    {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure)
    {I J : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) (hdisj : Disjoint I J)
    {y : Lp ℝ 1 unitIntervalMeasure} (hy : y ∈ localHaarSpan 𝒜 J) :
    weightedHaarInner N w (weightedTreeFunc N 𝒜 w I) y = 0 := by
  refine weightedHaarInner_eq_zero_of_disjoint_haarLevelRep w fun t _ ↦ ?_
  by_cases htI : t ∈ I
  · exact Or.inr (haarLevelRep_eq_zero_of_mem_localHaarSpan h𝒜 hy (Set.disjoint_left.mp hdisj htI))
  · exact Or.inl (haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w hI htI)

private lemma weightedHaarInner_weightedTreeFunc_of_disjoint {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure)
    {I J : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) (hJ : J ∈ dyadicIntervalsUpTo (N + 1))
    (hdisj : Disjoint I J) :
    weightedHaarInner N w (weightedTreeFunc N 𝒜 w I) (weightedTreeFunc N 𝒜 w J) = 0 := by
  refine weightedHaarInner_eq_zero_of_disjoint_haarLevelRep w fun t _ ↦ ?_
  by_cases htI : t ∈ I
  · exact Or.inr (haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w hJ (Set.disjoint_left.mp hdisj htI))
  · exact Or.inl (haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w hI htI)

/-- Base case at dyadic level $N + 1$: if $|I| = 2^{-(N+1)}$ and
$\mathcal{A} \subseteq \mathcal{D}_N$, then $Y_I = \{0\}$ and $b_I = \mathbf{1}_I$. -/
theorem weightedTreeFunc_of_volume_real_eq {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure)
    {I : Set ℝ} (hI : I ∈ dyadicIntervals) (hvol : volume.real I = (1 : ℝ) / (2 : ℝ) ^ (N + 1)) :
    weightedTreeFunc N 𝒜 w I = indLp I (measurableSet_of_mem_dyadicIntervals hI) := by
  have hempty : {K ∈ 𝒜 | K ⊆ I} = ∅ := by
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hK𝒜 ↦ not_subset_of_mem_dyadicIntervalsUpTo_of_volume_real_eq hI hvol (h𝒜 hK𝒜)
  have hbot : localHaarSpan 𝒜 I = ⊥ := by
    rw [localHaarSpan_def, hempty, haarSpan_def, Set.image_empty, Submodule.span_empty]
  rw [weightedTreeFunc_eq_sub N 𝒜 w (measurableSet_of_mem_dyadicIntervals hI), hbot,
    weightedSubspaceProj_bot, LinearMap.zero_apply, sub_zero]

/-- Every tree function $b_I$ for $I \in \mathcal{D}_{N+1}$ is nonzero in $L_1([0, 1))$. -/
theorem weightedTreeFunc_ne_zero {N : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (w : Lp ℝ 1 unitIntervalMeasure) {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) :
    weightedTreeFunc N 𝒜 w I ≠ 0 := by
  have hIdyad : I ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals (N + 1) hI
  have hImeas : MeasurableSet I := measurableSet_of_mem_dyadicIntervals hIdyad
  intro h0
  have hmem : indLp I hImeas ∈ haarSpan 𝒜 := by
    have h1 := indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w hImeas
    rw [h0, sub_zero] at h1; exact localHaarSpan_le_haarSpan 𝒜 I h1
  have hint0 : ∫ t, (indLp I hImeas : ℝ → ℝ) t ∂unitIntervalMeasure = 0 :=
    integral_eq_zero_of_mem_haarSpan (h𝒜.trans (dyadicIntervalsUpTo_subset_dyadicIntervals N)) hmem
  have hint_pos : ∫ t, (indLp I hImeas : ℝ → ℝ) t ∂unitIntervalMeasure = volume.real I := by
    rw [integral_congr_ae (coeFn_indLp I hImeas), integral_indicator_one hImeas,
      unitIntervalMeasure_real_of_subset (subset_unitIntervalIco_of_mem_dyadicIntervals hIdyad)]
  exact (volume_real_pos_of_mem_dyadicIntervals hIdyad).ne' (hint_pos.symm.trans hint0)

/-- Strict positivity $\langle b_I, b_I \rangle_w > 0$ for every $I \in \mathcal{D}_{N+1}$ when
$\mathcal{A} \subseteq \mathcal{D}_N$ and $w \in L_1^N$ is almost everywhere strictly positive. -/
theorem weightedHaarInner_weightedTreeFunc_self_pos {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) :
    0 < weightedHaarInner N w (weightedTreeFunc N 𝒜 w I) (weightedTreeFunc N 𝒜 w I) :=
  weightedHaarInner_self_pos hw_mem hw_pos (weightedTreeFunc_mem_haarLevelSubspace 𝒜 w hI)
    (weightedTreeFunc_ne_zero h𝒜 w hI)

private lemma localHaarSpan_eq_sup_of_notMem {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) {I : Set ℝ} (hI : I ∈ dyadicIntervals) (hI𝒜 : I ∉ 𝒜) :
    localHaarSpan 𝒜 I = localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I) := by
  rw [localHaarSpan_def, localHaarSpan_def, localHaarSpan_def,
    subset_dyadic_filter_of_notMem h𝒜 hI hI𝒜, haarSpan_def, haarSpan_def, haarSpan_def,
    Set.image_union, Submodule.span_union]

private lemma localHaarSpan_eq_sup_of_mem {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) {I : Set ℝ} (hI𝒜 : I ∈ 𝒜) :
    localHaarSpan 𝒜 I = Submodule.span ℝ {haarLp I} ⊔
      (localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I)) := by
  rw [localHaarSpan_def, localHaarSpan_def, localHaarSpan_def,
    subset_dyadic_filter_of_mem h𝒜 hI𝒜, haarSpan_def, haarSpan_def, haarSpan_def,
    Set.image_union, Set.image_union, Set.image_singleton, Submodule.span_union,
    Submodule.span_union]

private lemma weightedTreeFunc_ortho_children_sup {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) :
    (∀ u ∈ localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I),
      weightedHaarInner N w (weightedTreeFunc N 𝒜 w (leftHalfSet I)) u = 0) ∧
    (∀ u ∈ localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I),
      weightedHaarInner N w (weightedTreeFunc N 𝒜 w (rightHalfSet I)) u = 0) := by
  have hIL := leftHalfSet_mem_dyadicIntervalsUpTo hI
  have hIR := rightHalfSet_mem_dyadicIntervalsUpTo hI
  have hdisj := disjoint_leftHalfSet_rightHalfSet I
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
    obtain ⟨uL, huL, uR, huR, rfl⟩ := Submodule.mem_sup.mp hu
  · rw [weightedHaarInner_add_right,
      weightedHaarInner_weightedTreeFunc_eq_zero h𝒜 hw_mem hw_pos hIL huL,
      weightedHaarInner_weightedTreeFunc_localHaarSpan_of_disjoint h𝒜 w hIL hdisj huR, add_zero]
  · rw [weightedHaarInner_add_right,
      weightedHaarInner_weightedTreeFunc_localHaarSpan_of_disjoint h𝒜 w hIR hdisj.symm huL,
      weightedHaarInner_weightedTreeFunc_eq_zero h𝒜 hw_mem hw_pos hIR huR, zero_add]

/-- Tree recursion for $I \in \mathcal{D}_N \setminus \mathcal{A}$: $b_I = b_{I^+} + b_{I^-}$. -/
theorem weightedTreeFunc_eq_add_of_notMem {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) (hI𝒜 : I ∉ 𝒜) :
    weightedTreeFunc N 𝒜 w I =
      weightedTreeFunc N 𝒜 w (leftHalfSet I) + weightedTreeFunc N 𝒜 w (rightHalfSet I) := by
  have hIdyad : I ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals N hI
  have hspan := localHaarSpan_eq_sup_of_notMem h𝒜 hIdyad hI𝒜
  refine sub_weightedSubspaceProj_eq_of_sub_mem_of_ortho
    (localHaarSpan_le_haarLevelSubspace h𝒜 I) hw_mem hw_pos
    (setIndLp_mem_haarLevelSubspace (dyadicIntervalsUpTo_mono (Nat.le_succ N) hI)) ?_ ?_
  · rw [hspan, setIndLp_eq_add_halves hIdyad]
    have hrew : (setIndLp (leftHalfSet I) + setIndLp (rightHalfSet I)) -
        (weightedTreeFunc N 𝒜 w (leftHalfSet I) + weightedTreeFunc N 𝒜 w (rightHalfSet I)) =
        (indLp (leftHalfSet I) (measurableSet_leftHalfSet I) -
          weightedTreeFunc N 𝒜 w (leftHalfSet I)) +
        (indLp (rightHalfSet I) (measurableSet_rightHalfSet I) -
          weightedTreeFunc N 𝒜 w (rightHalfSet I)) := by
      rw [setIndLp_of_measurableSet (measurableSet_leftHalfSet I),
        setIndLp_of_measurableSet (measurableSet_rightHalfSet I)]; abel
    rw [hrew]
    exact Submodule.add_mem_sup
      (indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w (measurableSet_leftHalfSet I))
      (indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w (measurableSet_rightHalfSet I))
  · rw [hspan]
    obtain ⟨hoL, hoR⟩ := weightedTreeFunc_ortho_children_sup h𝒜 hw_mem hw_pos hI
    intro u hu; rw [weightedHaarInner_add_left, hoL u hu, hoR u hu, add_zero]

/-- The $w$-orthogonalized Haar vector $k_I = h_I - P_{D_I} h_I$, where
$D_I = Y_{I^+} \oplus_w Y_{I^-}$. -/
noncomputable def weightedOrthogHaar (N : ℕ) (𝒜 : Set (Set ℝ))
    (w : Lp ℝ 1 unitIntervalMeasure) (I : Set ℝ) : Lp ℝ 1 unitIntervalMeasure :=
  haarLp I - weightedSubspaceProj N
    (localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I)) w (haarLp I)

/-- Definitional equation for `weightedOrthogHaar`. -/
theorem weightedOrthogHaar_def (N : ℕ) (𝒜 : Set (Set ℝ)) (w : Lp ℝ 1 unitIntervalMeasure)
    (I : Set ℝ) :
    weightedOrthogHaar N 𝒜 w I =
      haarLp I - weightedSubspaceProj N
        (localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I)) w (haarLp I) := by
  rfl

/-- For $I \in \mathcal{A}$, $k_I \in Y_I$. -/
theorem weightedOrthogHaar_mem_localHaarSpan {N : ℕ} {𝒜 : Set (Set ℝ)}
    (w : Lp ℝ 1 unitIntervalMeasure) {I : Set ℝ} (hI : I ∈ 𝒜) (hIdyad : I ∈ dyadicIntervals) :
    weightedOrthogHaar N 𝒜 w I ∈ localHaarSpan 𝒜 I := by
  have hsup_le : localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I) ≤
      localHaarSpan 𝒜 I :=
    sup_le (localHaarSpan_mono_set 𝒜 (leftHalfSet_subset_of_mem_dyadicIntervals hIdyad))
      (localHaarSpan_mono_set 𝒜 (rightHalfSet_subset_of_mem_dyadicIntervals hIdyad))
  exact (localHaarSpan 𝒜 I).sub_mem (haarLp_mem_haarSpan ⟨hI, Subset.rfl⟩)
    (hsup_le (weightedSubspaceProj_mem N _ w (haarLp I)))

/-- For $\mathcal{A} \subseteq \mathcal{D}$ and $I \in \mathcal{A}$, $k_I \in Y$. -/
theorem weightedOrthogHaar_mem_haarSpan {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervals) (w : Lp ℝ 1 unitIntervalMeasure) {I : Set ℝ} (hI : I ∈ 𝒜) :
    weightedOrthogHaar N 𝒜 w I ∈ haarSpan 𝒜 :=
  localHaarSpan_le_haarSpan 𝒜 I (weightedOrthogHaar_mem_localHaarSpan w hI (h𝒜 hI))

/-- Difference identity $k_I = b_{I^+} - b_{I^-}$ for every $I \in \mathcal{D}_N$. -/
theorem weightedOrthogHaar_eq_sub_weightedTreeFunc {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) :
    weightedOrthogHaar N 𝒜 w I =
      weightedTreeFunc N 𝒜 w (leftHalfSet I) - weightedTreeFunc N 𝒜 w (rightHalfSet I) := by
  let D := localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I)
  have hD_le : D ≤ haarLevelSubspace N :=
    sup_le (localHaarSpan_le_haarLevelSubspace h𝒜 _) (localHaarSpan_le_haarLevelSubspace h𝒜 _)
  refine sub_weightedSubspaceProj_eq_of_sub_mem_of_ortho hD_le hw_mem hw_pos
    (haarLp_mem_haarLevelSubspace hI) ?_ ?_
  · have hrew : haarLp I -
        (weightedTreeFunc N 𝒜 w (leftHalfSet I) - weightedTreeFunc N 𝒜 w (rightHalfSet I)) =
        (indLp (leftHalfSet I) (measurableSet_leftHalfSet I) -
          weightedTreeFunc N 𝒜 w (leftHalfSet I)) -
        (indLp (rightHalfSet I) (measurableSet_rightHalfSet I) -
          weightedTreeFunc N 𝒜 w (rightHalfSet I)) := by rw [haarLp_eq_sub_indLp]; abel
    rw [hrew]
    exact D.sub_mem
      (le_sup_left (a := localHaarSpan 𝒜 (leftHalfSet I))
        (indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w (measurableSet_leftHalfSet I)))
      (le_sup_right (b := localHaarSpan 𝒜 (rightHalfSet I))
        (indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w (measurableSet_rightHalfSet I)))
  · obtain ⟨hoL, hoR⟩ := weightedTreeFunc_ortho_children_sup h𝒜 hw_mem hw_pos hI
    intro u hu; rw [weightedHaarInner_sub_left, hoL u hu, hoR u hu, sub_zero]

/-- Tree recursion for $I \in \mathcal{A}$:
$b_I = \frac{2\beta}{\alpha + \beta} b_{I^+} + \frac{2\alpha}{\alpha + \beta} b_{I^-}$, where
$\alpha = \|b_{I^+}\|_w^2$ and $\beta = \|b_{I^-}\|_w^2$. -/
theorem weightedTreeFunc_eq_smul_add_of_mem {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI𝒜 : I ∈ 𝒜) :
    let α := weightedHaarInner N w (weightedTreeFunc N 𝒜 w (leftHalfSet I))
      (weightedTreeFunc N 𝒜 w (leftHalfSet I))
    let β := weightedHaarInner N w (weightedTreeFunc N 𝒜 w (rightHalfSet I))
      (weightedTreeFunc N 𝒜 w (rightHalfSet I))
    weightedTreeFunc N 𝒜 w I =
      (2 * β / (α + β)) • weightedTreeFunc N 𝒜 w (leftHalfSet I) +
        (2 * α / (α + β)) • weightedTreeFunc N 𝒜 w (rightHalfSet I) := by
  intro α β
  have hI : I ∈ dyadicIntervalsUpTo N := h𝒜 hI𝒜
  have hIdyad : I ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals N hI
  have hIL := leftHalfSet_mem_dyadicIntervalsUpTo hI
  have hIR := rightHalfSet_mem_dyadicIntervalsUpTo hI
  have hαβ_ne : α + β ≠ 0 := (add_pos
    (weightedHaarInner_weightedTreeFunc_self_pos h𝒜 hw_mem hw_pos hIL)
    (weightedHaarInner_weightedTreeFunc_self_pos h𝒜 hw_mem hw_pos hIR)).ne'
  let bL := weightedTreeFunc N 𝒜 w (leftHalfSet I)
  let bR := weightedTreeFunc N 𝒜 w (rightHalfSet I)
  let cand := (2 * β / (α + β)) • bL + (2 * α / (α + β)) • bR
  have hcand_alt : cand = (bL + bR) - ((α - β) / (α + β)) • (bL - bR) := by
    have hc1 : 2 * β / (α + β) = 1 - (α - β) / (α + β) := by field_simp; ring
    have hc2 : 2 * α / (α + β) = 1 + (α - β) / (α + β) := by field_simp; ring
    dsimp [cand]; rw [hc1, hc2, sub_smul, add_smul, one_smul, one_smul, smul_sub]; abel
  refine sub_weightedSubspaceProj_eq_of_sub_mem_of_ortho
    (localHaarSpan_le_haarLevelSubspace h𝒜 I) hw_mem hw_pos
    (setIndLp_mem_haarLevelSubspace (dyadicIntervalsUpTo_mono (Nat.le_succ N) hI)) ?_ ?_
  · have hrew : setIndLp I - cand =
        (indLp (leftHalfSet I) (measurableSet_leftHalfSet I) - bL) +
        (indLp (rightHalfSet I) (measurableSet_rightHalfSet I) - bR) +
        ((α - β) / (α + β)) • weightedOrthogHaar N 𝒜 w I := by
      rw [setIndLp_eq_add_halves hIdyad, hcand_alt,
        weightedOrthogHaar_eq_sub_weightedTreeFunc h𝒜 hw_mem hw_pos hI,
        setIndLp_of_measurableSet (measurableSet_leftHalfSet I),
        setIndLp_of_measurableSet (measurableSet_rightHalfSet I)]; dsimp [bL, bR]; abel
    rw [hrew]
    exact (localHaarSpan 𝒜 I).add_mem ((localHaarSpan 𝒜 I).add_mem
      (localHaarSpan_mono_set 𝒜 (leftHalfSet_subset_of_mem_dyadicIntervals hIdyad)
        (indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w (measurableSet_leftHalfSet I)))
      (localHaarSpan_mono_set 𝒜 (rightHalfSet_subset_of_mem_dyadicIntervals hIdyad)
        (indLp_sub_weightedTreeFunc_mem_localHaarSpan N 𝒜 w (measurableSet_rightHalfSet I))))
      ((localHaarSpan 𝒜 I).smul_mem _ (weightedOrthogHaar_mem_localHaarSpan w hI𝒜 hIdyad))
  · rw [localHaarSpan_eq_sup_of_mem h𝒜 hI𝒜]
    obtain ⟨hoL, hoR⟩ := weightedTreeFunc_ortho_children_sup h𝒜 hw_mem hw_pos hI
    have hoD : ∀ u ∈ localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I),
        weightedHaarInner N w cand u = 0 := fun u hu ↦ by
      dsimp [cand]; rw [weightedHaarInner_add_left, weightedHaarInner_smul_left,
        weightedHaarInner_smul_left, hoL u hu, hoR u hu, mul_zero, mul_zero, add_zero]
    have hokI : weightedHaarInner N w cand (weightedOrthogHaar N 𝒜 w I) = 0 := by
      rw [weightedOrthogHaar_eq_sub_weightedTreeFunc h𝒜 hw_mem hw_pos hI]
      have hdisj0 := weightedHaarInner_weightedTreeFunc_of_disjoint h𝒜 w hIL hIR
        (disjoint_leftHalfSet_rightHalfSet I)
      have hdisj0' : weightedHaarInner N w bR bL = 0 := by rw [weightedHaarInner_comm]; exact hdisj0
      dsimp [cand, bL, bR]
      rw [weightedHaarInner_sub_right, weightedHaarInner_add_left, weightedHaarInner_add_left,
        weightedHaarInner_smul_left, weightedHaarInner_smul_left,
        weightedHaarInner_smul_left, weightedHaarInner_smul_left]
      change (2 * β / (α + β)) * α + (2 * α / (α + β)) * weightedHaarInner N w bR bL -
        ((2 * β / (α + β)) * weightedHaarInner N w bL bR + (2 * α / (α + β)) * β) = 0
      rw [hdisj0, hdisj0', mul_zero, mul_zero, add_zero, zero_add]; field_simp; ring
    have hohI : weightedHaarInner N w cand (haarLp I) = 0 := by
      have hsplit : haarLp I = weightedOrthogHaar N 𝒜 w I +
          weightedSubspaceProj N
            (localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I)) w (haarLp I) := by
        rw [weightedOrthogHaar_def]; abel
      rw [hsplit, weightedHaarInner_add_right, hokI,
        hoD _ (weightedSubspaceProj_mem N _ w (haarLp I)), add_zero]
    intro u hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    rw [weightedHaarInner_add_right, weightedHaarInner_smul_right, hohI, hoD u₂ hu₂,
      mul_zero, add_zero]

private lemma exists_pos_coeffs_weightedTreeFunc {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) :
    ∃ cL > (0 : ℝ), ∃ cR > (0 : ℝ), weightedTreeFunc N 𝒜 w I =
      cL • weightedTreeFunc N 𝒜 w (leftHalfSet I) +
        cR • weightedTreeFunc N 𝒜 w (rightHalfSet I) := by
  by_cases hI𝒜 : I ∈ 𝒜
  · have hα := weightedHaarInner_weightedTreeFunc_self_pos h𝒜 hw_mem hw_pos
      (leftHalfSet_mem_dyadicIntervalsUpTo hI)
    have hβ := weightedHaarInner_weightedTreeFunc_self_pos h𝒜 hw_mem hw_pos
      (rightHalfSet_mem_dyadicIntervalsUpTo hI)
    exact ⟨_, by positivity, _, by positivity,
      weightedTreeFunc_eq_smul_add_of_mem h𝒜 hw_mem hw_pos hI𝒜⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    rw [one_smul, one_smul]; exact weightedTreeFunc_eq_add_of_notMem h𝒜 hw_mem hw_pos hI hI𝒜

/-- Strict positivity of `haarLevelRep N (weightedTreeFunc N 𝒜 w I)` on $I$ for every
$I \in \mathcal{D}_{N+1}$. -/
theorem haarLevelRep_weightedTreeFunc_pos {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) :
    ∀ x ∈ I, 0 < haarLevelRep N (weightedTreeFunc N 𝒜 w I) x := by
  suffices ∀ (d m : ℕ), m ≤ N + 1 → N + 1 - m = d → ∀ (j : Fin (2 ^ m)),
      ∀ x ∈ dyadicAtom m j, 0 < haarLevelRep N (weightedTreeFunc N 𝒜 w (dyadicAtom m j)) x by
    obtain ⟨m, hm, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
    exact this (N + 1 - m) m hm rfl j
  intro d; induction d with
  | zero =>
    intro m hm hd j x hx; obtain rfl : m = N + 1 := by omega
    rw [weightedTreeFunc_of_volume_real_eq h𝒜 w (dyadicAtom_mem_dyadicIntervals (N + 1) j)
      (volume_real_dyadicAtom (N + 1) j), haarLevelRep_indLp_dyadicAtom le_rfl j,
      Set.indicator_of_mem hx, Pi.one_apply]
    exact zero_lt_one
  | succ d ih =>
    intro m hm hd j x hx; have hmN : m ≤ N := by omega
    have hImem : dyadicAtom m j ∈ dyadicIntervalsUpTo N :=
      mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr ⟨m, hmN, j, rfl⟩
    obtain ⟨cL, hcL, cR, hcR, hrec⟩ :=
      exists_pos_coeffs_weightedTreeFunc h𝒜 hw_mem hw_pos hImem
    rw [hrec, haarLevelRep_add, haarLevelRep_smul, haarLevelRep_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hx_split : x ∈ leftHalfSet (dyadicAtom m j) ∪ rightHalfSet (dyadicAtom m j) := by
      rwa [leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals
        (dyadicAtom_mem_dyadicIntervals m j)]
    rcases hx_split with hxL | hxR
    · rw [haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w
        (rightHalfSet_mem_dyadicIntervalsUpTo hImem)
        (Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet _) hxL), mul_zero, add_zero]
      rw [leftHalfSet_dyadicAtom] at hxL ⊢
      exact mul_pos hcL (ih (m + 1) (Nat.succ_le_succ hmN) (by omega) _ x hxL)
    · rw [haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w
        (leftHalfSet_mem_dyadicIntervalsUpTo hImem)
        (Set.disjoint_right.mp (disjoint_leftHalfSet_rightHalfSet _) hxR), mul_zero, zero_add]
      rw [rightHalfSet_dyadicAtom] at hxR ⊢
      exact mul_pos hcR (ih (m + 1) (Nat.succ_le_succ hmN) (by omega) _ x hxR)

/-- Strict positivity of `haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp)` everywhere on
$[0, 1)$. -/
theorem haarLevelRep_weightedHaarProj_constOneLp_pos {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) :
    ∀ x ∈ unitIntervalIco, 0 < haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) x := by
  rw [← weightedTreeFunc_unitIntervalIco h𝒜 w]
  exact haarLevelRep_weightedTreeFunc_pos h𝒜 hw_mem hw_pos
    (unitIntervalIco_mem_dyadicIntervalsUpTo (N + 1))

/-- Almost-everywhere strict positivity of $b = P_w \mathbf{1}_{[0, 1)}$ under
`unitIntervalMeasure`. -/
theorem ae_pos_weightedHaarProj_constOneLp {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t) :
    ∀ᵐ x ∂unitIntervalMeasure, 0 < weightedHaarProj N 𝒜 w constOneLp x :=
  (ae_pos_iff_forall_haarLevelRep_pos
    (weightedHaarProj_mem_haarLevelSubspace (constOneLp_mem_haarLevelSubspace N))).mpr
    (haarLevelRep_weightedHaarProj_constOneLp_pos h𝒜 hw_mem hw_pos)

/-- On every $I \in \mathcal{D}_{N+1}$, the restriction of $b = P_w \mathbf{1}_{[0, 1)}$ to $I$ is a
strictly positive scalar multiple $t_I > 0$ of $b_I$. -/
theorem exists_pos_haarLevelRep_eq_mul_weightedTreeFunc {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) :
    ∃ t > (0 : ℝ), ∀ x ∈ I,
      haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) x =
        t * haarLevelRep N (weightedTreeFunc N 𝒜 w I) x := by
  suffices ∀ (m : ℕ), m ≤ N + 1 → ∀ (j : Fin (2 ^ m)),
      ∃ t > (0 : ℝ), ∀ x ∈ dyadicAtom m j,
        haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) x =
          t * haarLevelRep N (weightedTreeFunc N 𝒜 w (dyadicAtom m j)) x by
    obtain ⟨m, hm, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
    exact this m hm j
  intro m; induction m with
  | zero =>
    intro _ j; refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    rw [dyadicAtom_zero j, weightedTreeFunc_unitIntervalIco h𝒜 w, one_mul]
  | succ m ih =>
    intro hm j
    have hmN : m ≤ N := Nat.succ_le_succ_iff.mp hm
    let p : Fin (2 ^ m) := ⟨j.val / 2, by have hj := j.isLt.trans_eq (pow_succ 2 m); omega⟩
    obtain ⟨tP, htP, hP⟩ := ih (Nat.le_succ_of_le hmN) p
    have hPmem : dyadicAtom m p ∈ dyadicIntervalsUpTo N :=
      mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr ⟨m, hmN, p, rfl⟩
    have hPdyad := dyadicAtom_mem_dyadicIntervals m p
    obtain ⟨cL, hcL, cR, hcR, hrec⟩ :=
      exists_pos_coeffs_weightedTreeFunc h𝒜 hw_mem hw_pos hPmem
    by_cases hpar : j.val % 2 = 0
    · have hj_eq : dyadicAtom (m + 1) j = leftHalfSet (dyadicAtom m p) :=
        (congrArg (dyadicAtom (m + 1)) (Fin.ext (by dsimp [p]; omega))).trans
          (leftHalfSet_dyadicAtom m p).symm
      refine ⟨tP * cL, mul_pos htP hcL, fun x hx ↦ ?_⟩
      rw [hj_eq] at hx ⊢
      rw [hP x (leftHalfSet_subset_of_mem_dyadicIntervals hPdyad hx), hrec, haarLevelRep_add,
        haarLevelRep_smul, haarLevelRep_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w
          (rightHalfSet_mem_dyadicIntervalsUpTo hPmem)
          (Set.disjoint_left.mp (disjoint_leftHalfSet_rightHalfSet _) hx),
        mul_zero, add_zero, mul_assoc]
    · have hj_eq : dyadicAtom (m + 1) j = rightHalfSet (dyadicAtom m p) :=
        (congrArg (dyadicAtom (m + 1)) (Fin.ext (by dsimp [p]; omega))).trans
          (rightHalfSet_dyadicAtom m p).symm
      refine ⟨tP * cR, mul_pos htP hcR, fun x hx ↦ ?_⟩
      rw [hj_eq] at hx ⊢
      rw [hP x (rightHalfSet_subset_of_mem_dyadicIntervals hPdyad hx), hrec, haarLevelRep_add,
        haarLevelRep_smul, haarLevelRep_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w
          (leftHalfSet_mem_dyadicIntervalsUpTo hPmem)
          (Set.disjoint_right.mp (disjoint_leftHalfSet_rightHalfSet _) hx),
        mul_zero, zero_add, mul_assoc]

/-- Outside $I$, `haarLevelRep N (weightedOrthogHaar N 𝒜 w I)` vanishes identically whenever
$I \in \mathcal{D}_N$ and $\mathcal{A} \subseteq \mathcal{D}_N$. -/
theorem haarLevelRep_weightedOrthogHaar_of_notMem {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo N) {x : ℝ} (hx : x ∉ I) :
    haarLevelRep N (weightedOrthogHaar N 𝒜 w I) x = 0 := by
  have hIdyad : I ∈ dyadicIntervals := dyadicIntervalsUpTo_subset_dyadicIntervals N hI
  rw [← leftHalfSet_union_rightHalfSet_of_mem_dyadicIntervals hIdyad, Set.mem_union, not_or] at hx
  rw [weightedOrthogHaar_eq_sub_weightedTreeFunc h𝒜 hw_mem hw_pos hI, haarLevelRep_sub,
    Pi.sub_apply,
    haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w (leftHalfSet_mem_dyadicIntervalsUpTo hI) hx.1,
    haarLevelRep_weightedTreeFunc_of_notMem h𝒜 w (rightHalfSet_mem_dyadicIntervalsUpTo hI) hx.2,
    sub_self]

/-- Pairwise $w$-orthogonality of $(k_J)_{J \in \mathcal{A}}$ for
$\mathcal{A} \subseteq \mathcal{D}_N$. -/
theorem weightedHaarInner_weightedOrthogHaar_eq_zero_of_ne {N : ℕ} {𝒜 : Set (Set ℝ)}
    {w : Lp ℝ 1 unitIntervalMeasure} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    (hw_mem : w ∈ haarLevelSubspace N) (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {I J : Set ℝ} (hI : I ∈ 𝒜) (hJ : J ∈ 𝒜) (hne : I ≠ J) :
    weightedHaarInner N w (weightedOrthogHaar N 𝒜 w I) (weightedOrthogHaar N 𝒜 w J) = 0 := by
  have aux : ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (i₁ : Fin (2 ^ m₁)) (i₂ : Fin (2 ^ m₂)),
      dyadicAtom m₁ i₁ ∈ 𝒜 → dyadicAtom m₂ i₂ ∈ 𝒜 → dyadicAtom m₁ i₁ ≠ dyadicAtom m₂ i₂ →
      weightedHaarInner N w (weightedOrthogHaar N 𝒜 w (dyadicAtom m₁ i₁))
        (weightedOrthogHaar N 𝒜 w (dyadicAtom m₂ i₂)) = 0 := by
    intro m₁ m₂ hm i₁ i₂ hA₁ hA₂ hne'
    have hI₁ : dyadicAtom m₁ i₁ ∈ dyadicIntervalsUpTo N := h𝒜 hA₁
    have hI₂ : dyadicAtom m₂ i₂ ∈ dyadicIntervalsUpTo N := h𝒜 hA₂
    rcases dyadicAtom_subset_or_disjoint hm i₁ i₂ with hsub | hdisj
    · have hk₂ : weightedOrthogHaar N 𝒜 w (dyadicAtom m₂ i₂) ∈
          localHaarSpan 𝒜 (leftHalfSet (dyadicAtom m₁ i₁)) ⊔
            localHaarSpan 𝒜 (rightHalfSet (dyadicAtom m₁ i₁)) := by
        rcases eq_or_subset_leftHalfSet_or_subset_rightHalfSet_of_subset
            (dyadicAtom_mem_dyadicIntervals m₂ i₂) (dyadicAtom_mem_dyadicIntervals m₁ i₁) hsub
            with hEq | hL | hR
        · exact (hne' hEq.symm).elim
        · exact le_sup_left (a := localHaarSpan 𝒜 (leftHalfSet (dyadicAtom m₁ i₁)))
            (localHaarSpan_mono_set 𝒜 hL
              (weightedOrthogHaar_mem_localHaarSpan w hA₂ (dyadicAtom_mem_dyadicIntervals m₂ i₂)))
        · exact le_sup_right (b := localHaarSpan 𝒜 (rightHalfSet (dyadicAtom m₁ i₁)))
            (localHaarSpan_mono_set 𝒜 hR
              (weightedOrthogHaar_mem_localHaarSpan w hA₂ (dyadicAtom_mem_dyadicIntervals m₂ i₂)))
      exact weightedHaarInner_sub_weightedSubspaceProj_eq_zero hw_mem hw_pos
        (haarLp_mem_haarLevelSubspace hI₁) hk₂
        ((sup_le (localHaarSpan_le_haarLevelSubspace h𝒜 _)
          (localHaarSpan_le_haarLevelSubspace h𝒜 _)) hk₂)
    · refine weightedHaarInner_eq_zero_of_disjoint_haarLevelRep w fun t _ ↦ ?_
      by_cases ht : t ∈ dyadicAtom m₂ i₂
      · exact Or.inl (haarLevelRep_weightedOrthogHaar_of_notMem h𝒜 hw_mem hw_pos hI₁
          (Set.disjoint_left.mp hdisj ht))
      · exact Or.inr (haarLevelRep_weightedOrthogHaar_of_notMem h𝒜 hw_mem hw_pos hI₂ ht)
  obtain ⟨m₁, _, i₁, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp (h𝒜 hI)
  obtain ⟨m₂, _, i₂, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp (h𝒜 hJ)
  rcases le_total m₁ m₂ with hm | hm
  · exact aux hm i₁ i₂ hI hJ hne
  · rw [weightedHaarInner_comm]; exact aux hm i₂ i₁ hJ hI hne.symm

/-- For every $I \in \mathcal{D}_{N+1}$, the orthogonalized Haar vectors
$(k_J)_{J \in \mathcal{A},\, J \subseteq I}$ span $Y_I$. -/
theorem span_weightedOrthogHaar_eq_localHaarSpan {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure)
    {I : Set ℝ} (hI : I ∈ dyadicIntervalsUpTo (N + 1)) :
    Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' {J ∈ 𝒜 | J ⊆ I}) = localHaarSpan 𝒜 I := by
  suffices ∀ (d m : ℕ), m ≤ N + 1 → N + 1 - m = d → ∀ (j : Fin (2 ^ m)),
      Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' {J ∈ 𝒜 | J ⊆ dyadicAtom m j}) =
        localHaarSpan 𝒜 (dyadicAtom m j) by
    obtain ⟨m, hm, j, rfl⟩ := mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mp hI
    exact this (N + 1 - m) m hm rfl j
  intro d; induction d with
  | zero =>
    intro m hm hd j; obtain rfl : m = N + 1 := by omega
    have hempty : {J ∈ 𝒜 | J ⊆ dyadicAtom (N + 1) j} = ∅ := by
      ext J; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hJ𝒜 ↦ not_subset_dyadicAtom_succ_of_mem_dyadicIntervalsUpTo j (h𝒜 hJ𝒜)
    simp [localHaarSpan_def, haarSpan_def, hempty]
  | succ d ih =>
    intro m hm hd j; have hmN : m ≤ N := by omega
    let I := dyadicAtom m j
    have hIdyad : I ∈ dyadicIntervals := dyadicAtom_mem_dyadicIntervals m j
    have ihL : Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' {J ∈ 𝒜 | J ⊆ leftHalfSet I}) =
        localHaarSpan 𝒜 (leftHalfSet I) := by
      dsimp [I]; rw [leftHalfSet_dyadicAtom]; exact ih (m + 1) (Nat.succ_le_succ hmN) (by omega) _
    have ihR : Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' {J ∈ 𝒜 | J ⊆ rightHalfSet I}) =
        localHaarSpan 𝒜 (rightHalfSet I) := by
      dsimp [I]; rw [rightHalfSet_dyadicAtom]
      exact ih (m + 1) (Nat.succ_le_succ hmN) (by omega) _
    by_cases hI𝒜 : I ∈ 𝒜
    · rw [subset_dyadic_filter_of_mem h𝒜 hI𝒜, Set.image_union, Set.image_union,
        Set.image_singleton, Submodule.span_union, Submodule.span_union, ihL, ihR,
        localHaarSpan_eq_sup_of_mem h𝒜 hI𝒜]
      let D := localHaarSpan 𝒜 (leftHalfSet I) ⊔ localHaarSpan 𝒜 (rightHalfSet I)
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [Submodule.span_singleton_le_iff_mem, ← localHaarSpan_eq_sup_of_mem h𝒜 hI𝒜]
        exact weightedOrthogHaar_mem_localHaarSpan w hI𝒜 hIdyad
      · rw [Submodule.span_singleton_le_iff_mem]
        have hsplit : haarLp I = weightedOrthogHaar N 𝒜 w I +
            weightedSubspaceProj N D w (haarLp I) := by rw [weightedOrthogHaar_def]; abel
        rw [hsplit]
        exact Submodule.add_mem _
          (le_sup_left (a := Submodule.span ℝ {weightedOrthogHaar N 𝒜 w I})
            (Submodule.subset_span (Set.mem_singleton _)))
          (le_sup_right (b := D) (weightedSubspaceProj_mem N D w (haarLp I)))
    · rw [subset_dyadic_filter_of_notMem h𝒜 hIdyad hI𝒜, Set.image_union, Submodule.span_union,
        ihL, ihR, localHaarSpan_eq_sup_of_notMem h𝒜 hIdyad hI𝒜]

/-- The orthogonalized Haar vectors $(k_J)_{J \in \mathcal{A}}$ span
$Y = \mathrm{span}\{h_J : J \in \mathcal{A}\}$. -/
theorem span_weightedOrthogHaar_eq_haarSpan {N : ℕ} {𝒜 : Set (Set ℝ)}
    (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (w : Lp ℝ 1 unitIntervalMeasure) :
    Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' 𝒜) = haarSpan 𝒜 := by
  have hset : {J ∈ 𝒜 | J ⊆ unitIntervalIco} = 𝒜 := by
    ext J
    exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, subset_unitIntervalIco_of_mem_dyadicIntervals
        (dyadicIntervalsUpTo_subset_dyadicIntervals N (h𝒜 h))⟩⟩
  calc
    Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' 𝒜)
      = Submodule.span ℝ (weightedOrthogHaar N 𝒜 w '' {J ∈ 𝒜 | J ⊆ unitIntervalIco}) := by
        nth_rw 2 [← hset]
    _ = localHaarSpan 𝒜 unitIntervalIco :=
        span_weightedOrthogHaar_eq_localHaarSpan h𝒜 w
          (unitIntervalIco_mem_dyadicIntervalsUpTo (N + 1))
    _ = haarSpan 𝒜 :=
        localHaarSpan_unitIntervalIco (h𝒜.trans (dyadicIntervalsUpTo_subset_dyadicIntervals N))

end Papers.arxiv_2609_31542
