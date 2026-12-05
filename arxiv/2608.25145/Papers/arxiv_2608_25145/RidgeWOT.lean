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

public import Papers.arxiv_2608_25145.VariationalFoundations

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Ridge-Regularized Primal Reductions and Fixed-Matrix Weak OT Block

This module formalizes Subsection 8.2 of `arXiv:2608.25145` (*Barycentric Weak Inner-Product
Gromov–Wasserstein* by Youssef Mroueh), establishing the ridge-regularized barycentric map and
moment primal reductions, $O(\varepsilon M_2(\nu))$ regularization bounds, quadratic coercivity and
strong convexity of the ridge cost, weak optimal transport duality and unique mean-map attainment
(Proposition 8.2), coupling-level convexity and non-uniqueness witnesses, and parameter Lipschitz
continuity of the weak OT oracle, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».wigwRidgeSq_nonneg`, `Papers.«arxiv-2608.25145».wigwRidge_sq`,
  `Papers.«arxiv-2608.25145».wigwRidgeSq_eq_sInf_admissibleMapSet`,
  `Papers.«arxiv-2608.25145».wigwRidgeSq_eq_sInf_isAdmissibleMeanMap`,
  `Papers.«arxiv-2608.25145».wigwRidgeSq_eq_moment_inf`,
  `Papers.«arxiv-2608.25145».wigwRidgeSq_sub_wigwSq_bounds`,
  `Papers.«arxiv-2608.25145».ridgeCost_coercive_and_strongConvex`: ridge map/moment primal
  equivalences, $O(\varepsilon M_2(\nu))$ approximation bounds, and coercivity/strong convexity
  (`\label{eq:ridge-map-primal}`, `\label{eq:ridge-moment-primal}`,
  `\label{eq:section8-ridge-coercivity}`).
- `Papers.«arxiv-2608.25145».ridge_wot_duality`, `Papers.«arxiv-2608.25145».ridgeOptMap`,
  `Papers.«arxiv-2608.25145».ridgeOptMap_spec`,
  `Papers.«arxiv-2608.25145».ridgeWOT_coupling_convex`,
  `Papers.«arxiv-2608.25145».exists_distinct_couplings_same_condMeanMap`,
  `Papers.«arxiv-2608.25145».integral_ridgeCost_eq_inner_moments`,
  `Papers.«arxiv-2608.25145».ridgeWOT_lipschitz`: Proposition 8.2 (`\label{prop:wot}`,
  `\label{eq:ridge-oracle-lipschitz}`).
- Shared matrix-norm, moment-ball, and integrability lemmas reused downstream:
  `Papers.«arxiv-2608.25145».norm_transpose_toEuclideanLin_le_frob`,
  `Papers.«arxiv-2608.25145».inner_toEuclideanLin_nonneg_of_posSemidef`,
  `Papers.«arxiv-2608.25145».abs_inner_toEuclideanLin_le_frob`,
  `Papers.«arxiv-2608.25145».quad_bilinear_excess`,
  `Papers.«arxiv-2608.25145».norm_sq_combo_excess`,
  `Papers.«arxiv-2608.25145».continuous_uncurry_ridgeCost`,
  `Papers.«arxiv-2608.25145».integrable_ridgeCost_lp`,
  `Papers.«arxiv-2608.25145».lpCrossMoment_mem_outerBallA`,
  `Papers.«arxiv-2608.25145».lpSecondMoment_mem_outerBallB`.

## Source correspondence

- `main.tex`: Subsection 8.2 (lines 1968–2103).
- `proofs_appendix_v_4.tex`: Appendix C.1 (`\label{proof:8.2}`,
  lines 801–877).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Algebraic, norm, and integrability helpers -/

private lemma lp_norm_sq_eq_integral_ridge {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

private lemma wigwMapObj_congr_ae_ridge {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m₁ m₂ : Eucl dx → Eucl dy} (h : m₁ =ᵐ[μ] m₂) :
    wigwMapObj μ m₁ = wigwMapObj μ m₂ := by
  rw [wigwMapObj_def, wigwMapObj_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp1 hp2
  rw [hp1, hp2]

private lemma wigwLpObj_nonneg_ridge {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) : 0 ≤ wigwLpObj m := by
  rw [wigwLpObj_def, wigwMapObj_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma norm_toEuclideanLin_le_frob {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Eucl n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg M) (norm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  rw [eucl_norm_sq_eq_sum, mul_pow, frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)).trans_eq
    (by rw [eucl_norm_sq_eq_sum])

private lemma norm_transpose_frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg A)]
  congr 1
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  rfl

/-- Frobenius bound $\lVert A^\top x \rVert \le \lVert A \rVert_F \lVert x \rVert$. -/
lemma norm_transpose_toEuclideanLin_le_frob {dx dy : ℕ}
    (A : Matrix (Fin dx) (Fin dy) ℝ) (x : Eucl dx) :
    ‖Aᵀ.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  calc ‖Aᵀ.toEuclideanLin x‖ ≤ ‖Aᵀ‖ * ‖x‖ := norm_toEuclideanLin_le_frob Aᵀ x
    _ = ‖A‖ * ‖x‖ := by rw [norm_transpose_frob]

/-- Nonnegativity of the quadratic form $\langle z, B z \rangle$ for $B \succeq 0$. -/
lemma inner_toEuclideanLin_nonneg_of_posSemidef {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) (z : Eucl d) :
    0 ≤ ⟪z, B.toEuclideanLin z⟫ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (WithLp.ofLp z)
  simpa only [eucl_inner_eq_sum, Matrix.toLpLin_apply, star_trivial, dotProduct] using h

/-- Frobenius Cauchy–Schwarz bound $|\langle u, M v \rangle| \le \lVert M \rVert_F \lVert u \rVert
\lVert v \rVert$. -/
lemma abs_inner_toEuclideanLin_le_frob {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : Eucl d) : |⟪u, M.toEuclideanLin v⟫| ≤ ‖M‖ * ‖u‖ * ‖v‖ := by
  calc |⟪u, M.toEuclideanLin v⟫|
      ≤ ‖u‖ * ‖M.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_frob M v)
        (norm_nonneg _)
    _ = ‖M‖ * ‖u‖ * ‖v‖ := by ring

/-- Affine-combination quadratic excess identity for any matrix quadratic form. -/
lemma quad_bilinear_excess {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (z₁ z₂ : Eucl d) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪z₁, M.toEuclideanLin z₁⟫ + b * ⟪z₂, M.toEuclideanLin z₂⟫ -
        ⟪a • z₁ + b • z₂, M.toEuclideanLin (a • z₁ + b • z₂)⟫ =
      a * b * ⟪z₁ - z₂, M.toEuclideanLin (z₁ - z₂)⟫ := by
  have ha1 : a * ⟪z₁, M.toEuclideanLin z₁⟫ = (a + b) * (a * ⟪z₁, M.toEuclideanLin z₁⟫) := by
    rw [hab, one_mul]
  have hb1 : b * ⟪z₂, M.toEuclideanLin z₂⟫ = (a + b) * (b * ⟪z₂, M.toEuclideanLin z₂⟫) := by
    rw [hab, one_mul]
  rw [ha1, hb1]
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Affine-combination norm-squared excess identity in any real inner product space. -/
lemma norm_sq_combo_excess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  have ha1 : a * ‖u‖ ^ 2 = (a + b) * (a * ‖u‖ ^ 2) := by rw [hab, one_mul]
  have hb1 : b * ‖v‖ ^ 2 = (a + b) * (b * ‖v‖ ^ 2) := by rw [hab, one_mul]
  rw [ha1, hb1, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right]
  have h1 : ‖a‖ ^ 2 = a ^ 2 := by simp [Real.norm_eq_abs]
  have h2 : ‖b‖ ^ 2 = b ^ 2 := by simp [Real.norm_eq_abs]
  nlinarith

/-- Joint continuity of `Function.uncurry (ridgeCost ε A B)`. -/
lemma continuous_uncurry_ridgeCost {dx dy : ℕ} (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    Continuous (Function.uncurry (ridgeCost ε A B)) := by
  have heq : Function.uncurry (ridgeCost ε A B) = fun p : Eucl dx × Eucl dy ↦
      (∑ j : Fin dy, p.2 j * ∑ k : Fin dy, ridgeMatrix B ε j k * p.2 k) -
        4 * ∑ j : Fin dy, p.2 j * ∑ i : Fin dx, A i j * p.1 i := by
    ext ⟨x, z⟩
    simp [Function.uncurry, ridgeCost_def, eucl_inner_eq_sum, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  rw [heq]
  fun_prop

/-- $\mu$-integrability of `fun x ↦ ridgeCost ε A B x (m x)` for every $m \in L^2(\mu;
\mathbb{R}^{d_y})$. -/
lemma integrable_ridgeCost_lp {dx dy : ℕ} {μ : Measure (Eucl dx)} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (ε : ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ)
    (m : Lp (Eucl dy) 2 μ) :
    Integrable (fun x ↦ ridgeCost ε A B x (m x)) μ := by
  let C : ℝ := 2 * ‖B‖ + |ε| + 2 * ‖A‖
  refine ((((integrable_const (1 : ℝ)).fun_add (hμ.integrable_norm_pow two_ne_zero)).fun_add
    ((Lp.memLp m).integrable_norm_pow two_ne_zero)).const_mul C).mono'
    ((continuous_uncurry_ridgeCost ε A B).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable m)))
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [id_eq]
  rw [Real.norm_eq_abs, ridgeCost_eq_unregCost_add, unregCost_def]
  have hB_bd : |2 * ⟪m x, B.toEuclideanLin (m x)⟫| ≤ 2 * ‖B‖ * ‖m x‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := abs_inner_toEuclideanLin_le_frob B (m x) (m x)
    nlinarith
  have hA_bd : |4 * ⟪m x, Aᵀ.toEuclideanLin x⟫| ≤ 2 * ‖A‖ * (‖x‖ ^ 2 + ‖m x‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have h1 : |⟪m x, Aᵀ.toEuclideanLin x⟫| ≤ ‖m x‖ * (‖A‖ * ‖x‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le_frob A x) (norm_nonneg _))
    nlinarith [sq_nonneg (‖x‖ - ‖m x‖), norm_nonneg A]
  have hε_bd : |ε * ‖m x‖ ^ 2| = |ε| * ‖m x‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖m x‖)]
  have htri : |2 * ⟪m x, B.toEuclideanLin (m x)⟫ - 4 * ⟪m x, Aᵀ.toEuclideanLin x⟫ +
      ε * ‖m x‖ ^ 2| ≤ |2 * ⟪m x, B.toEuclideanLin (m x)⟫| +
      |4 * ⟪m x, Aᵀ.toEuclideanLin x⟫| + |ε * ‖m x‖ ^ 2| := by
    linarith [abs_add_le (2 * ⟪m x, B.toEuclideanLin (m x)⟫ - 4 * ⟪m x, Aᵀ.toEuclideanLin x⟫)
      (ε * ‖m x‖ ^ 2), abs_sub (2 * ⟪m x, B.toEuclideanLin (m x)⟫)
      (4 * ⟪m x, Aᵀ.toEuclideanLin x⟫)]
  dsimp only [C]
  nlinarith [norm_nonneg B, norm_nonneg A, abs_nonneg ε, sq_nonneg ‖x‖, sq_nonneg ‖m x‖]

/-! ### Subsection 8.2: Ridge primal reductions, approximation bounds, and cost coercivity -/

/-- Nonnegativity of $\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu) \ge 0$ when
$\varepsilon \ge 0$. -/
theorem wigwRidgeSq_nonneg {dx dy : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    0 ≤ wigwRidgeSq ε μ ν := by
  rw [wigwRidgeSq_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨π, _, rfl⟩
  dsimp only
  rw [wigwMapObj_def]
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hε (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Exact square identity
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}(\mu, \nu)^2 =
\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu)$ for $\varepsilon \ge 0$. -/
@[simp, grind =]
theorem wigwRidge_sq {dx dy : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    wigwRidge ε μ ν ^ 2 = wigwRidgeSq ε μ ν := by
  rw [wigwRidge_def, Real.sq_sqrt (wigwRidgeSq_nonneg hε μ ν)]

/-- Ridge barycentric map primal equivalence:
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu) =
\inf_{m \in \mathcal{C}_\nu} \{ \mathcal{J}_\mu(m) +
\varepsilon \lVert m \rVert_{L^2(\mu)}^2 \}$. -/
theorem wigwRidgeSq_eq_sInf_admissibleMapSet {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) (ε : ℝ) :
    wigwRidgeSq ε μ ν =
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦ wigwLpObj m + ε * ‖m‖ ^ 2) '' admissibleMapSet μ ν) := by
  rw [wigwRidgeSq_def]
  congr 1
  ext r
  constructor
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨_, m, hm_mem, hm_ae, hm_eq⟩ := condMeanMap_mem_admissibleMapSet hν hπ
    refine ⟨m, hm_mem, ?_⟩
    dsimp only
    rw [hm_eq, lp_norm_sq_eq_integral_ridge m,
      integral_congr_ae (hm_ae.mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx)]
  · rintro ⟨m, hm_mem, rfl⟩
    obtain ⟨π, hπ, hm_ae, hm_eq⟩ := exists_isCoupling_condMeanMap_ae_eq hν hm_mem
    refine ⟨π, hπ, ?_⟩
    dsimp only
    rw [hm_eq, lp_norm_sq_eq_integral_ridge m,
      integral_congr_ae (hm_ae.symm.mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx)]

/-- Function-level admissible map representation of
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu)$. -/
theorem wigwRidgeSq_eq_sInf_isAdmissibleMeanMap {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) (ε : ℝ) :
    wigwRidgeSq ε μ ν =
      sInf ((fun m : Eucl dx → Eucl dy ↦ wigwMapObj μ m + ε * ∫ x, ‖m x‖ ^ 2 ∂μ) ''
        { m | IsAdmissibleMeanMap μ ν m }) := by
  rw [wigwRidgeSq_eq_sInf_admissibleMapSet hν ε]
  congr 1
  ext r
  constructor
  · rintro ⟨m, hm_mem, rfl⟩
    let f : Eucl dx → Eucl dy := (Lp.aestronglyMeasurable m).mk m
    have hf_ae : (m : Eucl dx → Eucl dy) =ᵐ[μ] f := (Lp.aestronglyMeasurable m).ae_eq_mk
    refine ⟨f, isAdmissibleMeanMap_iff.mpr ⟨(Lp.aestronglyMeasurable m).measurable_mk,
      (Lp.memLp m).ae_eq hf_ae,
      lpPushforward_eq_map_of_ae_eq m hf_ae ▸ mem_admissibleMapSet_iff.mp hm_mem⟩, ?_⟩
    dsimp only
    rw [wigwLpObj_def, wigwMapObj_congr_ae_ridge hf_ae.symm, lp_norm_sq_eq_integral_ridge m,
      integral_congr_ae (hf_ae.mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx)]
  · rintro ⟨f, hf_adm, rfl⟩
    obtain ⟨_, hf_mem, hf_cx⟩ := isAdmissibleMeanMap_iff.mp hf_adm
    let m : Lp (Eucl dy) 2 μ := hf_mem.toLp f
    have hm_ae := hf_mem.coeFn_toLp
    refine ⟨m, by rw [mem_admissibleMapSet_iff, lpPushforward_eq_map_of_ae_eq m hm_ae]; exact hf_cx,
      ?_⟩
    dsimp only
    rw [wigwLpObj_def, wigwMapObj_congr_ae_ridge hm_ae, lp_norm_sq_eq_integral_ridge m,
      integral_congr_ae (hm_ae.mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ ^ 2) hx)]

/-- Ridge moment primal reduction:
$\mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu) = \lVert S_\mu \rVert_F^2 +
\inf_{m \in \mathcal{C}_\nu} \{ \lVert S_m \rVert_F^2 - 2 \lVert M_m \rVert_F^2 +
\varepsilon \lVert m \rVert_{L^2(\mu)}^2 \}$. -/
theorem wigwRidgeSq_eq_moment_inf {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (ε : ℝ) :
    wigwRidgeSq ε μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦
          ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 + ε * ‖m‖ ^ 2) ''
        admissibleMapSet μ ν) := by
  set c : ℝ := ‖secondMomentMatrix μ‖ ^ 2
  set S := admissibleMapSet μ ν
  set g : Lp (Eucl dy) 2 μ → ℝ :=
    fun m ↦ ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2 + ε * ‖m‖ ^ 2
  have hcg : ∀ m ∈ S, wigwLpObj m + ε * ‖m‖ ^ 2 = c + g m ∧
      -|ε| * secondMoment ν ≤ c + g m := fun m hm ↦ by
    have heq : wigwLpObj m + ε * ‖m‖ ^ 2 = c + g m := by
      rw [wigwLpObj_eq_moment_norms hμ m]; dsimp only [c, g]; ring
    have hnorm : ‖m‖ ^ 2 ≤ secondMoment ν :=
      (norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm).2
    have hlow : -|ε| * secondMoment ν ≤ ε * ‖m‖ ^ 2 := by
      have h1 : -|ε| * ‖m‖ ^ 2 ≤ ε * ‖m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (neg_abs_le ε) (sq_nonneg _)
      have h2 : -|ε| * secondMoment ν ≤ -|ε| * ‖m‖ ^ 2 := by nlinarith [abs_nonneg ε]
      linarith
    exact ⟨heq, by linarith [wigwLpObj_nonneg_ridge m]⟩
  rw [wigwRidgeSq_eq_sInf_admissibleMapSet hν ε, Set.image_congr fun m hm ↦ (hcg m hm).1]
  have hne : S.Nonempty := admissibleMapSet_nonempty hν
  have hg_bdd : BddBelow (g '' S) :=
    ⟨-|ε| * secondMoment ν - c, by rintro _ ⟨m, hm, rfl⟩; linarith [(hcg m hm).2]⟩
  have hcg_bdd : BddBelow ((fun m ↦ c + g m) '' S) :=
    ⟨-|ε| * secondMoment ν, by rintro _ ⟨m, hm, rfl⟩; exact (hcg m hm).2⟩
  refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ hne) ?_)
  · have hle : sInf ((fun m ↦ c + g m) '' S) - c ≤ sInf (g '' S) := by
      refine le_csInf (Set.Nonempty.image g hne) ?_
      rintro _ ⟨m, hm, rfl⟩
      linarith [csInf_le hcg_bdd ⟨m, hm, rfl⟩]
    linarith
  · rintro _ ⟨m, hm, rfl⟩
    dsimp only
    linarith [csInf_le hg_bdd ⟨m, hm, rfl⟩]

/-- Ridge regularization approximation bounds: for $\varepsilon \ge 0$,
$0 \le \mathrm{wIGW}_{\mathrm{bar}, \varepsilon}^2(\mu, \nu) -
\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu) \le \varepsilon M_2(\nu)$. -/
theorem wigwRidgeSq_sub_wigwSq_bounds {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ wigwRidgeSq ε μ ν - wigwSq μ ν ∧
      wigwRidgeSq ε μ ν - wigwSq μ ν ≤ ε * secondMoment ν := by
  set S := admissibleMapSet μ ν
  have hne : S.Nonempty := admissibleMapSet_nonempty hν
  have hbdd0 : BddBelow (wigwLpObj '' S) :=
    ⟨0, by rintro _ ⟨m, _, rfl⟩; exact wigwLpObj_nonneg_ridge m⟩
  have hbddε : BddBelow ((fun m : Lp (Eucl dy) 2 μ ↦ wigwLpObj m + ε * ‖m‖ ^ 2) '' S) :=
    ⟨0, by rintro _ ⟨m, _, rfl⟩; exact add_nonneg (wigwLpObj_nonneg_ridge m) (by positivity)⟩
  rw [wigwRidgeSq_eq_sInf_admissibleMapSet hν ε, wigwSq_eq_sInf_admissibleMapSet hν]
  constructor
  · have hle : sInf (wigwLpObj '' S) ≤
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦ wigwLpObj m + ε * ‖m‖ ^ 2) '' S) := by
      refine le_csInf (Set.Nonempty.image _ hne) ?_
      rintro _ ⟨m, hm, rfl⟩
      exact (csInf_le hbdd0 ⟨m, hm, rfl⟩).trans (by linarith [mul_nonneg hε (sq_nonneg ‖m‖)])
    linarith
  · have hle : sInf ((fun m : Lp (Eucl dy) 2 μ ↦ wigwLpObj m + ε * ‖m‖ ^ 2) '' S) -
        ε * secondMoment ν ≤ sInf (wigwLpObj '' S) := by
      refine le_csInf (Set.Nonempty.image _ hne) ?_
      rintro _ ⟨m, hm, rfl⟩
      have hm_le := mul_le_mul_of_nonneg_left
        (norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm).2 hε
      linarith [csInf_le hbddε ⟨m, hm, rfl⟩]
    linarith

/-- Uniform quadratic coercivity, quadratic upper bound, and $2\varepsilon$-strong convexity in $z$
of the fixed-matrix ridge cost $c_{A, B}^\varepsilon(x, z)$. -/
theorem ridgeCost_coercive_and_strongConvex {dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    (∀ x z, (ε / 2) * ‖z‖ ^ 2 - (8 * ‖A‖ ^ 2 / ε) * ‖x‖ ^ 2 ≤ ridgeCost ε A B x z) ∧
    (∃ C₀ ≥ 0, ∀ x z, |ridgeCost ε A B x z| ≤ C₀ * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2)) ∧
    (∀ x, StrongConvexOn Set.univ (2 * ε) (ridgeCost ε A B x)) := by
  refine ⟨fun x z ↦ ?_, ⟨2 * ‖B‖ + ε + 2 * ‖A‖, by positivity, fun x z ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [ridgeCost_eq_unregCost_add, unregCost_def]
    have hB_nn : 0 ≤ ⟪z, B.toEuclideanLin z⟫ := inner_toEuclideanLin_nonneg_of_posSemidef hB z
    have hA_le : ⟪z, Aᵀ.toEuclideanLin x⟫ ≤ ‖z‖ * (‖A‖ * ‖x‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le_frob A x) (norm_nonneg _))
    have hyoung : 0 ≤ (ε * ‖z‖ - 4 * ‖A‖ * ‖x‖) ^ 2 / (2 * ε) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hexp : (ε * ‖z‖ - 4 * ‖A‖ * ‖x‖) ^ 2 / (2 * ε) =
        (ε / 2) * ‖z‖ ^ 2 - 4 * ‖A‖ * ‖x‖ * ‖z‖ + (8 * ‖A‖ ^ 2 / ε) * ‖x‖ ^ 2 := by
      field_simp [hε.ne']; ring
    linarith
  · rw [ridgeCost_eq_unregCost_add, unregCost_def]
    have hB_bd : |2 * ⟪z, B.toEuclideanLin z⟫| ≤ 2 * ‖B‖ * ‖z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_inner_toEuclideanLin_le_frob B z z]
    have hA_bd : |4 * ⟪z, Aᵀ.toEuclideanLin x⟫| ≤ 2 * ‖A‖ * (‖x‖ ^ 2 + ‖z‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h1 : |⟪z, Aᵀ.toEuclideanLin x⟫| ≤ ‖z‖ * (‖A‖ * ‖x‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le_frob A x) (norm_nonneg _))
      nlinarith [sq_nonneg (‖x‖ - ‖z‖), norm_nonneg A]
    have hε_bd : |ε * ‖z‖ ^ 2| = ε * ‖z‖ ^ 2 := abs_of_nonneg (by positivity)
    have htri : |2 * ⟪z, B.toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫ + ε * ‖z‖ ^ 2| ≤
        |2 * ⟪z, B.toEuclideanLin z⟫| + |4 * ⟪z, Aᵀ.toEuclideanLin x⟫| + |ε * ‖z‖ ^ 2| := by
      linarith [abs_add_le (2 * ⟪z, B.toEuclideanLin z⟫ - 4 * ⟪z, Aᵀ.toEuclideanLin x⟫)
        (ε * ‖z‖ ^ 2), abs_sub (2 * ⟪z, B.toEuclideanLin z⟫) (4 * ⟪z, Aᵀ.toEuclideanLin x⟫)]
    nlinarith [norm_nonneg B, norm_nonneg A, sq_nonneg ‖x‖, sq_nonneg ‖z‖]
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hsimp : ∀ z : Eucl dy,
        ridgeCost ε A B x z - (2 * ε) / 2 * ‖z‖ ^ 2 = unregCost A B x z := fun z ↦ by
      rw [ridgeCost_eq_unregCost_add]; ring
    simp only [hsimp, unregCost_def, smul_eq_mul]
    have hex := quad_bilinear_excess B z₁ z₂ hab
    have hnn : 0 ≤ a * b * ⟪z₁ - z₂, B.toEuclideanLin (z₁ - z₂)⟫ :=
      mul_nonneg (mul_nonneg ha hb) (inner_toEuclideanLin_nonneg_of_posSemidef hB (z₁ - z₂))
    have hlin : ⟪a • z₁ + b • z₂, Aᵀ.toEuclideanLin x⟫ =
        a * ⟪z₁, Aᵀ.toEuclideanLin x⟫ + b * ⟪z₂, Aᵀ.toEuclideanLin x⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith

/-! ### Proposition 8.2: Weak OT duality, coupling convexity, and parameter Lipschitz estimate -/

/-- Weak optimal transport duality and unique mean-map attainment for the fixed-matrix ridge cost
$c_{A, B}^\varepsilon$ ($B \succeq 0$, $\varepsilon > 0$):
(i) attainment of a minimizing coupling $\pi^\star \in \Pi(\mu, \nu)$;
(ii) primal coupling/map equality and existence of a unique optimal map
$m^\star \in \mathcal{C}_\nu \subset L^2(\mu; \mathbb{R}^{d_y})$;
(iii) $\mu$-a.e. agreement of `condMeanMap π` with $m^\star$ for every minimizing coupling $\pi$;
and (iv) strong duality over $u \in \mathcal{U}_2^{\mathrm{cvx}}$ with integrable
$Q_{A, B}^{(\varepsilon)} u$ and $u$. -/
theorem ridge_wot_duality {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    (∃ πStar : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling πStar μ ν ∧
      (∫ x, ridgeCost ε A B x (condMeanMap πStar x) ∂μ) = ridgeWOT ε A B μ ν) ∧
    (ridgeWOT ε A B μ ν =
        sInf ((fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m x) ∂μ) ''
          admissibleMapSet μ ν) ∧
      ∃! mStar : Lp (Eucl dy) 2 μ,
        mStar ∈ admissibleMapSet μ ν ∧
        IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m x) ∂μ)
          (admissibleMapSet μ ν) mStar ∧
        (∫ x, ridgeCost ε A B x (mStar x) ∂μ) = ridgeWOT ε A B μ ν) ∧
    (∀ mStar : Lp (Eucl dy) 2 μ,
      mStar ∈ admissibleMapSet μ ν →
      (∫ x, ridgeCost ε A B x (mStar x) ∂μ) = ridgeWOT ε A B μ ν →
      ∀ π : Measure (Eucl dx × Eucl dy), TauCeti.IsCoupling π μ ν →
        (∫ x, ridgeCost ε A B x (condMeanMap π x) ∂μ) = ridgeWOT ε A B μ ν →
        condMeanMap π =ᵐ[μ] (mStar : Eucl dx → Eucl dy)) ∧
    ((∀ u ∈ quadConvexPotentials dy,
        Integrable (ridgeQTransform ε A B u) μ ∧ Integrable u ν) ∧
      ridgeWOT ε A B μ ν =
        sSup ((fun u : Eucl dy → ℝ ↦ (∫ x, ridgeQTransform ε A B u x ∂μ) - ∫ y, u y ∂ν) ''
          quadConvexPotentials dy)) := by
  obtain ⟨hlb_raw, ⟨C₀, hC₀_nn, hub_raw⟩, hsc⟩ := ridgeCost_coercive_and_strongConvex hε A hB
  let C_tot : ℝ := max (8 * ‖A‖ ^ 2 / ε) C₀
  have hC_lb : ∀ x z, (ε / 2) * ‖z‖ ^ 2 - C_tot * (1 + ‖x‖ ^ 2) ≤ ridgeCost ε A B x z :=
    fun x z ↦ by
      have h1 : (8 * ‖A‖ ^ 2 / ε) * ‖x‖ ^ 2 ≤ C_tot * (1 + ‖x‖ ^ 2) := by
        have hle : 8 * ‖A‖ ^ 2 / ε ≤ C_tot := le_max_left _ _
        have hC_nn : 0 ≤ C_tot := hC₀_nn.trans (le_max_right _ _)
        nlinarith [sq_nonneg ‖x‖]
      linarith [hlb_raw x z]
  have hC_ub : ∀ x z, ridgeCost ε A B x z ≤ C_tot * (1 + ‖x‖ ^ 2 + ‖z‖ ^ 2) := fun x z ↦
    (le_abs_self _).trans ((hub_raw x z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hcont := continuous_uncurry_ridgeCost ε A B
  have hconv : ∀ x, ConvexOn ℝ Set.univ (ridgeCost ε A B x) := fun x ↦
    (hsc x).convexOn fun r ↦ by dsimp only; positivity
  obtain ⟨hwell, hπ_att, ⟨hmap_eq, mStar, hmStar_mem, hmStar_min, hmStar_val⟩, hdual⟩ :=
    barycentric_wot_blueprint hμ hν hcont hconv (by positivity : 0 < ε / 2) hC_lb hC_ub
  rw [← ridgeWOT_def] at hπ_att hmap_eq hmStar_val hdual
  have hmin_iff_eq : ∀ {m : Lp (Eucl dy) 2 μ}, m ∈ admissibleMapSet μ ν →
      (IsMinOn (fun m' : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m' x) ∂μ)
          (admissibleMapSet μ ν) m ↔
        (∫ x, ridgeCost ε A B x (m x) ∂μ) = ridgeWOT ε A B μ ν) := by
    intro m hm
    constructor
    · intro hmin
      exact le_antisymm
        (hmStar_val ▸ isMinOn_iff.mp hmin mStar hmStar_mem)
        (hmStar_val ▸ isMinOn_iff.mp hmStar_min m hm)
    · intro hval
      rw [isMinOn_iff]
      intro m' hm'
      rw [hval, ← hmStar_val]
      exact isMinOn_iff.mp hmStar_min m' hm'
  have huniq : ∀ m : Lp (Eucl dy) 2 μ,
      m ∈ admissibleMapSet μ ν →
      IsMinOn (fun m' : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m' x) ∂μ)
        (admissibleMapSet μ ν) m →
      m = mStar := fun m hm hmin ↦
    barycentric_wot_unique_map hμ hcont (by positivity : 0 < 2 * ε) hsc
      (fun x z ↦ by nlinarith [hC_lb x z, sq_nonneg ‖z‖]) hC_ub hm hmStar_mem hmin hmStar_min
  have hQ_eq : ∀ u : Eucl dy → ℝ,
      ridgeQTransform ε A B u = barycentricQTransform (ridgeCost ε A B) u :=
    fun u ↦ funext (ridgeQTransform_eq_barycentricQTransform ε A B u)
  refine ⟨hπ_att, ⟨hmap_eq, mStar, ⟨hmStar_mem, hmStar_min, hmStar_val⟩, ?_⟩, ?_, ?_⟩
  · rintro m ⟨hm_mem, hm_min, _⟩
    exact huniq m hm_mem hm_min
  · intro m₀ hm₀_mem hm₀_val π hπ hπ_val
    have hm₀_eq : m₀ = mStar := huniq m₀ hm₀_mem ((hmin_iff_eq hm₀_mem).mpr hm₀_val)
    rw [hm₀_eq]
    obtain ⟨_, _, hm_lp, hm_mem⟩ := condMeanMap_memLp_and_convexOrder hν hπ
    have hm_val : (∫ x, ridgeCost ε A B x ((hm_lp.toLp (condMeanMap π)) x) ∂μ) =
        ridgeWOT ε A B μ ν :=
      (integral_congr_ae (hm_lp.coeFn_toLp.mono fun _ hx ↦
        congrArg (ridgeCost ε A B _) hx)).trans hπ_val
    have hm_eq : hm_lp.toLp (condMeanMap π) = mStar :=
      huniq _ hm_mem ((hmin_iff_eq hm_mem).mpr hm_val)
    exact hm_lp.coeFn_toLp.symm.trans (hm_eq ▸ EventuallyEq.rfl)
  · refine ⟨fun u hu ↦ ?_, ?_⟩
    · rw [hQ_eq u]
      exact ⟨(hwell u hu).2.1, (hwell u hu).2.2⟩
    · rw [hdual]
      congr 1
      ext r
      constructor <;> (rintro ⟨u, hu, rfl⟩; refine ⟨u, hu, ?_⟩; dsimp only; rw [hQ_eq u])

/-- Unique optimal barycentric map $m_{A, B} \in \mathcal{C}_\nu \subset L^2(\mu; \mathbb{R}^{d_y})$
solving the fixed-matrix ridge weak optimal transport block
$\mathsf{W}_{A, B}^\varepsilon(\mu, \nu)$ for $\varepsilon > 0$ and $B \succeq 0$. -/
def ridgeOptMap {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) : Lp (Eucl dy) 2 μ :=
  Classical.choose (ridge_wot_duality hμ hν hε A hB).2.1.2

/-- Defining specification and uniqueness of `ridgeOptMap`. -/
theorem ridgeOptMap_spec {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    ridgeOptMap hμ hν hε A hB ∈ admissibleMapSet μ ν ∧
    IsMinOn (fun m : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m x) ∂μ)
      (admissibleMapSet μ ν) (ridgeOptMap hμ hν hε A hB) ∧
    (∫ x, ridgeCost ε A B x (ridgeOptMap hμ hν hε A hB x) ∂μ) = ridgeWOT ε A B μ ν ∧
    (∀ m ∈ admissibleMapSet μ ν,
      (IsMinOn (fun m' : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m' x) ∂μ)
          (admissibleMapSet μ ν) m ↔ m = ridgeOptMap hμ hν hε A hB) ∧
      ((∫ x, ridgeCost ε A B x (m x) ∂μ) = ridgeWOT ε A B μ ν ↔
        m = ridgeOptMap hμ hν hε A hB)) := by
  have hex := (ridge_wot_duality hμ hν hε A hB).2.1.2
  have hspec := Classical.choose_spec hex
  have hm₀ : ridgeOptMap hμ hν hε A hB = Classical.choose hex := rfl
  rw [← hm₀] at hspec
  obtain ⟨⟨hmem, hmin, hval⟩, huniq⟩ := hspec
  refine ⟨hmem, hmin, hval, fun m hm ↦ ⟨⟨fun hm_min ↦ ?_, ?_⟩, ⟨fun hm_val ↦ ?_, ?_⟩⟩⟩
  · have hm_val : (∫ x, ridgeCost ε A B x (m x) ∂μ) = ridgeWOT ε A B μ ν :=
      le_antisymm (hval ▸ isMinOn_iff.mp hm_min _ hmem) (hval ▸ isMinOn_iff.mp hmin m hm)
    exact huniq m ⟨hm, hm_min, hm_val⟩
  · rintro rfl; exact hmin
  · have hm_min : IsMinOn (fun m' : Lp (Eucl dy) 2 μ ↦ ∫ x, ridgeCost ε A B x (m' x) ∂μ)
        (admissibleMapSet μ ν) m := by
      rw [isMinOn_iff]; intro m' hm'
      rw [hm_val, ← hval]; exact isMinOn_iff.mp hmin m' hm'
    exact huniq m ⟨hm, hm_min, hm_val⟩
  · rintro rfl; exact hval

private lemma setIntegral_condMeanMap_eq_coupling {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) {s : Set (Eucl dx)} (hs : MeasurableSet s) :
    Integrable (fun q : Eucl dx × Eucl dy ↦ s.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2) π ∧
      (∫ x in s, condMeanMap π x ∂μ) =
        ∫ q, s.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2 ∂π := by
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let φ : Eucl dx × Eucl dy → Eucl dy := fun q ↦ s.indicator (fun _ ↦ (1 : ℝ)) q.1 • q.2
  have hφ_meas : Measurable φ :=
    (((measurable_const (a := (1 : ℝ))).indicator hs).comp measurable_fst).smul measurable_snd
  have hsnd_int : Integrable (Prod.snd : Eucl dx × Eucl dy → Eucl dy) π :=
    hπ.integrable_comp_snd (hasFiniteFirstMoment_of_memLp_two hν).integrable_id
  have hφ_int : Integrable φ π :=
    hsnd_int.norm.mono' hφ_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ by
      dsimp only [φ, Function.comp_apply]
      by_cases hq : q.1 ∈ s <;> simp [hq])
  refine ⟨hφ_int, ?_⟩
  have hφ_cp : Integrable φ (μ ⊗ₘ π.condKernel) := by rwa [hπ.compProd_condKernel]
  have hcomp := Measure.integral_compProd hφ_cp
  rw [hπ.compProd_condKernel] at hcomp
  rw [hcomp, ← integral_indicator hs]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [φ]
  by_cases hx : x ∈ s
  · simp [hx, condMeanMap_apply]
  · simp [hx]

/-- Affinity of `condMeanMap` and strong-in-mean convexity of the ridge coupling objective along
convex combinations $\pi_t = a \pi_0 + b \pi_1$ in $\Pi(\mu, \nu)$. -/
theorem ridgeWOT_coupling_convex {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin dx) (Fin dy) ℝ)
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    {π₀ π₁ : Measure (Eucl dx × Eucl dy)}
    (hπ₀ : TauCeti.IsCoupling π₀ μ ν) (hπ₁ : TauCeti.IsCoupling π₁ μ ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let π_t : Measure (Eucl dx × Eucl dy) := ENNReal.ofReal a • π₀ + ENNReal.ofReal b • π₁
    TauCeti.IsCoupling π_t μ ν ∧
    (condMeanMap π_t =ᵐ[μ] fun x ↦ a • condMeanMap π₀ x + b • condMeanMap π₁ x) ∧
    (∫ x, ridgeCost ε A B x (condMeanMap π_t x) ∂μ) ≤
      a * (∫ x, ridgeCost ε A B x (condMeanMap π₀ x) ∂μ) +
        b * (∫ x, ridgeCost ε A B x (condMeanMap π₁ x) ∂μ) -
        ε * a * b * ∫ x, ‖condMeanMap π₀ x - condMeanMap π₁ x‖ ^ 2 ∂μ := by
  intro π_t
  have hsmul_μ : ENNReal.ofReal a • μ + ENNReal.ofReal b • μ = μ := by
    rw [← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul]
  have hsmul_ν : ENNReal.ofReal a • ν + ENNReal.ofReal b • ν = ν := by
    rw [← add_smul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_smul]
  have hπ_t : TauCeti.IsCoupling π_t μ ν := by
    have hc := (hπ₀.smul (ENNReal.ofReal a)).add (hπ₁.smul (ENNReal.ofReal b))
    rwa [hsmul_μ, hsmul_ν] at hc
  obtain ⟨_, _, hm₀_lp, _⟩ := condMeanMap_memLp_and_convexOrder hν hπ₀
  obtain ⟨_, _, hm₁_lp, _⟩ := condMeanMap_memLp_and_convexOrder hν hπ₁
  obtain ⟨_, _, hm_t_lp, _⟩ := condMeanMap_memLp_and_convexOrder hν hπ_t
  have hm₀_int : Integrable (condMeanMap π₀) μ := hm₀_lp.integrable one_le_two
  have hm₁_int : Integrable (condMeanMap π₁) μ := hm₁_lp.integrable one_le_two
  have hm_t_int : Integrable (condMeanMap π_t) μ := hm_t_lp.integrable one_le_two
  have hae_mean : condMeanMap π_t =ᵐ[μ] fun x ↦ a • condMeanMap π₀ x + b • condMeanMap π₁ x := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s _ _ ↦ hm_t_int.integrableOn)
      (fun s _ _ ↦ ((hm₀_int.smul a).fun_add (hm₁_int.smul b)).integrableOn)
      fun s hs _ ↦ ?_
    obtain ⟨hφ₀, heq₀⟩ := setIntegral_condMeanMap_eq_coupling hν hπ₀ hs
    obtain ⟨hφ₁, heq₁⟩ := setIntegral_condMeanMap_eq_coupling hν hπ₁ hs
    obtain ⟨_, heq_t⟩ := setIntegral_condMeanMap_eq_coupling hν hπ_t hs
    rw [heq_t]
    dsimp only [π_t]
    rw [integral_add_measure (hφ₀.smul_measure ENNReal.ofReal_ne_top)
        (hφ₁.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, ← heq₀, ← heq₁]
    symm
    calc ∫ x in s, (a • condMeanMap π₀ x + b • condMeanMap π₁ x) ∂μ
        = (∫ x in s, a • condMeanMap π₀ x ∂μ) + ∫ x in s, b • condMeanMap π₁ x ∂μ :=
          integral_add (hm₀_int.smul a).integrableOn (hm₁_int.smul b).integrableOn
      _ = a • (∫ x in s, condMeanMap π₀ x ∂μ) + b • ∫ x in s, condMeanMap π₁ x ∂μ := by
          rw [integral_smul, integral_smul]
  refine ⟨hπ_t, hae_mean, ?_⟩
  have hsc := (ridgeCost_coercive_and_strongConvex hε A hB).2.2
  have hc_int : ∀ {f : Eucl dx → Eucl dy} (hf : MemLp f 2 μ),
      Integrable (fun x ↦ ridgeCost ε A B x (f x)) μ := fun {f} hf ↦
    (integrable_ridgeCost_lp hμ ε A B (hf.toLp f)).congr
      (hf.coeFn_toLp.mono fun _ hx ↦ congrArg (ridgeCost ε A B _) hx)
  have hint_t := hc_int hm_t_lp
  have hint₀ := hc_int hm₀_lp
  have hint₁ := hc_int hm₁_lp
  have hdiff_lp : MemLp (fun x ↦ condMeanMap π₀ x - condMeanMap π₁ x) 2 μ := hm₀_lp.sub hm₁_lp
  have hint_diff : Integrable (fun x ↦ (ε * a * b) * ‖condMeanMap π₀ x - condMeanMap π₁ x‖ ^ 2) μ :=
    (hdiff_lp.integrable_norm_pow two_ne_zero).const_mul (ε * a * b)
  have hrhs_eq : a * (∫ x, ridgeCost ε A B x (condMeanMap π₀ x) ∂μ) +
        b * (∫ x, ridgeCost ε A B x (condMeanMap π₁ x) ∂μ) -
        ε * a * b * ∫ x, ‖condMeanMap π₀ x - condMeanMap π₁ x‖ ^ 2 ∂μ =
      ∫ x, ((a * ridgeCost ε A B x (condMeanMap π₀ x) +
          b * ridgeCost ε A B x (condMeanMap π₁ x)) -
          (ε * a * b) * ‖condMeanMap π₀ x - condMeanMap π₁ x‖ ^ 2) ∂μ := by
    rw [integral_sub ((hint₀.const_mul a).fun_add (hint₁.const_mul b)) hint_diff,
      integral_add (hint₀.const_mul a) (hint₁.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs_eq]
  refine integral_mono_ae hint_t
    (((hint₀.const_mul a).fun_add (hint₁.const_mul b)).sub hint_diff)
    (hae_mean.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]
  have hconv := (strongConvexOn_iff_convex.mp (hsc x)).2
    (mem_univ (condMeanMap π₀ x)) (mem_univ (condMeanMap π₁ x)) ha hb hab
  have hpar := norm_sq_combo_excess (condMeanMap π₀ x) (condMeanMap π₁ x) hab
  simp only [smul_eq_mul] at hconv
  have h2ε : (2 * ε) / 2 = ε := by ring
  rw [h2ε] at hconv
  nlinarith [congrArg (fun r ↦ ε * r) hpar]

/-- Non-strict convexity and non-uniqueness witness on $\mathbb{R}^1$:
there exist non-Dirac probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^1)$ and two
distinct couplings $\pi_0 \ne \pi_1$ in $\Pi(\mu, \nu)$ that induce the exact same $\mu$-a.e.
conditional mean (`condMeanMap π₀ =ᵐ[μ] condMeanMap π₁`), attain equal coupling objective along
their midpoint for all $(\varepsilon, A, B)$, and both minimize
$\mathsf{W}_{0, 0}^\varepsilon(\mu, \nu)$ for every $\varepsilon > 0$. -/
theorem exists_distinct_couplings_same_condMeanMap :
    ∃ (μ ν : Measure (Eucl 1)) (π₀ π₁ : Measure (Eucl 1 × Eucl 1)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x, μ ≠ Measure.dirac x) ∧ (∀ y, ν ≠ Measure.dirac y) ∧
      MemLp (id : Eucl 1 → Eucl 1) 2 μ ∧ MemLp (id : Eucl 1 → Eucl 1) 2 ν ∧
      TauCeti.IsCoupling π₀ μ ν ∧ TauCeti.IsCoupling π₁ μ ν ∧ π₀ ≠ π₁ ∧
      (condMeanMap π₀ =ᵐ[μ] condMeanMap π₁) ∧
      (∀ (ε : ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ),
        let πMid := (2⁻¹ : ℝ≥0∞) • π₀ + (2⁻¹ : ℝ≥0∞) • π₁
        (∫ x, ridgeCost ε A B x (condMeanMap πMid x) ∂μ) =
          (2⁻¹ : ℝ) * (∫ x, ridgeCost ε A B x (condMeanMap π₀ x) ∂μ) +
            (2⁻¹ : ℝ) * (∫ x, ridgeCost ε A B x (condMeanMap π₁ x) ∂μ)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        (∫ x, ridgeCost ε 0 0 x (condMeanMap π₀ x) ∂μ) = ridgeWOT ε 0 0 μ ν ∧
        (∫ x, ridgeCost ε 0 0 x (condMeanMap π₁ x) ∂μ) = ridgeWOT ε 0 0 μ ν) := by
  let e : Eucl 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have he_ne : e ≠ -e := fun h ↦ by
    have h0 := congrArg (fun v : Eucl 1 ↦ v 0) h; simp [e] at h0; linarith
  have he0 : e ≠ 0 := fun h ↦ by have h0 := congrArg (fun v : Eucl 1 ↦ v 0) h; simp [e] at h0
  have hne0 : -e ≠ 0 := neg_ne_zero.mpr he0
  let μ : Measure (Eucl 1) := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e
  let ν : Measure (Eucl 1) :=
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac e
  let π₀ : Measure (Eucl 1 × Eucl 1) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e, 0) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (e, -e) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (e, e)
  let π₁ : Measure (Eucl 1 × Eucl 1) :=
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e, -e) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e, e) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (e, 0)
  have hquarter : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hprob_μ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hπ₀_c : TauCeti.IsCoupling π₀ μ ν := by
    have hc := (((TauCeti.isCoupling_dirac_dirac (-e) (0 : Eucl 1)).smul (2⁻¹ : ℝ≥0∞)).add
      ((TauCeti.isCoupling_dirac_dirac e (-e)).smul (4⁻¹ : ℝ≥0∞))).add
      ((TauCeti.isCoupling_dirac_dirac e e).smul (4⁻¹ : ℝ≥0∞))
    have hm1 : (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (4⁻¹ : ℝ≥0∞) • Measure.dirac e +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac e = μ := by rw [add_assoc, ← add_smul, hquarter]
    have hm2 : (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Eucl 1) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e) +
        (4⁻¹ : ℝ≥0∞) • Measure.dirac e = ν := by dsimp only [ν]; abel
    rwa [hm1, hm2] at hc
  have hπ₁_c : TauCeti.IsCoupling π₁ μ ν := by
    have hc := (((TauCeti.isCoupling_dirac_dirac (-e) (-e)).smul (4⁻¹ : ℝ≥0∞)).add
      ((TauCeti.isCoupling_dirac_dirac (-e) e).smul (4⁻¹ : ℝ≥0∞))).add
      ((TauCeti.isCoupling_dirac_dirac e (0 : Eucl 1)).smul (2⁻¹ : ℝ≥0∞))
    have hm1 : (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac e = μ := by rw [← add_smul, hquarter]
    have hm2 : (4⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (4⁻¹ : ℝ≥0∞) • Measure.dirac e +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Eucl 1) = ν := by dsimp only [ν]; abel
    rwa [hm1, hm2] at hc
  have hprob_ν : IsProbabilityMeasure ν := hπ₀_c.isProbabilityMeasure_right
  have hμ_ndir : ∀ x : Eucl 1, μ ≠ Measure.dirac x := fun x hx ↦ by
    have h1 := congrArg (fun m : Measure (Eucl 1) ↦ m {e}) hx
    by_cases hxe : x = e <;> simp [μ, hxe, Ne.symm he_ne] at h1
  have hν_ndir : ∀ y : Eucl 1, ν ≠ Measure.dirac y := fun y hy ↦ by
    have h1 := congrArg (fun m : Measure (Eucl 1) ↦ m {0}) hy
    by_cases hy0 : y = 0 <;> simp [ν, hy0, he0, hne0] at h1
  have hμ_lp : MemLp (id : Eucl 1 → Eucl 1) 2 μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      (((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp)))
  have hν_lp : MemLp (id : Eucl 1 → Eucl 1) 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      ((((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp))).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp)))
  have hne_π : π₀ ≠ π₁ := fun h ↦ by
    have heval := congrArg (fun m : Measure (Eucl 1 × Eucl 1) ↦ m {(-e, (0 : Eucl 1))}) h
    simp [π₀, π₁, Ne.symm he_ne, he0] at heval
  let _ : IsFiniteMeasure π₀ := hπ₀_c.isFiniteMeasure
  let _ : IsFiniteMeasure π₁ := hπ₁_c.isFiniteMeasure
  have hfst_ne : ∀ (π : Measure (Eucl 1 × Eucl 1)), TauCeti.IsCoupling π μ ν →
      π.fst {-e} = 2⁻¹ ∧ π.fst {e} = 2⁻¹ := fun π hπ ↦ by
    rw [hπ.fst_eq]; exact ⟨by simp [μ, he_ne], by simp [μ, Ne.symm he_ne]⟩
  have htwo_q : (2⁻¹ : ℝ≥0∞)⁻¹ * 4⁻¹ = 2⁻¹ := by
    rw [inv_inv, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have htwo_h : (2⁻¹ : ℝ≥0∞)⁻¹ * 2⁻¹ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  have dirac_prod_eq : ∀ (a b x : Eucl 1) {s : Set (Eucl 1)}, MeasurableSet s →
      Measure.dirac (a, b) ({x} ×ˢ s) = if a = x then Measure.dirac b s else 0 :=
    fun a b x {s} hs ↦ by
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton x |>.prod hs), Measure.dirac_apply' _ hs]
      by_cases hax : a = x <;> by_cases hbs : b ∈ s <;> simp [hax, hbs]
  have hck₀_neg : π₀.condKernel (-e) = Measure.dirac 0 := by
    ext s hs
    rw [Measure.condKernel_apply_of_ne_zero (by rw [(hfst_ne π₀ hπ₀_c).1]; simp),
      (hfst_ne π₀ hπ₀_c).1]
    have hprod : π₀ ({-e} ×ˢ s) = (2⁻¹ : ℝ≥0∞) * Measure.dirac (0 : Eucl 1) s := by
      simp [π₀, dirac_prod_eq _ _ _ hs, he_ne]
    rw [hprod, ← mul_assoc, htwo_h, one_mul]
  have hck₀_pos : π₀.condKernel e =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e := by
    ext s hs
    rw [Measure.condKernel_apply_of_ne_zero (by rw [(hfst_ne π₀ hπ₀_c).2]; simp),
      (hfst_ne π₀ hπ₀_c).2]
    have hprod : π₀ ({e} ×ˢ s) =
        (4⁻¹ : ℝ≥0∞) * Measure.dirac (-e) s + (4⁻¹ : ℝ≥0∞) * Measure.dirac e s := by
      simp [π₀, dirac_prod_eq _ _ _ hs, Ne.symm he_ne]
    rw [hprod, mul_add, ← mul_assoc, ← mul_assoc, htwo_q]; simp
  have hck₁_neg : π₁.condKernel (-e) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e := by
    ext s hs
    rw [Measure.condKernel_apply_of_ne_zero (by rw [(hfst_ne π₁ hπ₁_c).1]; simp),
      (hfst_ne π₁ hπ₁_c).1]
    have hprod : π₁ ({-e} ×ˢ s) =
        (4⁻¹ : ℝ≥0∞) * Measure.dirac (-e) s + (4⁻¹ : ℝ≥0∞) * Measure.dirac e s := by
      simp [π₁, dirac_prod_eq _ _ _ hs, he_ne]
    rw [hprod, mul_add, ← mul_assoc, ← mul_assoc, htwo_q]; simp
  have hck₁_pos : π₁.condKernel e = Measure.dirac 0 := by
    ext s hs
    rw [Measure.condKernel_apply_of_ne_zero (by rw [(hfst_ne π₁ hπ₁_c).2]; simp),
      (hfst_ne π₁ hπ₁_c).2]
    have hprod : π₁ ({e} ×ˢ s) = (2⁻¹ : ℝ≥0∞) * Measure.dirac (0 : Eucl 1) s := by
      simp [π₁, dirac_prod_eq _ _ _ hs, Ne.symm he_ne]
    rw [hprod, ← mul_assoc, htwo_h, one_mul]
  have hint_rad : ∫ y : Eucl 1, y ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac (-e) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac e) = 0 := by
    have h1 : Integrable (id : Eucl 1 → Eucl 1) ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-e)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    have h2 : Integrable (id : Eucl 1 → Eucl 1) ((2⁻¹ : ℝ≥0∞) • Measure.dirac e) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    change ∫ y, id y ∂_ = 0
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    ext i; simp [e]
  have hnull : μ ({-e, e}ᶜ) = 0 := by
    simp [μ]
  have hae_supp : ∀ᵐ x ∂μ, x = -e ∨ x = e := by
    rw [ae_iff]
    convert hnull using 2
    ext x; simp [not_or]
  have hae₀_zero : condMeanMap π₀ =ᵐ[μ] fun _ : Eucl 1 ↦ (0 : Eucl 1) := by
    filter_upwards [hae_supp] with x hx
    rcases hx with rfl | rfl
    · simp [condMeanMap_apply, hck₀_neg]
    · simp [condMeanMap_apply, hck₀_pos, hint_rad]
  have hae₁_zero : condMeanMap π₁ =ᵐ[μ] fun _ : Eucl 1 ↦ (0 : Eucl 1) := by
    filter_upwards [hae_supp] with x hx
    rcases hx with rfl | rfl
    · simp [condMeanMap_apply, hck₁_neg, hint_rad]
    · simp [condMeanMap_apply, hck₁_pos]
  have hae_eq : condMeanMap π₀ =ᵐ[μ] condMeanMap π₁ := hae₀_zero.trans hae₁_zero.symm
  refine ⟨μ, ν, π₀, π₁, hprob_μ, hprob_ν, hμ_ndir, hν_ndir, hμ_lp, hν_lp, hπ₀_c, hπ₁_c,
    hne_π, hae_eq, fun ε A B ↦ ?_, fun {ε} hε ↦ ?_⟩
  · intro πMid
    have hhalf_ofReal : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [← one_div, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      simp
    have hπMid_eq : πMid = ENNReal.ofReal (2⁻¹ : ℝ) • π₀ + ENNReal.ofReal (2⁻¹ : ℝ) • π₁ := by
      simp [πMid, hhalf_ofReal]
    have hae_mid := (ridgeWOT_coupling_convex hμ_lp hν_lp one_pos 0 Matrix.PosSemidef.zero
      hπ₀_c hπ₁_c (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).2.1
    have hae_mid_zero : condMeanMap πMid =ᵐ[μ] fun _ : Eucl 1 ↦ (0 : Eucl 1) := by
      rw [hπMid_eq]
      filter_upwards [hae_mid, hae₀_zero, hae₁_zero] with x hm h0 h1
      rw [hm, h0, h1]; simp
    have h0_val : (∫ x, ridgeCost ε A B x (condMeanMap π₀ x) ∂μ) =
        ∫ x, ridgeCost ε A B x 0 ∂μ :=
      integral_congr_ae (hae₀_zero.mono fun _ hx ↦ congrArg (ridgeCost ε A B _) hx)
    have h1_val : (∫ x, ridgeCost ε A B x (condMeanMap π₁ x) ∂μ) =
        ∫ x, ridgeCost ε A B x 0 ∂μ :=
      integral_congr_ae (hae₁_zero.mono fun _ hx ↦ congrArg (ridgeCost ε A B _) hx)
    have hm_val : (∫ x, ridgeCost ε A B x (condMeanMap πMid x) ∂μ) =
        ∫ x, ridgeCost ε A B x 0 ∂μ :=
      integral_congr_ae (hae_mid_zero.mono fun _ hx ↦ congrArg (ridgeCost ε A B _) hx)
    rw [hm_val, h0_val, h1_val]
    ring
  · have hc00 : ∀ x z, ridgeCost ε (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 x z = ε * ‖z‖ ^ 2 :=
      fun x z ↦ by simp [ridgeCost_eq_unregCost_add, unregCost_def]
    have h0_int : (∫ x, ridgeCost ε 0 0 x (condMeanMap π₀ x) ∂μ) = 0 := by
      calc (∫ x, ridgeCost ε 0 0 x (condMeanMap π₀ x) ∂μ)
          = ∫ x, ridgeCost ε 0 0 x 0 ∂μ :=
            integral_congr_ae (hae₀_zero.mono fun _ hx ↦ congrArg (ridgeCost ε 0 0 _) hx)
        _ = 0 := by simp [hc00]
    have h1_int : (∫ x, ridgeCost ε 0 0 x (condMeanMap π₁ x) ∂μ) = 0 := by
      calc (∫ x, ridgeCost ε 0 0 x (condMeanMap π₁ x) ∂μ)
          = ∫ x, ridgeCost ε 0 0 x 0 ∂μ :=
            integral_congr_ae (hae₁_zero.mono fun _ hx ↦ congrArg (ridgeCost ε 0 0 _) hx)
        _ = 0 := by simp [hc00]
    set img := (fun π : Measure (Eucl 1 × Eucl 1) ↦ ∫ x, ridgeCost ε 0 0 x (condMeanMap π x) ∂μ) ''
      { π | TauCeti.IsCoupling π μ ν }
    have hbdd_img : BddBelow img :=
      ⟨0, by rintro _ ⟨π, _, rfl⟩; exact integral_nonneg fun x ↦ by rw [hc00]; positivity⟩
    have hmem_img : (∫ x, ridgeCost ε 0 0 x (condMeanMap π₀ x) ∂μ) ∈ img := ⟨π₀, hπ₀_c, rfl⟩
    have hwot_zero : ridgeWOT ε 0 0 μ ν = 0 := by
      rw [ridgeWOT_def, barycentricWOTCost_def]
      refine le_antisymm ((csInf_le hbdd_img hmem_img).trans_eq h0_int) (Real.sInf_nonneg ?_)
      rintro _ ⟨π, _, rfl⟩
      exact integral_nonneg fun x ↦ by rw [hc00]; positivity
    exact ⟨h0_int.trans hwot_zero.symm, h1_int.trans hwot_zero.symm⟩

/-- Outer cross-moment ball membership $M_m \in \mathcal{A}_2(\mu, \nu)$ for every admissible map
$m \in \mathcal{C}_\nu$. -/
theorem lpCrossMoment_mem_outerBallA {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {m : Lp (Eucl dy) 2 μ}
    (hm : m ∈ admissibleMapSet μ ν) :
    lpCrossMoment m ∈ outerBallA μ ν := by
  rw [mem_outerBallA_iff, lpCrossMoment_def]
  obtain ⟨hnorm_eq, hnorm_le⟩ := norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm
  exact (frobNorm_mapCrossMoment_le hμ (Lp.memLp m)).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hnorm_eq.symm.trans_le hnorm_le)
      (secondMoment_nonneg μ)))

/-- Outer second-moment ball membership $S_m \in \mathcal{B}_2(\nu)$ for every admissible map
$m \in \mathcal{C}_\nu$. -/
theorem lpSecondMoment_mem_outerBallB {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {m : Lp (Eucl dy) 2 μ} (hm : m ∈ admissibleMapSet μ ν) :
    lpSecondMoment m ∈ outerBallB ν := by
  rw [mem_outerBallB_iff, lpSecondMoment_def]
  obtain ⟨hnorm_eq, hnorm_le⟩ := norm_sq_le_secondMoment_of_mem_admissibleMapSet hν hm
  exact ⟨posSemidef_mapSecondMoment (Lp.memLp m),
    (frobNorm_mapSecondMoment_le_integral (Lp.memLp m)).trans
      (hnorm_eq.symm.trans_le hnorm_le)⟩

/-- Moment-matrix inner-product representation of the integrated ridge cost:
$\int c_{A, B}^\varepsilon(x, m(x)) \, d\mu(x) = -4 \langle A, M_m \rangle_F +
2 \langle B, S_m \rangle_F + \varepsilon \lVert m \rVert_{L^2(\mu)}^2$. -/
theorem integral_ridgeCost_eq_inner_moments {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (ε : ℝ) (m : Lp (Eucl dy) 2 μ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    (∫ x, ridgeCost ε A B x (m x) ∂μ) =
      -4 * ⟪A, lpCrossMoment m⟫ + 2 * ⟪B, lpSecondMoment m⟫ + ε * ‖m‖ ^ 2 := by
  have hunreg_int : Integrable (fun x ↦ unregCost A B x (m x)) μ := by
    have hpt : (fun x ↦ unregCost A B x (m x)) = fun x ↦
        2 * ∑ j : Fin dy, ∑ k : Fin dy, B j k * (m x j * m x k) -
          4 * ∑ i : Fin dx, ∑ j : Fin dy, A i j * (x i * m x j) := by
      ext x
      rw [unregCost_def, eucl_inner_eq_sum, eucl_inner_eq_sum, Finset.sum_comm (s := Finset.univ)
        (t := Finset.univ) (f := fun i j ↦ A i j * (x i * m x j))]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt]
    exact ((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        (integrable_coord_mul_of_memLp_two (Lp.memLp m) (Lp.memLp m) j k).const_mul
          (B j k)).const_mul 2).sub
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_coord_mul_of_memLp_two hμ (Lp.memLp m) i j).const_mul (A i j)).const_mul 4)
  have hnorm_int : Integrable (fun x ↦ ε * ‖m x‖ ^ 2) μ :=
    ((Lp.memLp m).integrable_norm_pow two_ne_zero).const_mul ε
  have hrew : (fun x ↦ ridgeCost ε A B x (m x)) =
      fun x ↦ unregCost A B x (m x) + ε * ‖m x‖ ^ 2 :=
    funext fun x ↦ ridgeCost_eq_unregCost_add ε A B x (m x)
  rw [hrew, integral_add hunreg_int hnorm_int,
    integral_unregCost_eq_inner_moments hμ (Lp.memLp m) A B, integral_const_mul,
    ← lp_norm_sq_eq_integral_ridge m, ← lpCrossMoment_def, ← lpSecondMoment_def]

/-- Parameter Lipschitz continuity of the fixed-matrix ridge weak OT oracle: for $B, B' \succeq 0$
and $\varepsilon > 0$,
$|\mathsf{W}_{A, B}^\varepsilon(\mu, \nu) - \mathsf{W}_{A', B'}^\varepsilon(\mu, \nu)| \le
4 \sqrt{M_2(\mu) M_2(\nu)} \lVert A - A' \rVert_F + 2 M_2(\nu) \lVert B - B' \rVert_F$. -/
theorem ridgeWOT_lipschitz {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ε : ℝ} (hε : 0 < ε) (A A' : Matrix (Fin dx) (Fin dy) ℝ)
    {B B' : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) (hB' : B'.PosSemidef) :
    |ridgeWOT ε A B μ ν - ridgeWOT ε A' B' μ ν| ≤
      4 * Real.sqrt (secondMoment μ * secondMoment ν) * ‖A - A'‖ +
        2 * secondMoment ν * ‖B - B'‖ := by
  have hone_dir : ∀ (A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ)
      {B₁ B₂ : Matrix (Fin dy) (Fin dy) ℝ} (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef),
      ridgeWOT ε A₁ B₁ μ ν - ridgeWOT ε A₂ B₂ μ ν ≤
        4 * Real.sqrt (secondMoment μ * secondMoment ν) * ‖A₁ - A₂‖ +
          2 * secondMoment ν * ‖B₁ - B₂‖ := by
    intro A₁ A₂ B₁ B₂ hB₁ hB₂
    let m₂ := ridgeOptMap hμ hν hε A₂ hB₂
    obtain ⟨hm₂_mem, _, hm₂_val, _⟩ := ridgeOptMap_spec hμ hν hε A₂ hB₂
    obtain ⟨_, hmin₁, hval₁, _⟩ := ridgeOptMap_spec hμ hν hε A₁ hB₁
    have hle₁ : ridgeWOT ε A₁ B₁ μ ν ≤ ∫ x, ridgeCost ε A₁ B₁ x (m₂ x) ∂μ :=
      hval₁ ▸ isMinOn_iff.mp hmin₁ m₂ hm₂_mem
    have hdiff : (∫ x, ridgeCost ε A₁ B₁ x (m₂ x) ∂μ) - (∫ x, ridgeCost ε A₂ B₂ x (m₂ x) ∂μ) =
        -4 * ⟪A₁ - A₂, lpCrossMoment m₂⟫ + 2 * ⟪B₁ - B₂, lpSecondMoment m₂⟫ := by
      rw [integral_ridgeCost_eq_inner_moments hμ ε m₂ A₁ B₁,
        integral_ridgeCost_eq_inner_moments hμ ε m₂ A₂ B₂, inner_sub_left, inner_sub_left]
      ring
    have hM_le : ‖lpCrossMoment m₂‖ ≤ Real.sqrt (secondMoment μ * secondMoment ν) :=
      mem_outerBallA_iff.mp (lpCrossMoment_mem_outerBallA hμ hν hm₂_mem)
    have hS_le : ‖lpSecondMoment m₂‖ ≤ secondMoment ν :=
      (mem_outerBallB_iff.mp (lpSecondMoment_mem_outerBallB hν hm₂_mem)).2
    have hA_cs : -4 * ⟪A₁ - A₂, lpCrossMoment m₂⟫ ≤
        4 * Real.sqrt (secondMoment μ * secondMoment ν) * ‖A₁ - A₂‖ := by
      have h1 : |⟪A₁ - A₂, lpCrossMoment m₂⟫| ≤ ‖A₁ - A₂‖ * ‖lpCrossMoment m₂‖ :=
        abs_real_inner_le_norm _ _
      have h2 : ‖A₁ - A₂‖ * ‖lpCrossMoment m₂‖ ≤
          ‖A₁ - A₂‖ * Real.sqrt (secondMoment μ * secondMoment ν) :=
        mul_le_mul_of_nonneg_left hM_le (norm_nonneg _)
      linarith [neg_abs_le ⟪A₁ - A₂, lpCrossMoment m₂⟫]
    have hB_cs : 2 * ⟪B₁ - B₂, lpSecondMoment m₂⟫ ≤ 2 * secondMoment ν * ‖B₁ - B₂‖ := by
      have h1 : ⟪B₁ - B₂, lpSecondMoment m₂⟫ ≤ ‖B₁ - B₂‖ * ‖lpSecondMoment m₂‖ :=
        real_inner_le_norm _ _
      have h2 : ‖B₁ - B₂‖ * ‖lpSecondMoment m₂‖ ≤ ‖B₁ - B₂‖ * secondMoment ν :=
        mul_le_mul_of_nonneg_left hS_le (norm_nonneg _)
      linarith
    linarith
  rw [abs_le]
  refine ⟨?_, hone_dir A A' hB hB'⟩
  have hrev := hone_dir A' A hB' hB
  rw [norm_sub_rev A' A, norm_sub_rev B' B] at hrev
  linarith

end Papers.arxiv_2608_25145

end
