module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yang Yu, Songyuan Zhang,
   Matthew Cleaveland, Mitchell Black, Chuchu Fan, "Solving Parameter-Robust Avoid Problems with
   Unknown Feasibility using Reinforcement Learning", arXiv:2602.15817 (v1),
   https://arxiv.org/abs/2602.15817. Original paper copyright (c) 2026 the author(s) and
   (c) 2025 Massachusetts Institute of Technology (see camera.tex),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.OnlineConvex.FTRL
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proximal Linearized FTRL and Saddle-Point Convergence

Formalization under standard Lean axioms of the approximate linearized proximal FTRL policy step
(Section 4.2 and Appendix A.5) and the saddle-point convergence guarantees (Appendix C) from
`arXiv:2602.15817v1`.

## Main declarations

- `Papers.«arxiv-2602.15817».proxLinearFTRLObj`,
  `Papers.«arxiv-2602.15817».proxLinearFTRLObj_eq_sub_norm_sq`,
  `Papers.«arxiv-2602.15817».approxFTRLNext`,
  `Papers.«arxiv-2602.15817».approxFTRLNext_eq_inv_sum`,
  `Papers.«arxiv-2602.15817».isMaxOn_proxLinearFTRLObj_iff`,
  `Papers.«arxiv-2602.15817».existsUnique_isMaxOn_proxLinearFTRLObj`,
  `Papers.«arxiv-2602.15817».hasFDerivAt_proxLinearFTRLObj`,
  `Papers.«arxiv-2602.15817».fderiv_proxLinearFTRLObj_eq_zero_iff`:
  quadratic proximal linearized FTRL objective, completing-the-square unique maximizer, and exact
  Fréchet-derivative vanishing characterization on any real inner product space.
- `Papers.«arxiv-2602.15817».IsSaddleAssump`,
  `Papers.«arxiv-2602.15817».avgIterate1`,
  `Papers.«arxiv-2602.15817».playerRegret1`,
  `Papers.«arxiv-2602.15817».alg1FTRLObj`:
  convex-concave Lipschitz assumptions, 1-based time averages, 1-based regret, and 1-based FTRL
  objective with index-shift identities to `Finset.range`.
- `Papers.«arxiv-2602.15817».thm_saddle_regret`,
  `Papers.«arxiv-2602.15817».thm_saddle_regret_dualityGap`:
  average-iterate duality-gap bound by average player regret.
- `Papers.«arxiv-2602.15817».thm_regret_sublinear`,
  `Papers.«arxiv-2602.15817».thm_regret_sublinear_alg1FTRLObj`,
  `Papers.«arxiv-2602.15817».tendsto_saddlePoint_dualityGap_zero_alg1`,
  `Papers.«arxiv-2602.15817».exists_alg1_rollout_of_compact`:
  explicit $O(\sqrt{T})$ regret bound, $O(1/\sqrt{T})$ duality-gap convergence, and compact-domain
  rollout existence.
- `Papers.«arxiv-2602.15817».exists_alg1_unbounded_regularizer_failure`,
  `Papers.«arxiv-2602.15817».exists_alg1_exact_rollout_unbounded_failure`,
  `Papers.«arxiv-2602.15817».bilinear_alg1_witness`,
  `Papers.«arxiv-2602.15817».quadratic_saddle_joint_witness`:
  unbounded-domain sharpness witnesses and intended-domain joint witnesses on `ℝ` and
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

In `arXiv:2602.15817v1`:
- `camera.tex:356-368` (`\label{eq:saddlepoint:approx_ftrl}`), `subtex/proofs.tex:189-196`
  (`\label{app:proof:saddlepoint:approx_ftrl}`): `proxLinearFTRLObj`, `approxFTRLNext`,
  `approxFTRLNext_eq_inv_sum`, `isMaxOn_proxLinearFTRLObj_iff`, `hasFDerivAt_proxLinearFTRLObj`,
  `fderiv_proxLinearFTRLObj_eq_zero_iff`, `hasFDerivAt_avg_sum`.
- `subtex/saddle_point.tex:9-34` (`\label{assmp:saddle}`): `IsSaddleAssump`, `avgIterate1`,
  `playerRegret1`, `alg1FTRLObj`.
- `subtex/saddle_point.tex:40-83` (`\label{thm:saddle_regret}`): `thm_saddle_regret`,
  `thm_saddle_regret_dualityGap`.
- `subtex/saddle_point.tex:89-123` (`\label{thm:regret_sublinear}`): `thm_regret_sublinear`,
  `thm_regret_sublinear_alg1FTRLObj`, `tendsto_saddlePoint_dualityGap_zero_alg1`,
  `exists_alg1_rollout_of_compact`.
- `camera.tex:323` (`\label{fig:gda_vs_fge}`), `subtex/convergence_toy.tex:48-63`
  (`\label{app:bilinear_game}`): `bilinear_alg1_witness`, `quadratic_saddle_joint_witness`.

## Formalization notes

In `subtex/saddle_point.tex` (`arXiv:2602.15817v1`):
1. `subtex/saddle_point.tex:15` typesets
   $\mu_{t+1} = \psi_t(\mu) + \argmin_{\mu \in \mathcal{M}} \sum_{s=1}^t J(\mu, \theta_s)$,
   placing $\psi_t(\mu)$ outside the $\argmin$ and leaving $\mu$ free on the right-hand side; the
   FTRL update used in the convergence argument (`subtex/saddle_point.tex:107`, matching
   `camera.tex:347`) minimizes $\psi_t(\mu) + \sum_{s=1}^t J(\mu, \theta_s)$ over
   $\mu \in \mathcal{M}$ (`alg1FTRLObj`).
2. `subtex/saddle_point.tex:90-101` (`\label{thm:regret_sublinear}`) assumes only that $\psi$ is
   closed and $m$-strongly convex on $\mathcal{M}$ without assuming compactness of $\mathcal{M}$
   or a uniform upper bound on $\psi(\mu) - \min_z \psi(z)$ over $\mu \in \mathcal{M}$ (nor
   attainment of $\min_{\mu \in \mathcal{M}} J(\mu, \bar{\theta}_T)$). On $\mathcal{M} =
   \mathbb{R}$, $\Theta = [-1, 1]$, $J(\mu, \theta) = \mu \theta$, and $\psi(x) = x^2 / 2$,
   regret is unbounded over $u \in \mathcal{M}$ at every $T \ge 1$ and the round-1 slice
   $J(\cdot, \bar{\theta}_1)$ is unbounded below
   (`exists_alg1_unbounded_regularizer_failure`, `exists_alg1_exact_rollout_unbounded_failure`).
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2602_15817

/-! ### Section 1: Approximate Linearized Proximal FTRL Step -/

section ProximalLinearizedFTRL

/-- Quadratic proximal linearized FTRL maximization objective around base point `π₀` at step `t`
with step size `η`, base values `Jval`, and gradients `gradJ`:
`-(t / (2 * η)) * ‖π - π₀‖ ^ 2 + ∑ i ∈ range t, (Jval i + ⟪gradJ i, π - π₀⟫_ℝ)`. -/
noncomputable def proxLinearFTRLObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) : ℝ :=
  -((t : ℝ) / (2 * η)) * ‖π - π₀‖ ^ 2 + ∑ i ∈ Finset.range t, (Jval i + ⟪gradJ i, π - π₀⟫_ℝ)

/-- Definitional equality for `proxLinearFTRLObj`. -/
theorem proxLinearFTRLObj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) :
    proxLinearFTRLObj t η π₀ Jval gradJ = fun π ↦
      -((t : ℝ) / (2 * η)) * ‖π - π₀‖ ^ 2 +
        ∑ i ∈ Finset.range t, (Jval i + ⟪gradJ i, π - π₀⟫_ℝ) :=
  rfl

/-- Pointwise evaluation formula for `proxLinearFTRLObj`. -/
@[simp, grind =]
theorem proxLinearFTRLObj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    proxLinearFTRLObj t η π₀ Jval gradJ π =
      -((t : ℝ) / (2 * η)) * ‖π - π₀‖ ^ 2 +
        ∑ i ∈ Finset.range t, (Jval i + ⟪gradJ i, π - π₀⟫_ℝ) :=
  rfl

/-- Approximate linearized proximal FTRL next iterate:
`π₀ + (η / t) • ∑ i ∈ Finset.range t, gradJ i`. -/
noncomputable def approxFTRLNext {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (gradJ : ℕ → E) : E :=
  π₀ + (η / (t : ℝ)) • ∑ i ∈ Finset.range t, gradJ i

/-- Definitional equality for `approxFTRLNext`. -/
theorem approxFTRLNext_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) :
    approxFTRLNext t η π₀ = fun gradJ ↦ π₀ + (η / (t : ℝ)) • ∑ i ∈ Finset.range t, gradJ i :=
  rfl

/-- Evaluation formula for `approxFTRLNext`. -/
@[simp, grind =]
theorem approxFTRLNext_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (gradJ : ℕ → E) :
    approxFTRLNext t η π₀ gradJ = π₀ + (η / (t : ℝ)) • ∑ i ∈ Finset.range t, gradJ i :=
  rfl

/-- Exact equivalence of `approxFTRLNext` with the averaged-gradient step
`π₀ + η • ((t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, gradJ i)`. -/
theorem approxFTRLNext_eq_inv_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (gradJ : ℕ → E) :
    approxFTRLNext t η π₀ gradJ = π₀ + η • ((t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, gradJ i) := by
  simp only [approxFTRLNext_apply, smul_smul, div_eq_mul_inv]

/-- Completing-the-square identity for `proxLinearFTRLObj` when `1 ≤ t` and `η ≠ 0`. -/
theorem proxLinearFTRLObj_eq_sub_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : η ≠ 0)
    (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    proxLinearFTRLObj t η π₀ Jval gradJ π =
      proxLinearFTRLObj t η π₀ Jval gradJ (approxFTRLNext t η π₀ gradJ) -
        ((t : ℝ) / (2 * η)) * ‖π - approxFTRLNext t η π₀ gradJ‖ ^ 2 := by
  let gSum : E := ∑ i ∈ Finset.range t, gradJ i
  let πStar : E := approxFTRLNext t η π₀ gradJ
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hdiff : πStar - π₀ = (η / (t : ℝ)) • gSum := by
    simp only [πStar, approxFTRLNext_apply, gSum, add_sub_cancel_left]
  have hsub_eq : π - πStar = (π - π₀) - (πStar - π₀) := by abel
  have hnorm_sub :
      ‖π - πStar‖ ^ 2 =
        ‖π - π₀‖ ^ 2 - 2 * ⟪π - π₀, πStar - π₀⟫_ℝ + ‖πStar - π₀‖ ^ 2 := by
    rw [hsub_eq, norm_sub_sq_real]
  have hinner_star :
      ⟪π - π₀, πStar - π₀⟫_ℝ = (η / (t : ℝ)) * ⟪gSum, π - π₀⟫_ℝ := by
    rw [hdiff, real_inner_smul_right, real_inner_comm]
  have hnorm_star : ‖πStar - π₀‖ ^ 2 = (η / (t : ℝ)) ^ 2 * ‖gSum‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum_inner : ∑ i ∈ Finset.range t, ⟪gradJ i, π - π₀⟫_ℝ = ⟪gSum, π - π₀⟫_ℝ := by
    dsimp only [gSum]
    rw [sum_inner]
  have hsum_star :
      ∑ i ∈ Finset.range t, ⟪gradJ i, πStar - π₀⟫_ℝ = (η / (t : ℝ)) * ‖gSum‖ ^ 2 := by
    rw [← sum_inner]
    change ⟪gSum, πStar - π₀⟫_ℝ = _
    rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [proxLinearFTRLObj_apply, Finset.sum_add_distrib]
  change -((t : ℝ) / (2 * η)) * ‖π - π₀‖ ^ 2 +
      (∑ i ∈ Finset.range t, Jval i + ∑ i ∈ Finset.range t, ⟪gradJ i, π - π₀⟫_ℝ) =
    -((t : ℝ) / (2 * η)) * ‖πStar - π₀‖ ^ 2 +
      (∑ i ∈ Finset.range t, Jval i + ∑ i ∈ Finset.range t, ⟪gradJ i, πStar - π₀⟫_ℝ) -
      ((t : ℝ) / (2 * η)) * ‖π - πStar‖ ^ 2
  rw [hsum_inner, hsum_star, hnorm_sub, hinner_star, hnorm_star]
  field_simp [ht_ne, hη]
  ring

/-- Strict suboptimality of any `π ≠ approxFTRLNext t η π₀ gradJ` for `1 ≤ t` and `0 < η`. -/
theorem proxLinearFTRLObj_lt_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : 0 < η)
    (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) {π : E}
    (hne : π ≠ approxFTRLNext t η π₀ gradJ) :
    proxLinearFTRLObj t η π₀ Jval gradJ π <
      proxLinearFTRLObj t η π₀ Jval gradJ (approxFTRLNext t η π₀ gradJ) := by
  rw [proxLinearFTRLObj_eq_sub_norm_sq ht hη.ne' π₀ Jval gradJ π]
  have htr : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hcoeff : 0 < (t : ℝ) / (2 * η) := by positivity
  have hnorm : 0 < ‖π - approxFTRLNext t η π₀ gradJ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [mul_pos hcoeff hnorm]

/-- Global maximizer characterization for `proxLinearFTRLObj` when `1 ≤ t` and `0 < η`:
`π` maximizes `proxLinearFTRLObj t η π₀ Jval gradJ` over `Set.univ` iff
`π = approxFTRLNext t η π₀ gradJ`. -/
theorem isMaxOn_proxLinearFTRLObj_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : 0 < η)
    (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π ↔
      π = approxFTRLNext t η π₀ gradJ := by
  constructor
  · intro hmax
    by_contra hne
    have hlt := proxLinearFTRLObj_lt_of_ne ht hη π₀ Jval gradJ hne
    have hle :
        proxLinearFTRLObj t η π₀ Jval gradJ (approxFTRLNext t η π₀ gradJ) ≤
          proxLinearFTRLObj t η π₀ Jval gradJ π :=
      hmax (Set.mem_univ (approxFTRLNext t η π₀ gradJ))
    linarith
  · rintro rfl x _
    by_cases hx : x = approxFTRLNext t η π₀ gradJ
    · rw [hx]; exact le_rfl
    · exact (proxLinearFTRLObj_lt_of_ne ht hη π₀ Jval gradJ hx).le

/-- Existence and uniqueness of the global maximizer of `proxLinearFTRLObj` when `1 ≤ t` and
`0 < η`. -/
theorem existsUnique_isMaxOn_proxLinearFTRLObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : 0 < η)
    (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) :
    ∃! π : E, IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π :=
  ⟨approxFTRLNext t η π₀ gradJ,
    (isMaxOn_proxLinearFTRLObj_iff ht hη π₀ Jval gradJ _).mpr rfl,
    fun _ hπ ↦ (isMaxOn_proxLinearFTRLObj_iff ht hη π₀ Jval gradJ _).mp hπ⟩

/-- Exact Fréchet derivative of `proxLinearFTRLObj t η π₀ Jval gradJ` at `π` on any real inner
product space. -/
theorem hasFDerivAt_proxLinearFTRLObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    HasFDerivAt (proxLinearFTRLObj t η π₀ Jval gradJ)
      (innerSL ℝ (-((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i)) π := by
  have hsub : HasFDerivAt (fun x : E ↦ x - π₀) (ContinuousLinearMap.id ℝ E) π :=
    (hasFDerivAt_id π).sub_const π₀
  have hquad :
      HasFDerivAt (fun x : E ↦ -((t : ℝ) / (2 * η)) * ‖x - π₀‖ ^ 2)
        (-((t : ℝ) / (2 * η)) • (2 • (innerSL ℝ (π - π₀)).comp (ContinuousLinearMap.id ℝ E)))
        π :=
    (hsub.norm_sq).const_mul (-((t : ℝ) / (2 * η)))
  have hterm :
      ∀ i ∈ Finset.range t,
        HasFDerivAt (fun x : E ↦ Jval i + ⟪gradJ i, x - π₀⟫_ℝ) (innerSL ℝ (gradJ i)) π :=
    fun i _ ↦ by
      have hlin : HasFDerivAt (fun x : E ↦ ⟪gradJ i, x - π₀⟫_ℝ)
          ((innerSL ℝ (gradJ i)).comp (ContinuousLinearMap.id ℝ E)) π :=
        (innerSL ℝ (gradJ i)).hasFDerivAt.comp π hsub
      simpa only [ContinuousLinearMap.comp_id] using hlin.const_add (Jval i)
  have hsum :
      HasFDerivAt (fun x : E ↦ ∑ i ∈ Finset.range t, (Jval i + ⟪gradJ i, x - π₀⟫_ℝ))
        (∑ i ∈ Finset.range t, innerSL ℝ (gradJ i)) π :=
    HasFDerivAt.fun_sum hterm
  have htot := hquad.add hsum
  have hd_eq :
      (-((t : ℝ) / (2 * η)) • (2 • (innerSL ℝ (π - π₀)).comp (ContinuousLinearMap.id ℝ E)) +
          ∑ i ∈ Finset.range t, innerSL ℝ (gradJ i)) =
        innerSL ℝ (-((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i) := by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_id, sum_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    change -((t : ℝ) / (2 * η)) * (2 * ⟪π - π₀, v⟫_ℝ) + ∑ i ∈ Finset.range t, ⟪gradJ i, v⟫_ℝ =
      ⟪-((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i, v⟫_ℝ
    rw [inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left, sum_inner]
    by_cases hη : η = 0
    · subst hη; simp
    · field_simp [hη]
  rw [hd_eq] at htot
  exact htot

/-- Formula for `fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) π`. -/
theorem fderiv_proxLinearFTRLObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) π =
      innerSL ℝ (-((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i) :=
  (hasFDerivAt_proxLinearFTRLObj t η π₀ Jval gradJ π).fderiv

/-- The Fréchet derivative of `proxLinearFTRLObj` vanishes at `π` iff the linearized gradient
equation `-((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i = 0` holds. -/
theorem fderiv_proxLinearFTRLObj_eq_zero_iff_grad_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) π = 0 ↔
      -((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i = 0 := by
  rw [fderiv_proxLinearFTRLObj, ← map_zero (innerSL ℝ (E := E)), innerSL_inj]

/-- Solving the gradient equation `-((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i = 0`
for `π` when `1 ≤ t` and `η ≠ 0`. -/
theorem grad_eq_zero_iff_eq_approxFTRLNext {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : η ≠ 0)
    (π₀ : E) (gradJ : ℕ → E) (π : E) :
    -((t : ℝ) / η) • (π - π₀) + ∑ i ∈ Finset.range t, gradJ i = 0 ↔
      π = approxFTRLNext t η π₀ gradJ := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  have hmul1 : (η / (t : ℝ)) * ((t : ℝ) / η) = 1 := by field_simp [ht_ne, hη]
  have hmul2 : -((t : ℝ) / η) * (η / (t : ℝ)) = -1 := by field_simp [ht_ne, hη]
  constructor
  · intro hgrad
    have heq : ((t : ℝ) / η) • (π - π₀) = ∑ i ∈ Finset.range t, gradJ i := by
      have h1 : -((t : ℝ) / η) • (π - π₀) = -(∑ i ∈ Finset.range t, gradJ i) :=
        eq_neg_of_add_eq_zero_left hgrad
      simpa only [neg_smul, neg_inj] using h1
    have hinv := congr_arg (fun v : E ↦ (η / (t : ℝ)) • v) heq
    rw [smul_smul, hmul1, one_smul] at hinv
    rw [approxFTRLNext_apply, ← hinv, add_sub_cancel]
  · intro hπ
    rw [hπ, approxFTRLNext_apply, add_sub_cancel_left, smul_smul, hmul2, neg_one_smul,
      neg_add_cancel]

/-- First-order optimality equivalence: for `1 ≤ t` and `η ≠ 0`, the Fréchet derivative of
`proxLinearFTRLObj` at `π` vanishes iff `π = approxFTRLNext t η π₀ gradJ`. -/
theorem fderiv_proxLinearFTRLObj_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : η ≠ 0)
    (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) π = 0 ↔
      π = approxFTRLNext t η π₀ gradJ :=
  (fderiv_proxLinearFTRLObj_eq_zero_iff_grad_eq_zero t η π₀ Jval gradJ π).trans
    (grad_eq_zero_iff_eq_approxFTRLNext ht hη π₀ gradJ π)

/-- Equivalence between global maximization and vanishing Fréchet derivative for
`proxLinearFTRLObj` when `1 ≤ t` and `0 < η`. -/
theorem isMaxOn_proxLinearFTRLObj_iff_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℕ} {η : ℝ} (ht : 1 ≤ t) (hη : 0 < η)
    (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E) (π : E) :
    IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π ↔
      fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) π = 0 :=
  (isMaxOn_proxLinearFTRLObj_iff ht hη π₀ Jval gradJ π).trans
    (fderiv_proxLinearFTRLObj_eq_zero_iff ht hη.ne' π₀ Jval gradJ π).symm

/-- Exact Fréchet derivative of the empirical average objective
`π ↦ (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, Jfn i π` at `π₀` when each `Jfn i` has gradient
`gradJ i` at `π₀`. -/
theorem hasFDerivAt_avg_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (Jfn : ℕ → E → ℝ) (gradJ : ℕ → E) (π₀ : E)
    (hJ : ∀ i ∈ Finset.range t, HasFDerivAt (Jfn i) (innerSL ℝ (gradJ i)) π₀) :
    HasFDerivAt (fun π ↦ (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, Jfn i π)
      (innerSL ℝ ((t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, gradJ i)) π₀ := by
  have hsum := (HasFDerivAt.fun_sum hJ).const_mul (t : ℝ)⁻¹
  have hd_eq : (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, innerSL ℝ (gradJ i) =
      innerSL ℝ ((t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, gradJ i) := by
    ext v
    simp only [smul_apply, sum_apply, smul_eq_mul]
    change (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, ⟪gradJ i, v⟫_ℝ =
      ⟪(t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, gradJ i, v⟫_ℝ
    rw [real_inner_smul_left, sum_inner]
  rwa [hd_eq] at hsum

end ProximalLinearizedFTRL

/-! ### Section 2: Saddle-Point Assumptions, 1-Based Averages, and Regret -/

section AssumptionsAndAverages

/-- Standing assumptions for saddle-point convergence: `M` and `Θ` are convex, `J(·, θ)` is
convex on `M` for each `θ ∈ Θ`, `J(μ, ·)` is concave on `Θ` for each `μ ∈ M`, and `J(·, θ)` is
`L`-Lipschitz on `M` uniformly over `θ ∈ Θ`. -/
def IsSaddleAssump {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (M : Set E₁) (Θ : Set E₂) (J : E₁ → E₂ → ℝ) (L : ℝ) :
    Prop :=
  Convex ℝ M ∧ Convex ℝ Θ ∧
    (∀ θ ∈ Θ, ConvexOn ℝ M (fun μ ↦ J μ θ)) ∧
    (∀ μ ∈ M, ConcaveOn ℝ Θ (fun θ ↦ J μ θ)) ∧
    (∀ θ ∈ Θ, ∀ μ₁ ∈ M, ∀ μ₂ ∈ M, |J μ₁ θ - J μ₂ θ| ≤ L * ‖μ₁ - μ₂‖)

/-- Definitional characterization of `IsSaddleAssump`. -/
theorem isSaddleAssump_def {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (M : Set E₁) (Θ : Set E₂) (J : E₁ → E₂ → ℝ) (L : ℝ) :
    IsSaddleAssump M Θ J L ↔
      Convex ℝ M ∧ Convex ℝ Θ ∧
        (∀ θ ∈ Θ, ConvexOn ℝ M (fun μ ↦ J μ θ)) ∧
        (∀ μ ∈ M, ConcaveOn ℝ Θ (fun θ ↦ J μ θ)) ∧
        (∀ θ ∈ Θ, ∀ μ₁ ∈ M, ∀ μ₂ ∈ M, |J μ₁ θ - J μ₂ θ| ≤ L * ‖μ₁ - μ₂‖) :=
  Iff.rfl

/-- Simplification characterization of `IsSaddleAssump`. -/
@[simp, grind =]
theorem isSaddleAssump_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (M : Set E₁) (Θ : Set E₂) (J : E₁ → E₂ → ℝ) (L : ℝ) :
    IsSaddleAssump M Θ J L ↔
      Convex ℝ M ∧ Convex ℝ Θ ∧
        (∀ θ ∈ Θ, ConvexOn ℝ M (fun μ ↦ J μ θ)) ∧
        (∀ μ ∈ M, ConcaveOn ℝ Θ (fun θ ↦ J μ θ)) ∧
        (∀ θ ∈ Θ, ∀ μ₁ ∈ M, ∀ μ₂ ∈ M, |J μ₁ θ - J μ₂ θ| ≤ L * ‖μ₁ - μ₂‖) :=
  Iff.rfl

/-- Instantiation of `IsSaddleAssump` on the inner-product bilinear game `J μ θ = ⟪μ, θ⟫_ℝ` over
convex sets `M` and `Θ ⊆ Metric.closedBall 0 R`. -/
theorem isSaddleAssump_inner_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M Θ : Set E} {R : ℝ} (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hΘ_ball : Θ ⊆ Metric.closedBall (0 : E) R) :
    IsSaddleAssump M Θ (fun μ θ : E ↦ ⟪μ, θ⟫_ℝ) R := by
  refine ⟨hM, hΘ, ?_, ?_, ?_⟩
  · intro θ _
    refine ⟨hM, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_left, inner_smul_left]
    rfl
  · intro μ _
    refine ⟨hΘ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]
    rfl
  · intro θ hθ μ₁ _ μ₂ _
    have hθ_norm : ‖θ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hΘ_ball hθ
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (μ₁ - μ₂) θ).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hθ_norm (norm_nonneg _))

/-- 1-based time-averaged iterate `(T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t`. -/
noncomputable def avgIterate1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : ℕ → E) (T : ℕ) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t

/-- Definitional equality for `avgIterate1`. -/
theorem avgIterate1_def {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ℕ → E) :
    avgIterate1 x = fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t :=
  rfl

/-- Evaluation formula for `avgIterate1`. -/
@[simp, grind =]
theorem avgIterate1_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ℕ → E) (T : ℕ) :
    avgIterate1 x T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 T, x t :=
  rfl

/-- 1-based player regret against comparator `u`:
`∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t) - ∑ t ∈ Finset.Icc 1 T, J u (θ t)`. -/
noncomputable def playerRegret1 {E₁ E₂ : Type*} (J : E₁ → E₂ → ℝ) (μ : ℕ → E₁) (θ : ℕ → E₂)
    (T : ℕ) (u : E₁) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t) - ∑ t ∈ Finset.Icc 1 T, J u (θ t)

/-- Definitional equality for `playerRegret1`. -/
theorem playerRegret1_def {E₁ E₂ : Type*} (J : E₁ → E₂ → ℝ) (μ : ℕ → E₁) (θ : ℕ → E₂) (T : ℕ) :
    playerRegret1 J μ θ T = fun u ↦
      ∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t) - ∑ t ∈ Finset.Icc 1 T, J u (θ t) :=
  rfl

/-- Evaluation formula for `playerRegret1`. -/
@[simp, grind =]
theorem playerRegret1_apply {E₁ E₂ : Type*} (J : E₁ → E₂ → ℝ) (μ : ℕ → E₁) (θ : ℕ → E₂)
    (T : ℕ) (u : E₁) :
    playerRegret1 J μ θ T u =
      ∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t) - ∑ t ∈ Finset.Icc 1 T, J u (θ t) :=
  rfl

private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1) := by
  refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht
    exact Finset.mem_range.mpr (by omega)
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_Icc] at ht₁ ht₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    congr 1
    omega

/-- Index-shifted expression for `avgIterate1` over `Finset.range T`. -/
theorem avgIterate1_eq_range {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ℕ → E) (T : ℕ) :
    avgIterate1 x T = (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 1) := by
  rw [avgIterate1_apply, sum_Icc_one_eq_sum_range]

/-- Index-shifted expression for `playerRegret1` over `Finset.range T`. -/
theorem playerRegret1_eq_range {E₁ E₂ : Type*} (J : E₁ → E₂ → ℝ) (μ : ℕ → E₁) (θ : ℕ → E₂)
    (T : ℕ) (u : E₁) :
    playerRegret1 J μ θ T u =
      ∑ k ∈ Finset.range T, (J (μ (k + 1)) (θ (k + 1)) - J u (θ (k + 1))) := by
  rw [playerRegret1_apply, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
    Finset.sum_sub_distrib]

/-- Convex combinations of 1-based iterates stay inside a convex set `M` for `1 ≤ T`. -/
theorem avgIterate1_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} (hM : Convex ℝ M) {x : ℕ → E} {T : ℕ} (hT : 1 ≤ T)
    (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ M) :
    avgIterate1 x T ∈ M := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw_nn : ∀ t ∈ Finset.Icc 1 T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hTr.le
  have hw_sum : ∑ _t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
  rw [avgIterate1_apply, Finset.smul_sum]
  exact hM.sum_mem hw_nn hw_sum hx

/-- 1-based FTRL objective minimized to produce `μ (k + 1)` at round `k ≥ 1`:
`(ftrlSqrtStep α m L (k - 1))⁻¹ * (ψ μ - c) + ∑ s ∈ Finset.Icc 1 k, J μ (θ s)`. -/
noncomputable def alg1FTRLObj {E₁ E₂ : Type*} (ψ : E₁ → ℝ) (c α m L : ℝ) (J : E₁ → E₂ → ℝ)
    (θ : ℕ → E₂) (k : ℕ) (μ : E₁) : ℝ :=
  (Optimization.ftrlSqrtStep α m L (k - 1))⁻¹ * (ψ μ - c) + ∑ s ∈ Finset.Icc 1 k, J μ (θ s)

/-- Definitional equality for `alg1FTRLObj`. -/
theorem alg1FTRLObj_def {E₁ E₂ : Type*} (ψ : E₁ → ℝ) (c α m L : ℝ) (J : E₁ → E₂ → ℝ)
    (θ : ℕ → E₂) (k : ℕ) :
    alg1FTRLObj ψ c α m L J θ k = fun μ ↦
      (Optimization.ftrlSqrtStep α m L (k - 1))⁻¹ * (ψ μ - c) +
        ∑ s ∈ Finset.Icc 1 k, J μ (θ s) :=
  rfl

/-- Evaluation formula for `alg1FTRLObj`. -/
@[simp, grind =]
theorem alg1FTRLObj_apply {E₁ E₂ : Type*} (ψ : E₁ → ℝ) (c α m L : ℝ) (J : E₁ → E₂ → ℝ)
    (θ : ℕ → E₂) (k : ℕ) (μ : E₁) :
    alg1FTRLObj ψ c α m L J θ k μ =
      (Optimization.ftrlSqrtStep α m L (k - 1))⁻¹ * (ψ μ - c) +
        ∑ s ∈ Finset.Icc 1 k, J μ (θ s) :=
  rfl

/-- Exact equality between the 1-based objective `alg1FTRLObj` and `Optimization.ftrlObj` on the
shifted loss sequence `s ↦ J · (θ (s + 1))`. -/
theorem alg1FTRLObj_eq_ftrlObj {E₁ E₂ : Type*} (ψ : E₁ → ℝ) (c α m L : ℝ) (J : E₁ → E₂ → ℝ)
    (θ : ℕ → E₂) (k : ℕ) :
    alg1FTRLObj ψ c α m L J θ k =
      Optimization.ftrlObj ψ c (Optimization.ftrlSqrtStep α m L (k - 1))
        (fun s x ↦ J x (θ (s + 1))) k := by
  ext μ
  simp only [alg1FTRLObj_apply, Optimization.ftrlObj_apply]
  congr 1
  exact sum_Icc_one_eq_sum_range (fun s ↦ J μ (θ s)) k

end AssumptionsAndAverages

/-! ### Section 3: Saddle-Point Regret Bound -/

section SaddleRegret

private lemma bddAbove_avgIterate1_of_isMaxOn {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ}
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    {T : ℕ} (hT : 1 ≤ T) {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hμ : ∀ t ∈ Finset.Icc 1 T, μ t ∈ M)
    (hθ_max : ∀ t ∈ Finset.Icc 1 T, IsMaxOn (J (μ t)) Θ (θ t)) :
    BddAbove ((fun y ↦ J (avgIterate1 μ T) y) '' Θ) := by
  refine ⟨(∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t)) / (T : ℝ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hw_nn : ∀ t ∈ Finset.Icc 1 T, (0 : ℝ) ≤ (T : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hTr.le
  have hw_sum : ∑ _t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
  have hjensen := (hJ_conv y hy).map_sum_le hw_nn hw_sum hμ
  rw [← Finset.smul_sum, ← avgIterate1_apply] at hjensen
  simp only [smul_eq_mul] at hjensen
  have hbr : ∑ t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ * J (μ t) y ≤
      (∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t)) / (T : ℝ) := by
    calc ∑ t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ * J (μ t) y
        ≤ ∑ t ∈ Finset.Icc 1 T, (T : ℝ)⁻¹ * J (μ t) (θ t) :=
          Finset.sum_le_sum fun t ht ↦
            mul_le_mul_of_nonneg_left (hθ_max t ht hy) (inv_nonneg.mpr hTr.le)
      _ = (∑ t ∈ Finset.Icc 1 T, J (μ t) (θ t)) / (T : ℝ) := by
          rw [← Finset.mul_sum, ← div_eq_inv_mul]
  exact hjensen.trans hbr

/-- **Saddle-point regret inequality**: for convex `M` and `Θ`, convex-concave `J`, `1 ≤ T`,
feasible iterates `μ t ∈ M` and best responses `θ t ∈ Θ` (`IsMaxOn (J (μ t)) Θ (θ t)`) for
`1 ≤ t ≤ T`, and `μ' ∈ M` minimizing `x ↦ J x (avgIterate1 θ T)` on `M`, the primal-dual gap is
nonnegative and bounded by `playerRegret1 J μ θ T μ' / (T : ℝ)`. -/
theorem thm_saddle_regret {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ}
    (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    {T : ℕ} (hT : 1 ≤ T) {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hμ : ∀ t ∈ Finset.Icc 1 T, μ t ∈ M)
    (hθ_mem : ∀ t ∈ Finset.Icc 1 T, θ t ∈ Θ)
    (hθ_max : ∀ t ∈ Finset.Icc 1 T, IsMaxOn (J (μ t)) Θ (θ t))
    {μ' : E₁} (hμ' : μ' ∈ M)
    (hμ'_min : IsMinOn (fun x ↦ J x (avgIterate1 θ T)) M μ') :
    0 ≤ sSup ((fun y ↦ J (avgIterate1 μ T) y) '' Θ) - J μ' (avgIterate1 θ T) ∧
      sSup ((fun y ↦ J (avgIterate1 μ T) y) '' Θ) - J μ' (avgIterate1 θ T) ≤
        playerRegret1 J μ θ T μ' / (T : ℝ) := by
  have hbdd := bddAbove_avgIterate1_of_isMaxOn hJ_conv hT hμ hθ_max
  have hmem : ∀ k < T, k + 1 ∈ Finset.Icc 1 T := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  simp only [avgIterate1_eq_range, playerRegret1_eq_range] at hμ'_min hbdd ⊢
  exact Optimization.saddlePoint_dualityGap_le_regret_div hM hΘ hJ_conv hJ_conc hT
    (fun k hk ↦ hμ (k + 1) (hmem k hk))
    (fun k hk ↦ hθ_mem (k + 1) (hmem k hk))
    (fun k hk ↦ hθ_max (k + 1) (hmem k hk))
    hμ' hμ'_min hbdd

/-- Reformulation of `thm_saddle_regret` in terms of `Optimization.saddlePointDualityGap`. -/
theorem thm_saddle_regret_dualityGap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ}
    (hM : Convex ℝ M) (hΘ : Convex ℝ Θ)
    (hJ_conv : ∀ y ∈ Θ, ConvexOn ℝ M (fun x ↦ J x y))
    (hJ_conc : ∀ x ∈ M, ConcaveOn ℝ Θ (fun y ↦ J x y))
    {T : ℕ} (hT : 1 ≤ T) {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hμ : ∀ t ∈ Finset.Icc 1 T, μ t ∈ M)
    (hθ_mem : ∀ t ∈ Finset.Icc 1 T, θ t ∈ Θ)
    (hθ_max : ∀ t ∈ Finset.Icc 1 T, IsMaxOn (J (μ t)) Θ (θ t))
    {μ' : E₁} (hμ' : μ' ∈ M)
    (hμ'_min : IsMinOn (fun x ↦ J x (avgIterate1 θ T)) M μ') :
    0 ≤ Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T) ∧
      Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T) ≤
        playerRegret1 J μ θ T μ' / (T : ℝ) := by
  have hgap := Optimization.saddlePointDualityGap_eq_sub_of_isMinOn (Θ := Θ)
    (x := avgIterate1 μ T) hμ' hμ'_min
  rw [hgap]
  exact thm_saddle_regret hM hΘ hJ_conv hJ_conc hT hμ hθ_mem hθ_max hμ' hμ'_min

end SaddleRegret

/-! ### Section 4: Sublinear Regret and Average-Iterate Convergence -/

section SublinearRegretAndConvergence

/-- **Sublinear $O(\sqrt{T})$ regret bound for shifted 1-based FTRL**:
under `IsSaddleAssump M Θ J L` (`0 < L`), an `m`-strongly convex regularizer `ψ` (`0 < m`)
minimized at `z₀` on `M` with uniform range bound `∀ x ∈ M, ψ x - ψ z₀ ≤ B`, step scale `0 < α`,
initial `μ 1 ∈ M`, and FTRL updates `μ (k + 1) ∈ M` minimizing
`Optimization.ftrlObj ψ (ψ z₀) (ftrlSqrtStep α m L (k - 1)) ... k` for `k ∈ Finset.Icc 1 T`,
every comparator `u ∈ M` satisfies an explicit $O(\sqrt{T})$ bound. -/
theorem thm_regret_sublinear {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {z₀ : E₁}
    {B α m L : ℝ} {μ : ℕ → E₁} {θ : ℕ → E₂} {T : ℕ}
    (hAssump : IsSaddleAssump M Θ J L) (hT : 1 ≤ T) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_min : IsMinOn ψ M z₀)
    (hψ_bdd : ∀ x ∈ M, ψ x - ψ z₀ ≤ B)
    (hθ_mem : ∀ t ∈ Finset.Icc 1 T, θ t ∈ Θ)
    (hμ1 : μ 1 ∈ M) (hμ_mem : ∀ k ∈ Finset.Icc 1 T, μ (k + 1) ∈ M)
    (hμ_min : ∀ k ∈ Finset.Icc 1 T,
      IsMinOn (Optimization.ftrlObj ψ (ψ z₀) (Optimization.ftrlSqrtStep α m L (k - 1))
        (fun s x ↦ J x (θ (s + 1))) k) M (μ (k + 1)))
    {u : E₁} (hu : u ∈ M) :
    playerRegret1 J μ θ T u ≤
      L * Real.sqrt (8 * B / m) +
        (L * B / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ) := by
  rcases hAssump with ⟨_, _, hJ_conv, _, hJ_lip⟩
  have hθ_shift : ∀ s < T, θ (s + 1) ∈ Θ := fun s hs ↦
    hθ_mem (s + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos s, hs⟩)
  have hψ_bounds : ∀ x ∈ M, ψ z₀ ≤ ψ x ∧ ψ x - ψ z₀ ≤ B := fun x hx ↦
    ⟨hψ_min hx, hψ_bdd x hx⟩
  rw [playerRegret1_eq_range]
  exact Optimization.ftrl_regret_shifted_sqrt_le (μ := fun k ↦ μ (k + 1)) hT hα hm hL hψ_sc
    hψ_bounds (fun s hs ↦ hJ_conv (θ (s + 1)) (hθ_shift s hs))
    (fun s hs ↦ hJ_lip (θ (s + 1)) (hθ_shift s hs))
    hμ1 hμ_mem hμ_min hu

/-- Equivalent formulation of `thm_regret_sublinear` stated directly with the 1-based FTRL
objective `alg1FTRLObj`. -/
theorem thm_regret_sublinear_alg1FTRLObj {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {z₀ : E₁}
    {B α m L : ℝ} {μ : ℕ → E₁} {θ : ℕ → E₂} {T : ℕ}
    (hAssump : IsSaddleAssump M Θ J L) (hT : 1 ≤ T) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_min : IsMinOn ψ M z₀)
    (hψ_bdd : ∀ x ∈ M, ψ x - ψ z₀ ≤ B)
    (hθ_mem : ∀ t ∈ Finset.Icc 1 T, θ t ∈ Θ)
    (hμ1 : μ 1 ∈ M) (hμ_mem : ∀ k ∈ Finset.Icc 1 T, μ (k + 1) ∈ M)
    (hμ_min : ∀ k ∈ Finset.Icc 1 T, IsMinOn (alg1FTRLObj ψ (ψ z₀) α m L J θ k) M (μ (k + 1)))
    {u : E₁} (hu : u ∈ M) :
    playerRegret1 J μ θ T u ≤
      L * Real.sqrt (8 * B / m) +
        (L * B / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ) := by
  refine thm_regret_sublinear hAssump hT hα hm hL hψ_sc hψ_min hψ_bdd hθ_mem hμ1 hμ_mem
    (fun k hk ↦ ?_) hu
  simpa only [← alg1FTRLObj_eq_ftrlObj] using hμ_min k hk

/-- Uniform-in-horizon $O(\sqrt{T})$ regret bound when `ψ - ψ z₀` is bounded above on `M`. -/
theorem thm_regret_sublinear_exists {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {z₀ : E₁}
    {α m L : ℝ} {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hAssump : IsSaddleAssump M Θ J L) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_min : IsMinOn ψ M z₀)
    (hψ_bdd : ∃ B : ℝ, ∀ x ∈ M, ψ x - ψ z₀ ≤ B)
    (hθ_mem : ∀ t, 1 ≤ t → θ t ∈ Θ)
    (hμ_mem : ∀ t, 1 ≤ t → μ t ∈ M)
    (hμ_min : ∀ k, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ z₀) α m L J θ k) M (μ (k + 1))) :
    ∃ C₀ C₁ : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
      playerRegret1 J μ θ T u ≤ C₀ + C₁ * Real.sqrt (T : ℝ) := by
  obtain ⟨B, hB⟩ := hψ_bdd
  refine ⟨L * Real.sqrt (8 * B / m),
    L * B / (α * Real.sqrt m) + α * L / Real.sqrt m, fun T hT u hu ↦ ?_⟩
  exact thm_regret_sublinear_alg1FTRLObj hAssump hT hα hm hL hψ_sc hψ_min hB
    (fun t ht ↦ hθ_mem t (Finset.mem_Icc.mp ht).1) (hμ_mem 1 le_rfl)
    (fun k _ ↦ hμ_mem (k + 1) (Nat.succ_pos k)) (fun k hk ↦ hμ_min k (Finset.mem_Icc.mp hk).1)
    hu

/-- **Average-iterate saddle-point convergence**: under `IsSaddleAssump M Θ J L`, a bounded
strongly convex regularizer `ψ` minimized at `z₀` on `M`, 1-based FTRL updates `μ`, and best
responses `θ`, the duality gap `Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T)
(avgIterate1 θ T)` converges to `0` as `T → ∞`. -/
theorem tendsto_saddlePoint_dualityGap_zero_alg1 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} {J : E₁ → E₂ → ℝ} {ψ : E₁ → ℝ} {z₀ : E₁}
    {α m L : ℝ} {μ : ℕ → E₁} {θ : ℕ → E₂}
    (hAssump : IsSaddleAssump M Θ J L) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_min : IsMinOn ψ M z₀)
    (hψ_bdd : ∃ B : ℝ, ∀ x ∈ M, ψ x - ψ z₀ ≤ B)
    (hμ_mem : ∀ t, 1 ≤ t → μ t ∈ M)
    (hμ_min : ∀ k, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ z₀) α m L J θ k) M (μ (k + 1)))
    (hθ_mem : ∀ t, 1 ≤ t → θ t ∈ Θ)
    (hθ_max : ∀ t, 1 ≤ t → IsMaxOn (J (μ t)) Θ (θ t))
    (hmin_bar : ∀ T : ℕ, 1 ≤ T → ∃ μ' ∈ M, IsMinOn (fun x ↦ J x (avgIterate1 θ T)) M μ') :
    Tendsto (fun T : ℕ ↦
        Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T))
      atTop (𝓝 0) := by
  rcases hAssump with ⟨hM, hΘ, hJ_conv, hJ_conc, hJ_lip⟩
  obtain ⟨B, hB⟩ := hψ_bdd
  have hbdd : ∀ T : ℕ, 1 ≤ T → BddAbove ((fun y ↦ J (avgIterate1 μ T) y) '' Θ) :=
    fun T hT ↦ bddAbove_avgIterate1_of_isMaxOn hJ_conv hT
      (fun t ht ↦ hμ_mem t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hθ_max t (Finset.mem_Icc.mp ht).1)
  have htend := Optimization.tendsto_saddlePoint_dualityGap_zero_shifted
    (μ := fun k ↦ μ (k + 1)) (θ := fun k ↦ θ (k + 1)) (c := ψ z₀)
    hM hΘ hJ_conv hJ_conc hJ_lip hα hm hL hψ_sc
    ⟨B, fun x hx ↦ ⟨hψ_min hx, hB x hx⟩⟩
    (fun k ↦ hμ_mem (k + 1) (Nat.succ_pos k))
    (fun k hk ↦ by simpa only [← alg1FTRLObj_eq_ftrlObj] using hμ_min k hk)
    (fun k ↦ hθ_mem (k + 1) (Nat.succ_pos k))
    (fun k ↦ hθ_max (k + 1) (Nat.succ_pos k))
    (fun T hT ↦ by simpa only [← avgIterate1_eq_range] using hbdd T hT)
    (fun T hT ↦ by simpa only [← avgIterate1_eq_range] using hmin_bar T hT)
  simpa only [← avgIterate1_eq_range] using htend

private lemma continuousOn_of_lipOn_alg1 {E : Type*} [NormedAddCommGroup E]
    {M : Set E} {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x₁ ∈ M, ∀ x₂ ∈ M, |f x₁ - f x₂| ≤ L * ‖x₁ - x₂‖) :
    ContinuousOn f M := by
  have hlip : LipschitzOnWith L.toNNReal f M := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x₁ hx₁ x₂ hx₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
    exact hLip x₁ hx₁ x₂ hx₂
  exact hlip.continuousOn

private noncomputable def alg1BrPair {E₁ E₂ : Type*}
    (M : Set E₁) (Θ : Set E₂) (ψ : E₁ → ℝ) (c : ℝ) (η : ℕ → ℝ) (J : E₁ → E₂ → ℝ)
    (μ₁ : E₁) (θ₀ : E₂) (t : ℕ) : E₁ × E₂ :=
  match t with
  | 0 => (μ₁, θ₀)
  | 1 =>
    let θ₁ : E₂ := @dite E₂ (∃ y ∈ Θ, IsMaxOn (J μ₁) Θ y) (Classical.propDecidable _)
      Classical.choose (fun _ ↦ θ₀)
    (μ₁, θ₁)
  | k + 2 =>
    let θHist : ℕ → E₂ := fun s ↦ if _ : s < k + 1 then (alg1BrPair M Θ ψ c η J μ₁ θ₀ (s + 1)).2
      else θ₀
    let obj : E₁ → ℝ := Optimization.ftrlObj ψ c (η k) (fun s x ↦ J x (θHist s)) (k + 1)
    let μt : E₁ := @dite E₁ (∃ x ∈ M, IsMinOn obj M x) (Classical.propDecidable _)
      Classical.choose (fun _ ↦ μ₁)
    let θt : E₂ := @dite E₂ (∃ y ∈ Θ, IsMaxOn (J μt) Θ y) (Classical.propDecidable _)
      Classical.choose (fun _ ↦ θ₀)
    (μt, θt)
termination_by t

private lemma alg1BrPair_spec {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {M : Set E₁} {Θ : Set E₂} (ψ : E₁ → ℝ) (c : ℝ) {L : ℝ} (η : ℕ → ℝ) (J : E₁ → E₂ → ℝ)
    (hM_comp : IsCompact M) (hM_ne : M.Nonempty)
    (hΘ_comp : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    (hψ_cont : ContinuousOn ψ M)
    (hL : 0 ≤ L) (hJ_lip : ∀ y ∈ Θ, ∀ x₁ ∈ M, ∀ x₂ ∈ M, |J x₁ y - J x₂ y| ≤ L * ‖x₁ - x₂‖)
    (hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ)
    {μ₁ : E₁} (hμ₁ : μ₁ ∈ M) (θ₀ : E₂) :
    let seq := alg1BrPair M Θ ψ c η J μ₁ θ₀
    (seq 1).1 = μ₁ ∧
      (∀ t, 1 ≤ t → (seq t).1 ∈ M ∧ (seq t).2 ∈ Θ ∧ IsMaxOn (J (seq t).1) Θ (seq t).2) ∧
      (∀ k, 1 ≤ k →
        IsMinOn (Optimization.ftrlObj ψ c (η (k - 1)) (fun s x ↦ J x (seq (s + 1)).2) k) M
          (seq (k + 1)).1) := by
  classical
  let seq := alg1BrPair M Θ ψ c η J μ₁ θ₀
  have h1_max : ∃ y ∈ Θ, IsMaxOn (J μ₁) Θ y := hΘ_comp.exists_isMaxOn hΘ_ne (hJ_cont_y μ₁ hμ₁)
  have h1_pair : seq 1 = (μ₁, Classical.choose h1_max) := by
    change alg1BrPair M Θ ψ c η J μ₁ θ₀ 1 = _
    rw [alg1BrPair]
    rw [dite_eq_left h1_max]
  have hmain : ∀ t, 1 ≤ t →
      (seq t).1 ∈ M ∧ (seq t).2 ∈ Θ ∧ IsMaxOn (J (seq t).1) Θ (seq t).2 ∧
        (∀ k, t = k + 2 →
          IsMinOn (Optimization.ftrlObj ψ c (η k) (fun s x ↦ J x (seq (s + 1)).2) (k + 1)) M
            (seq (k + 2)).1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases t with _ | _ | k
      · omega
      · change (seq 1).1 ∈ M ∧ (seq 1).2 ∈ Θ ∧ IsMaxOn (J (seq 1).1) Θ (seq 1).2 ∧ _
        rw [h1_pair]
        exact ⟨hμ₁, (Classical.choose_spec h1_max).1, (Classical.choose_spec h1_max).2,
          fun k hk ↦ by omega⟩
      · let θHist : ℕ → E₂ := fun s ↦ if _ : s < k + 1 then (seq (s + 1)).2 else θ₀
        let obj : E₁ → ℝ := Optimization.ftrlObj ψ c (η k) (fun s x ↦ J x (θHist s)) (k + 1)
        have hθHist_mem : ∀ s < k + 1, θHist s ∈ Θ := fun s hs ↦ by
          simp only [θHist, dite_eq_left hs]
          exact (ih (s + 1) (by omega) (Nat.succ_pos s)).2.1
        have hobj_cont : ContinuousOn obj M :=
          Optimization.continuousOn_ftrlObj c (η k) hψ_cont fun s hs ↦
            continuousOn_of_lipOn_alg1 hL (hJ_lip (θHist s) (hθHist_mem s hs))
        have hex_min : ∃ x ∈ M, IsMinOn obj M x := hM_comp.exists_isMinOn hM_ne hobj_cont
        have hpair : seq (k + 2) =
            (Classical.choose hex_min,
              @dite E₂ (∃ y ∈ Θ, IsMaxOn (J (Classical.choose hex_min)) Θ y)
                (Classical.propDecidable _) Classical.choose (fun _ ↦ θ₀)) := by
          change alg1BrPair M Θ ψ c η J μ₁ θ₀ (k + 2) = _
          rw [alg1BrPair]
          dsimp only
          rw [dite_eq_left hex_min]
        have hμ_mem : (seq (k + 2)).1 ∈ M := by rw [hpair]; exact (Classical.choose_spec hex_min).1
        have hμ_min_obj : IsMinOn obj M (seq (k + 2)).1 := by
          rw [hpair]; exact (Classical.choose_spec hex_min).2
        have hobj_eq :
            obj = Optimization.ftrlObj ψ c (η k) (fun s x ↦ J x (seq (s + 1)).2) (k + 1) := by
          ext x
          simp only [obj, Optimization.ftrlObj_apply]
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [θHist, dite_eq_left (Finset.mem_range.mp hs)]
        have hex_max' : ∃ y ∈ Θ, IsMaxOn (J (Classical.choose hex_min)) Θ y :=
          hΘ_comp.exists_isMaxOn hΘ_ne (hJ_cont_y _ (Classical.choose_spec hex_min).1)
        have hθ_eq : (seq (k + 2)).2 = Classical.choose hex_max' := by
          rw [hpair]; exact dite_eq_left hex_max'
        have hθ_mem : (seq (k + 2)).2 ∈ Θ := by
          rw [hθ_eq]; exact (Classical.choose_spec hex_max').1
        have hθ_max : IsMaxOn (J (seq (k + 2)).1) Θ (seq (k + 2)).2 := by
          have h1 : (seq (k + 2)).1 = Classical.choose hex_min := by rw [hpair]
          rw [hθ_eq, h1]; exact (Classical.choose_spec hex_max').2
        refine ⟨hμ_mem, hθ_mem, hθ_max, fun k' hk' ↦ ?_⟩
        obtain rfl : k = k' := by omega
        rwa [← hobj_eq]
  refine ⟨congrArg Prod.fst h1_pair, fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · exact ⟨(hmain t ht).1, (hmain t ht).2.1, (hmain t ht).2.2.1⟩
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    subst hr
    simp only [Nat.succ_sub_one]
    exact (hmain (r + 2) (by omega)).2.2.2 r rfl

/-- **Compact-domain existence and convergence for 1-based FTRL + best-response rollouts**:
on nonempty compact convex `M ⊆ E₁`, `Θ ⊆ E₂` with continuous `m`-strongly convex regularizer `ψ`
and any initial `μ₁ ∈ M`, there exists an exact rollout `(μ, θ)` with `μ 1 = μ₁`, `O(√T)` regret,
duality-gap convergence to `0`, and `GameTheory.maximinValue M Θ J = GameTheory.minimaxValue M Θ J`.
-/
theorem exists_alg1_rollout_of_compact {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {M : Set E₁} {Θ : Set E₂} (J : E₁ → E₂ → ℝ) (ψ : E₁ → ℝ) {α m L : ℝ}
    (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (hAssump : IsSaddleAssump M Θ J L) (hα : 0 < α) (hm : 0 < m) (hL : 0 < L)
    (hψ_sc : StrongConvexOn M m ψ) (hψ_cont : ContinuousOn ψ M)
    (hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ)
    {μ₁ : E₁} (hμ₁ : μ₁ ∈ M) :
    ∃ (z₀ : E₁) (B : ℝ) (μ : ℕ → E₁) (θ : ℕ → E₂),
      z₀ ∈ M ∧ IsMinOn ψ M z₀ ∧ (∀ x ∈ M, ψ x - ψ z₀ ≤ B) ∧
      μ 1 = μ₁ ∧
      (∀ t, 1 ≤ t → μ t ∈ M ∧ θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t)) ∧
      (∀ k, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ z₀) α m L J θ k) M (μ (k + 1))) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
        playerRegret1 J μ θ T u ≤
          L * Real.sqrt (8 * B / m) +
            (L * B / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ)) ∧
      Tendsto (fun T : ℕ ↦
          Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T))
        atTop (𝓝 0) ∧
      GameTheory.maximinValue M Θ J = GameTheory.minimaxValue M Θ J := by
  obtain ⟨z₀, hz₀, hψ_min⟩ := hM_comp.exists_isMinOn hM_ne hψ_cont
  obtain ⟨z₁, _, hψ_max⟩ := hM_comp.exists_isMaxOn hM_ne hψ_cont
  let B : ℝ := ψ z₁ - ψ z₀
  have hB : ∀ x ∈ M, ψ x - ψ z₀ ≤ B := fun x hx ↦ sub_le_sub_right (hψ_max hx) (ψ z₀)
  let seq := alg1BrPair M Θ ψ (ψ z₀) (Optimization.ftrlSqrtStep α m L) J μ₁ hΘ_ne.some
  let μ : ℕ → E₁ := fun t ↦ (seq t).1
  let θ : ℕ → E₂ := fun t ↦ (seq t).2
  have hspec := alg1BrPair_spec ψ (ψ z₀) (Optimization.ftrlSqrtStep α m L) J hM_comp hM_ne
    hΘ_comp hΘ_ne hψ_cont hL.le (fun y hy x₁ hx₁ x₂ hx₂ ↦ hAssump.2.2.2.2 y hy x₁ hx₁ x₂ hx₂)
    hJ_cont_y hμ₁ hΘ_ne.some
  have hμ1_eq : μ 1 = μ₁ := hspec.1
  have hmem : ∀ t, 1 ≤ t → μ t ∈ M ∧ θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t) := hspec.2.1
  have hmin : ∀ k, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ z₀) α m L J θ k) M (μ (k + 1)) :=
    fun k hk ↦ by
      rw [alg1FTRLObj_eq_ftrlObj]
      exact hspec.2.2 k hk
  have hreg : ∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
      playerRegret1 J μ θ T u ≤
        L * Real.sqrt (8 * B / m) +
          (L * B / (α * Real.sqrt m) + α * L / Real.sqrt m) * Real.sqrt (T : ℝ) :=
    fun T hT u hu ↦ thm_regret_sublinear_alg1FTRLObj hAssump hT hα hm hL hψ_sc hψ_min hB
      (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.1)
      (hmem 1 le_rfl).1 (fun k _ ↦ (hmem (k + 1) (Nat.succ_pos k)).1)
      (fun k hk ↦ hmin k (Finset.mem_Icc.mp hk).1) hu
  have hmin_bar : ∀ T : ℕ, 1 ≤ T → ∃ μ' ∈ M, IsMinOn (fun x ↦ J x (avgIterate1 θ T)) M μ' :=
    fun T hT ↦ hM_comp.exists_isMinOn hM_ne
      (continuousOn_of_lipOn_alg1 hL.le
        (hAssump.2.2.2.2 _ (avgIterate1_mem_of_convex hAssump.2.1 hT
          (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.1))))
  have htend := tendsto_saddlePoint_dualityGap_zero_alg1 hAssump hα hm hL hψ_sc hψ_min
    ⟨B, hB⟩ (fun t ht ↦ (hmem t ht).1) hmin (fun t ht ↦ (hmem t ht).2.1)
    (fun t ht ↦ (hmem t ht).2.2) hmin_bar
  have hbdd_below : ∀ y ∈ Θ, BddBelow ((fun x ↦ J x y) '' M) := fun y hy ↦
    (hM_comp.image_of_continuousOn
      (continuousOn_of_lipOn_alg1 hL.le (hAssump.2.2.2.2 y hy))).bddBelow
  have hbdd_above : ∀ x ∈ M, BddAbove ((fun y ↦ J x y) '' Θ) := fun x hx ↦
    (hΘ_comp.image_of_continuousOn (hJ_cont_y x hx)).bddAbove
  have hweak := GameTheory.maximinValue_le_minimaxValue hM_ne hΘ_ne hbdd_below hbdd_above
  have hdiff_le : ∀ᶠ T : ℕ in atTop,
      GameTheory.minimaxValue M Θ J - GameTheory.maximinValue M Θ J ≤
        Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact Optimization.minimaxValue_sub_maximinValue_le_saddlePointDualityGap
      (avgIterate1_mem_of_convex hAssump.1 hT (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).1))
      (avgIterate1_mem_of_convex hAssump.2.1 hT
        (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.1))
      hbdd_below hbdd_above
  have hdiff_nonpos : GameTheory.minimaxValue M Θ J - GameTheory.maximinValue M Θ J ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hdiff_le
  exact ⟨z₀, B, μ, θ, hz₀, hψ_min, hB, hμ1_eq, hmem, hmin, hreg, htend,
    le_antisymm hweak (by linarith)⟩

end SublinearRegretAndConvergence

/-! ### Section 5: Discrepancy Witnesses and Intended-Domain Joint Witnesses -/

section Witnesses

private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Set E) (hM : Convex ℝ M) :
    StrongConvexOn M (1 : ℝ) (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨hM, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid :
      ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hb_eq : b = 1 - a := by linarith
  have hlin :
      (1 / 2 : ℝ) * (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2) =
        a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
          a * b * (1 / 2 * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) := by
    rw [hb_eq]
    ring
  rw [hid, hsub, hlin]

/-- **Source discrepancy witness (`Optimization.exists_unbounded_regularizer_and_regret_on_univ`)**:
on `M = Set.univ : Set ℝ`, `Θ = [-1, 1]`, `J μ θ = μ * θ`, and `ψ x = x ^ 2 / 2`, `IsSaddleAssump`
holds with `L = 1` and `ψ` is `1`-strongly convex and continuous attaining its minimum `0` at `0`,
yet `ψ` has no uniform upper bound on `M`, the 1-based shifted regret against `θ _ = 1` is
unbounded across `u ∈ M` for every `T ≥ 1`, and the round-1 slice `J · (avgIterate1 θ 1)` fails
to be bounded below. -/
theorem exists_alg1_unbounded_regularizer_failure :
    let M : Set ℝ := Set.univ
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let μ : ℕ → ℝ := fun t ↦ -(Optimization.ftrlSqrtStep 1 1 1 (t - 1) * ((t - 1 : ℕ) : ℝ))
    let θ : ℕ → ℝ := fun _ ↦ 1
    IsSaddleAssump M Θ J 1 ∧
      StrongConvexOn M 1 ψ ∧ Continuous ψ ∧ IsMinOn ψ M 0 ∧
      (¬ ∃ B : ℝ, ∀ x ∈ M, ψ x - ψ 0 ≤ B) ∧
      (∀ t : ℕ, 1 ≤ t →
        IsMinOn (Optimization.ftrlObj ψ (ψ 0) (Optimization.ftrlSqrtStep 1 1 1 (t - 1))
          (fun s x ↦ J x (θ (s + 1))) (t - 1)) M (μ t)) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ R : ℝ, ∃ u ∈ M, R < playerRegret1 J μ θ T u) ∧
      (IsMaxOn (J (μ 1)) Θ (θ 1) ∧
        ¬ BddBelow ((fun x ↦ J x (avgIterate1 θ 1)) '' M)) := by
  dsimp only
  let M : Set ℝ := Set.univ
  let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let μ : ℕ → ℝ := fun t ↦ -(Optimization.ftrlSqrtStep 1 1 1 (t - 1) * ((t - 1 : ℕ) : ℝ))
  let θ : ℕ → ℝ := fun _ ↦ 1
  have hw := Optimization.exists_unbounded_regularizer_and_regret_on_univ
  dsimp only at hw
  obtain ⟨hψ_sc, hnoB, hμ_min, hreg_unbdd, hmax0, hnot_bdd⟩ := hw
  have hAssump : IsSaddleAssump M Θ J 1 := by
    refine ⟨convex_univ, convex_Icc (-1) 1, ?_, ?_, ?_⟩
    · intro y _
      exact ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ by simp only [J, smul_eq_mul]; linarith⟩
    · intro x _
      exact ⟨convex_Icc (-1) 1, fun y₁ _ y₂ _ a b _ _ _ ↦ by simp only [J, smul_eq_mul]; linarith⟩
    · intro y hy x₁ _ x₂ _
      have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
      rw [Real.norm_eq_abs, one_mul]
      simpa only [J, ← sub_mul, abs_mul, mul_one] using
        mul_le_mul_of_nonneg_left hy_abs (abs_nonneg (x₁ - x₂))
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_min : IsMinOn ψ M 0 := fun x _ ↦ by dsimp only [ψ]; norm_num; positivity
  have hμ_min1 : ∀ t : ℕ, 1 ≤ t →
      IsMinOn (Optimization.ftrlObj ψ (ψ 0) (Optimization.ftrlSqrtStep 1 1 1 (t - 1))
        (fun s x ↦ J x (θ (s + 1))) (t - 1)) M (μ t) := fun t _ ↦ by
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [h0]
    simpa only [J, θ, mul_one] using hμ_min (t - 1)
  have hreg1 : ∀ T : ℕ, 1 ≤ T → ∀ R : ℝ, ∃ u ∈ M, R < playerRegret1 J μ θ T u := by
    intro T hT R
    obtain ⟨u, hu, hlt⟩ := hreg_unbdd T hT R
    refine ⟨u, hu, ?_⟩
    rw [playerRegret1_eq_range]
    simpa only [J, θ, mul_one, μ, Nat.add_sub_cancel] using hlt
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; norm_num
  have hμ1_zero : μ 1 = 0 := by simp [μ]
  have havg1 : avgIterate1 θ 1 = (1 : ℝ)⁻¹ • ∑ _t ∈ Finset.range 1, (1 : ℝ) := by
    simp [θ]
  refine ⟨hAssump, hψ_sc, hψ_cont, hψ_min, ?_, hμ_min1, hreg1, ?_, ?_⟩
  · change ¬ ∃ B : ℝ, ∀ x ∈ M, ψ x - ψ 0 ≤ B
    rw [hψ0]
    exact hnoB
  · change IsMaxOn (J (μ 1)) Θ (θ 1)
    rw [hμ1_zero]
    exact hmax0
  · change ¬ BddBelow ((fun x ↦ J x (avgIterate1 θ 1)) '' M)
    rw [havg1]
    exact hnot_bdd

/-- **Exact 1-based rollout unboundedness witness**: on `M = Set.univ : Set ℝ` and `Θ = {1}`,
for `J μ θ = μ * θ` and `ψ x = x ^ 2 / 2`, the trajectory `μ 1 = 0`, `μ (k + 1) = -ftrlSqrtStep 1 1
1 (k - 1) * k`, `θ t = 1` satisfies `IsSaddleAssump M Θ J 1`, exact best response at every
`t ≥ 1`, and exact `alg1FTRLObj` minimization at every `k ≥ 1`, yet regret is unbounded over
`u ∈ M` and `J · (avgIterate1 θ T)` is unbounded below for every `T ≥ 1`. -/
theorem exists_alg1_exact_rollout_unbounded_failure :
    let M : Set ℝ := Set.univ
    let Θ : Set ℝ := {1}
    let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let μ : ℕ → ℝ := fun t ↦
      if t ≤ 1 then 0 else -(Optimization.ftrlSqrtStep 1 1 1 (t - 2) * ((t - 1 : ℕ) : ℝ))
    let θ : ℕ → ℝ := fun _ ↦ 1
    IsSaddleAssump M Θ J 1 ∧
      StrongConvexOn M 1 ψ ∧ Continuous ψ ∧ IsMinOn ψ M 0 ∧
      (¬ ∃ B : ℝ, ∀ x ∈ M, ψ x - ψ 0 ≤ B) ∧
      (∀ t : ℕ, 1 ≤ t → μ t ∈ M ∧ θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t)) ∧
      (∀ k : ℕ, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ 0) 1 1 1 J θ k) M (μ (k + 1))) ∧
      (∀ T : ℕ, 1 ≤ T →
        (∀ R : ℝ, ∃ u ∈ M, R < playerRegret1 J μ θ T u) ∧
        ¬ BddBelow ((fun x ↦ J x (avgIterate1 θ T)) '' M)) := by
  dsimp only
  let M : Set ℝ := Set.univ
  let Θ : Set ℝ := {1}
  let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let μ : ℕ → ℝ := fun t ↦
    if t ≤ 1 then 0 else -(Optimization.ftrlSqrtStep 1 1 1 (t - 2) * ((t - 1 : ℕ) : ℝ))
  let θ : ℕ → ℝ := fun _ ↦ 1
  have hAssump : IsSaddleAssump M Θ J 1 := by
    refine ⟨convex_univ, convex_singleton 1, ?_, ?_, ?_⟩
    · intro y _
      exact ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ _ ↦ by simp only [J, smul_eq_mul]; linarith⟩
    · intro x _
      exact ⟨convex_singleton 1, fun y₁ _ y₂ _ a b _ _ _ ↦ by simp only [J, smul_eq_mul]; linarith⟩
    · intro y hy x₁ _ x₂ _
      rcases Set.mem_singleton_iff.mp hy with rfl
      simp [J, Real.norm_eq_abs]
  have hψ_sc : StrongConvexOn M 1 ψ := by
    have h1 := strongConvexOn_half_norm_sq M convex_univ
    convert h1 using 2 with x
    rw [Real.norm_eq_abs, sq_abs]; ring
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ_min : IsMinOn ψ M 0 := fun x _ ↦ by dsimp only [ψ]; norm_num; positivity
  have hnoB : ¬ ∃ B : ℝ, ∀ x ∈ M, ψ x - ψ 0 ≤ B := by
    rintro ⟨B, hB⟩
    have h := hB (|B| + 2) (Set.mem_univ _)
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [h0] at h
    have habs : B ≤ |B| := le_abs_self B
    have hnn : 0 ≤ |B| := abs_nonneg B
    dsimp only [ψ] at h
    nlinarith
  have hroll : ∀ t : ℕ, 1 ≤ t → μ t ∈ M ∧ θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t) :=
    fun t _ ↦ ⟨Set.mem_univ _, Set.mem_singleton _, fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; simp [θ]⟩
  have hmin : ∀ k : ℕ, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ 0) 1 1 1 J θ k) M (μ (k + 1)) := by
    intro k hk x _
    have hnot : ¬ k + 1 ≤ 1 := by omega
    have hμ_eq : μ (k + 1) = -(Optimization.ftrlSqrtStep 1 1 1 (k - 1) * (k : ℝ)) := by
      simp [μ, hnot]
    have hη_pos : 0 < Optimization.ftrlSqrtStep 1 1 1 (k - 1) :=
      Optimization.ftrlSqrtStep_pos zero_lt_one zero_lt_one zero_lt_one (k - 1)
    have hsum : ∀ z : ℝ, ∑ s ∈ Finset.Icc 1 k, J z (θ s) = (k : ℝ) * z := fun z ↦ by
      simp [J, θ, Nat.card_Icc, mul_comm]
    have h0 : ψ 0 = 0 := by simp [ψ]
    simp only [alg1FTRLObj_apply, h0, sub_zero, hsum]
    have hsq :
        (Optimization.ftrlSqrtStep 1 1 1 (k - 1))⁻¹ * ψ (μ (k + 1)) + (k : ℝ) * μ (k + 1) ≤
          (Optimization.ftrlSqrtStep 1 1 1 (k - 1))⁻¹ * ψ x + (k : ℝ) * x := by
      have hid : ∀ z : ℝ,
          (Optimization.ftrlSqrtStep 1 1 1 (k - 1))⁻¹ * (z ^ 2 / 2) + (k : ℝ) * z =
            (Optimization.ftrlSqrtStep 1 1 1 (k - 1))⁻¹ / 2 *
                (z + Optimization.ftrlSqrtStep 1 1 1 (k - 1) * (k : ℝ)) ^ 2 -
              Optimization.ftrlSqrtStep 1 1 1 (k - 1) * (k : ℝ) ^ 2 / 2 := fun z ↦ by
        field_simp [hη_pos.ne']; ring
      dsimp only [ψ]
      rw [hid (μ (k + 1)), hid x, hμ_eq]
      have hzero : -(Optimization.ftrlSqrtStep 1 1 1 (k - 1) * (k : ℝ)) +
          Optimization.ftrlSqrtStep 1 1 1 (k - 1) * (k : ℝ) = 0 := by ring
      rw [hzero]
      have hnn : 0 ≤ (Optimization.ftrlSqrtStep 1 1 1 (k - 1))⁻¹ / 2 *
          (x + Optimization.ftrlSqrtStep 1 1 1 (k - 1) * (k : ℝ)) ^ 2 := by positivity
      linarith
    exact hsq
  have hfail : ∀ T : ℕ, 1 ≤ T →
      (∀ R : ℝ, ∃ u ∈ M, R < playerRegret1 J μ θ T u) ∧
      ¬ BddBelow ((fun x ↦ J x (avgIterate1 θ T)) '' M) := by
    intro T hT
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have havg : avgIterate1 θ T = 1 := by
      rw [avgIterate1_apply]
      simp [θ, Nat.card_Icc, hTr.ne']
    constructor
    · intro R
      let S : ℝ := ∑ t ∈ Finset.Icc 1 T, μ t
      let u : ℝ := (S - R - 1) / (T : ℝ)
      refine ⟨u, Set.mem_univ _, ?_⟩
      have hreg : playerRegret1 J μ θ T u = S - (T : ℝ) * u := by
        simp [playerRegret1_apply, J, θ, S, Nat.card_Icc]
      have hTu : (T : ℝ) * u = S - R - 1 := by dsimp only [u]; field_simp [hTr.ne']
      rw [hreg, hTu]
      linarith
    · rintro ⟨L, hL⟩
      have hmem : J (-|L| - 1) (avgIterate1 θ T) ∈ (fun x ↦ J x (avgIterate1 θ T)) '' M :=
        ⟨-|L| - 1, Set.mem_univ _, rfl⟩
      have hle := hL hmem
      rw [havg] at hle
      dsimp only [J] at hle
      linarith [neg_le_abs L]
  exact ⟨hAssump, hψ_sc, hψ_cont, hψ_min, hnoB, hroll, hmin, hfail⟩

/-- **Intended-domain bilinear game witness**: on `M = Θ = [-1, 1]` and `J μ θ = μ * θ` with
`ψ x = x ^ 2 / 2`, (1) `Optimization.ftrl_bilinear_saddlePoint_witness` exhibits a 0-based FTRL
saddle-point trajectory at `(0, 0)`, (2) the proximal linearized FTRL step `approxFTRLNext`
characterizes both global maximization and Fréchet-derivative vanishing of `proxLinearFTRLObj`, and
(3) `exists_alg1_rollout_of_compact` constructs a nontrivial 1-based shifted FTRL rollout starting
at `μ 1 = 1` that jointly satisfies `IsSaddleAssump`, `thm_saddle_regret`, `thm_regret_sublinear`,
and average-iterate convergence `Tendsto (saddlePointDualityGap ...) atTop (𝓝 0)`. -/
theorem bilinear_alg1_witness :
    let M : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
    let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    IsSaddleAssump M Θ J 1 ∧
      (∀ (t : ℕ) (η : ℝ) (π₀ : ℝ) (Jval : ℕ → ℝ) (gradJ : ℕ → ℝ),
        1 ≤ t → 0 < η →
        (∀ π : ℝ, IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π ↔
          π = approxFTRLNext t η π₀ gradJ) ∧
        fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) (approxFTRLNext t η π₀ gradJ) = 0) ∧
      (∃ (μ₀ : ℕ → ℝ) (θ₀ : ℕ → ℝ),
        (∀ t, μ₀ t ∈ M ∧ IsMinOn (Optimization.ftrlObj ψ 0 (Optimization.ftrlSqrtStep 1 1 1 t)
          (fun s x ↦ J x (θ₀ s)) t) M (μ₀ t)) ∧
        Tendsto (fun T : ℕ ↦ Optimization.saddlePointDualityGap M Θ J
            ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, μ₀ t)
            ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ₀ t)) atTop (𝓝 0)) ∧
      (∃ (μ : ℕ → ℝ) (θ : ℕ → ℝ),
        μ 1 = 1 ∧
        (∀ t, 1 ≤ t → μ t ∈ M ∧ θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t)) ∧
        (∀ k, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ 0) 1 1 1 J θ k) M (μ (k + 1))) ∧
        (∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
          playerRegret1 J μ θ T u ≤
            Real.sqrt 4 + (3 / 2 : ℝ) * Real.sqrt (T : ℝ)) ∧
        Tendsto (fun T : ℕ ↦
            Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T))
          atTop (𝓝 0)) := by
  dsimp only
  let M : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let J : ℝ → ℝ → ℝ := fun μ θ ↦ μ * θ
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hAssump : IsSaddleAssump M Θ J 1 := by
    have hball : Θ ⊆ Metric.closedBall (0 : ℝ) 1 := fun y hy ↦ by
      rw [Set.mem_Icc] at hy
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] using hy
    have hJ_eq : (fun μ θ : ℝ ↦ ⟪μ, θ⟫_ℝ) = J := by
      ext μ θ
      simp [J, mul_comm]
    have h1 := isSaddleAssump_inner_closedBall (convex_Icc (-1 : ℝ) 1) (convex_Icc (-1 : ℝ) 1) hball
    rwa [hJ_eq] at h1
  have hprox : ∀ (t : ℕ) (η : ℝ) (π₀ : ℝ) (Jval : ℕ → ℝ) (gradJ : ℕ → ℝ),
      1 ≤ t → 0 < η →
      (∀ π : ℝ, IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π ↔
        π = approxFTRLNext t η π₀ gradJ) ∧
      fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) (approxFTRLNext t η π₀ gradJ) = 0 :=
    fun t η π₀ Jval gradJ ht hη ↦
      ⟨fun π ↦ isMaxOn_proxLinearFTRLObj_iff ht hη π₀ Jval gradJ π,
        (fderiv_proxLinearFTRLObj_eq_zero_iff ht hη.ne' π₀ Jval gradJ _).mpr rfl⟩
  obtain ⟨_, _, _, μ₀, θ₀, hμ₀, _, htend₀⟩ := Optimization.ftrl_bilinear_saddlePoint_witness
  have hψ_sc : StrongConvexOn M 1 ψ := by
    have h1 := strongConvexOn_half_norm_sq M (convex_Icc (-1 : ℝ) 1)
    convert h1 using 2 with x
    rw [Real.norm_eq_abs, sq_abs]; ring
  have hψ_cont : ContinuousOn ψ M := (by dsimp only [ψ]; fun_prop : Continuous ψ).continuousOn
  have hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ := fun x _ ↦
    (by dsimp only [J]; fun_prop : Continuous (fun y ↦ J x y)).continuousOn
  have hroll := exists_alg1_rollout_of_compact (M := M) (Θ := Θ) J ψ
    ⟨(0 : ℝ), by norm_num, by norm_num⟩ isCompact_Icc
    ⟨(0 : ℝ), by norm_num, by norm_num⟩ isCompact_Icc hAssump
    zero_lt_one zero_lt_one zero_lt_one hψ_sc hψ_cont hJ_cont_y (μ₁ := (1 : ℝ))
    ⟨by norm_num, by norm_num⟩
  obtain ⟨z₀, _, μ, θ, _, hψ_min, _, hμ1, hmem, hmin, _, htend, -⟩ := hroll
  have hz₀_eq : z₀ = 0 := by
    have h0 : ψ z₀ ≤ ψ 0 := hψ_min ⟨by norm_num, by norm_num⟩
    have hsq : z₀ ^ 2 ≤ 0 := by dsimp only [ψ] at h0; linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg z₀))
  subst hz₀_eq
  have hB_half : ∀ x ∈ M, ψ x - ψ 0 ≤ 1 / 2 := fun x hx ↦ by
    have hx1 : -1 ≤ x := hx.1
    have hx2 : x ≤ 1 := hx.2
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    dsimp only [ψ]; linarith
  have hreg : ∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
      playerRegret1 J μ θ T u ≤ Real.sqrt 4 + (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
    intro T hT u hu
    have hbase := thm_regret_sublinear_alg1FTRLObj hAssump hT zero_lt_one zero_lt_one zero_lt_one
      hψ_sc hψ_min hB_half (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.1)
      (hmem 1 le_rfl).1 (fun k _ ↦ (hmem (k + 1) (Nat.succ_pos k)).1)
      (fun k hk ↦ hmin k (Finset.mem_Icc.mp hk).1) hu
    have hrhs :
        (1 : ℝ) * Real.sqrt (8 * (1 / 2 : ℝ) / 1) +
            ((1 : ℝ) * (1 / 2 : ℝ) / (1 * Real.sqrt 1) + 1 * 1 / Real.sqrt 1) *
              Real.sqrt (T : ℝ) =
          Real.sqrt 4 + (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_one]; norm_num
    linarith
  exact ⟨hAssump, hprox, ⟨μ₀, θ₀, hμ₀, htend₀⟩, μ, θ, hμ1, hmem, hmin, hreg, htend⟩

/-- **Intended-domain 2D joint witness on `EuclideanSpace ℝ (Fin 2)`**: on the unit closed balls
`M = Θ = Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` with `J μ θ = ⟪μ, θ⟫_ℝ` and
`ψ x = (1 / 2) * ‖x‖ ^ 2`, starting from nonzero `μ₁ = !₂[1, 0]`, all components
(`proxLinearFTRLObj` / `approxFTRLNext` Fréchet-derivative optimality, `IsSaddleAssump`,
`thm_saddle_regret_dualityGap`, `thm_regret_sublinear_alg1FTRLObj`, and
`tendsto_saddlePoint_dualityGap_zero_alg1`) hold jointly. -/
theorem quadratic_saddle_joint_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let M : Set E := Metric.closedBall 0 1
    let Θ : Set E := Metric.closedBall 0 1
    let J : E → E → ℝ := fun μ θ ↦ ⟪μ, θ⟫_ℝ
    let ψ : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let μ₁ : E := !₂[(1 : ℝ), 0]
    IsSaddleAssump M Θ J 1 ∧
      μ₁ ∈ M ∧ μ₁ ≠ 0 ∧
      (∀ (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E),
        1 ≤ t → 0 < η →
        (∃! π : E, IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π) ∧
        fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) (approxFTRLNext t η π₀ gradJ) = 0) ∧
      (∃ (μ : ℕ → E) (θ : ℕ → E),
        μ 1 = μ₁ ∧
        (∀ t, 1 ≤ t → μ t ∈ M ∧ θ t ∈ Θ ∧ IsMaxOn (J (μ t)) Θ (θ t)) ∧
        (∀ k, 1 ≤ k → IsMinOn (alg1FTRLObj ψ (ψ 0) 1 1 1 J θ k) M (μ (k + 1))) ∧
        (∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
          playerRegret1 J μ θ T u ≤
            Real.sqrt 4 + (3 / 2 : ℝ) * Real.sqrt (T : ℝ)) ∧
        (∀ T : ℕ, 1 ≤ T → ∀ μ' ∈ M,
          IsMinOn (fun x ↦ J x (avgIterate1 θ T)) M μ' →
          Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T) ≤
            playerRegret1 J μ θ T μ' / (T : ℝ)) ∧
        Tendsto (fun T : ℕ ↦
            Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T))
          atTop (𝓝 0)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let M : Set E := Metric.closedBall 0 1
  let Θ : Set E := Metric.closedBall 0 1
  let J : E → E → ℝ := fun μ θ ↦ ⟪μ, θ⟫_ℝ
  let ψ : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let μ₁ : E := !₂[(1 : ℝ), 0]
  have hAssump : IsSaddleAssump M Θ J 1 :=
    isSaddleAssump_inner_closedBall (convex_closedBall 0 1) (convex_closedBall 0 1) Subset.rfl
  have hμ₁_sq : ‖μ₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [μ₁]
  have hμ₁_norm : ‖μ₁‖ = 1 := by nlinarith [norm_nonneg μ₁]
  have hμ₁_mem : μ₁ ∈ M := by
    simp [M, Metric.mem_closedBall, dist_zero_right, hμ₁_norm]
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hμ₁_norm
    norm_num at hμ₁_norm
  have hprox : ∀ (t : ℕ) (η : ℝ) (π₀ : E) (Jval : ℕ → ℝ) (gradJ : ℕ → E),
      1 ≤ t → 0 < η →
      (∃! π : E, IsMaxOn (proxLinearFTRLObj t η π₀ Jval gradJ) Set.univ π) ∧
      fderiv ℝ (proxLinearFTRLObj t η π₀ Jval gradJ) (approxFTRLNext t η π₀ gradJ) = 0 :=
    fun t η π₀ Jval gradJ ht hη ↦
      ⟨existsUnique_isMaxOn_proxLinearFTRLObj ht hη π₀ Jval gradJ,
        (fderiv_proxLinearFTRLObj_eq_zero_iff ht hη.ne' π₀ Jval gradJ _).mpr rfl⟩
  have hψ_sc : StrongConvexOn M 1 ψ := strongConvexOn_half_norm_sq M (convex_closedBall 0 1)
  have hψ_cont : ContinuousOn ψ M := (by dsimp only [ψ]; fun_prop : Continuous ψ).continuousOn
  have hJ_cont_y : ∀ x ∈ M, ContinuousOn (fun y ↦ J x y) Θ := fun x _ ↦
    ((innerSL ℝ x).continuous).continuousOn
  have h0M : (0 : E) ∈ M := Metric.mem_closedBall_self zero_le_one
  have h0Θ : (0 : E) ∈ Θ := Metric.mem_closedBall_self zero_le_one
  have hroll := exists_alg1_rollout_of_compact (M := M) (Θ := Θ) J ψ
    ⟨0, h0M⟩ (isCompact_closedBall 0 1)
    ⟨0, h0Θ⟩ (isCompact_closedBall 0 1) hAssump zero_lt_one zero_lt_one zero_lt_one
    hψ_sc hψ_cont hJ_cont_y hμ₁_mem
  obtain ⟨z₀, _, μ, θ, _, hψ_min, _, hμ1, hmem, hmin, _, htend, -⟩ := hroll
  have hz₀_eq : z₀ = 0 := by
    have h0 : ψ z₀ ≤ ψ 0 := hψ_min h0M
    dsimp only [ψ] at h0
    rw [norm_zero] at h0
    have hsq : ‖z₀‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖z₀‖)))
  subst hz₀_eq
  have hB_half : ∀ x ∈ M, ψ x - ψ 0 ≤ 1 / 2 := fun x hx ↦ by
    have hnx : ‖x‖ ≤ 1 := by simpa [M, Metric.mem_closedBall, dist_zero_right] using hx
    have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    dsimp only [ψ]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
    linarith
  have hreg : ∀ T : ℕ, 1 ≤ T → ∀ u ∈ M,
      playerRegret1 J μ θ T u ≤ Real.sqrt 4 + (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
    intro T hT u hu
    have hbase := thm_regret_sublinear_alg1FTRLObj hAssump hT zero_lt_one zero_lt_one zero_lt_one
      hψ_sc hψ_min hB_half (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.1)
      (hmem 1 le_rfl).1 (fun k _ ↦ (hmem (k + 1) (Nat.succ_pos k)).1)
      (fun k hk ↦ hmin k (Finset.mem_Icc.mp hk).1) hu
    have hrhs :
        (1 : ℝ) * Real.sqrt (8 * (1 / 2 : ℝ) / 1) +
            ((1 : ℝ) * (1 / 2 : ℝ) / (1 * Real.sqrt 1) + 1 * 1 / Real.sqrt 1) *
              Real.sqrt (T : ℝ) =
          Real.sqrt 4 + (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_one]; norm_num
    linarith
  have hgap_bd : ∀ T : ℕ, 1 ≤ T → ∀ μ' ∈ M,
      IsMinOn (fun x ↦ J x (avgIterate1 θ T)) M μ' →
      Optimization.saddlePointDualityGap M Θ J (avgIterate1 μ T) (avgIterate1 θ T) ≤
        playerRegret1 J μ θ T μ' / (T : ℝ) := by
    intro T hT μ' hμ' hμ'_min
    exact (thm_saddle_regret_dualityGap hAssump.1 hAssump.2.1 hAssump.2.2.1 hAssump.2.2.2.1 hT
      (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).1)
      (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.1)
      (fun t ht ↦ (hmem t (Finset.mem_Icc.mp ht).1).2.2)
      hμ' hμ'_min).2
  exact ⟨hAssump, hμ₁_mem, hμ₁_ne, hprox, μ, θ, hμ1, hmem, hmin, hreg, hgap_bd, htend⟩

end Witnesses

end Papers.arxiv_2602_15817
