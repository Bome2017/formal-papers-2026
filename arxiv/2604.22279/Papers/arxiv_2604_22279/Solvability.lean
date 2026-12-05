module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Finite-Approximate
   Solvability of Linear Operator Equations", arXiv:2604.22279,
   https://arxiv.org/abs/2604.22279. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22279.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Invertibility of Regularized Operators and Finite-Approximate Solvability

This module formalizes Propositions 1–2 and Theorem 1 from Section 2 of Nazim I. Mahmudov,
*Finite-Approximate Solvability of Linear Operator Equations* (`arXiv:2604.22279`).

## Main declarations

- `Papers.arxiv_2604_22279.IsStrictlyPositive`: strict positivity of a bounded operator on a
  Hilbert space.
- `Papers.arxiv_2604_22279.isUnit_regOperator_of_ker_inf_eq_bot`,
  `Papers.arxiv_2604_22279.isUnit_regOperator`: Proposition 1 (`COAT_2026.tex:110-141`),
  establishing bounded-below coercivity and invertibility of $T_\alpha = \alpha(I - \pi) + \Gamma$
  for $\alpha > 0$ when $H_0$ is finite-dimensional and $\ker(\Gamma) \cap H_0 = \{0\}$.
- `Papers.arxiv_2604_22279.isUnit_qOperator_of_ker_inf_eq_bot`,
  `Papers.arxiv_2604_22279.isUnit_qOperator`: Proposition 2 (`COAT_2026.tex:143-153`),
  establishing invertibility of $Q_\alpha = I - \alpha(\alpha I + \Gamma)^{-1} \pi$.
- `Papers.arxiv_2604_22279.gramOperator_comp_regOperator_inverse`,
  `Papers.arxiv_2604_22279.apply_regControlVec_eq`,
  `Papers.arxiv_2604_22279.starProjection_apply_regControlVec`,
  `Papers.arxiv_2604_22279.apply_regControlVec_sub_eq`,
  `Papers.arxiv_2604_22279.norm_apply_regControlVec_sub_le`: regularized resolvent and control
  identities (`COAT_2026.tex:177-208`).
- `Papers.arxiv_2604_22279.tikhonov_constrained_identity`,
  `Papers.arxiv_2604_22279.isFiniteApproxSolvable_iff_tendsto_regResidualVec`, and
  `Papers.arxiv_2604_22279.\
    isFiniteApproxSolvable_iff_tendsto_regResidualVec_of_isStrictlyPositive`
  (Theorem 1, `COAT_2026.tex:155-270`), characterizing finite-approximate solvability of $L u = h$
  with respect to $H_0$ by $\lim_{\alpha \to 0^+} \alpha T_\alpha^{-1} h = 0$.

## Source correspondence

- Proposition 1 (`COAT_2026.tex:110-141`): `exists_pos_mul_norm_le_norm_regOperator`,
  `isUnit_regOperator_of_ker_inf_eq_bot`, `isUnit_regOperator`.
- Proposition 2 (`COAT_2026.tex:143-153`): `isUnit_alpha_id_add_gramOperator`,
  `alpha_id_add_gramOperator_comp_qOperator`, `isUnit_qOperator_of_ker_inf_eq_bot`,
  `isUnit_qOperator`.
- Resolvent identities (`COAT_2026.tex:177-208`): `gramOperator_comp_regOperator_inverse`,
  `apply_regControlVec_eq`, `starProjection_apply_regControlVec`,
  `apply_regControlVec_sub_eq`, `norm_apply_regControlVec_sub_le`.
- Theorem 1 (`COAT_2026.tex:155-270`): `tikhonov_constrained_identity`,
  `isFiniteApproxSolvable_iff_tendsto_regResidualVec`,
  `isFiniteApproxSolvable_iff_tendsto_regResidualVec_of_isStrictlyPositive`.
-/

namespace Papers.arxiv_2604_22279

open Filter
open scoped Topology

public section

section StrictPositivity

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]

/-- A bounded linear operator $A \colon H \to H$ is *strictly positive* if
$\mathrm{Re}\,\langle A x, x \rangle > 0$ for every nonzero $x \in H$. -/
def IsStrictlyPositive (A : H →L[𝕜] H) : Prop :=
  ∀ x : H, x ≠ 0 → 0 < RCLike.re (inner 𝕜 (A x) x)

/-- Characterization lemma for `IsStrictlyPositive`. -/
@[simp]
theorem isStrictlyPositive_iff (A : H →L[𝕜] H) :
    IsStrictlyPositive A ↔ ∀ x : H, x ≠ 0 → 0 < RCLike.re (inner 𝕜 (A x) x) :=
  Iff.rfl

/-- For $\Gamma = L L^*$, strict positivity is equivalent to $\ker(\Gamma) = \{0\}$. -/
theorem isStrictlyPositive_gramOperator_iff_ker_eq_bot [CompleteSpace H] [CompleteSpace U]
    (L : U →L[𝕜] H) :
    IsStrictlyPositive (gramOperator L) ↔
      LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) = ⊥ := by
  rw [isStrictlyPositive_iff, Submodule.eq_bot_iff]
  constructor
  · intro hpos x hx
    by_contra hx0
    have hlt := hpos x hx0
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    simp [hx] at hlt
  · intro hker x hx0
    have hre : RCLike.re (inner 𝕜 (gramOperator L x) x) = ‖L.adjoint x‖ ^ 2 := by
      rw [inner_gramOperator_self]
      norm_cast
    rw [hre]
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro heq
    have hnorm0 : L.adjoint x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp heq.symm)
    exact hx0 (hker x ((mem_ker_gramOperator_iff L x).mpr hnorm0))

/-- Strict positivity of $\Gamma = L L^*$ implies $\ker(\Gamma) \cap H_0 = \{0\}$ for every
submodule $H_0 \subseteq H$. -/
theorem ker_gramOperator_inf_eq_bot_of_isStrictlyPositive [CompleteSpace H] [CompleteSpace U]
    {L : U →L[𝕜] H} (hpos : IsStrictlyPositive (gramOperator L)) (H₀ : Submodule 𝕜 H) :
    LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥ := by
  rw [(isStrictlyPositive_gramOperator_iff_ker_eq_bot L).mp hpos, bot_inf_eq]

end StrictPositivity

section Proposition1

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

omit [CompleteSpace H] in
private lemma comp_inverse_of_isUnit {A : H →L[𝕜] H} (hu : IsUnit A) :
    A ∘L A.inverse = ContinuousLinearMap.id 𝕜 H := by
  rcases hu with ⟨u, rfl⟩
  have h1 : (u : H →L[𝕜] H) ∘L ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) =
      ContinuousLinearMap.id 𝕜 H := u.mul_inv
  have h2 : ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) ∘L (u : H →L[𝕜] H) =
      ContinuousLinearMap.id 𝕜 H := u.inv_mul
  rw [ContinuousLinearMap.inverse_eq h1 h2]
  exact h1

omit [CompleteSpace H] in
private lemma inverse_comp_of_isUnit {A : H →L[𝕜] H} (hu : IsUnit A) :
    A.inverse ∘L A = ContinuousLinearMap.id 𝕜 H := by
  rcases hu with ⟨u, rfl⟩
  have h1 : (u : H →L[𝕜] H) ∘L ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) =
      ContinuousLinearMap.id 𝕜 H := u.mul_inv
  have h2 : ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) ∘L (u : H →L[𝕜] H) =
      ContinuousLinearMap.id 𝕜 H := u.inv_mul
  rw [ContinuousLinearMap.inverse_eq h1 h2]
  exact h2

omit [CompleteSpace H] in
private lemma norm_sub_starProjection_le (H₀ : Submodule 𝕜 H) [H₀.HasOrthogonalProjection]
    (y : H) : ‖y - H₀.starProjection y‖ ≤ ‖y‖ := by
  have horth : inner 𝕜 (y - H₀.starProjection y) (H₀.starProjection y) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (H₀.starProjection_apply_mem y)
      (H₀.sub_starProjection_mem_orthogonal y)
  have hpyth : ‖y‖ ^ 2 =
      ‖y - H₀.starProjection y‖ ^ 2 + ‖H₀.starProjection y‖ ^ 2 := by
    conv_lhs => rw [← sub_add_cancel y (H₀.starProjection y)]
    rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero]
    ring
  have hsq : ‖y - H₀.starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    linarith [sq_nonneg ‖H₀.starProjection y‖]
  nlinarith [norm_nonneg (y - H₀.starProjection y), norm_nonneg y]

/-- Coercivity / bounded-below estimate (`COAT_2026.tex:118-140`): if $H_0$ is finite-dimensional,
$\ker(\Gamma) \cap H_0 = \{0\}$, and $\alpha > 0$, then $T_\alpha = \alpha(I - \pi) + \Gamma$
satisfies $\|T_\alpha x\| \ge c \|x\|$ for some $c > 0$. -/
theorem exists_pos_mul_norm_le_norm_regOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖regOperator L H₀ α x‖ := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ z : H,
      ‖regOperator L H₀ α z‖ < (1 / ((n : ℝ) + 1)) * ‖z‖ :=
    fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose z hz using hseq
  have hz_ne : ∀ n : ℕ, z n ≠ 0 := by
    intro n h0
    have hlt := hz n
    simp [h0] at hlt
  let x : ℕ → H := fun n ↦ (‖z n‖⁻¹ : 𝕜) • z n
  have hx_norm : ∀ n : ℕ, ‖x n‖ = 1 := by
    intro n
    simp only [x, norm_smul, norm_inv, RCLike.norm_coe_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz_ne n))
  have hTx_bound : ∀ n : ℕ, ‖regOperator L H₀ α (x n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hlin : regOperator L H₀ α (x n) = (‖z n‖⁻¹ : 𝕜) • regOperator L H₀ α (z n) :=
      map_smul _ _ _
    rw [hlin, norm_smul, norm_inv, RCLike.norm_coe_norm]
    have hle : ‖z n‖⁻¹ * ‖regOperator L H₀ α (z n)‖ ≤
        ‖z n‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖z n‖) :=
      mul_le_mul_of_nonneg_left (le_of_lt (hz n)) (inv_nonneg.mpr (norm_nonneg _))
    have hinv : ‖z n‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖z n‖) = 1 / ((n : ℝ) + 1) := by
      have hzn : ‖z n‖ ≠ 0 := norm_ne_zero_iff.mpr (hz_ne n)
      field_simp [hzn]
    linarith
  have hTx_tendsto : Tendsto (fun n ↦ ‖regOperator L H₀ α (x n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) hTx_bound
  have hquad : ∀ n : ℕ,
      α * ‖x n - H₀.starProjection (x n)‖ ^ 2 + ‖L.adjoint (x n)‖ ^ 2 ≤
        ‖regOperator L H₀ α (x n)‖ := by
    intro n
    have hre : RCLike.re (inner 𝕜 (regOperator L H₀ α (x n)) (x n)) =
        α * ‖x n - H₀.starProjection (x n)‖ ^ 2 + ‖L.adjoint (x n)‖ ^ 2 := by
      rw [inner_regOperator_self]
      norm_cast
    calc
      α * ‖x n - H₀.starProjection (x n)‖ ^ 2 + ‖L.adjoint (x n)‖ ^ 2
          = RCLike.re (inner 𝕜 (regOperator L H₀ α (x n)) (x n)) := hre.symm
      _ ≤ ‖inner 𝕜 (regOperator L H₀ α (x n)) (x n)‖ := RCLike.re_le_norm _
      _ ≤ ‖regOperator L H₀ α (x n)‖ * ‖x n‖ := norm_inner_le_norm _ _
      _ = ‖regOperator L H₀ α (x n)‖ := by rw [hx_norm n, mul_one]
  have hperp_sq : Tendsto (fun n ↦ ‖x n - H₀.starProjection (x n)‖ ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ ‖regOperator L H₀ α (x n)‖ / α) atTop (𝓝 (0 / α)) :=
      hTx_tendsto.div_const α
    rw [zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    rw [le_div_iff₀' hα]
    linarith [hquad n, sq_nonneg ‖L.adjoint (x n)‖]
  have hperp_tendsto : Tendsto (fun n ↦ x n - H₀.starProjection (x n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hperp_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hadj_sq : Tendsto (fun n ↦ ‖L.adjoint (x n)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTx_tendsto
      (fun _ ↦ sq_nonneg _) (fun n ↦ by
        linarith [hquad n, mul_nonneg (le_of_lt hα)
          (sq_nonneg ‖x n - H₀.starProjection (x n)‖)])
  have hadj_tendsto : Tendsto (fun n ↦ L.adjoint (x n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hadj_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  let p : ℕ → H₀ := fun n ↦ H₀.orthogonalProjectionOnto (x n)
  have hp_mem : ∀ n : ℕ, p n ∈ Metric.closedBall (0 : H₀) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle := ContinuousLinearMap.le_of_opNorm_le _
      (Submodule.orthogonalProjectionOnto_norm_le H₀) (x n)
    simpa [p, hx_norm n] using hle
  obtain ⟨y₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : H₀) 1).tendsto_subseq hp_mem
  let y : H := (y₀ : H)
  have hproj_sub : Tendsto (fun k ↦ H₀.starProjection (x (φ k))) atTop (𝓝 y) := by
    have hcoe : Tendsto (fun k ↦ ((p (φ k) : H₀) : H)) atTop (𝓝 y) :=
      (continuous_subtype_val.tendsto y₀).comp hφ_tendsto
    simpa [p] using hcoe
  have hx_sub : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 y) := by
    have hsum := (hperp_tendsto.comp hφ_mono.tendsto_atTop).add hproj_sub
    simpa [sub_add_cancel] using hsum
  have hy_norm : ‖y‖ = 1 := by
    have hnorm_lim := hx_sub.norm
    have hconst : (fun k ↦ ‖x (φ k)‖) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hx_norm (φ k)
    rw [hconst] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hadj_y : L.adjoint y = 0 := by
    have h1 := (L.adjoint.continuous.tendsto y).comp hx_sub
    have h2 := hadj_tendsto.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hy_ker : y ∈ LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ :=
    ⟨(mem_ker_gramOperator_iff L y).mpr hadj_y, y₀.2⟩
  rw [hker, Submodule.mem_bot] at hy_ker
  rw [hy_ker, norm_zero] at hy_norm
  norm_num at hy_norm

/-- Proposition 1 (`COAT_2026.tex:110-141`, sharp condition at `COAT_2026.tex:167`): if $H_0$ is
finite-dimensional, $\ker(\Gamma) \cap H_0 = \{0\}$, and $\alpha > 0$, then
$T_\alpha = \alpha(I - \pi) + \Gamma$ is invertible. -/
theorem isUnit_regOperator_of_ker_inf_eq_bot (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    {α : ℝ} (hα : 0 < α) :
    IsUnit (regOperator L H₀ α) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_le_norm_regOperator L H₀ hker hα
  let T : H →L[𝕜] H := regOperator L H₀ α
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hle : c * ‖x‖ ≤ 0 := by
      have hb := hbound x
      rw [hx, norm_zero] at hb
      exact hb
    have hnorm0 : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg x))
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine AddMonoidHomClass.antilipschitz_of_bound T fun x ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (le_of_lt hc)), inv_mul_eq_div, le_div_iff₀' hc]
    exact hbound x
  have hclosed : IsClosed (Set.range T) :=
    hanti.isClosed_range T.uniformContinuous
  let R : Submodule 𝕜 H := LinearMap.range (T : H →ₗ[𝕜] H)
  have hR_closed : IsClosed (R : Set H) := hclosed
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have horth : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hadj : IsSelfAdjoint T := isSelfAdjoint_regOperator L H₀ α
    have hsymm : ∀ u v : H, inner 𝕜 (T u) v = inner 𝕜 u (T v) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hadj
    have hTTw_mem : T (T w) ∈ R := LinearMap.mem_range.mpr ⟨T w, rfl⟩
    have hTw0 : inner 𝕜 (T w) (T w) = 0 := by
      rw [hsymm w (T w)]
      exact Submodule.inner_left_of_mem_orthogonal hTTw_mem hw
    exact hinj ((inner_self_eq_zero.mp hTw0).trans (map_zero T).symm)
  have hR_top : R = ⊤ := (Submodule.orthogonal_eq_bot_iff).mp horth
  have hsurj : Function.Surjective T := by
    intro y
    have hy : y ∈ R := by
      rw [hR_top]
      exact Submodule.mem_top
    exact hy
  exact (ContinuousLinearMap.isUnit_iff_bijective).mpr ⟨hinj, hsurj⟩

/-- Proposition 1 (`COAT_2026.tex:110-116`): if $\Gamma = L L^*$ is strictly positive, $H_0$ is
finite-dimensional, and $\alpha > 0$, then $T_\alpha = \alpha(I - \pi) + \Gamma$ is invertible. -/
theorem isUnit_regOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hpos : IsStrictlyPositive (gramOperator L)) {α : ℝ} (hα : 0 < α) :
    IsUnit (regOperator L H₀ α) :=
  isUnit_regOperator_of_ker_inf_eq_bot L H₀
    (ker_gramOperator_inf_eq_bot_of_isStrictlyPositive hpos H₀) hα

/-- Right-inverse evaluation $T_\alpha (T_\alpha^{-1} x) = x$ when $T_\alpha$ is invertible. -/
theorem regOperator_inverse_apply (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (x : H) :
    regOperator L H₀ α ((regOperator L H₀ α).inverse x) = x :=
  DFunLike.congr_fun (comp_inverse_of_isUnit hu) x

/-- Left-inverse evaluation $T_\alpha^{-1} (T_\alpha x) = x$ when $T_\alpha$ is invertible. -/
theorem inverse_regOperator_apply (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (x : H) :
    (regOperator L H₀ α).inverse (regOperator L H₀ α x) = x :=
  DFunLike.congr_fun (inverse_comp_of_isUnit hu) x

/-- Defining equation $T_\alpha z_\alpha = h$ for $z_\alpha = T_\alpha^{-1} h$. -/
theorem regOperator_apply_regResolventVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (h : H) :
    regOperator L H₀ α (regResolventVec L H₀ α h) = h := by
  rw [regResolventVec_def]
  exact regOperator_inverse_apply L H₀ α hu h

end Proposition1

section Proposition2

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- For every $\alpha > 0$ and every bounded operator $L \colon U \to H$, the shifted Gram
operator $\alpha I + \Gamma$ is invertible. -/
theorem isUnit_alpha_id_add_gramOperator (L : U →L[𝕜] H) {α : ℝ} (hα : 0 < α) :
    IsUnit ((α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L) := by
  have hu := isUnit_regOperator_of_ker_inf_eq_bot L (⊥ : Submodule 𝕜 H) (inf_bot_eq _) hα
  have heq : regOperator L (⊥ : Submodule 𝕜 H) α =
      (α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L := by
    rw [regOperator_def, Submodule.starProjection_bot, sub_zero]
  rwa [heq] at hu

/-- Factorization $(\alpha I + \Gamma) Q_\alpha = T_\alpha$ for $\alpha > 0$. -/
theorem alpha_id_add_gramOperator_comp_qOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] {α : ℝ} (hα : 0 < α) :
    ((α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L) ∘L qOperator L H₀ α =
      regOperator L H₀ α := by
  set A : H →L[𝕜] H := (α : 𝕜) • ContinuousLinearMap.id 𝕜 H + gramOperator L
  have hA_inv : A ∘L A.inverse = ContinuousLinearMap.id 𝕜 H :=
    comp_inverse_of_isUnit (isUnit_alpha_id_add_gramOperator L hα)
  rw [qOperator_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc, hA_inv,
    ContinuousLinearMap.id_comp, regOperator_def, smul_sub]
  dsimp [A]
  abel

/-- Proposition 2 (`COAT_2026.tex:143-153`, sharp condition): if $H_0$ is finite-dimensional,
$\ker(\Gamma) \cap H_0 = \{0\}$, and $\alpha > 0$, then
$Q_\alpha = I - \alpha(\alpha I + \Gamma)^{-1} \pi$ is invertible. -/
theorem isUnit_qOperator_of_ker_inf_eq_bot (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    {α : ℝ} (hα : 0 < α) :
    IsUnit (qOperator L H₀ α) := by
  rcases isUnit_alpha_id_add_gramOperator L hα with ⟨uA, huA⟩
  have huT := isUnit_regOperator_of_ker_inf_eq_bot L H₀ hker hα
  rw [← alpha_id_add_gramOperator_comp_qOperator L H₀ hα] at huT
  rcases huT with ⟨uT, huT⟩
  refine ⟨uA⁻¹ * uT, ?_⟩
  change ((uA⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) * (uT : H →L[𝕜] H) = qOperator L H₀ α
  rw [huT, ← huA, ← ContinuousLinearMap.mul_def, ← mul_assoc, Units.inv_mul, one_mul]

/-- Proposition 2 (`COAT_2026.tex:143-153`): if $\Gamma = L L^*$ is strictly positive, $H_0$ is
finite-dimensional, and $\alpha > 0$, then $Q_\alpha$ is invertible. -/
theorem isUnit_qOperator (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hpos : IsStrictlyPositive (gramOperator L)) {α : ℝ} (hα : 0 < α) :
    IsUnit (qOperator L H₀ α) :=
  isUnit_qOperator_of_ker_inf_eq_bot L H₀
    (ker_gramOperator_inf_eq_bot_of_isStrictlyPositive hpos H₀) hα

end Proposition2

section AlgebraicIdentities

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- Resolvent identity (`COAT_2026.tex:182-184`):
$\Gamma T_\alpha^{-1} = I - \alpha(I - \pi) T_\alpha^{-1}$. -/
theorem gramOperator_comp_regOperator_inverse (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) :
    gramOperator L ∘L (regOperator L H₀ α).inverse =
      ContinuousLinearMap.id 𝕜 H -
        (α : 𝕜) • ((ContinuousLinearMap.id 𝕜 H - H₀.starProjection) ∘L
          (regOperator L H₀ α).inverse) := by
  have h1 : regOperator L H₀ α ∘L (regOperator L H₀ α).inverse = ContinuousLinearMap.id 𝕜 H :=
    comp_inverse_of_isUnit hu
  rw [regOperator_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp] at h1
  exact eq_sub_of_add_eq' h1

/-- Exact formula (`COAT_2026.tex:187-190`):
$L u_\alpha = h - (I - \pi) y_\alpha$. -/
theorem apply_regControlVec_eq (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (h : H) :
    L (regControlVec L H₀ α h) =
      h - (regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)) := by
  have h1 : L (regControlVec L H₀ α h) =
      (gramOperator L ∘L (regOperator L H₀ α).inverse) h := by
    rw [regControlVec_def, regResolventVec_def, ContinuousLinearMap.comp_apply,
      gramOperator_apply]
  rw [h1, gramOperator_comp_regOperator_inverse L H₀ α hu]
  simp only [regResidualVec_def, regResolventVec_def, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_sub, map_smul]

/-- Exact projection matching (`COAT_2026.tex:197`):
$\pi(L u_\alpha) = \pi h$ whenever $T_\alpha$ is invertible. -/
theorem starProjection_apply_regControlVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (h : H) :
    H₀.starProjection (L (regControlVec L H₀ α h)) = H₀.starProjection h := by
  rw [apply_regControlVec_eq L H₀ α hu h, map_sub, map_sub,
    Submodule.starProjection_eq_self_iff.mpr (H₀.starProjection_apply_mem _), sub_self, sub_zero]

/-- Error representation (`COAT_2026.tex:200-203`):
$L u_\alpha - h = -(I - \pi) y_\alpha$. -/
theorem apply_regControlVec_sub_eq (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (h : H) :
    L (regControlVec L H₀ α h) - h =
      -(regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)) := by
  rw [apply_regControlVec_eq L H₀ α hu h, sub_sub_cancel_left]

/-- Residual error bound (`COAT_2026.tex:206-207`):
$\|L u_\alpha - h\| \le \|y_\alpha\|$. -/
theorem norm_apply_regControlVec_sub_le (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (h : H) :
    ‖L (regControlVec L H₀ α h) - h‖ ≤ ‖regResidualVec L H₀ α h‖ := by
  rw [apply_regControlVec_sub_eq L H₀ α hu h, norm_neg]
  exact norm_sub_starProjection_le H₀ (regResidualVec L H₀ α h)

end AlgebraicIdentities

section Theorem1

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- Exact Tikhonov optimality identity on the affine constraint $\{u \in U : \pi(L u) = \pi h\}$:
for every $u \in U$ with $\pi(L u) = \pi h$,
$$\|L u_\alpha - h\|^2 + \alpha \|u_\alpha\|^2 + \|L(u - u_\alpha)\|^2 + \alpha \|u - u_\alpha\|^2
  = \|L u - h\|^2 + \alpha \|u\|^2.$$ -/
theorem tikhonov_constrained_identity (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] (α : ℝ) (hu : IsUnit (regOperator L H₀ α)) (h : H)
    {u : U} (hproj : H₀.starProjection (L u) = H₀.starProjection h) :
    ‖L (regControlVec L H₀ α h) - h‖ ^ 2 + α * ‖regControlVec L H₀ α h‖ ^ 2 +
        ‖L (u - regControlVec L H₀ α h)‖ ^ 2 + α * ‖u - regControlVec L H₀ α h‖ ^ 2 =
      ‖L u - h‖ ^ 2 + α * ‖u‖ ^ 2 := by
  set uₐ : U := regControlVec L H₀ α h
  set zₐ : H := regResolventVec L H₀ α h
  set yₐ : H := regResidualVec L H₀ α h
  set w : U := u - uₐ
  have hLw_orth : H₀.starProjection (L w) = 0 := by
    rw [show w = u - uₐ from rfl, map_sub, map_sub, hproj,
      starProjection_apply_regControlVec L H₀ α hu h, sub_self]
  have hLw_mem : L w ∈ H₀ᗮ := by
    simpa [hLw_orth] using H₀.sub_starProjection_mem_orthogonal (L w)
  have hcross : inner 𝕜 (L uₐ - h) (L w) + (α : 𝕜) * inner 𝕜 uₐ w = 0 := by
    have hadj : (α : 𝕜) * inner 𝕜 uₐ w = inner 𝕜 yₐ (L w) := by
      rw [show uₐ = L.adjoint zₐ from regControlVec_def L H₀ α h,
        ContinuousLinearMap.adjoint_inner_left,
        show yₐ = (α : 𝕜) • zₐ from regResidualVec_def L H₀ α h,
        inner_smul_left, RCLike.conj_ofReal]
    rw [apply_regControlVec_sub_eq L H₀ α hu h, hadj, inner_neg_left, inner_sub_left,
      neg_sub, sub_add_cancel]
    exact Submodule.inner_right_of_mem_orthogonal (H₀.starProjection_apply_mem yₐ) hLw_mem
  have hre_cross :
      RCLike.re (inner 𝕜 (L uₐ - h) (L w)) + α * RCLike.re (inner 𝕜 uₐ w) = 0 := by
    have h0 := congrArg RCLike.re hcross
    simpa [map_add, RCLike.smul_re] using h0
  have hnormH : ‖L u - h‖ ^ 2 = ‖L uₐ - h‖ ^ 2 + ‖L w‖ ^ 2 +
      2 * RCLike.re (inner 𝕜 (L uₐ - h) (L w)) := by
    have hsplit : L u - h = (L uₐ - h) + L w := by
      rw [show w = u - uₐ from rfl, map_sub]
      abel
    rw [hsplit, norm_add_sq (𝕜 := 𝕜)]
    ring
  have hnormU : ‖u‖ ^ 2 = ‖uₐ‖ ^ 2 + ‖w‖ ^ 2 + 2 * RCLike.re (inner 𝕜 uₐ w) := by
    have hsplit : u = uₐ + w := by
      rw [show w = u - uₐ from rfl]
      abel
    rw [hsplit, norm_add_sq (𝕜 := 𝕜)]
    ring
  calc
    ‖L uₐ - h‖ ^ 2 + α * ‖uₐ‖ ^ 2 + ‖L w‖ ^ 2 + α * ‖w‖ ^ 2
        = (‖L uₐ - h‖ ^ 2 + ‖L w‖ ^ 2 + 2 * RCLike.re (inner 𝕜 (L uₐ - h) (L w))) +
            α * (‖uₐ‖ ^ 2 + ‖w‖ ^ 2 + 2 * RCLike.re (inner 𝕜 uₐ w)) -
            2 * (RCLike.re (inner 𝕜 (L uₐ - h) (L w)) + α * RCLike.re (inner 𝕜 uₐ w)) := by
          ring
    _ = ‖L u - h‖ ^ 2 + α * ‖u‖ ^ 2 := by
          rw [← hnormH, ← hnormU, hre_cross]
          ring

/-- Under finite-approximate solvability, $(I - \pi) y_\alpha \to 0$ as $\alpha \to 0^+$. -/
theorem tendsto_sub_starProjection_regResidualVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥) {h : H}
    (hsol : IsFiniteApproxSolvable L H₀ h) :
    Tendsto (fun α ↦ regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / Real.sqrt 2 := div_pos hε (Real.sqrt_pos.mpr zero_lt_two)
  obtain ⟨u, hnorm_u, hproj_u⟩ := hsol (ε / Real.sqrt 2) hδ
  have hp : H₀.starProjection (L u) = H₀.starProjection h := by
    rwa [map_sub, sub_eq_zero] at hproj_u
  have hδ_sq : ‖L u - h‖ ^ 2 < ε ^ 2 / 2 := by
    have hlt : ‖L u - h‖ ^ 2 < (ε / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hnorm_u (norm_nonneg _) two_ne_zero
    have hsq2 : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    linarith
  let α₀ : ℝ := (ε ^ 2 / 2) / (‖u‖ ^ 2 + 1)
  have hα₀ : 0 < α₀ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
  obtain ⟨hα_pos, hα_lt⟩ := hα
  have hu : IsUnit (regOperator L H₀ α) :=
    isUnit_regOperator_of_ker_inf_eq_bot L H₀ hker hα_pos
  have hid := tikhonov_constrained_identity L H₀ α hu h hp
  have herr_sq : ‖regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)‖ ^ 2 ≤
      ‖L u - h‖ ^ 2 + α * ‖u‖ ^ 2 := by
    have heq : ‖L (regControlVec L H₀ α h) - h‖ =
        ‖regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)‖ := by
      rw [apply_regControlVec_sub_eq L H₀ α hu h, norm_neg]
    rw [← heq]
    nlinarith [sq_nonneg ‖regControlVec L H₀ α h‖,
      sq_nonneg ‖L (u - regControlVec L H₀ α h)‖,
      sq_nonneg ‖u - regControlVec L H₀ α h‖]
  have hα_term : α * ‖u‖ ^ 2 < ε ^ 2 / 2 := by
    calc
      α * ‖u‖ ^ 2 ≤ α * (‖u‖ ^ 2 + 1) := by nlinarith
      _ < α₀ * (‖u‖ ^ 2 + 1) := mul_lt_mul_of_pos_right hα_lt (by positivity)
      _ = ε ^ 2 / 2 := div_mul_cancel₀ _ (by positivity)
  have hlt_sq : ‖regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)‖ ^ 2 <
      ε ^ 2 := by
    linarith
  rw [dist_zero_right]
  nlinarith [norm_nonneg (regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h))]

private noncomputable def projGramProjEquiv (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥) :
    H₀ ≃L[𝕜] H₀ := by
  let B : H₀ →ₗ[𝕜] H₀ :=
    (H₀.orthogonalProjectionOnto : H →ₗ[𝕜] H₀) ∘ₗ
      ((gramOperator L : H →ₗ[𝕜] H) ∘ₗ H₀.subtype)
  have hB_ker : LinearMap.ker B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hp0 : H₀.starProjection (gramOperator L (w : H)) = 0 := by
      rw [Submodule.starProjection_apply]
      exact congrArg Subtype.val hw
    have hinner0 : inner 𝕜 (gramOperator L (w : H)) (w : H) = 0 := by
      calc
        inner 𝕜 (gramOperator L (w : H)) (w : H)
            = inner 𝕜 (gramOperator L (w : H)) (H₀.starProjection (w : H)) := by
              rw [Submodule.starProjection_eq_self_iff.mpr w.2]
        _ = inner 𝕜 (H₀.starProjection (gramOperator L (w : H))) (w : H) :=
              (Submodule.inner_starProjection_left_eq_right H₀ _ _).symm
        _ = 0 := by rw [hp0, inner_zero_left]
    have hmem_ker : (w : H) ∈ LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ := by
      refine ⟨(mem_ker_gramOperator_iff L (w : H)).mpr ?_, w.2⟩
      rw [inner_gramOperator_self] at hinner0
      exact norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hinner0))
    rw [hker, Submodule.mem_bot] at hmem_ker
    exact Subtype.ext hmem_ker
  have hinj : Function.Injective B := LinearMap.ker_eq_bot.mp hB_ker
  have hbij : Function.Bijective B := ⟨hinj, (LinearMap.injective_iff_surjective).mp hinj⟩
  exact (LinearEquiv.ofBijective B hbij).toContinuousLinearEquiv

/-- Under finite-approximate solvability, $\pi y_\alpha \to 0$ as $\alpha \to 0^+$
(`COAT_2026.tex:226-235`). -/
theorem tendsto_starProjection_regResidualVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥) {h : H}
    (hsol : IsFiniteApproxSolvable L H₀ h) :
    Tendsto (fun α ↦ H₀.starProjection (regResidualVec L H₀ α h)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let E : H₀ ≃L[𝕜] H₀ := projGramProjEquiv L H₀ hker
  have hformula : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      H₀.orthogonalProjectionOnto (regResidualVec L H₀ α h) =
        E.symm (H₀.orthogonalProjectionOnto
          ((α : 𝕜) • h -
            gramOperator L
              (regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)))) := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hu : IsUnit (regOperator L H₀ α) :=
      isUnit_regOperator_of_ker_inf_eq_bot L H₀ hker hα
    set zₐ : H := regResolventVec L H₀ α h
    set yₐ : H := regResidualVec L H₀ α h
    have hTz : (α : 𝕜) • (zₐ - H₀.starProjection zₐ) + gramOperator L zₐ = h := by
      have h1 := regOperator_apply_regResolventVec L H₀ α hu h
      rw [regOperator_apply, ← gramOperator_apply] at h1
      exact h1
    have hp_gam : H₀.starProjection (gramOperator L zₐ) = H₀.starProjection h := by
      have h1 := congrArg H₀.starProjection hTz
      rw [map_add, map_smul, map_sub,
        Submodule.starProjection_eq_self_iff.mpr (H₀.starProjection_apply_mem zₐ),
        sub_self, smul_zero, zero_add] at h1
      exact h1
    have hp_decomp : H₀.starProjection (gramOperator L (H₀.starProjection zₐ)) =
        H₀.starProjection (h - gramOperator L (zₐ - H₀.starProjection zₐ)) := by
      have hz_split : zₐ = H₀.starProjection zₐ + (zₐ - H₀.starProjection zₐ) := by abel
      have h1 := hp_gam
      conv_lhs at h1 => rw [hz_split, map_add, map_add]
      rw [map_sub]
      exact eq_sub_of_add_eq h1
    have hE_eq : E (H₀.orthogonalProjectionOnto zₐ) =
        H₀.orthogonalProjectionOnto (h - gramOperator L (zₐ - H₀.starProjection zₐ)) := by
      apply Subtype.ext
      change H₀.starProjection (gramOperator L (H₀.starProjection zₐ)) =
        H₀.starProjection (h - gramOperator L (zₐ - H₀.starProjection zₐ))
      exact hp_decomp
    have hE_y : E (H₀.orthogonalProjectionOnto yₐ) =
        H₀.orthogonalProjectionOnto
          ((α : 𝕜) • h - gramOperator L (yₐ - H₀.starProjection yₐ)) := by
      have hy_eq : yₐ = (α : 𝕜) • zₐ := regResidualVec_def L H₀ α h
      rw [hy_eq, map_smul, map_smul, hE_eq, ← map_smul]
      congr 1
      rw [smul_sub, ← map_smul, smul_sub, ← map_smul]
    exact (ContinuousLinearEquiv.eq_symm_apply E).mpr hE_y
  have h1 : Tendsto (fun α : ℝ ↦ (α : 𝕜) • h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcast : Tendsto (fun α : ℝ ↦ (α : 𝕜)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : 𝕜)) :=
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hcast.smul_const h
  have h2 : Tendsto
      (fun α : ℝ ↦ gramOperator L
        (regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := ((gramOperator L).continuous.tendsto (0 : H)).comp
      (tendsto_sub_starProjection_regResidualVec L H₀ hker hsol)
    rwa [map_zero] at hcomp
  have h3 : Tendsto
      (fun α : ℝ ↦ E.symm (H₀.orthogonalProjectionOnto
        ((α : 𝕜) • h -
          gramOperator L
            (regResidualVec L H₀ α h - H₀.starProjection (regResidualVec L H₀ α h)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    have hproj := (H₀.orthogonalProjectionOnto.continuous.tendsto (0 : H)).comp hsub
    rw [map_zero] at hproj
    have hres := (E.symm.continuous.tendsto (0 : H₀)).comp hproj
    rwa [map_zero] at hres
  have horth_tendsto : Tendsto (fun α : ℝ ↦ H₀.orthogonalProjectionOnto (regResidualVec L H₀ α h))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    h3.congr' (hformula.mono fun _ hf ↦ hf.symm)
  have hcoe := (continuous_subtype_val.tendsto (0 : H₀)).comp horth_tendsto
  exact hcoe

/-- "Only if" direction of Theorem 1 (`COAT_2026.tex:218-267`): if $L u = h$ is
finite-approximately solvable with respect to $H_0$, then
$\lim_{\alpha \to 0^+} \alpha T_\alpha^{-1} h = 0$. -/
theorem tendsto_regResidualVec_of_isFiniteApproxSolvable (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥) {h : H}
    (hsol : IsFiniteApproxSolvable L H₀ h) :
    Tendsto (fun α ↦ regResidualVec L H₀ α h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum := (tendsto_sub_starProjection_regResidualVec L H₀ hker hsol).add
    (tendsto_starProjection_regResidualVec L H₀ hker hsol)
  simpa [sub_add_cancel] using hsum

/-- "If" direction of Theorem 1 (`COAT_2026.tex:211-215`): if
$\lim_{\alpha \to 0^+} \alpha T_\alpha^{-1} h = 0$, then $L u = h$ is finite-approximately
solvable with respect to $H_0$. -/
theorem isFiniteApproxSolvable_of_tendsto_regResidualVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥) {h : H}
    (htend : Tendsto (fun α ↦ regResidualVec L H₀ α h) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsFiniteApproxSolvable L H₀ h := by
  intro ε hε
  rw [Metric.tendsto_nhds] at htend
  have hboth : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < α ∧ dist (regResidualVec L H₀ α h) 0 < ε :=
    Filter.Eventually.and self_mem_nhdsWithin (htend ε hε)
  obtain ⟨α, hα_pos, hα_norm⟩ := hboth.exists
  rw [dist_zero_right] at hα_norm
  have hu : IsUnit (regOperator L H₀ α) :=
    isUnit_regOperator_of_ker_inf_eq_bot L H₀ hker hα_pos
  refine ⟨regControlVec L H₀ α h, ?_, ?_⟩
  · exact lt_of_le_of_lt (norm_apply_regControlVec_sub_le L H₀ α hu h) hα_norm
  · rw [map_sub, starProjection_apply_regControlVec L H₀ α hu h, sub_self]

/-- Theorem 1 (`COAT_2026.tex:155-270`, sharp condition $\ker(\Gamma) \cap H_0 = \{0\}$):
$L u = h$ is finite-approximately solvable with respect to the finite-dimensional subspace $H_0$
if and only if $\lim_{\alpha \to 0^+} \alpha (\alpha(I - \pi) + \Gamma)^{-1} h = 0$. -/
theorem isFiniteApproxSolvable_iff_tendsto_regResidualVec (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥) (h : H) :
    IsFiniteApproxSolvable L H₀ h ↔
      Tendsto (fun α ↦ regResidualVec L H₀ α h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨tendsto_regResidualVec_of_isFiniteApproxSolvable L H₀ hker,
    isFiniteApproxSolvable_of_tendsto_regResidualVec L H₀ hker⟩

/-- Theorem 1 (`COAT_2026.tex:155-270`, under strict positivity of $\Gamma = L L^*$):
$L u = h$ is finite-approximately solvable with respect to the finite-dimensional subspace $H_0$
if and only if $\lim_{\alpha \to 0^+} \alpha (\alpha(I - \pi) + \Gamma)^{-1} h = 0$. -/
theorem isFiniteApproxSolvable_iff_tendsto_regResidualVec_of_isStrictlyPositive
    (L : U →L[𝕜] H) (H₀ : Submodule 𝕜 H)
    [H₀.HasOrthogonalProjection] [FiniteDimensional 𝕜 H₀]
    (hpos : IsStrictlyPositive (gramOperator L)) (h : H) :
    IsFiniteApproxSolvable L H₀ h ↔
      Tendsto (fun α ↦ regResidualVec L H₀ α h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  isFiniteApproxSolvable_iff_tendsto_regResidualVec L H₀
    (ker_gramOperator_inf_eq_bot_of_isStrictlyPositive hpos H₀) h

end Theorem1

end

end Papers.arxiv_2604_22279
