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
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Galerkin Approximations for Finite-Approximate Solvability

This module formalizes Section 3 (Galerkin Approximations) and Example 4 of Nazim I. Mahmudov,
*Finite-Approximate Solvability of Linear Operator Equations* (`arXiv:2604.22279`).

## Main declarations

- `Papers.arxiv_2604_22279.tendsto_starProjection_of_monotone_iSup_closure`: strong convergence
  $\pi_n x \to \pi x$ of orthogonal projections onto an increasing sequence of subspaces whose
  union is dense in $H_0$.
- `Papers.arxiv_2604_22279.galerkinResolventVec` and `galerkinControlVec`: the finite-level
  regularized elements $z_{\alpha, n} = (\alpha(I - \pi_n) + \Gamma)^{-1} h$ and
  $u_{\alpha, n} = L^* z_{\alpha, n}$.
- `Papers.arxiv_2604_22279.apply_galerkinControlVec_eq` and `starProjection_galerkinControlVec`:
  the identities $L u_{\alpha, n} = h - (I - \pi_n)(\alpha z_{\alpha, n})$ and
  $\pi_n(L u_{\alpha, n}) = \pi_n h$.
- `Papers.arxiv_2604_22279.tendsto_galerkinControlVec_fixed_level` and
  `exists_diagonal_galerkinControlVec`: convergence
  $\lim_{\alpha \to 0^+} \|L u_{\alpha, n} - h\| = 0$ at each Galerkin level and existence of a
  diagonal sequence $(\alpha_n, n)$ achieving both $L u_{\alpha_n, n} \to h$ and
  $\pi_n(L u_{\alpha_n, n}) \to \pi h$.
- `Papers.arxiv_2604_22279.L2UnitInterval`, `trigBasisElem`, `galerkinTrigSubspace`,
  `galerkinTrigLimitSubspace`, and `example4_galerkin_convergence`: Example 4 on $L^2(0, 1)$.

## Source correspondence

- Strong projection convergence (`COAT_2026.tex:344-352`):
  `tendsto_starProjection_of_monotone_iSup_closure`.
- Galerkin regularized vectors and identities (`COAT_2026.tex:354-364`):
  `galerkinResolventVec`, `galerkinControlVec`, `isUnit_regOperator_galerkin`,
  `apply_galerkinControlVec_eq`, `starProjection_galerkinControlVec`.
- Fixed-level and diagonal convergence (`COAT_2026.tex:366-372`):
  `tendsto_starProjection_galerkinControlVec`, `tendsto_galerkinControlVec_fixed_level`,
  `exists_diagonal_galerkinControlVec`.
- Trigonometric Galerkin approximation (`COAT_2026.tex:378-382`, Example 4):
  `L2UnitInterval`, `trigBasisElem`, `galerkinTrigSubspace`, `galerkinTrigLimitSubspace`,
  `example4_galerkin_convergence`.
-/

namespace Papers.arxiv_2604_22279

public section

section StrongProjection

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Strong convergence of orthogonal projections (`COAT_2026.tex:344-352`): if
$\{H_n\}_{n \in \mathbb{N}}$ is a monotone sequence of subspaces of $H$ with orthogonal
projections and $\overline{\bigcup_{n \in \mathbb{N}} H_n} = H_0$, then $\pi_n x \to \pi x$ in $H$
for every $x \in H$. -/
theorem tendsto_starProjection_of_monotone_iSup_closure
    (Hₙ : ℕ → Submodule 𝕜 H) [∀ n, (Hₙ n).HasOrthogonalProjection]
    (hmono : Monotone Hₙ) {H₀ : Submodule 𝕜 H} [H₀.HasOrthogonalProjection]
    (hclosure : (⨆ n, Hₙ n).topologicalClosure = H₀) (x : H) :
    Filter.Tendsto (fun n ↦ (Hₙ n).starProjection x) Filter.atTop
      (nhds (H₀.starProjection x)) := by
  have hle : ∀ n, Hₙ n ≤ H₀ := fun n ↦
    (le_iSup Hₙ n).trans ((Submodule.le_topologicalClosure _).trans_eq hclosure)
  have hy_mem : H₀.starProjection x ∈ closure ((⨆ n, Hₙ n : Submodule 𝕜 H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    change H₀.starProjection x ∈ (⨆ n, Hₙ n).topologicalClosure
    rw [hclosure]
    exact H₀.starProjection_apply_mem x
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.mem_closure_iff.mp hy_mem ε hε with ⟨v, hv_sup, hv_dist⟩
  have hv_mem : v ∈ ⨆ n, Hₙ n := hv_sup
  rcases (Submodule.mem_iSup_of_directed Hₙ hmono.directed_le).mp hv_mem with ⟨N, hvN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hproj_eq : (Hₙ n).starProjection x = (Hₙ n).starProjection (H₀.starProjection x) := by
    have hcomp := (Hₙ n).starProjection_comp_starProjection_of_le (hle n)
    exact (DFunLike.congr_fun hcomp x).symm
  have hmin : ‖H₀.starProjection x - (Hₙ n).starProjection (H₀.starProjection x)‖ ≤
      ‖H₀.starProjection x - v‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      (⟨v, hmono hn hvN⟩ : Hₙ n)
  calc
    dist ((Hₙ n).starProjection x) (H₀.starProjection x)
        = ‖(Hₙ n).starProjection x - H₀.starProjection x‖ := dist_eq_norm _ _
    _ = ‖H₀.starProjection x - (Hₙ n).starProjection (H₀.starProjection x)‖ := by
        rw [hproj_eq, norm_sub_rev]
    _ ≤ ‖H₀.starProjection x - v‖ := hmin
    _ < ε := by simpa [dist_eq_norm] using hv_dist

end StrongProjection

section GalerkinApproximation

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [CompleteSpace U]

/-- Lower bound on $\|L^* x_0\|$ for $x_0$ in a finite-dimensional subspace $K$ disjoint from
$\ker \Gamma$. -/
private lemma exists_pos_mul_norm_le_adjoint_on_subspace (L : U →L[𝕜] H)
    (K : Submodule 𝕜 H) [FiniteDimensional 𝕜 K]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ K = ⊥) :
    ∃ m : ℝ, 0 < m ∧ ∀ x₀ : K, m * ‖x₀‖ ≤ ‖L.adjoint (x₀ : H)‖ := by
  by_cases hnt : Nontrivial K
  · have hcompact : IsCompact (Metric.sphere (0 : K) 1) :=
      isCompact_sphere (0 : K) 1
    have hne : (Metric.sphere (0 : K) 1).Nonempty := by
      rcases exists_ne (0 : K) with ⟨y, hy⟩
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      refine ⟨(‖y‖⁻¹ : 𝕜) • y, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_coe_norm,
        inv_mul_cancel₀ hny.ne']
    have hcont : Continuous (fun x₀ : K ↦ ‖L.adjoint (x₀ : H)‖) := by
      fun_prop
    rcases hcompact.exists_isMinOn hne hcont.continuousOn with ⟨w, hw_mem, hw_min⟩
    have hw_norm : ‖w‖ = 1 := by simpa using hw_mem
    have hw_pos : 0 < ‖L.adjoint (w : H)‖ := by
      rw [norm_pos_iff]
      intro hadj0
      have hmem_ker : (w : H) ∈ LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) :=
        (mem_ker_gramOperator_iff L (w : H)).mpr hadj0
      have hmem_bot : (w : H) ∈ (⊥ : Submodule 𝕜 H) := by
        rw [← hker]
        exact ⟨hmem_ker, w.2⟩
      rw [Submodule.mem_bot] at hmem_bot
      have hw0 : w = 0 := Subtype.ext hmem_bot
      simp [hw0] at hw_norm
    refine ⟨‖L.adjoint (w : H)‖, hw_pos, fun x₀ ↦ ?_⟩
    by_cases hx₀ : x₀ = 0
    · simp [hx₀]
    · have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      let u : K := (‖x₀‖⁻¹ : 𝕜) • x₀
      have hu_mem : u ∈ Metric.sphere (0 : K) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_coe_norm,
          inv_mul_cancel₀ hnx.ne']
      have hmin_u : ‖L.adjoint (w : H)‖ ≤ ‖L.adjoint (u : H)‖ := hw_min hu_mem
      have hadj_u : ‖L.adjoint (u : H)‖ = ‖x₀‖⁻¹ * ‖L.adjoint (x₀ : H)‖ := by
        have hcoe : (u : H) = (‖x₀‖⁻¹ : 𝕜) • (x₀ : H) := rfl
        rw [hcoe, map_smul, norm_smul, norm_inv, RCLike.norm_coe_norm]
      rw [hadj_u] at hmin_u
      calc
        ‖L.adjoint (w : H)‖ * ‖x₀‖ ≤ (‖x₀‖⁻¹ * ‖L.adjoint (x₀ : H)‖) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right hmin_u hnx.le
        _ = ‖L.adjoint (x₀ : H)‖ := by
          rw [mul_comm ‖x₀‖⁻¹ _, mul_assoc, inv_mul_cancel₀ hnx.ne', mul_one]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun x₀ ↦ ?_⟩
    have hx₀ : x₀ = 0 := Subsingleton.elim x₀ 0
    simp [hx₀]

/-- Coercivity and invertibility of $T_\alpha = \alpha(I - \pi_K) + \Gamma$ on a Hilbert space
when $K$ is finite-dimensional, $\ker \Gamma \cap K = \{0\}$, and $\alpha > 0$. -/
private lemma isUnit_regOperator_of_finiteDimensional (L : U →L[𝕜] H)
    (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] [FiniteDimensional 𝕜 K]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ K = ⊥)
    {α : ℝ} (hα : 0 < α) :
    IsUnit (regOperator L K α) := by
  rcases exists_pos_mul_norm_le_adjoint_on_subspace L K hker with ⟨m, hm_pos, hm⟩
  set δ : ℝ := min (1 / 2) (α / (4 * (‖L.adjoint‖ ^ 2 + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    positivity
  have hδ_half : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hδ_adj : 2 * δ * ‖L.adjoint‖ ^ 2 ≤ α / 2 := by
    have h1 : δ ≤ α / (4 * (‖L.adjoint‖ ^ 2 + 1)) := min_le_right _ _
    have hpos : 0 < 4 * (‖L.adjoint‖ ^ 2 + 1) := by positivity
    have h2 : δ * (4 * (‖L.adjoint‖ ^ 2 + 1)) ≤ α := (le_div_iff₀ hpos).mp h1
    nlinarith [sq_nonneg ‖L.adjoint‖]
  set c_val : ℝ := min (δ * m ^ 2) (α / 2)
  have hc_pos : 0 < c_val := lt_min (by positivity) (by positivity)
  let c : NNReal := ⟨c_val, hc_pos.le⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (regOperator L K α)
    (show (0 : NNReal) < c from hc_pos) ?_
  intro x
  let x₀ : K := K.orthogonalProjectionOnto x
  have hx₀_val : (x₀ : H) = K.starProjection x := K.coe_orthogonalProjectionOnto_apply x
  set x_perp : H := x - K.starProjection x
  have hpyth : ‖x‖ ^ 2 = ‖x₀‖ ^ 2 + ‖x_perp‖ ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖Kᗮ.starProjection x‖ ^ 2 :=
      Submodule.norm_sq_eq_add_norm_sq_starProjection x K
    have h2 : ‖x₀‖ = ‖K.starProjection x‖ := by
      rw [← hx₀_val]
      rfl
    have h3 : ‖Kᗮ.starProjection x‖ = ‖x_perp‖ := by
      rw [Submodule.starProjection_orthogonal_val]
    rw [h1, h2, h3]
  have hadj_split : L.adjoint (x₀ : H) = L.adjoint x - L.adjoint x_perp := by
    rw [hx₀_val, ← map_sub]
    congr 1
    simp [x_perp]
  have hnorm_adj₀ : m * ‖x₀‖ ≤ ‖L.adjoint x‖ + ‖L.adjoint‖ * ‖x_perp‖ := by
    calc
      m * ‖x₀‖ ≤ ‖L.adjoint (x₀ : H)‖ := hm x₀
      _ = ‖L.adjoint x - L.adjoint x_perp‖ := by rw [hadj_split]
      _ ≤ ‖L.adjoint x‖ + ‖L.adjoint x_perp‖ := norm_sub_le _ _
      _ ≤ ‖L.adjoint x‖ + ‖L.adjoint‖ * ‖x_perp‖ := by
          gcongr
          exact L.adjoint.le_opNorm x_perp
  have hsq₁ : m ^ 2 * ‖x₀‖ ^ 2 ≤ 2 * ‖L.adjoint x‖ ^ 2 + 2 * ‖L.adjoint‖ ^ 2 * ‖x_perp‖ ^ 2 := by
    have hnonneg : 0 ≤ m * ‖x₀‖ := by positivity
    have hsq0 : (m * ‖x₀‖) ^ 2 ≤ (‖L.adjoint x‖ + ‖L.adjoint‖ * ‖x_perp‖) ^ 2 :=
      pow_le_pow_left₀ hnonneg hnorm_adj₀ 2
    have hsq2 : (‖L.adjoint x‖ + ‖L.adjoint‖ * ‖x_perp‖) ^ 2 ≤
        2 * ‖L.adjoint x‖ ^ 2 + 2 * (‖L.adjoint‖ * ‖x_perp‖) ^ 2 := by
      nlinarith [sq_nonneg (‖L.adjoint x‖ - ‖L.adjoint‖ * ‖x_perp‖)]
    nlinarith
  have hsq₂ : δ * m ^ 2 * ‖x₀‖ ^ 2 ≤ ‖L.adjoint x‖ ^ 2 + (α / 2) * ‖x_perp‖ ^ 2 := by
    have hmul : δ * (m ^ 2 * ‖x₀‖ ^ 2) ≤
        δ * (2 * ‖L.adjoint x‖ ^ 2 + 2 * ‖L.adjoint‖ ^ 2 * ‖x_perp‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq₁ hδ_pos.le
    nlinarith [sq_nonneg ‖L.adjoint x‖, sq_nonneg ‖x_perp‖]
  have hcoerc : c_val * ‖x‖ ^ 2 ≤ α * ‖x_perp‖ ^ 2 + ‖L.adjoint x‖ ^ 2 := by
    have hc1 : c_val ≤ δ * m ^ 2 := min_le_left _ _
    have hc2 : c_val ≤ α / 2 := min_le_right _ _
    have hx₀_sq : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg _
    have hxp_sq : 0 ≤ ‖x_perp‖ ^ 2 := sq_nonneg _
    calc
      c_val * ‖x‖ ^ 2 = c_val * ‖x₀‖ ^ 2 + c_val * ‖x_perp‖ ^ 2 := by rw [hpyth]; ring
      _ ≤ (δ * m ^ 2) * ‖x₀‖ ^ 2 + (α / 2) * ‖x_perp‖ ^ 2 := by gcongr
      _ ≤ ‖L.adjoint x‖ ^ 2 + (α / 2) * ‖x_perp‖ ^ 2 + (α / 2) * ‖x_perp‖ ^ 2 := by linarith
      _ = α * ‖x_perp‖ ^ 2 + ‖L.adjoint x‖ ^ 2 := by ring
  have hre : RCLike.re (inner 𝕜 (regOperator L K α x) x) =
      α * ‖x_perp‖ ^ 2 + ‖L.adjoint x‖ ^ 2 := by
    rw [inner_regOperator_self]
    simp [x_perp, map_add, RCLike.mul_re]
  calc
    ‖x‖ ^ 2 * (c : ℝ) = c_val * ‖x‖ ^ 2 := mul_comm (‖x‖ ^ 2) c_val
    _ ≤ α * ‖x_perp‖ ^ 2 + ‖L.adjoint x‖ ^ 2 := hcoerc
    _ = RCLike.re (inner 𝕜 (regOperator L K α x) x) := hre.symm
    _ ≤ ‖inner 𝕜 (regOperator L K α x) x‖ := RCLike.re_le_norm _

omit [CompleteSpace H] in
private lemma isInvertible_of_isUnit {f : H →L[𝕜] H} (hu : IsUnit f) : f.IsInvertible := by
  rcases hu with ⟨u, rfl⟩
  exact ContinuousLinearMap.IsInvertible.of_inverse u.mul_inv u.inv_mul

/-- The finite-level Galerkin resolvent vector
$z_{\alpha, n} = (\alpha(I - \pi_n) + \Gamma)^{-1} h$ (`COAT_2026.tex:356`). -/
@[expose] noncomputable def galerkinResolventVec (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] (α : ℝ) (n : ℕ) (h : H) : H :=
  regResolventVec L (Hₙ n) α h

/-- Definition lemma for `galerkinResolventVec`. -/
theorem galerkinResolventVec_def (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] (α : ℝ) (n : ℕ) (h : H) :
    galerkinResolventVec L Hₙ α n h = regResolventVec L (Hₙ n) α h := rfl

/-- Evaluation of `galerkinResolventVec`. -/
@[simp]
theorem galerkinResolventVec_apply (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] (α : ℝ) (n : ℕ) (h : H) :
    galerkinResolventVec L Hₙ α n h = (regOperator L (Hₙ n) α).inverse h := rfl

/-- The finite-level Galerkin control vector
$u_{\alpha, n} = L^* z_{\alpha, n}$ (`COAT_2026.tex:357`). -/
@[expose] noncomputable def galerkinControlVec (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] (α : ℝ) (n : ℕ) (h : H) : U :=
  regControlVec L (Hₙ n) α h

/-- Definition lemma for `galerkinControlVec`. -/
theorem galerkinControlVec_def (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] (α : ℝ) (n : ℕ) (h : H) :
    galerkinControlVec L Hₙ α n h = regControlVec L (Hₙ n) α h := rfl

/-- Evaluation of `galerkinControlVec`. -/
@[simp]
theorem galerkinControlVec_apply (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] (α : ℝ) (n : ℕ) (h : H) :
    galerkinControlVec L Hₙ α n h = L.adjoint (galerkinResolventVec L Hₙ α n h) := rfl

/-- Invertibility of $T_{\alpha, n} = \alpha(I - \pi_n) + \Gamma$ at every finite-dimensional
Galerkin level $H_n \le H_0$ when $\ker \Gamma \cap H_0 = \{0\}$ and $\alpha > 0$. -/
theorem isUnit_regOperator_galerkin (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] {H₀ : Submodule 𝕜 H}
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    (n : ℕ) [FiniteDimensional 𝕜 (Hₙ n)] (hle : Hₙ n ≤ H₀)
    {α : ℝ} (hα : 0 < α) :
    IsUnit (regOperator L (Hₙ n) α) := by
  have hker_n : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ Hₙ n = ⊥ :=
    le_antisymm ((inf_le_inf_left _ hle).trans hker.le) bot_le
  exact isUnit_regOperator_of_finiteDimensional L (Hₙ n) hker_n hα

/-- Fundamental identity $L u_{\alpha, n} = h - (I - \pi_n)(\alpha z_{\alpha, n})$ at Galerkin
level $n$ (`COAT_2026.tex:362`). -/
theorem apply_galerkinControlVec_eq (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] {H₀ : Submodule 𝕜 H}
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    (n : ℕ) [FiniteDimensional 𝕜 (Hₙ n)] (hle : Hₙ n ≤ H₀)
    {α : ℝ} (hα : 0 < α) (h : H) :
    L (galerkinControlVec L Hₙ α n h) =
      h - ((α : 𝕜) • galerkinResolventVec L Hₙ α n h -
        (Hₙ n).starProjection ((α : 𝕜) • galerkinResolventVec L Hₙ α n h)) := by
  have hu : IsUnit (regOperator L (Hₙ n) α) :=
    isUnit_regOperator_galerkin L Hₙ hker n hle hα
  have hinv : regOperator L (Hₙ n) α (galerkinResolventVec L Hₙ α n h) = h := by
    rw [galerkinResolventVec_apply]
    exact (isInvertible_of_isUnit hu).self_apply_inverse h
  rw [regOperator_apply] at hinv
  have hsmul : (α : 𝕜) • (galerkinResolventVec L Hₙ α n h -
      (Hₙ n).starProjection (galerkinResolventVec L Hₙ α n h)) =
      (α : 𝕜) • galerkinResolventVec L Hₙ α n h -
        (Hₙ n).starProjection ((α : 𝕜) • galerkinResolventVec L Hₙ α n h) := by
    rw [smul_sub, map_smul]
  calc
    L (galerkinControlVec L Hₙ α n h)
        = L (L.adjoint (galerkinResolventVec L Hₙ α n h)) := rfl
    _ = ((α : 𝕜) • (galerkinResolventVec L Hₙ α n h -
          (Hₙ n).starProjection (galerkinResolventVec L Hₙ α n h)) +
          L (L.adjoint (galerkinResolventVec L Hₙ α n h))) -
          (α : 𝕜) • (galerkinResolventVec L Hₙ α n h -
            (Hₙ n).starProjection (galerkinResolventVec L Hₙ α n h)) := by abel
    _ = h - ((α : 𝕜) • galerkinResolventVec L Hₙ α n h -
          (Hₙ n).starProjection ((α : 𝕜) • galerkinResolventVec L Hₙ α n h)) := by
        rw [hinv, hsmul]

/-- Exact finite-dimensional constraint satisfaction $\pi_n(L u_{\alpha, n}) = \pi_n h$ for all
$\alpha > 0$ (`COAT_2026.tex:363`). -/
theorem starProjection_galerkinControlVec (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] {H₀ : Submodule 𝕜 H}
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    (n : ℕ) [FiniteDimensional 𝕜 (Hₙ n)] (hle : Hₙ n ≤ H₀)
    {α : ℝ} (hα : 0 < α) (h : H) :
    (Hₙ n).starProjection (L (galerkinControlVec L Hₙ α n h)) = (Hₙ n).starProjection h := by
  rw [apply_galerkinControlVec_eq L Hₙ hker n hle hα h, map_sub, map_sub]
  have hidem : (Hₙ n).starProjection
      ((Hₙ n).starProjection ((α : 𝕜) • galerkinResolventVec L Hₙ α n h)) =
      (Hₙ n).starProjection ((α : 𝕜) • galerkinResolventVec L Hₙ α n h) :=
    DFunLike.congr_fun (Hₙ n).isIdempotentElem_starProjection _
  rw [hidem, sub_self, sub_zero]

/-- Strong convergence $\pi_n(L u_{\alpha_n, n}) \to \pi h$ along any sequence $\alpha_n > 0$
(`COAT_2026.tex:371`). -/
theorem tendsto_starProjection_galerkinControlVec (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] [∀ n, FiniteDimensional 𝕜 (Hₙ n)]
    (hmono : Monotone Hₙ) {H₀ : Submodule 𝕜 H} [H₀.HasOrthogonalProjection]
    (hclosure : (⨆ n, Hₙ n).topologicalClosure = H₀)
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    (α : ℕ → ℝ) (hα : ∀ n, 0 < α n) (h : H) :
    Filter.Tendsto (fun n ↦ (Hₙ n).starProjection (L (galerkinControlVec L Hₙ (α n) n h)))
      Filter.atTop (nhds (H₀.starProjection h)) := by
  have hle : ∀ n, Hₙ n ≤ H₀ := fun n ↦
    (le_iSup Hₙ n).trans ((Submodule.le_topologicalClosure _).trans_eq hclosure)
  have heq : (fun n ↦ (Hₙ n).starProjection (L (galerkinControlVec L Hₙ (α n) n h))) =
      (fun n ↦ (Hₙ n).starProjection h) :=
    funext fun n ↦ starProjection_galerkinControlVec L Hₙ hker n (hle n) (hα n) h
  rw [heq]
  exact tendsto_starProjection_of_monotone_iSup_closure Hₙ hmono hclosure h

/-- Fixed-level Tikhonov convergence: at any finite-dimensional Galerkin level $H_n \le H_0$,
$\lim_{\alpha \to 0^+} L u_{\alpha, n} = h$ whenever $L u = h$ is finite-approximately solvable
with respect to $H_0$ (`COAT_2026.tex:366, 370`). -/
theorem tendsto_galerkinControlVec_fixed_level (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] {H₀ : Submodule 𝕜 H} [H₀.HasOrthogonalProjection]
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    (n : ℕ) [FiniteDimensional 𝕜 (Hₙ n)] (hle : Hₙ n ≤ H₀)
    {h : H} (hsol : IsFiniteApproxSolvable L H₀ h) :
    Filter.Tendsto (fun α ↦ L (galerkinControlVec L Hₙ α n h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds h) := by
  have hsol_n : IsFiniteApproxSolvable L (Hₙ n) h := hsol.mono hle
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases hsol_n (ε / 2) (half_pos hε) with ⟨w, hw_norm, hw_proj⟩
  set δ : ℝ := (3 / 4 * ε ^ 2) / (‖w‖ ^ 2 + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {α} hα_pos hdist ↦ ?_⟩
  have hα : 0 < α := hα_pos
  have hα_lt : α < δ := by
    simpa [Real.dist_eq, abs_of_pos hα] using hdist
  set z : H := galerkinResolventVec L Hₙ α n h
  set u : U := galerkinControlVec L Hₙ α n h
  set z_perp : H := z - (Hₙ n).starProjection z
  have h_id : L u - h = -((α : 𝕜) • z_perp) := by
    rw [apply_galerkinControlVec_eq L Hₙ hker n hle hα h]
    simp [z, z_perp, smul_sub]
  have herr_norm : ‖L u - h‖ = α * ‖z_perp‖ := by
    rw [h_id, norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
  have hreg : regOperator L (Hₙ n) α z = h := by
    have hu := isUnit_regOperator_galerkin L Hₙ hker n hle hα
    exact (isInvertible_of_isUnit hu).self_apply_inverse h
  have hinner_lhs : RCLike.re (inner 𝕜 h z) = α * ‖z_perp‖ ^ 2 + ‖u‖ ^ 2 := by
    have h1 : inner 𝕜 h z = inner 𝕜 (regOperator L (Hₙ n) α z) z := by rw [hreg]
    rw [h1, inner_regOperator_self]
    simp [z, u, z_perp, map_add, RCLike.mul_re]
  have hw_orth : inner 𝕜 (h - L w) ((Hₙ n).starProjection z) = 0 := by
    have hp : (Hₙ n).starProjection (h - L w) = 0 := by
      have hneg : h - L w = -(L w - h) := (neg_sub _ _).symm
      rw [hneg, map_neg, hw_proj, neg_zero]
    have hmem_orth : h - L w ∈ (Hₙ n)ᗮ := by
      rw [← Submodule.ker_starProjection]
      exact hp
    exact Submodule.inner_left_of_mem_orthogonal ((Hₙ n).starProjection_apply_mem z) hmem_orth
  have hinner_split : inner 𝕜 h z =
      inner 𝕜 (h - L w) z_perp + inner 𝕜 w u := by
    have hsplit : h = (h - L w) + L w := (sub_add_cancel h (L w)).symm
    have hz_split : z = z_perp + (Hₙ n).starProjection z := (sub_add_cancel z _).symm
    calc
      inner 𝕜 h z = inner 𝕜 ((h - L w) + L w) z := by nth_rw 1 [hsplit]
      _ = inner 𝕜 (h - L w) z + inner 𝕜 (L w) z := inner_add_left _ _ _
      _ = inner 𝕜 (h - L w) (z_perp + (Hₙ n).starProjection z) +
            inner 𝕜 w (L.adjoint z) := by
          nth_rw 1 [hz_split]
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = inner 𝕜 (h - L w) z_perp + inner 𝕜 (h - L w) ((Hₙ n).starProjection z) +
            inner 𝕜 w u := by
          rw [inner_add_right]
          rfl
      _ = inner 𝕜 (h - L w) z_perp + inner 𝕜 w u := by rw [hw_orth, add_zero]
  have hinner_bound : α * ‖z_perp‖ ^ 2 + ‖u‖ ^ 2 ≤
      ‖h - L w‖ * ‖z_perp‖ + ‖w‖ * ‖u‖ := by
    have hre_le : RCLike.re (inner 𝕜 h z) ≤
        ‖inner 𝕜 (h - L w) z_perp‖ + ‖inner 𝕜 w u‖ := by
      rw [hinner_split, map_add]
      exact add_le_add (RCLike.re_le_norm _) (RCLike.re_le_norm _)
    rw [hinner_lhs] at hre_le
    calc
      α * ‖z_perp‖ ^ 2 + ‖u‖ ^ 2 ≤ ‖inner 𝕜 (h - L w) z_perp‖ + ‖inner 𝕜 w u‖ := hre_le
      _ ≤ ‖h - L w‖ * ‖z_perp‖ + ‖w‖ * ‖u‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
  have hmul_α : (α * ‖z_perp‖) ^ 2 + α * ‖u‖ ^ 2 ≤
      ‖h - L w‖ * (α * ‖z_perp‖) + α * ‖w‖ * ‖u‖ := by
    have h := mul_le_mul_of_nonneg_left hinner_bound hα.le
    nlinarith
  have hamgm1 : ‖h - L w‖ * (α * ‖z_perp‖) ≤
      (1 / 2) * ‖h - L w‖ ^ 2 + (1 / 2) * (α * ‖z_perp‖) ^ 2 := by
    nlinarith [sq_nonneg (‖h - L w‖ - α * ‖z_perp‖)]
  have hamgm2 : α * ‖w‖ * ‖u‖ ≤ (α / 2) * ‖w‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 := by
    have hnonneg : 0 ≤ α * (‖w‖ - ‖u‖) ^ 2 := by positivity
    nlinarith
  have herr_sq : (α * ‖z_perp‖) ^ 2 ≤ ‖h - L w‖ ^ 2 + α * ‖w‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u‖]
  have hhw_norm : ‖h - L w‖ < ε / 2 := by rwa [norm_sub_rev]
  have hhw_sq : ‖h - L w‖ ^ 2 < (ε / 2) ^ 2 :=
    pow_lt_pow_left₀ hhw_norm (norm_nonneg _) (by norm_num)
  have hα_w : α * ‖w‖ ^ 2 ≤ 3 / 4 * ε ^ 2 := by
    have h1 : α * (‖w‖ ^ 2 + 1) ≤ 3 / 4 * ε ^ 2 := by
      have hpos : 0 < ‖w‖ ^ 2 + 1 := by positivity
      exact (le_div_iff₀ hpos).mp hα_lt.le
    nlinarith [sq_nonneg ‖w‖]
  have hlt_sq : (α * ‖z_perp‖) ^ 2 < ε ^ 2 := by
    nlinarith
  rw [dist_eq_norm, herr_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq

/-- Existence of a diagonal sequence $(\alpha_n, n)$ with $\alpha_n \to 0^+$ such that both
$L u_{\alpha_n, n} \to h$ and $\pi_n(L u_{\alpha_n, n}) \to \pi h$ (`COAT_2026.tex:368-371`). -/
theorem exists_diagonal_galerkinControlVec (L : U →L[𝕜] H) (Hₙ : ℕ → Submodule 𝕜 H)
    [∀ n, (Hₙ n).HasOrthogonalProjection] [∀ n, FiniteDimensional 𝕜 (Hₙ n)]
    (hmono : Monotone Hₙ) {H₀ : Submodule 𝕜 H} [H₀.HasOrthogonalProjection]
    (hclosure : (⨆ n, Hₙ n).topologicalClosure = H₀)
    (hker : LinearMap.ker (gramOperator L : H →ₗ[𝕜] H) ⊓ H₀ = ⊥)
    {h : H} (hsol : IsFiniteApproxSolvable L H₀ h) :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ L (galerkinControlVec L Hₙ (α n) n h))
        Filter.atTop (nhds h) ∧
      Filter.Tendsto (fun n ↦ (Hₙ n).starProjection (L (galerkinControlVec L Hₙ (α n) n h)))
        Filter.atTop (nhds (H₀.starProjection h)) := by
  have hle : ∀ n, Hₙ n ≤ H₀ := fun n ↦
    (le_iSup Hₙ n).trans ((Submodule.le_topologicalClosure _).trans_eq hclosure)
  have hex : ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧ a < 1 / ((n : ℝ) + 1) ∧
      ‖L (galerkinControlVec L Hₙ a n h) - h‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have ht := tendsto_galerkinControlVec_fixed_level L Hₙ hker n (hle n) hsol
    have hev1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a ∈ Set.Ioi (0 : ℝ) :=
      eventually_mem_nhdsWithin
    have hev2 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < 1 / ((n : ℝ) + 1) :=
      nhdsWithin_le_nhds (eventually_lt_nhds hε)
    have hev3 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖L (galerkinControlVec L Hₙ a n h) - h‖ < 1 / ((n : ℝ) + 1) := by
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp ht (1 / ((n : ℝ) + 1)) hε)
    exact ((hev1.and (hev2.and hev3)).exists)
  choose α hα_pos hα_lt hα_err using hex
  have hα_tendsto : Filter.Tendsto α Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ (hα_pos n).le) (fun n ↦ (hα_lt n).le)
  have hL_tendsto : Filter.Tendsto (fun n ↦ L (galerkinControlVec L Hₙ (α n) n h))
      Filter.atTop (nhds h) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hα_err n).le)
  exact ⟨α, hα_pos, hα_tendsto, hL_tendsto,
    tendsto_starProjection_galerkinControlVec L Hₙ hmono hclosure hker α hα_pos h⟩

end GalerkinApproximation

section Example4

/-- The real Hilbert space $L^2(0, 1)$ (`COAT_2026.tex:379`). -/
abbrev L2UnitInterval : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Raw trigonometric basis function on $(0, 1)$: $1$ for $k = 0$ and $\sin(2\pi k x)$ for
$k \ge 1$. -/
private noncomputable def trigRawFun (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else Real.sin (2 * Real.pi * (k : ℝ) * x)

private lemma continuous_trigRawFun (k : ℕ) : Continuous (trigRawFun k) := by
  unfold trigRawFun
  split_ifs <;> fun_prop

private lemma norm_trigRawFun_le_one (k : ℕ) (x : ℝ) : ‖trigRawFun k x‖ ≤ 1 := by
  unfold trigRawFun
  split_ifs
  · norm_num
  · rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

private lemma memLp_trigRawFun (k : ℕ) :
    MeasureTheory.MemLp (trigRawFun k) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact MeasureTheory.MemLp.of_bound (continuous_trigRawFun k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_trigRawFun_le_one k))

/-- The $k$-th trigonometric basis element in $L^2(0, 1)$, representing $1$ for $k = 0$ and
$\sin(2\pi k x)$ for $k \ge 1$ (`COAT_2026.tex:379`). -/
noncomputable def trigBasisElem (k : ℕ) : L2UnitInterval :=
  (memLp_trigRawFun k).toLp (trigRawFun k)

/-- The finite-dimensional trigonometric Galerkin subspace
$H_n = \mathrm{span}\{1, \sin(2\pi x), \dots, \sin(2\pi n x)\} \subset L^2(0, 1)$
(`COAT_2026.tex:379`). -/
@[expose] noncomputable def galerkinTrigSubspace (n : ℕ) : Submodule ℝ L2UnitInterval :=
  Submodule.span ℝ (trigBasisElem '' Set.Iic n)

/-- Definition lemma for `galerkinTrigSubspace`. -/
theorem galerkinTrigSubspace_def (n : ℕ) :
    galerkinTrigSubspace n = Submodule.span ℝ (trigBasisElem '' Set.Iic n) := rfl

/-- Every `galerkinTrigSubspace n` is finite-dimensional. -/
instance instFiniteDimensionalGalerkinTrigSubspace (n : ℕ) :
    FiniteDimensional ℝ (galerkinTrigSubspace n) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image trigBasisElem)

/-- The closed limit subspace $\overline{\bigcup_{n \in \mathbb{N}} H_n} \subseteq L^2(0, 1)$
(`COAT_2026.tex:379`). -/
@[expose] noncomputable def galerkinTrigLimitSubspace : Submodule ℝ L2UnitInterval :=
  (⨆ n, galerkinTrigSubspace n).topologicalClosure

/-- Definition lemma for `galerkinTrigLimitSubspace`. -/
theorem galerkinTrigLimitSubspace_def :
    galerkinTrigLimitSubspace = (⨆ n, galerkinTrigSubspace n).topologicalClosure := rfl

/-- Orthogonal projection instance for the closed limit subspace `galerkinTrigLimitSubspace`. -/
instance instHasOrthogonalProjectionGalerkinTrigLimitSubspace :
    galerkinTrigLimitSubspace.HasOrthogonalProjection :=
  let _ : CompleteSpace galerkinTrigLimitSubspace :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace galerkinTrigLimitSubspace

/-- The trigonometric Galerkin subspaces form an increasing sequence. -/
theorem monotone_galerkinTrigSubspace : Monotone galerkinTrigSubspace := fun _ _ hmn ↦
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))

/-- Closure identity for the union of `galerkinTrigSubspace`. -/
theorem iSup_closure_galerkinTrigSubspace :
    (⨆ n, galerkinTrigSubspace n).topologicalClosure = galerkinTrigLimitSubspace := rfl

/-- Example 4 (`COAT_2026.tex:378-382`): trigonometric Galerkin approximation on $H = L^2(0, 1)$
with $H_n = \mathrm{span}\{1, \sin(2\pi x), \dots, \sin(2\pi n x)\}$ yields exact finite-level
constraints $\pi_n(L u_{\alpha, n}) = \pi_n h$ and diagonal convergence $L u_{\alpha_n, n} \to h$
and $\pi_n(L u_{\alpha_n, n}) \to \pi h$. -/
theorem example4_galerkin_convergence
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (L : U →L[ℝ] L2UnitInterval)
    (hker : LinearMap.ker (gramOperator L : L2UnitInterval →ₗ[ℝ] L2UnitInterval) ⊓
      galerkinTrigLimitSubspace = ⊥)
    {h : L2UnitInterval} (hsol : IsFiniteApproxSolvable L galerkinTrigLimitSubspace h) :
    (∀ (n : ℕ) {α : ℝ}, 0 < α →
      galerkinTrigSubspace n ≤ galerkinTrigLimitSubspace ∧
      IsUnit (regOperator L (galerkinTrigSubspace n) α) ∧
      (galerkinTrigSubspace n).starProjection
        (L (galerkinControlVec L galerkinTrigSubspace α n h)) =
        (galerkinTrigSubspace n).starProjection h) ∧
    (∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Filter.Tendsto α Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ L (galerkinControlVec L galerkinTrigSubspace (α n) n h))
        Filter.atTop (nhds h) ∧
      Filter.Tendsto
        (fun n ↦ (galerkinTrigSubspace n).starProjection
          (L (galerkinControlVec L galerkinTrigSubspace (α n) n h)))
        Filter.atTop (nhds (galerkinTrigLimitSubspace.starProjection h))) := by
  have hle : ∀ n, galerkinTrigSubspace n ≤ galerkinTrigLimitSubspace := fun n ↦
    le_iSup galerkinTrigSubspace n |>.trans (Submodule.le_topologicalClosure _)
  refine ⟨fun n {α} hα ↦ ⟨hle n, ?_, ?_⟩, ?_⟩
  · exact isUnit_regOperator_galerkin L galerkinTrigSubspace hker n (hle n) hα
  · exact starProjection_galerkinControlVec L galerkinTrigSubspace hker n (hle n) hα h
  · exact exists_diagonal_galerkinControlVec L galerkinTrigSubspace
      monotone_galerkinTrigSubspace iSup_closure_galerkinTrigSubspace hker hsol

end Example4

end

end Papers.arxiv_2604_22279
