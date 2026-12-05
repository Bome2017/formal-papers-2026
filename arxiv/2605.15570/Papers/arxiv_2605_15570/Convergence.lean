module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabenge Hamiss, Mohammed Alshahrani,
   Mujahid N. Syed, "Spectral conjugate gradient projection methods for large-scale monotone
   equations without Lipschitz continuity", arXiv:2605.15570, https://arxiv.org/abs/2605.15570v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15570.Preliminaries
public import Papers.arxiv_2605_15570.Methods

/-!
# Global Convergence Analysis of GMOPCGM and GCGPM

This module formalizes the global convergence analysis of the two derivative-free spectral
conjugate gradient projection algorithms (`GMOPCGM` and `GCGPM`) in Section 4 and the adaptive
relaxation preservation in Section 5 of Kabenge Hamiss, Mohammed Alshahrani, and Mujahid N. Syed,
*Spectral conjugate gradient projection methods for large-scale monotone equations without Lipschitz
continuity* (`arXiv:2605.15570v1`), under standard Lean axioms:

1. **Shared Fejér contraction, summability, and step-norm vanishing**: squared-distance Fejér
   contraction toward any constrained zero `xStar ∈ solutionSet Γ G` along `IsAlgProjSequence`,
   antitonicity and boundedness of `{‖x k - xStar‖ ^ 2}` and `{x k}`, summability and vanishing of
   the dissipation sequence, invariance of bounded adaptive relaxation sequences `γ_k ∈ (0, 2)`,
   and asymptotic vanishing `α k * ‖p k‖ → 0` for `GMOPCGM` and `GCGPM`.
2. **Armijo step-size lower bounds**: positive quadratic residual-to-direction lower bounds on
   `armijoStep` for Lipschitz monotone operators, specialized to `GMOPCGM` and `GCGPM`.
3. **GMOPCGM trust-region bound and counterexample**: upper and lower norm bounds
   `αMin * ‖G (x (k + 1))‖ ≤ ‖p (k + 1)‖ ≤ gmopTrustKappa L γ τ αMax * ‖G (x (k + 1))‖` when
   `x k ∈ Γ` and `0 ≤ ⟪s_k, y_k⟫_ℝ`, together with a concrete two-dimensional affine monotone
   Lipschitz counterexample showing that the upper bound can fail when `⟪s_0, y_0⟫_ℝ < 0`.
4. **Main global convergence theorems**: `Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0` for
   `GMOPCGM` without Lipschitz continuity (via Bolzano–Weierstrass subsequence extraction) and with
   Lipschitz continuity (via step-size lower bounds), as well as for `GCGPM` under Lipschitz
   continuity and `(1 + τ) / 2 < αMin`.

## Main declarations

- `fejer_contraction_of_isAlgProjSequence`, `antitone_norm_sub_sq_of_isAlgProjSequence`,
  `norm_sub_le_init_of_isAlgProjSequence`, `exists_bound_norm_of_isAlgProjSequence`,
  `summable_fejer_dissipation_of_isAlgProjSequence`,
  `tendsto_fejer_dissipation_zero_of_isAlgProjSequence`,
  `tendsto_step_mul_norm_of_bounded_gz`, `tendsto_step_mul_norm_of_bounded_dir`,
  `adaptiveGamma_mem_Icc`, `tendsto_step_mul_norm_of_adaptiveGamma`,
  `tendsto_step_mul_norm_gmop`, `tendsto_step_mul_norm_gcgpm`
- `armijoStep_lower_bound`, `stepSize_lower_bound_gmop_succ`, `stepSize_lower_bound_gmop`,
  `stepSize_lower_bound_gcgpm_succ`, `stepSize_lower_bound_gcgpm`
- `gmopTrustKappa`, `gmopTrustKappa_def`, `gmopTrustKappa_apply`, `trustRegion_gmopDir`,
  `trustRegion_gmopDir_succ`, `exists_trustRegion_gmopDir_counterexample`,
  `exists_unbounded_gmopDir_of_bounded_grad`
- `liminf_norm_gmop_eq_zero`, `liminf_norm_gmop_eq_zero_of_secant_nonneg`,
  `liminf_norm_gmop_eq_zero_of_lipschitz`,
  `liminf_norm_gmop_eq_zero_of_lipschitz_of_secant_nonneg`, `liminf_norm_gcgpm_eq_zero`

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.15570v1`):
- Section 4, Lemma 7 (`\label{lem:stepsizeGMOP}`, lines 394–411): `armijoStep_lower_bound`,
  `stepSize_lower_bound_gmop_succ`, `stepSize_lower_bound_gmop`.
- Section 4, Lemma 8 (`\label{lem:trustregionGMOP}`, lines 413–428): `gmopTrustKappa`,
  `trustRegion_gmopDir`, `trustRegion_gmopDir_succ`, `exists_trustRegion_gmopDir_counterexample`.
- Section 4, Lemma 9 (`\label{lem:limGMOP}`, `\label{eq:hyperplane_ineq}`–`\label{eq:descent_seq}`,
  lines 430–456) and Section 5 (line 556): `fejer_contraction_of_isAlgProjSequence`,
  `antitone_norm_sub_sq_of_isAlgProjSequence`, `norm_sub_le_init_of_isAlgProjSequence`,
  `exists_bound_norm_of_isAlgProjSequence`, `summable_fejer_dissipation_of_isAlgProjSequence`,
  `tendsto_fejer_dissipation_zero_of_isAlgProjSequence`, `tendsto_step_mul_norm_of_bounded_dir`,
  `adaptiveGamma_mem_Icc`, `tendsto_step_mul_norm_of_adaptiveGamma`, `tendsto_step_mul_norm_gmop`.
- Section 4, Theorem 1 (`\label{thm:convergenceGMOP}`, lines 458–472): `liminf_norm_gmop_eq_zero`,
  `liminf_norm_gmop_eq_zero_of_secant_nonneg`.
- Section 4, Theorem 2 (`\label{thm:convergenceGMOP_Lip}`, lines 476–485):
  `liminf_norm_gmop_eq_zero_of_lipschitz`, `liminf_norm_gmop_eq_zero_of_lipschitz_of_secant_nonneg`.
- Section 4, Lemma 10 (`\label{lem:stepsizeGCGPM}`, lines 489–497):
  `stepSize_lower_bound_gcgpm_succ`, `stepSize_lower_bound_gcgpm`.
- Section 4, Lemma 11 (`\label{lem:limGCGPM}`, lines 499–504): `tendsto_step_mul_norm_gcgpm`.
- Section 4, Theorem 3 (`\label{thm:convergenceGCGPM}`, lines 506–518): `liminf_norm_gcgpm_eq_zero`.

## Formalization Notes

1. **Secant nonnegativity and feasibility hypotheses in Lemma 8 (`\label{lem:trustregionGMOP}`,
   `arXiv:2605.15570v1`, lines 413–428)**: Lemma 8 states `α_min ‖G_k‖ ≤ ‖p_k‖ ≤ κ ‖G_k‖` under
   Assumptions A1–A3 alone. In its proof, `‖v_{k-1}‖ ≤ (L γ + τ) ‖s_{k-1}‖` requires `x_{k-1} ∈ Γ`
   (automatic for `k ≥ 2`, and at `k = 1` when `x_0 ∈ Γ`), while bounding `|θ_k^G|` requires
   `p_{k-1}^T v_{k-1} ≥ τ α_{k-1} ‖p_{k-1}‖^2 > 0`, which holds whenever `0 ≤ ⟪s_{k-1}, y_{k-1}⟫`.
   Because `s_{k-1} = z_{k-1} - x_{k-1}` and `y_{k-1} = G(x_k) - G(x_{k-1})` evaluate `G` at
   `x_k` rather than `z_{k-1}`, monotonicity of `G` does not force `0 ≤ ⟪s_{k-1}, y_{k-1}⟫`:
   `exists_trustRegion_gmopDir_counterexample` constructs a monotone `10`-Lipschitz affine map on
   `EuclideanSpace ℝ (Fin 2)` over a proper closed convex half-space containing `0` and `x_0`
   where `⟪s_0, y_0⟫ < 0` and `‖p_1‖ > κ ‖G(x_1)‖`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_15570

variable {n : ℕ}

/-! ### Shared Fejér Contraction, Summability, and Step-Norm Convergence -/

private lemma strict_descent_forall
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x p : ℕ → EuclideanSpace ℝ (Fin n)}
    (hgx : ∀ k, G (x k) ≠ 0) {cDesc : ℝ} (hc : 0 < cDesc)
    (hdesc : ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) (k : ℕ) :
    ⟪G (x k), p k⟫_ℝ < 0 :=
  inner_lt_zero_of_descent hc (hgx k) (hdesc k)

/-- **Solodov–Svaiter Fejér contraction along `IsAlgProjSequence`**: for a monotone continuous
operator `G`, any constrained solution `xStar ∈ solutionSet Γ G`, and uniform sufficient descent,
each iterate contracts squared Euclidean distance to `xStar` by at least
`γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2)`. -/
theorem fejer_contraction_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hmono : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet Γ G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 -
        γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2) := by
  obtain ⟨cDesc, hc, hdesc_k⟩ := hdesc
  have hdec := strict_descent_forall hrun.gx_ne_zero hc hdesc_k
  obtain ⟨hα_pos, -, hls, -⟩ := hrun.step_properties hcont hdec k
  have hsep_lb := mul_zeta_one_le_inner_sub_of_satisfiesLineSearch
    hls hα_pos.le hrun.ζ_pos.le (hrun.z_eq k)
  have hsep : 0 ≤ ⟪G (z k), x k - z k⟫_ℝ := by
    have := hrun.ζ_pos; have := hrun.ζ₁_pos
    exact le_trans (by positivity) hsep_lb
  rw [hrun.x_succ k]
  exact norm_hilbertProjection_solodovPoint_sub_sq_le hne hclosed hconv hmono
    (mem_solutionSet_iff.mp hxStar).1 (mem_solutionSet_iff.mp hxStar).2
    (hrun.γ_pos k).le hsep

/-- Fourth-power trial-step Fejér decrease inequality
`‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - γSeq k * (2 - γSeq k) *
((ζ * ζ₁) ^ 2 * ‖x k - z k‖ ^ 4 / ‖G (z k)‖ ^ 2)`. -/
theorem fejer_step_norm_fourth_le_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hmono : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet Γ G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) (k : ℕ) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 -
        γSeq k * (2 - γSeq k) * ((ζ * ζ₁) ^ 2 * ‖x k - z k‖ ^ 4 / ‖G (z k)‖ ^ 2) := by
  have hfejer := fejer_contraction_of_isAlgProjSequence hrun hcont hmono hxStar hdesc k
  obtain ⟨cDesc, hc, hdesc_k⟩ := hdesc
  have hdec := strict_descent_forall hrun.gx_ne_zero hc hdesc_k
  obtain ⟨hα_pos, -, hls, -⟩ := hrun.step_properties hcont hdec k
  have hsep_lb := mul_zeta_one_le_inner_sub_of_satisfiesLineSearch
    hls hα_pos.le hrun.ζ_pos.le (hrun.z_eq k)
  have hnonneg : 0 ≤ ζ * ζ₁ * ‖x k - z k‖ ^ 2 := by
    have := hrun.ζ_pos; have := hrun.ζ₁_pos; positivity
  have hsq : (ζ * ζ₁) ^ 2 * ‖x k - z k‖ ^ 4 ≤ ⟪G (z k), x k - z k⟫_ℝ ^ 2 := by
    have hpow := pow_le_pow_left₀ hnonneg hsep_lb 2
    linarith [show (ζ * ζ₁ * ‖x k - z k‖ ^ 2) ^ 2 = (ζ * ζ₁) ^ 2 * ‖x k - z k‖ ^ 4 by ring]
  have hdiv : ((ζ * ζ₁) ^ 2 * ‖x k - z k‖ ^ 4) / ‖G (z k)‖ ^ 2 ≤
      ⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2 :=
    div_le_div_of_nonneg_right hsq (sq_nonneg _)
  have hγ_pos := hrun.γ_pos k
  have hγ_lt := hrun.γ_lt_two k
  have hγ_prod : 0 ≤ γSeq k * (2 - γSeq k) := mul_nonneg hγ_pos.le (by linarith)
  nlinarith

/-- Nonnegativity of the Fejér dissipation term along `IsAlgProjSequence`. -/
theorem fejer_dissipation_nonneg_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (k : ℕ) :
    0 ≤ γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2) := by
  have hγ_pos := hrun.γ_pos k
  have hγ_lt := hrun.γ_lt_two k
  exact mul_nonneg (mul_nonneg hγ_pos.le (by linarith)) (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Antitonicity of `k ↦ ‖x k - xStar‖ ^ 2` for any constrained solution
`xStar ∈ solutionSet Γ G`. -/
theorem antitone_norm_sub_sq_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hmono : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet Γ G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) :
    Antitone (fun k ↦ ‖x k - xStar‖ ^ 2) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h1 := fejer_contraction_of_isAlgProjSequence hrun hcont hmono hxStar hdesc k
    have h2 := fejer_dissipation_nonneg_of_isAlgProjSequence hrun k
    linarith

/-- Uniform distance bound `‖x k - xStar‖ ≤ ‖x 0 - xStar‖` along `IsAlgProjSequence`. -/
theorem norm_sub_le_init_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hmono : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet Γ G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) (k : ℕ) :
    ‖x k - xStar‖ ≤ ‖x 0 - xStar‖ := by
  have hant :=
    antitone_norm_sub_sq_of_isAlgProjSequence hrun hcont hmono hxStar hdesc (Nat.zero_le k)
  exact le_of_sq_le_sq hant (norm_nonneg _)

/-- Boundedness of the iterate sequence `{x k}` along `IsAlgProjSequence` whenever
`HasNonemptySolutionSet Γ G` holds. -/
theorem exists_bound_norm_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) :
    ∃ R > 0, ∀ k, ‖x k‖ ≤ R := by
  obtain ⟨xStar, hxStar⟩ := hsol
  refine ⟨‖x 0 - xStar‖ + ‖xStar‖ + 1, by positivity, fun k ↦ ?_⟩
  have hsub := norm_sub_le_init_of_isAlgProjSequence hrun hcont hmono hxStar hdesc k
  have htri : ‖x k‖ ≤ ‖x k - xStar‖ + ‖xStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (x k - xStar) xStar
  linarith

/-- Summability of the Fejér dissipation series along `IsAlgProjSequence`. -/
theorem summable_fejer_dissipation_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hmono : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet Γ G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) :
    Summable (fun k ↦ γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2)) :=
  MonotoneEquation.summable_of_fejer_decrease
    (fejer_dissipation_nonneg_of_isAlgProjSequence hrun)
    (fejer_contraction_of_isAlgProjSequence hrun hcont hmono hxStar hdesc)

/-- Asymptotic vanishing of the Fejér dissipation sequence along `IsAlgProjSequence`. -/
theorem tendsto_fejer_dissipation_zero_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hmono : IsMonotoneOperator G)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ solutionSet Γ G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) :
    Tendsto (fun k ↦ γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2))
      atTop (𝓝 0) :=
  (summable_fejer_dissipation_of_isAlgProjSequence hrun hcont hmono hxStar hdesc).tendsto_atTop_zero

private lemma tendsto_zero_of_pow_four_tendsto_zero {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hpow : Tendsto (fun k ↦ u k ^ 4) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hpow (ε ^ 4) (pow_pos hε 4)
  refine ⟨N, fun k hk ↦ ?_⟩
  specialize hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hu k) 4)] at hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu k)]
  by_contra! hge
  have : ε ^ 4 ≤ u k ^ 4 := pow_le_pow_left₀ hε.le hge 4
  linarith

/-- Step-norm convergence `α k * ‖p k‖ → 0` when `γSeq` is bounded away from `0` and `2` and
`‖G (z k)‖` is uniformly bounded. -/
theorem tendsto_step_mul_norm_of_bounded_gz
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2)
    (hγ : ∃ γMin γMax, 0 < γMin ∧ γMax < 2 ∧ ∀ k, γSeq k ∈ Icc γMin γMax)
    (hgz_bdd : ∃ M_G > 0, ∀ k, ‖G (z k)‖ ≤ M_G) :
    Tendsto (fun k ↦ α k * ‖p k‖) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hsol
  obtain ⟨γMin, γMax, hγMin, hγMax, hγ_mem⟩ := hγ
  obtain ⟨M_G, hMG_pos, hMG⟩ := hgz_bdd
  obtain ⟨cDesc, hc, hdesc_k⟩ := hdesc
  have hdec := strict_descent_forall hrun.gx_ne_zero hc hdesc_k
  have hdiss := tendsto_fejer_dissipation_zero_of_isAlgProjSequence
    hrun hcont hmono hxStar ⟨cDesc, hc, hdesc_k⟩
  set c0 : ℝ := γMin * (2 - γMax) * (ζ * ζ₁) ^ 2 / M_G ^ 2
  have hc0_pos : 0 < c0 := by
    have := hrun.ζ_pos; have := hrun.ζ₁_pos
    exact div_pos (mul_pos (mul_pos hγMin (by linarith)) (sq_pos_of_pos (by positivity)))
      (sq_pos_of_pos hMG_pos)
  have hle_diss : ∀ k, c0 * (α k * ‖p k‖) ^ 4 ≤
      γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2) := by
    intro k
    obtain ⟨hα_pos, -, hls, -⟩ := hrun.step_properties hcont hdec k
    have hsep_lb := mul_zeta_one_le_inner_sub_of_satisfiesLineSearch
      hls hα_pos.le hrun.ζ_pos.le (hrun.z_eq k)
    have hxz_norm : ‖x k - z k‖ = α k * ‖p k‖ := by
      rw [hrun.z_eq k, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hα_pos.le]
    have hsep_sq : (ζ * ζ₁) ^ 2 * (α k * ‖p k‖) ^ 4 ≤ ⟪G (z k), x k - z k⟫_ℝ ^ 2 := by
      have hnonneg : 0 ≤ ζ * ζ₁ * ‖x k - z k‖ ^ 2 := by
        have := hrun.ζ_pos; have := hrun.ζ₁_pos; positivity
      have hpow := pow_le_pow_left₀ hnonneg hsep_lb 2
      rw [hxz_norm] at hpow
      linarith [show (ζ * ζ₁ * (α k * ‖p k‖) ^ 2) ^ 2 = (ζ * ζ₁) ^ 2 * (α k * ‖p k‖) ^ 4 by ring]
    have hgz_pos : 0 < ‖G (z k)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hrun.gz_ne_zero k))
    have hgz_sq : ‖G (z k)‖ ^ 2 ≤ M_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMG k) 2
    have hdiv1 : ((ζ * ζ₁) ^ 2 * (α k * ‖p k‖) ^ 4) / M_G ^ 2 ≤
        ((ζ * ζ₁) ^ 2 * (α k * ‖p k‖) ^ 4) / ‖G (z k)‖ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hgz_pos hgz_sq
    have hdiv2 : ((ζ * ζ₁) ^ 2 * (α k * ‖p k‖) ^ 4) / ‖G (z k)‖ ^ 2 ≤
        ⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2 :=
      div_le_div_of_nonneg_right hsep_sq hgz_pos.le
    obtain ⟨hγ_lo, hγ_hi⟩ := hγ_mem k
    have hγ_prod : γMin * (2 - γMax) ≤ γSeq k * (2 - γSeq k) := by nlinarith
    have hmul := mul_le_mul hγ_prod (hdiv1.trans hdiv2)
      (div_nonneg (by positivity) (sq_nonneg M_G))
      (mul_nonneg (hrun.γ_pos k).le (by linarith [hrun.γ_lt_two k]))
    calc c0 * (α k * ‖p k‖) ^ 4
        = (γMin * (2 - γMax)) * (((ζ * ζ₁) ^ 2 * (α k * ‖p k‖) ^ 4) / M_G ^ 2) := by
          dsimp [c0]; ring
      _ ≤ γSeq k * (2 - γSeq k) * (⟪G (z k), x k - z k⟫_ℝ ^ 2 / ‖G (z k)‖ ^ 2) := hmul
  have hnonneg_step : ∀ k, 0 ≤ α k * ‖p k‖ := fun k ↦
    mul_nonneg (hrun.step_properties hcont hdec k).1.le (norm_nonneg _)
  have hpow4 : Tendsto (fun k ↦ (α k * ‖p k‖) ^ 4) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun k ↦ c0 * (α k * ‖p k‖) ^ 4) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ mul_nonneg hc0_pos.le (pow_nonneg (hnonneg_step k) 4)) hle_diss hdiss
    simpa [hc0_pos.ne'] using hscaled.const_mul c0⁻¹
  exact tendsto_zero_of_pow_four_tendsto_zero hnonneg_step hpow4

/-- **Step-norm convergence `α k * ‖p k‖ → 0` under bounded directions**: when `{p k}` is
uniformly bounded and `γSeq` stays inside a compact subinterval `[γMin, γMax] ⊂ (0, 2)`,
boundedness of `{x k}` and `0 < α k ≤ β` keep `{z k}` in a compact ball on which the continuous
operator `G` is bounded, yielding `α k * ‖p k‖ → 0`. -/
theorem tendsto_step_mul_norm_of_bounded_dir
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2)
    (hγ : ∃ γMin γMax, 0 < γMin ∧ γMax < 2 ∧ ∀ k, γSeq k ∈ Icc γMin γMax)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Tendsto (fun k ↦ α k * ‖p k‖) atTop (𝓝 0) := by
  obtain ⟨R_x, hRx_pos, hRx⟩ := exists_bound_norm_of_isAlgProjSequence hrun hsol hmono hcont hdesc
  obtain ⟨C_p, hCp⟩ := hp_bdd
  obtain ⟨cDesc, hc, hdesc_k⟩ := hdesc
  have hdec := strict_descent_forall hrun.gx_ne_zero hc hdesc_k
  set C_p' : ℝ := max 0 C_p
  set R_z : ℝ := R_x + β * C_p'
  have hz_mem : ∀ k, z k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_z := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, hrun.z_eq k]
    obtain ⟨hα_pos, hα_le, -, -⟩ := hrun.step_properties hcont hdec k
    have h1 : ‖x k + α k • p k‖ ≤ ‖x k‖ + α k * ‖p k‖ := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_pos.le] using
        norm_add_le (x k) (α k • p k)
    have h2 : α k * ‖p k‖ ≤ β * C_p' :=
      mul_le_mul hα_le ((hCp k).trans (le_max_right 0 C_p)) (norm_nonneg _) hrun.β_pos.le
    linarith [hRx k]
  obtain ⟨C_G, hCG⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_z).exists_bound_of_continuousOn
      hcont.continuousOn
  refine tendsto_step_mul_norm_of_bounded_gz hrun hsol hmono hcont ⟨cDesc, hc, hdesc_k⟩ hγ
    ⟨max 1 C_G, by positivity, fun k ↦ (hCG (z k) (hz_mem k)).trans (le_max_right 1 C_G)⟩

/-- **Section 5 adaptive relaxation invariance**: starting from `γ₀ ∈ (0, γCap]` with `γCap < 2`,
the adaptive update `γ_{k+1} = min γCap (1.1 * γ_k)` when `‖G_{k+1}‖ < ‖G_k‖` and `γ_k`
otherwise stays inside `Set.Icc γ₀ γCap ⊂ (0, 2)` for every `k : ℕ`. -/
theorem adaptiveGamma_mem_Icc
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {γ₀ γCap : ℝ} (hγ₀ : 0 < γ₀) (hcap : γ₀ ≤ γCap)
    {γSeq : ℕ → ℝ} (hinit : γSeq 0 = γ₀)
    (hstep : ∀ k, γSeq (k + 1) =
      if ‖G (x (k + 1))‖ < ‖G (x k)‖ then min γCap ((11 / 10 : ℝ) * γSeq k) else γSeq k)
    (k : ℕ) :
    γSeq k ∈ Icc γ₀ γCap := by
  induction k with
  | zero => rw [hinit]; exact ⟨le_rfl, hcap⟩
  | succ k ih =>
    rw [hstep k]
    split_ifs
    · refine ⟨le_min hcap (by linarith [ih.1]), min_le_left _ _⟩
    · exact ih

/-- Step-norm convergence `α k * ‖p k‖ → 0` under Section 5's adaptive relaxation update
(covering `γCap = 1.8` for GMOPCGM and `γCap = 1.7` for GCGPM). -/
theorem tendsto_step_mul_norm_of_adaptiveGamma
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2)
    {γ₀ γCap : ℝ} (hγ₀ : 0 < γ₀) (hcap : γ₀ ≤ γCap) (hcap2 : γCap < 2) (hinit : γSeq 0 = γ₀)
    (hstep : ∀ k, γSeq (k + 1) =
      if ‖G (x (k + 1))‖ < ‖G (x k)‖ then min γCap ((11 / 10 : ℝ) * γSeq k) else γSeq k)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Tendsto (fun k ↦ α k * ‖p k‖) atTop (𝓝 0) :=
  tendsto_step_mul_norm_of_bounded_dir hrun hsol hmono hcont hdesc
    ⟨γ₀, γCap, hγ₀, hcap2, adaptiveGamma_mem_Icc hγ₀ hcap hinit hstep⟩ hp_bdd

private lemma gmop_uniform_descent_const
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) (k : ℕ) :
    ⟪G (x k), p k⟫_ℝ ≤ -min 1 αMin * ‖G (x k)‖ ^ 2 := by
  cases k with
  | zero =>
    rw [hrun.p_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    have hm : min 1 αMin ≤ 1 := min_le_left _ _
    nlinarith [sq_nonneg ‖G (x 0)‖]
  | succ k =>
    rw [hrun.p_succ k]
    let s := stepDiff (z k) (x k)
    let v := regGradDiff τ (gradDiff (G (x (k + 1))) (G (x k))) s
    have hstep := descent_gmopDir_succ k αMin αMax s v (p k) (G (x (k + 1)))
    have hm : min 1 αMin ≤ αMin := min_le_right _ _
    nlinarith [sq_nonneg ‖G (x (k + 1))‖]

private lemma gmop_uniform_descent
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) :
    ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2 :=
  ⟨min 1 αMin, lt_min zero_lt_one hrun.αMin_pos, gmop_uniform_descent_const hrun⟩

private lemma gcgpm_uniform_descent_const
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hα : (1 + τ) / 2 < αMin) (k : ℕ) :
    ⟪G (x k), p k⟫_ℝ ≤ -min 1 (gcgpmDescentConst τ αMin) * ‖G (x k)‖ ^ 2 := by
  cases k with
  | zero =>
    rw [hrun.p_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    have hm : min 1 (gcgpmDescentConst τ αMin) ≤ 1 := min_le_left _ _
    nlinarith [sq_nonneg ‖G (x 0)‖]
  | succ k =>
    rw [hrun.p_succ k]
    let w := gcgpmW (gradDiff (G (x (k + 1))) (G (x k))) (p k) (G (x (k + 1)))
    have hstep := descent_gcgpmDir_succ k hrun.τ_nonneg hα αMax (p k) w (G (x (k + 1)))
    have hm : min 1 (gcgpmDescentConst τ αMin) ≤ gcgpmDescentConst τ αMin := min_le_right _ _
    nlinarith [sq_nonneg ‖G (x (k + 1))‖]

private lemma gcgpm_uniform_descent
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hα : (1 + τ) / 2 < αMin) :
    ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2 :=
  ⟨min 1 (gcgpmDescentConst τ αMin),
    lt_min zero_lt_one (gcgpmDescentConst_pos hrun.τ_nonneg hα),
    gcgpm_uniform_descent_const hrun hα⟩

/-- **Step-norm convergence for `GMOPCGM` (`lim_{k → ∞} α_k ‖p_k‖ = 0`)**. -/
theorem tendsto_step_mul_norm_gmop
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Tendsto (fun k ↦ α k * ‖p k‖) atTop (𝓝 0) :=
  tendsto_step_mul_norm_of_bounded_dir hrun.toIsAlgProjSequence hsol hmono hcont
    (gmop_uniform_descent hrun) ⟨γ, γ, hrun.γ_pos, hrun.γ_lt_two, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    hp_bdd

/-- **Step-norm convergence for `GCGPM` (`lim_{k → ∞} α_k ‖p_k‖ = 0`)**. -/
theorem tendsto_step_mul_norm_gcgpm
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hα : (1 + τ) / 2 < αMin) (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Tendsto (fun k ↦ α k * ‖p k‖) atTop (𝓝 0) :=
  tendsto_step_mul_norm_of_bounded_dir hrun.toIsAlgProjSequence hsol hmono hcont
    (gcgpm_uniform_descent hrun hα) ⟨γ, γ, hrun.γ_pos, hrun.γ_lt_two, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    hp_bdd

/-! ### Armijo Step-Size Lower Bounds -/

private lemma lipschitz_violated_linesearch_bound
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ ζ₁ ζ₂ cDesc : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β) (hζ : 0 < ζ) (hζ₁₂ : ζ₁ ≤ ζ₂) (hc : 0 < cDesc)
    {x p : EuclideanSpace ℝ (Fin n)} (hgx : G x ≠ 0)
    (hdesc : ⟪G x, p⟫_ℝ ≤ -cDesc * ‖G x‖ ^ 2)
    (hlt : armijoStep G ρ β ζ ζ₁ ζ₂ x p < β) :
    cDesc * ‖G x‖ ^ 2 ≤ ((L + ζ * ζ₂) / ρ) * armijoStep G ρ β ζ ζ₁ ζ₂ x p * ‖p‖ ^ 2 := by
  set α := armijoStep G ρ β ζ ζ₁ ζ₂ x p
  have hdec := inner_lt_zero_of_descent hc hgx hdesc
  have hα_pos : 0 < α := armijoStep_pos hL.continuous.continuousAt hρ₀ hρ₁ hβ ζ ζ₁ ζ₂ hdec
  have hnot := not_satisfiesLineSearch_div_rho hL.continuous.continuousAt hρ₀ hρ₁ hdec hlt
  have hviol := neg_inner_lt_of_not_satisfiesLineSearch hζ.le (div_nonneg hα_pos.le hρ₀.le)
    hζ₁₂ hnot
  have hdiff_sub : (x + (α / ρ) • p) - x = (α / ρ) • p := by abel
  have hlip_inner : ⟪G (x + (α / ρ) • p) - G x, p⟫_ℝ ≤ L * (α / ρ) * ‖p‖ ^ 2 := by
    calc ⟪G (x + (α / ρ) • p) - G x, p⟫_ℝ
        ≤ ‖G (x + (α / ρ) • p) - G x‖ * ‖p‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖(x + (α / ρ) • p) - x‖) * ‖p‖ :=
          mul_le_mul_of_nonneg_right (hL.norm_sub_le _ _) (norm_nonneg _)
      _ = (L * ((α / ρ) * ‖p‖)) * ‖p‖ := by
          rw [hdiff_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hα_pos.le hρ₀.le)]
      _ = L * (α / ρ) * ‖p‖ ^ 2 := by ring
  have hdecomp : -⟪G x, p⟫_ℝ =
      ⟪G (x + (α / ρ) • p) - G x, p⟫_ℝ - ⟪G (x + (α / ρ) • p), p⟫_ℝ := by
    rw [inner_sub_left]; ring
  calc cDesc * ‖G x‖ ^ 2
      ≤ -⟪G x, p⟫_ℝ := by linarith
    _ ≤ L * (α / ρ) * ‖p‖ ^ 2 + ζ * (α / ρ) * ‖p‖ ^ 2 * ζ₂ := by linarith
    _ = ((L + ζ * ζ₂) / ρ) * α * ‖p‖ ^ 2 := by ring

/-- **General Armijo step-size lower bound**: for an `L`-Lipschitz operator `G` and a direction
`p` satisfying `⟪G x, p⟫_ℝ ≤ -cDesc * ‖G x‖ ^ 2` with `G x ≠ 0` and `cDesc > 0`, the backtracking
step size satisfies
`min β ((cDesc * ρ) / (L + ζ * ζ₂) * (‖G x‖ ^ 2 / ‖p‖ ^ 2)) ≤ armijoStep G ρ β ζ ζ₁ ζ₂ x p`. -/
theorem armijoStep_lower_bound
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ ζ₁ ζ₂ cDesc : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β) (hζ : 0 < ζ) (hζ₁ : 0 < ζ₁) (hζ₁₂ : ζ₁ ≤ ζ₂)
    (hc : 0 < cDesc) {x p : EuclideanSpace ℝ (Fin n)} (hgx : G x ≠ 0)
    (hdesc : ⟪G x, p⟫_ℝ ≤ -cDesc * ‖G x‖ ^ 2) :
    min β ((cDesc * ρ) / (L + ζ * ζ₂) * (‖G x‖ ^ 2 / ‖p‖ ^ 2)) ≤
      armijoStep G ρ β ζ ζ₁ ζ₂ x p := by
  set α := armijoStep G ρ β ζ ζ₁ ζ₂ x p
  have hα_le : α ≤ β := armijoStep_le_init G hρ₀.le hρ₁.le hβ.le ζ ζ₁ ζ₂ x p
  rcases eq_or_lt_of_le hα_le with heq | hlt
  · exact (min_le_left _ _).trans heq.ge
  · refine (min_le_right _ _).trans ?_
    have hbound := lipschitz_violated_linesearch_bound hL hρ₀ hρ₁ hβ hζ hζ₁₂ hc hgx hdesc hlt
    have hp_ne : p ≠ 0 := ne_zero_right_of_inner_lt_zero (inner_lt_zero_of_descent hc hgx hdesc)
    have hp_sq : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
    have hdenom : 0 < L + ζ * ζ₂ := by
      have := hL.pos; have := hζ; have : 0 ≤ ζ₂ := le_trans hζ₁.le hζ₁₂
      positivity
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hdenom hp_sq)]
    have hmul := mul_le_mul_of_nonneg_left hbound hρ₀.le
    have hcancel : ρ * (((L + ζ * ζ₂) / ρ) * α * ‖p‖ ^ 2) =
        α * ((L + ζ * ζ₂) * ‖p‖ ^ 2) := by
      field_simp [hρ₀.ne']
    linarith

/-- **Step-size lower bound for `GMOPCGM` at positive iterations `k + 1`**. -/
theorem stepSize_lower_bound_gmop_succ
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) (k : ℕ) :
    min β ((αMin * ρ) / (L + ζ * ζ₂) * (‖G (x (k + 1))‖ ^ 2 / ‖p (k + 1)‖ ^ 2)) ≤
      α (k + 1) := by
  rw [hrun.α_eq (k + 1)]
  exact armijoStep_lower_bound hL hrun.ρ_pos hrun.ρ_lt_one hrun.β_pos hrun.ζ_pos hrun.ζ₁_pos
    hrun.ζ₁_le_ζ₂ hrun.αMin_pos (hrun.gx_ne_zero (k + 1))
    (by rw [hrun.p_succ k]; exact descent_gmopDir_succ (n := n) k αMin αMax _ _ _ _)

/-- **All-iteration step-size lower bound for `GMOPCGM`** with uniform constant `min 1 αMin`. -/
theorem stepSize_lower_bound_gmop
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) (k : ℕ) :
    min β (((min 1 αMin) * ρ) / (L + ζ * ζ₂) * (‖G (x k)‖ ^ 2 / ‖p k‖ ^ 2)) ≤ α k := by
  rw [hrun.α_eq k]
  exact armijoStep_lower_bound hL hrun.ρ_pos hrun.ρ_lt_one hrun.β_pos hrun.ζ_pos hrun.ζ₁_pos
    hrun.ζ₁_le_ζ₂ (lt_min zero_lt_one hrun.αMin_pos) (hrun.gx_ne_zero k)
    (gmop_uniform_descent_const hrun k)

/-- **Step-size lower bound for `GCGPM` at positive iterations `k + 1`**. -/
theorem stepSize_lower_bound_gcgpm_succ
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hα : (1 + τ) / 2 < αMin) (k : ℕ) :
    min η ((gcgpmDescentConst τ αMin * ρ) / (L + ζ * ζ₂) *
      (‖G (x (k + 1))‖ ^ 2 / ‖p (k + 1)‖ ^ 2)) ≤ α (k + 1) := by
  rw [hrun.α_eq (k + 1)]
  exact armijoStep_lower_bound hL hrun.ρ_pos hrun.ρ_lt_one hrun.η_pos hrun.ζ_pos hrun.ζ₁_pos
    hrun.ζ₁_le_ζ₂ (gcgpmDescentConst_pos hrun.τ_nonneg hα) (hrun.gx_ne_zero (k + 1))
    (by rw [hrun.p_succ k]; exact descent_gcgpmDir_succ (n := n) k hrun.τ_nonneg hα αMax _ _ _)

/-- **All-iteration step-size lower bound for `GCGPM`** with uniform constant
`min 1 (gcgpmDescentConst τ αMin)`. -/
theorem stepSize_lower_bound_gcgpm
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hα : (1 + τ) / 2 < αMin) (k : ℕ) :
    min η (((min 1 (gcgpmDescentConst τ αMin)) * ρ) / (L + ζ * ζ₂) *
      (‖G (x k)‖ ^ 2 / ‖p k‖ ^ 2)) ≤ α k := by
  rw [hrun.α_eq k]
  exact armijoStep_lower_bound hL hrun.ρ_pos hrun.ρ_lt_one hrun.η_pos hrun.ζ_pos hrun.ζ₁_pos
    hrun.ζ₁_le_ζ₂ (lt_min zero_lt_one (gcgpmDescentConst_pos hrun.τ_nonneg hα))
    (hrun.gx_ne_zero k) (gcgpm_uniform_descent_const hrun hα k)

/-! ### GMOPCGM Trust-Region Property and Counterexample -/

/-- Trust-region upper-bound constant `αMax + 2 * (1 + αMax) * ((L * γ + τ) / τ)` for `GMOPCGM`. -/
noncomputable def gmopTrustKappa (L γ τ αMax : ℝ) : ℝ :=
  αMax + 2 * (1 + αMax) * ((L * γ + τ) / τ)

/-- Definitional unfolding of `gmopTrustKappa`. -/
theorem gmopTrustKappa_def (L γ τ αMax : ℝ) :
    gmopTrustKappa L γ τ αMax = αMax + 2 * (1 + αMax) * ((L * γ + τ) / τ) :=
  rfl

/-- Simp evaluation formula for `gmopTrustKappa`. -/
@[simp, grind =]
theorem gmopTrustKappa_apply (L γ τ αMax : ℝ) :
    gmopTrustKappa L γ τ αMax = αMax + 2 * (1 + αMax) * ((L * γ + τ) / τ) :=
  rfl

/-- **Trust-region bounds for `GMOPCGM`**: for an `L`-Lipschitz operator `G`, whenever `x k ∈ Γ`
(automatic for `k ≥ 1`, and for `k = 0` when `x 0 ∈ Γ`) and `0 ≤ ⟪s_k, y_k⟫_ℝ`, the search
direction `p (k + 1)` obeys `αMin * ‖G (x (k + 1))‖ ≤ ‖p (k + 1)‖ ≤ gmopTrustKappa L γ τ αMax *
‖G (x (k + 1))‖`. -/
theorem trustRegion_gmopDir
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    {k : ℕ} (hxk : x k ∈ Γ)
    (hsec : 0 ≤ ⟪stepDiff (z k) (x k), gradDiff (G (x (k + 1))) (G (x k))⟫_ℝ) :
    αMin * ‖G (x (k + 1))‖ ≤ ‖p (k + 1)‖ ∧
      ‖p (k + 1)‖ ≤ gmopTrustKappa L γ τ αMax * ‖G (x (k + 1))‖ := by
  set s := stepDiff (z k) (x k)
  set y := gradDiff (G (x (k + 1))) (G (x k))
  set v := regGradDiff τ y s
  set lam := gmopLambda αMin αMax s v
  set θ := gmopTheta lam s v (p k) (G (x (k + 1)))
  have hlower : αMin * ‖G (x (k + 1))‖ ≤ ‖p (k + 1)‖ := by
    apply mul_norm_le_norm_of_inner_le αMin
    rw [hrun.p_succ k]
    exact descent_gmopDir_succ k αMin αMax s v (p k) (G (x (k + 1)))
  refine ⟨hlower, ?_⟩
  obtain ⟨hα_pos, -, hls, -⟩ :=
    hrun.toIsAlgProjSequence.step_properties hL.continuous hrun.inner_lt_zero k
  have hp_ne : p k ≠ 0 := ne_zero_right_of_inner_lt_zero (hrun.inner_lt_zero k)
  have hp_pos : 0 < ‖p k‖ := norm_pos_iff.mpr hp_ne
  have hs_eq : s = α k • p k := by
    dsimp only [s]; rw [stepDiff_apply, hrun.z_eq k]; abel
  have hs_norm : ‖s‖ = α k * ‖p k‖ := by
    rw [hs_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_pos.le]
  have hs_pos : 0 < ‖s‖ := by rw [hs_norm]; positivity
  have hsep_lb := mul_zeta_one_le_inner_sub_of_satisfiesLineSearch
    hls hα_pos.le hrun.ζ_pos.le (hrun.z_eq k)
  have hsep : 0 ≤ ⟪G (z k), x k - z k⟫_ℝ := by
    have := hrun.ζ_pos; have := hrun.ζ₁_pos
    exact le_trans (by positivity) hsep_lb
  have hstep_norm : ‖x (k + 1) - x k‖ ≤ γ * ‖s‖ := by
    have hfix : GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv (x k) = x k :=
      GameTheory.hilbertProjection_eq_self hne hclosed.isComplete hconv hxk
    have hproj_le : ‖x (k + 1) - x k‖ ≤ ‖solodovPoint γ (G (z k)) (x k) (z k) - x k‖ := by
      rw [hrun.x_succ k]
      have hlip_proj :=
        (GameTheory.lipschitzWith_one_hilbertProjection Γ hne hclosed.isComplete hconv).dist_le_mul
          (solodovPoint γ (G (z k)) (x k) (z k)) (x k)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hfix] at hlip_proj
      exact hlip_proj
    have hpt_sub : solodovPoint γ (G (z k)) (x k) (z k) - x k =
        -(γ * (⟪G (z k), x k - z k⟫_ℝ / ‖G (z k)‖ ^ 2)) • G (z k) := by
      rw [solodovPoint_apply, sub_sub_cancel_left, neg_smul]
    have hxz_norm : ‖x k - z k‖ = ‖s‖ := by
      dsimp only [s]; rw [stepDiff_apply, ← neg_sub (x k) (z k), norm_neg]
    have hcs : ⟪G (z k), x k - z k⟫_ℝ ≤ ‖G (z k)‖ * ‖s‖ := by
      rw [← hxz_norm]; exact real_inner_le_norm _ _
    have hgz_pos : 0 < ‖G (z k)‖ := norm_pos_iff.mpr (hrun.gz_ne_zero k)
    have hmu_le : γ * (⟪G (z k), x k - z k⟫_ℝ / ‖G (z k)‖ ^ 2) * ‖G (z k)‖ ≤ γ * ‖s‖ := by
      have hdiv : ⟪G (z k), x k - z k⟫_ℝ / ‖G (z k)‖ ^ 2 * ‖G (z k)‖ ≤ ‖s‖ := by
        rw [div_mul_eq_mul_div, sq, mul_div_mul_right _ _ hgz_pos.ne',
          div_le_iff₀ hgz_pos, mul_comm]
        exact hcs
      calc γ * (⟪G (z k), x k - z k⟫_ℝ / ‖G (z k)‖ ^ 2) * ‖G (z k)‖
          = γ * (⟪G (z k), x k - z k⟫_ℝ / ‖G (z k)‖ ^ 2 * ‖G (z k)‖) := by ring
        _ ≤ γ * ‖s‖ := mul_le_mul_of_nonneg_left hdiv hrun.γ_pos.le
    calc ‖x (k + 1) - x k‖
        ≤ ‖solodovPoint γ (G (z k)) (x k) (z k) - x k‖ := hproj_le
      _ = γ * (⟪G (z k), x k - z k⟫_ℝ / ‖G (z k)‖ ^ 2) * ‖G (z k)‖ := by
          rw [hpt_sub, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (mul_nonneg hrun.γ_pos.le (div_nonneg hsep (sq_nonneg _)))]
      _ ≤ γ * ‖s‖ := hmu_le
  have hy_norm : ‖y‖ ≤ (L * γ) * ‖s‖ := by
    dsimp only [y]; rw [gradDiff_apply]
    calc ‖G (x (k + 1)) - G (x k)‖
        ≤ L * ‖x (k + 1) - x k‖ := hL.norm_sub_le _ _
      _ ≤ L * (γ * ‖s‖) := mul_le_mul_of_nonneg_left hstep_norm hL.pos.le
      _ = (L * γ) * ‖s‖ := by ring
  have hv_norm : ‖v‖ ≤ (L * γ + τ) * ‖s‖ := by
    dsimp only [v]; rw [regGradDiff_apply]
    calc ‖y + τ • s‖
        ≤ ‖y‖ + ‖τ • s‖ := norm_add_le _ _
      _ = ‖y‖ + τ * ‖s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrun.τ_pos.le]
      _ ≤ (L * γ) * ‖s‖ + τ * ‖s‖ := by linarith
      _ = (L * γ + τ) * ‖s‖ := by ring
  have hlam_pos : 0 < lam := gmopLambda_pos hrun.αMin_pos αMax s v
  have hlam_le : lam ≤ αMax := gmopLambda_le hrun.αMin_le_αMax s v
  have ht_abs : |gmopTStar lam s v| ≤ αMax * (L * γ + τ) := by
    rw [gmopTStar_def, abs_mul, abs_of_pos hlam_pos, abs_div, abs_of_pos (sq_pos_of_pos hs_pos)]
    have hsv : |⟪s, v⟫_ℝ| ≤ (L * γ + τ) * ‖s‖ ^ 2 := by
      calc |⟪s, v⟫_ℝ| ≤ ‖s‖ * ‖v‖ := abs_real_inner_le_norm s v
        _ ≤ ‖s‖ * ((L * γ + τ) * ‖s‖) := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg s)
        _ = (L * γ + τ) * ‖s‖ ^ 2 := by ring
    have hdiv : |⟪s, v⟫_ℝ| / ‖s‖ ^ 2 ≤ L * γ + τ := by
      rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]; exact hsv
    exact mul_le_mul hlam_le hdiv (div_nonneg (abs_nonneg _) (sq_nonneg _))
      (lt_of_lt_of_le hrun.αMin_pos hrun.αMin_le_αMax).le
  have hpv_lb : τ * α k * ‖p k‖ ^ 2 ≤ ⟪p k, v⟫_ℝ := by
    have hpy : 0 ≤ ⟪p k, y⟫_ℝ := by
      have hsy : 0 ≤ α k * ⟪p k, y⟫_ℝ := by
        simpa only [hs_eq, real_inner_smul_left] using hsec
      exact nonneg_of_mul_nonneg_right hsy hα_pos
    dsimp only [v]
    rw [regGradDiff_apply, inner_add_right, hs_eq, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [show τ * (α k * ‖p k‖ ^ 2) = τ * α k * ‖p k‖ ^ 2 by ring]
  have hpv_pos : 0 < ⟪p k, v⟫_ℝ :=
    lt_of_lt_of_le (mul_pos (mul_pos hrun.τ_pos hα_pos) (sq_pos_of_pos hp_pos)) hpv_lb
  have hnum_norm : ‖v - gmopTStar lam s v • s‖ ≤ (1 + αMax) * (L * γ + τ) * (α k * ‖p k‖) := by
    calc ‖v - gmopTStar lam s v • s‖
        ≤ ‖v‖ + ‖gmopTStar lam s v • s‖ := norm_sub_le _ _
      _ = ‖v‖ + |gmopTStar lam s v| * ‖s‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (L * γ + τ) * ‖s‖ + (αMax * (L * γ + τ)) * ‖s‖ := by gcongr
      _ = (1 + αMax) * (L * γ + τ) * (α k * ‖p k‖) := by rw [hs_norm]; ring
  have hθ_abs : |θ| ≤ (1 + αMax) * ((L * γ + τ) / τ) * (‖G (x (k + 1))‖ / ‖p k‖) := by
    dsimp only [θ]
    rw [gmopTheta_def, abs_div, abs_of_pos hpv_pos]
    have hnum_abs : |⟪v - gmopTStar lam s v • s, G (x (k + 1))⟫_ℝ| ≤
        (1 + αMax) * (L * γ + τ) * (α k * ‖p k‖) * ‖G (x (k + 1))‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hnum_norm (norm_nonneg _))
    have hnum_nonneg : 0 ≤ (1 + αMax) * (L * γ + τ) * (α k * ‖p k‖) * ‖G (x (k + 1))‖ := by
      have hα_max : 0 ≤ αMax := le_trans hrun.αMin_pos.le hrun.αMin_le_αMax
      have hL_pos := hL.pos; have hγ_pos := hrun.γ_pos; have hτ_pos := hrun.τ_pos
      positivity
    calc |⟪v - gmopTStar lam s v • s, G (x (k + 1))⟫_ℝ| / ⟪p k, v⟫_ℝ
        ≤ ((1 + αMax) * (L * γ + τ) * (α k * ‖p k‖) * ‖G (x (k + 1))‖) /
            (τ * α k * ‖p k‖ ^ 2) :=
          div_le_div₀ hnum_nonneg hnum_abs
            (mul_pos (mul_pos hrun.τ_pos hα_pos) (sq_pos_of_pos hp_pos)) hpv_lb
      _ = (1 + αMax) * ((L * γ + τ) / τ) * (‖G (x (k + 1))‖ / ‖p k‖) := by
          field_simp [hrun.τ_pos.ne', hα_pos.ne', hp_pos.ne']
  have hg_pos : 0 < ‖G (x (k + 1))‖ := norm_pos_iff.mpr (hrun.gx_ne_zero (k + 1))
  have hm_abs : |gmopM lam θ (p k) (G (x (k + 1)))| ≤
      αMax + |θ| * (‖p k‖ / ‖G (x (k + 1))‖) := by
    rw [gmopM_def]
    have hcs_gp : |⟪G (x (k + 1)), p k⟫_ℝ| / ‖G (x (k + 1))‖ ^ 2 ≤
        ‖p k‖ / ‖G (x (k + 1))‖ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hg_pos) hg_pos]
      calc |⟪G (x (k + 1)), p k⟫_ℝ| * ‖G (x (k + 1))‖
          ≤ (‖G (x (k + 1))‖ * ‖p k‖) * ‖G (x (k + 1))‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hg_pos.le
        _ = ‖p k‖ * ‖G (x (k + 1))‖ ^ 2 := by ring
    have hprod_le : |θ| * (|⟪G (x (k + 1)), p k⟫_ℝ| / ‖G (x (k + 1))‖ ^ 2) ≤
        |θ| * (‖p k‖ / ‖G (x (k + 1))‖) :=
      mul_le_mul_of_nonneg_left hcs_gp (abs_nonneg θ)
    calc |lam + θ * (⟪G (x (k + 1)), p k⟫_ℝ / ‖G (x (k + 1))‖ ^ 2)|
        ≤ |lam| + |θ * (⟪G (x (k + 1)), p k⟫_ℝ / ‖G (x (k + 1))‖ ^ 2)| := abs_add_le _ _
      _ = lam + |θ| * (|⟪G (x (k + 1)), p k⟫_ℝ| / ‖G (x (k + 1))‖ ^ 2) := by
          rw [abs_of_pos hlam_pos, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hg_pos)]
      _ ≤ αMax + |θ| * (‖p k‖ / ‖G (x (k + 1))‖) := by linarith
  have hθp_le : |θ| * ‖p k‖ ≤ (1 + αMax) * ((L * γ + τ) / τ) * ‖G (x (k + 1))‖ := by
    calc |θ| * ‖p k‖
        ≤ ((1 + αMax) * ((L * γ + τ) / τ) * (‖G (x (k + 1))‖ / ‖p k‖)) * ‖p k‖ :=
          mul_le_mul_of_nonneg_right hθ_abs hp_pos.le
      _ = (1 + αMax) * ((L * γ + τ) / τ) * ‖G (x (k + 1))‖ := by field_simp [hp_pos.ne']
  rw [hrun.p_succ k, gmopDir_succ, gmopStepDir_def, gmopTrustKappa_apply]
  calc ‖-gmopM lam θ (p k) (G (x (k + 1))) • G (x (k + 1)) + θ • p k‖
      ≤ ‖-gmopM lam θ (p k) (G (x (k + 1))) • G (x (k + 1))‖ + ‖θ • p k‖ := norm_add_le _ _
    _ = |gmopM lam θ (p k) (G (x (k + 1)))| * ‖G (x (k + 1))‖ + |θ| * ‖p k‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    _ ≤ (αMax + |θ| * (‖p k‖ / ‖G (x (k + 1))‖)) * ‖G (x (k + 1))‖ + |θ| * ‖p k‖ := by
        gcongr
    _ = αMax * ‖G (x (k + 1))‖ + 2 * (|θ| * ‖p k‖) := by field_simp [hg_pos.ne']; ring
    _ ≤ (αMax + 2 * (1 + αMax) * ((L * γ + τ) / τ)) * ‖G (x (k + 1))‖ := by linarith

/-- Trust-region bounds for `GMOPCGM` at any iteration `k + 2` (for `k + 1 ≥ 1`, where
`x (k + 1) ∈ Γ` holds automatically). -/
theorem trustRegion_gmopDir_succ
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) (k : ℕ)
    (hsec : 0 ≤ ⟪stepDiff (z (k + 1)) (x (k + 1)), gradDiff (G (x (k + 2))) (G (x (k + 1)))⟫_ℝ) :
    αMin * ‖G (x (k + 2))‖ ≤ ‖p (k + 2)‖ ∧
      ‖p (k + 2)‖ ≤ gmopTrustKappa L γ τ αMax * ‖G (x (k + 2))‖ :=
  trustRegion_gmopDir hL hrun (hrun.toIsAlgProjSequence.x_succ_mem k) hsec

private def diagAffineOp (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u.ofLp 0 - 1, 10 * u.ofLp 1 - 1]

private noncomputable abbrev ceHalfspace : Set (EuclideanSpace ℝ (Fin 2)) :=
  MonotoneEquation.sepHalfspace 0 (WithLp.toLp 2 ![-1, 0])

private lemma diagAffineOp_first_step :
    let hne := MonotoneEquation.sepHalfspace_nonempty (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![-1, 0])
    let hclosed := MonotoneEquation.isClosed_sepHalfspace (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![-1, 0])
    let hconv := MonotoneEquation.convex_sepHalfspace (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![-1, 0])
    ceHalfspace ≠ Set.univ ∧ IsMonotoneOperator diagAffineOp ∧ IsLipschitzMapping 10 diagAffineOp ∧
      HasNonemptySolutionSet ceHalfspace diagAffineOp ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ ceHalfspace ∧
      armijoStep diagAffineOp (1 / 2) (3 / 20) (1 / 100) (1 / 100) 1 0 (-diagAffineOp 0) =
        3 / 20 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) +
        armijoStep diagAffineOp (1 / 2) (3 / 20) (1 / 100) (1 / 100) 1 0 (-diagAffineOp 0) •
          (-diagAffineOp 0) = WithLp.toLp 2 ![3 / 20, 3 / 20] ∧
      GameTheory.hilbertProjection ceHalfspace hne hclosed.isComplete hconv
        (solodovPoint (389 / 210) (diagAffineOp (WithLp.toLp 2 ![3 / 20, 3 / 20])) 0
          (WithLp.toLp 2 ![3 / 20, 3 / 20])) = WithLp.toLp 2 ![17 / 200, -1 / 20] := by
  dsimp only
  have hne := MonotoneEquation.sepHalfspace_nonempty (0 : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![-1, 0])
  have hclosed := MonotoneEquation.isClosed_sepHalfspace (0 : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![-1, 0])
  have hconv := MonotoneEquation.convex_sepHalfspace (0 : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 ![-1, 0])
  have huniv : ceHalfspace ≠ Set.univ := fun h ↦ by
    have hm : WithLp.toLp 2 ![-1, 0] ∈ ceHalfspace := by rw [h]; exact Set.mem_univ _
    exact MonotoneEquation.notMem_sepHalfspace_of_inner_pos (z := 0)
      (v := WithLp.toLp 2 ![-1, 0]) (x := WithLp.toLp 2 ![-1, 0]) (by
        rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_two]
        simp) hm
  have hmono : IsMonotoneOperator diagAffineOp := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [diagAffineOp, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
  have hlip : IsLipschitzMapping 10 diagAffineOp := ⟨by norm_num, fun u v ↦ by
    have hsq : ‖diagAffineOp u - diagAffineOp v‖ ^ 2 ≤ (10 * ‖u - v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [diagAffineOp, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg _))⟩
  have hsol : HasNonemptySolutionSet ceHalfspace diagAffineOp := by
    refine ⟨WithLp.toLp 2 ![1, 1 / 10], ?_, ?_⟩
    · rw [MonotoneEquation.mem_sepHalfspace_iff, sub_zero,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp
    · ext i; fin_cases i <;> simp [diagAffineOp]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ceHalfspace :=
    MonotoneEquation.self_mem_sepHalfspace 0 _
  set p₀ : EuclideanSpace ℝ (Fin 2) := -diagAffineOp 0
  have hls0 : SatisfiesLineSearch diagAffineOp (1 / 100) (1 / 100) 1 0 p₀ (3 / 20) := by
    rw [satisfiesLineSearch_iff]
    have hclamp : spectralClamp (1 / 100) 1
        ‖diagAffineOp ((0 : EuclideanSpace ℝ (Fin 2)) + (3 / 20 : ℝ) • p₀)‖ ≤ 1 :=
      spectralClamp_le (by norm_num) _
    have hp₀_sq : ‖p₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [p₀, diagAffineOp, PiLp.neg_apply, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    have hinner : ⟪diagAffineOp ((0 : EuclideanSpace ℝ (Fin 2)) + (3 / 20 : ℝ) • p₀), p₀⟫_ℝ =
        -(7 / 20) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [p₀, diagAffineOp, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hp₀_sq, hinner]
    nlinarith
  have hα₀ : armijoStep diagAffineOp (1 / 2) (3 / 20) (1 / 100) (1 / 100) 1 0 p₀ = 3 / 20 :=
    armijoStep_eq_init_of_satisfies hls0
  have hz₀_eq : (0 : EuclideanSpace ℝ (Fin 2)) +
      armijoStep diagAffineOp (1 / 2) (3 / 20) (1 / 100) (1 / 100) 1 0 p₀ • p₀ =
      WithLp.toLp 2 ![3 / 20, 3 / 20] := by
    rw [hα₀]; ext i; fin_cases i <;> simp [p₀, diagAffineOp]
  have hpt_eq : solodovPoint (389 / 210) (diagAffineOp (WithLp.toLp 2 ![3 / 20, 3 / 20])) 0
      (WithLp.toLp 2 ![3 / 20, 3 / 20]) = WithLp.toLp 2 ![17 / 200, -1 / 20] := by
    rw [solodovPoint_apply]; ext i
    fin_cases i <;>
      (simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq, dotProduct,
        Fin.sum_univ_two, diagAffineOp, sq_abs]; norm_num)
  have hx₁_mem : WithLp.toLp 2 ![17 / 200, -1 / 20] ∈ ceHalfspace := by
    rw [MonotoneEquation.mem_sepHalfspace_iff, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp; norm_num
  have hx₁_eq : GameTheory.hilbertProjection ceHalfspace hne hclosed.isComplete hconv
      (solodovPoint (389 / 210) (diagAffineOp (WithLp.toLp 2 ![3 / 20, 3 / 20])) 0
        (WithLp.toLp 2 ![3 / 20, 3 / 20])) = WithLp.toLp 2 ![17 / 200, -1 / 20] := by
    rw [hpt_eq]
    exact GameTheory.hilbertProjection_eq_self hne hclosed.isComplete hconv hx₁_mem
  exact ⟨huniv, hmono, hlip, hsol, h0_mem, hα₀, hz₀_eq, hx₁_eq⟩

/-- **Counterexample to the unconditional upper trust-region bound in Lemma 8**: on
`EuclideanSpace ℝ (Fin 2)` with the monotone `10`-Lipschitz affine map
`G(u, v) = (u - 1, 10 v - 1)`, the proper closed convex half-space `Γ = {w | 0 ≤ w₀}` containing
`0`, `x₀ = 0`, and the zero `(1, 1 / 10)` of `G`, and an exact Algorithm 1 step `(z₀, x₁, p₁)`,
we have `⟪s₀, y₀⟫_ℝ < 0` and `‖p₁‖ > gmopTrustKappa 10 (389 / 210) (8301 / 6000) 1 * ‖G x₁‖`. -/
theorem exists_trustRegion_gmopDir_counterexample :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
      (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      Γ ≠ Set.univ ∧ IsMonotoneOperator G ∧ IsLipschitzMapping 10 G ∧
      HasNonemptySolutionSet Γ G ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Γ ∧ x₀ ∈ Γ ∧
      let ρ : ℝ := 1 / 2
      let β : ℝ := 3 / 20
      let ζ : ℝ := 1 / 100
      let ζ₁ : ℝ := 1 / 100
      let ζ₂ : ℝ := 1
      let τ : ℝ := 8301 / 6000
      let αMin : ℝ := 1
      let αMax : ℝ := 1
      let γ : ℝ := 389 / 210
      let p₀ := -G x₀
      let α₀ := armijoStep G ρ β ζ ζ₁ ζ₂ x₀ p₀
      let z₀ := x₀ + α₀ • p₀
      let x₁ := GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
        (solodovPoint γ (G z₀) x₀ z₀)
      let s₀ := stepDiff z₀ x₀
      let v₀ := regGradDiff τ (gradDiff (G x₁) (G x₀)) s₀
      let p₁ := gmopDir 1 (gmopLambda αMin αMax s₀ v₀) s₀ v₀ p₀ (G x₁)
      0 < ρ ∧ ρ < 1 ∧ 0 < β ∧ 0 < ζ ∧ 0 < ζ₁ ∧ ζ₁ ≤ ζ₂ ∧ 0 < τ ∧
      0 < αMin ∧ αMin ≤ αMax ∧ 0 < γ ∧ γ < 2 ∧
      ⟪s₀, gradDiff (G x₁) (G x₀)⟫_ℝ < 0 ∧
      gmopTrustKappa 10 γ τ αMax * ‖G x₁‖ < ‖p₁‖ := by
  obtain ⟨huniv, hmono, hlip, hsol, h0_mem, -, hz₀_eq, hx₁_eq⟩ := diagAffineOp_first_step
  refine ⟨ceHalfspace, MonotoneEquation.sepHalfspace_nonempty 0 _,
    MonotoneEquation.isClosed_sepHalfspace 0 _, MonotoneEquation.convex_sepHalfspace 0 _,
    diagAffineOp, 0, huniv, hmono, hlip, hsol, h0_mem, h0_mem, ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, le_rfl, by norm_num, by norm_num, ?_⟩
  set p₀ : EuclideanSpace ℝ (Fin 2) := -diagAffineOp 0
  set z₀ : EuclideanSpace ℝ (Fin 2) :=
    (0 : EuclideanSpace ℝ (Fin 2)) +
      armijoStep diagAffineOp (1 / 2) (3 / 20) (1 / 100) (1 / 100) 1 0 p₀ • p₀
  set x₁ : EuclideanSpace ℝ (Fin 2) :=
    GameTheory.hilbertProjection ceHalfspace (MonotoneEquation.sepHalfspace_nonempty 0 _)
      (MonotoneEquation.isClosed_sepHalfspace 0 _).isComplete
      (MonotoneEquation.convex_sepHalfspace 0 _)
      (solodovPoint (389 / 210) (diagAffineOp z₀) 0 z₀)
  have hx₁' : x₁ = WithLp.toLp 2 ![17 / 200, -1 / 20] := by
    dsimp only [x₁]; rw [hz₀_eq]; exact hx₁_eq
  refine ⟨?_, ?_⟩
  · rw [stepDiff_apply, gradDiff_apply, hz₀_eq, hx₁',
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [diagAffineOp, PiLp.sub_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · set s₀ := stepDiff z₀ 0
    set v₀ := regGradDiff (8301 / 6000) (gradDiff (diagAffineOp x₁) (diagAffineOp 0)) s₀
    have hlam : gmopLambda 1 1 s₀ v₀ = 1 := by rw [gmopLambda_apply, spectralClamp_same]
    have hkappa_lt : gmopTrustKappa 10 (389 / 210) (8301 / 6000) 1 < 60 := by
      rw [gmopTrustKappa_apply]; norm_num
    have hgx₁_lt : ‖diagAffineOp x₁‖ < 2 := by
      have hsq : ‖diagAffineOp x₁‖ ^ 2 < 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx₁']
        simp only [diagAffineOp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        norm_num
      nlinarith [norm_nonneg (diagAffineOp x₁)]
    have hp₁_gt : 120 < ‖gmopDir 1 (gmopLambda 1 1 s₀ v₀) s₀ v₀ p₀ (diagAffineOp x₁)‖ := by
      have hsq : 120 ^ 2 < ‖gmopDir 1 (gmopLambda 1 1 s₀ v₀) s₀ v₀ p₀ (diagAffineOp x₁)‖ ^ 2 := by
        rw [gmopDir_succ, hlam, gmopStepDir_apply, gmopTheta_def, gmopTStar_def,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v₀, s₀, stepDiff_apply, regGradDiff_apply, gradDiff_apply, hz₀_eq, hx₁', p₀,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq, star_trivial,
          dotProduct, Fin.sum_univ_two, diagAffineOp, PiLp.add_apply, PiLp.sub_apply,
          PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      nlinarith [norm_nonneg (gmopDir 1 (gmopLambda 1 1 s₀ v₀) s₀ v₀ p₀ (diagAffineOp x₁))]
    have hkappa_pos : 0 ≤ gmopTrustKappa 10 (389 / 210) (8301 / 6000) 1 := by
      rw [gmopTrustKappa_apply]; norm_num
    nlinarith [norm_nonneg (diagAffineOp x₁)]

/-- **Disproof of uniform direction boundedness from Assumptions A1–A3 and sufficient descent**:
for every target bound `B > 0`, there exists a proper closed convex set `Γ ⊂ ℝ²`, a monotone
`10`-Lipschitz affine operator `G` with a solution in `Γ`, an initial point `x₀ ∈ Γ`, and valid
Algorithm 1 parameters (`τ = 83 / 60 + 1 / (600 * (B + 1))`) such that the first two iterates
satisfy sufficient descent `⟪G x_k, p_k⟫_ℝ ≤ -αMin * ‖G x_k‖ ^ 2` and uniform residual bounds
`‖G x₀‖ ≤ 2 ∧ ‖G x₁‖ ≤ 2`, yet `‖p₁‖ > B`. -/
theorem exists_unbounded_gmopDir_of_bounded_grad {B : ℝ} (hB : 0 < B) :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
      (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      Γ ≠ Set.univ ∧ IsMonotoneOperator G ∧ IsLipschitzMapping 10 G ∧
      HasNonemptySolutionSet Γ G ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Γ ∧ x₀ ∈ Γ ∧
      let ρ : ℝ := 1 / 2
      let β : ℝ := 3 / 20
      let ζ : ℝ := 1 / 100
      let ζ₁ : ℝ := 1 / 100
      let ζ₂ : ℝ := 1
      let τ : ℝ := 83 / 60 + 1 / (600 * (B + 1))
      let αMin : ℝ := 1
      let αMax : ℝ := 1
      let γ : ℝ := 389 / 210
      let p₀ := -G x₀
      let α₀ := armijoStep G ρ β ζ ζ₁ ζ₂ x₀ p₀
      let z₀ := x₀ + α₀ • p₀
      let x₁ := GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
        (solodovPoint γ (G z₀) x₀ z₀)
      let s₀ := stepDiff z₀ x₀
      let v₀ := regGradDiff τ (gradDiff (G x₁) (G x₀)) s₀
      let p₁ := gmopDir 1 (gmopLambda αMin αMax s₀ v₀) s₀ v₀ p₀ (G x₁)
      0 < ρ ∧ ρ < 1 ∧ 0 < β ∧ 0 < ζ ∧ 0 < ζ₁ ∧ ζ₁ ≤ ζ₂ ∧ 0 < τ ∧
      0 < αMin ∧ αMin ≤ αMax ∧ 0 < γ ∧ γ < 2 ∧
      ⟪G x₀, p₀⟫_ℝ ≤ -αMin * ‖G x₀‖ ^ 2 ∧
      ⟪G x₁, p₁⟫_ℝ ≤ -αMin * ‖G x₁‖ ^ 2 ∧
      ‖G x₀‖ ≤ 2 ∧ ‖G x₁‖ ≤ 2 ∧ B < ‖p₁‖ := by
  obtain ⟨huniv, hmono, hlip, hsol, h0_mem, -, hz₀_eq, hx₁_eq⟩ := diagAffineOp_first_step
  refine ⟨ceHalfspace, MonotoneEquation.sepHalfspace_nonempty 0 _,
    MonotoneEquation.isClosed_sepHalfspace 0 _, MonotoneEquation.convex_sepHalfspace 0 _,
    diagAffineOp, 0, huniv, hmono, hlip, hsol, h0_mem, h0_mem, ?_⟩
  dsimp only
  rw [hz₀_eq, hx₁_eq]
  have hB1_pos : 0 < B + 1 := by linarith
  have hτ_pos : 0 < 83 / 60 + 1 / (600 * (B + 1)) := by positivity
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hτ_pos,
    zero_lt_one, le_rfl, by norm_num, by norm_num, ?_⟩
  set p₀ : EuclideanSpace ℝ (Fin 2) := -diagAffineOp 0
  set z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 20, 3 / 20]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![17 / 200, -1 / 20]
  set τ : ℝ := 83 / 60 + 1 / (600 * (B + 1))
  set s₀ := stepDiff z₀ 0
  set v₀ := regGradDiff τ (gradDiff (diagAffineOp x₁) (diagAffineOp 0)) s₀
  set p₁ := gmopDir 1 (gmopLambda 1 1 s₀ v₀) s₀ v₀ p₀ (diagAffineOp x₁)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p₀]; rw [inner_neg_right, real_inner_self_eq_norm_sq]; linarith
  · exact descent_gmopDir_succ 0 1 1 s₀ v₀ p₀ (diagAffineOp x₁)
  · have hsq : ‖diagAffineOp 0‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [diagAffineOp, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (diagAffineOp 0)]
  · have hsq : ‖diagAffineOp x₁‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [x₁, diagAffineOp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (diagAffineOp x₁)]
  · have hlam : gmopLambda 1 1 s₀ v₀ = 1 := by rw [gmopLambda_apply, spectralClamp_same]
    have hpv_eq : ⟪p₀, v₀⟫_ℝ = 1 / (2000 * (B + 1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [v₀, s₀, z₀, x₁, p₀, stepDiff_apply, regGradDiff_apply, gradDiff_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, diagAffineOp]
      dsimp only [τ]
      field_simp [hB1_pos.ne']
      ring
    have hs_sq : ‖s₀‖ ^ 2 = 9 / 200 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [s₀, z₀, stepDiff_apply, PiLp.sub_apply, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      norm_num
    have hsv_eq : ⟪s₀, v₀⟫_ℝ = 3 / (40000 * (B + 1)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [v₀, s₀, z₀, x₁, stepDiff_apply, regGradDiff_apply, gradDiff_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, diagAffineOp]
      dsimp only [τ]
      field_simp [hB1_pos.ne']
      ring
    have ht_eq : gmopTStar 1 s₀ v₀ = 1 / (600 * (B + 1)) := by
      rw [gmopTStar_def, hs_sq, hsv_eq]
      field_simp [hB1_pos.ne']
      ring
    have hnum_eq : ⟪v₀ - gmopTStar 1 s₀ v₀ • s₀, diagAffineOp x₁⟫_ℝ = 13689 / 80000 := by
      rw [ht_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]
      simp only [v₀, s₀, z₀, x₁, stepDiff_apply, regGradDiff_apply, gradDiff_apply,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, diagAffineOp]
      dsimp only [τ]
      field_simp [hB1_pos.ne']
      ring
    have hθ_eq : gmopTheta 1 s₀ v₀ p₀ (diagAffineOp x₁) = (13689 / 40) * (B + 1) := by
      rw [gmopTheta_def, hnum_eq, hpv_eq]
      field_simp [hB1_pos.ne']
      ring
    have hg_sq : ‖diagAffineOp x₁‖ ^ 2 = 123489 / 40000 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [x₁, diagAffineOp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    have hgp_eq : ⟪diagAffineOp x₁, p₀⟫_ℝ = -(483 / 200) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [p₀, diagAffineOp, x₁, PiLp.neg_apply, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hp_diff : p₁.ofLp 0 - p₁.ofLp 1 =
        (117 / 200) * ((13689 / 40) * (B + 1) * (96600 / 123489) - 1) := by
      dsimp only [p₁]
      rw [gmopDir_succ, hlam, gmopStepDir_def, gmopM_def, hθ_eq, hg_sq, hgp_eq]
      simp only [p₀, diagAffineOp, x₁, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hcoord0 : |p₁.ofLp 0| ≤ ‖p₁‖ := PiLp.norm_apply_le p₁ 0
    have hcoord1 : |p₁.ofLp 1| ≤ ‖p₁‖ := PiLp.norm_apply_le p₁ 1
    have habs0 : p₁.ofLp 0 ≤ ‖p₁‖ := (le_abs_self _).trans hcoord0
    have habs1 : -p₁.ofLp 1 ≤ ‖p₁‖ := (neg_le_abs _).trans hcoord1
    have hlower : 2 * B < (117 / 200) * ((13689 / 40) * (B + 1) * (96600 / 123489) - 1) := by
      nlinarith
    linarith

/-! ### Main Global Convergence Theorems -/

private lemma liminf_nonneg_of_bounded_above {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hbdd : ∃ M, ∀ k, u k ≤ M) :
    0 ≤ Filter.liminf u atTop := by
  obtain ⟨M, hM⟩ := hbdd
  have hub : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨M, Eventually.of_forall (p := fun k : ℕ ↦ u k ≤ M) hM⟩
  exact Filter.le_liminf_of_le hub.isCoboundedUnder_ge
    (Eventually.of_forall (p := fun k : ℕ ↦ 0 ≤ u k) hu)

private lemma exists_bound_norm_op_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hdesc : ∃ cDesc > 0, ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2) :
    ∃ M_G > 0, ∀ k, ‖G (x k)‖ ≤ M_G := by
  obtain ⟨R_x, _, hRx⟩ := exists_bound_norm_of_isAlgProjSequence hrun hsol hmono hcont hdesc
  obtain ⟨C_G, hCG⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x).exists_bound_of_continuousOn
      hcont.continuousOn
  refine ⟨max 1 C_G, by positivity, fun k ↦ ?_⟩
  have hx_mem : x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hRx k
  exact (hCG (x k) hx_mem).trans (le_max_right 1 C_G)

private lemma eventually_step_lt_init_of_liminf_pos
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)}
    {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G)
    {cDesc : ℝ} (hc : 0 < cDesc) (hdesc : ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2)
    (hstep_lim : Tendsto (fun k ↦ α k * ‖p k‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hge : ∃ N, ∀ k ≥ N, ε < ‖G (x k)‖) :
    ∃ M, (∀ k ≥ M, ε < ‖G (x k)‖) ∧ (∀ k ≥ M, α k < β) ∧
      Tendsto (fun k ↦ α (k + M)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := hge
  have hdec := strict_descent_forall hrun.gx_ne_zero hc hdesc
  have hp_lb : ∀ k ≥ N, cDesc * ε ≤ ‖p k‖ := fun k hk ↦ by
    have h1 := mul_norm_le_norm_of_inner_le cDesc (hdesc k)
    have h2 : cDesc * ε ≤ cDesc * ‖G (x k)‖ := mul_le_mul_of_nonneg_left (hN k hk).le hc.le
    linarith
  have hα_shift : Tendsto (fun k ↦ α (k + N)) atTop (𝓝 0) := by
    have hshift_prod : Tendsto (fun k ↦ α (k + N) * ‖p (k + N)‖) atTop (𝓝 0) :=
      hstep_lim.comp (tendsto_add_atTop_nat N)
    have hsq : Tendsto (fun k ↦ α (k + N) * (cDesc * ε)) atTop (𝓝 0) :=
      squeeze_zero
        (fun k ↦ mul_nonneg (hrun.step_properties hcont hdec (k + N)).1.le (by positivity))
        (fun k ↦ mul_le_mul_of_nonneg_left (hp_lb (k + N) (Nat.le_add_left N k))
          (hrun.step_properties hcont hdec (k + N)).1.le)
        hshift_prod
    have hinv : Tendsto (fun k ↦ α (k + N) * (cDesc * ε) * (cDesc * ε)⁻¹) atTop (𝓝 0) := by
      simpa using hsq.mul_const (cDesc * ε)⁻¹
    refine hinv.congr fun k ↦ ?_
    exact mul_inv_cancel_right₀ (mul_ne_zero hc.ne' hε.ne') _
  have hlt_ev := (tendsto_order.mp hα_shift).2 β hrun.β_pos
  rw [Filter.eventually_atTop] at hlt_ev
  obtain ⟨K, hK⟩ := hlt_ev
  refine ⟨K + N, fun k hk ↦ hN k (by omega), fun k hk ↦ ?_, ?_⟩
  · have hsub : k = (k - N) + N := (Nat.sub_add_cancel (by omega)).symm
    rw [hsub]; exact hK (k - N) (by omega)
  · have heq : (fun k ↦ α (k + (K + N))) = (fun k ↦ α ((k + K) + N)) := by
      ext k; congr 1; omega
    rw [heq]; exact hα_shift.comp (tendsto_add_atTop_nat K)

/-- **Theorem 1 — Global convergence of `GMOPCGM` without
Lipschitz continuity**: under `HasNonemptySolutionSet Γ G`, `IsMonotoneOperator G`, `Continuous G`,
and uniform boundedness of `{p k}`, `Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0`. -/
theorem liminf_norm_gmop_eq_zero
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G) (hcont : Continuous G)
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0 := by
  have hseq := hrun.toIsAlgProjSequence
  obtain ⟨cDesc, hc, hdesc⟩ := gmop_uniform_descent hrun
  obtain ⟨M_G, _, hMG⟩ :=
    exists_bound_norm_op_of_isAlgProjSequence hseq hsol hmono hcont ⟨cDesc, hc, hdesc⟩
  have hnonneg : 0 ≤ Filter.liminf (fun k ↦ ‖G (x k)‖) atTop :=
    liminf_nonneg_of_bounded_above (fun k ↦ norm_nonneg _) ⟨M_G, hMG⟩
  refine le_antisymm ?_ hnonneg
  by_contra! hpos
  set ε : ℝ := Filter.liminf (fun k ↦ ‖G (x k)‖) atTop / 2
  have hε : 0 < ε := half_pos hpos
  have hlb : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ‖G (x k)‖) :=
    ⟨0, Eventually.of_forall (p := fun k : ℕ ↦ 0 ≤ ‖G (x k)‖) fun k ↦ norm_nonneg (G (x k))⟩
  have hev : ∀ᶠ k in atTop, ε < ‖G (x k)‖ :=
    Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hlb
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM_gt, hM_lt, hα_lim⟩ := eventually_step_lt_init_of_liminf_pos hseq hcont hc hdesc
    (tendsto_step_mul_norm_gmop hrun hsol hmono hcont hp_bdd) hε hev
  obtain ⟨R_x, _, hRx⟩ :=
    exists_bound_norm_of_isAlgProjSequence hseq hsol hmono hcont ⟨cDesc, hc, hdesc⟩
  obtain ⟨C_p, hCp⟩ := hp_bdd
  set C_p' : ℝ := max 0 C_p
  have hcomp : IsCompact
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) C_p') :=
    (isCompact_closedBall 0 R_x).prod (isCompact_closedBall 0 C_p')
  obtain ⟨⟨xBar, pBar⟩, -, φ, hφ, hsub⟩ :=
    hcomp.tendsto_subseq (x := fun j ↦ (x (j + M), p (j + M))) fun j ↦
      ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hRx (j + M),
       by rw [Metric.mem_closedBall, dist_zero_right]
          exact (hCp (j + M)).trans (le_max_right 0 C_p)⟩
  have hx_sub : Tendsto (fun j ↦ x (φ j + M)) atTop (𝓝 xBar) :=
    (continuous_fst.tendsto _).comp hsub
  have hp_sub : Tendsto (fun j ↦ p (φ j + M)) atTop (𝓝 pBar) :=
    (continuous_snd.tendsto _).comp hsub
  have hα_sub : Tendsto (fun j ↦ α (φ j + M)) atTop (𝓝 0) :=
    hα_lim.comp hφ.tendsto_atTop
  have hα_div_sub : Tendsto (fun j ↦ α (φ j + M) / ρ) atTop (𝓝 0) := by
    simpa [zero_div] using hα_sub.div_const ρ
  have htrial_sub : Tendsto (fun j ↦ x (φ j + M) + (α (φ j + M) / ρ) • p (φ j + M))
      atTop (𝓝 xBar) := by
    simpa using hx_sub.add (hα_div_sub.smul hp_sub)
  have hlhs_sub : Tendsto
      (fun j ↦ -⟪G (x (φ j + M) + (α (φ j + M) / ρ) • p (φ j + M)), p (φ j + M)⟫_ℝ)
      atTop (𝓝 (-⟪G xBar, pBar⟫_ℝ)) :=
    ((hcont.tendsto xBar).comp htrial_sub).inner hp_sub |>.neg
  have hrhs_sub : Tendsto
      (fun j ↦ ζ * (α (φ j + M) / ρ) * ‖p (φ j + M)‖ ^ 2 * ζ₂)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ ζ * (α (φ j + M) / ρ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hα_div_sub
    have h2 : Tendsto (fun j ↦ ‖p (φ j + M)‖ ^ 2) atTop (𝓝 (‖pBar‖ ^ 2)) :=
      (hp_sub.norm).pow 2
    simpa using (h1.mul h2).mul tendsto_const_nhds
  have hdec := strict_descent_forall hseq.gx_ne_zero hc hdesc
  have hviol_le : ∀ j,
      -⟪G (x (φ j + M) + (α (φ j + M) / ρ) • p (φ j + M)), p (φ j + M)⟫_ℝ ≤
        ζ * (α (φ j + M) / ρ) * ‖p (φ j + M)‖ ^ 2 * ζ₂ := fun j ↦ by
    have hk_ge : M ≤ φ j + M := Nat.le_add_left M (φ j)
    have hnot := (hseq.step_properties hcont hdec (φ j + M)).2.2.2 (hM_lt (φ j + M) hk_ge)
    exact (neg_inner_lt_of_not_satisfiesLineSearch hrun.ζ_pos.le
      (div_nonneg (hseq.step_properties hcont hdec (φ j + M)).1.le hrun.ρ_pos.le)
      hrun.ζ₁_le_ζ₂ hnot).le
  have hlim_nonpos : -⟪G xBar, pBar⟫_ℝ ≤ 0 := le_of_tendsto_of_tendsto' hlhs_sub hrhs_sub hviol_le
  have hdesc_sub : Tendsto (fun j ↦ ⟪G (x (φ j + M)), p (φ j + M)⟫_ℝ)
      atTop (𝓝 ⟪G xBar, pBar⟫_ℝ) :=
    ((hcont.tendsto xBar).comp hx_sub).inner hp_sub
  have hdesc_le : ∀ j, ⟪G (x (φ j + M)), p (φ j + M)⟫_ℝ ≤ -cDesc * ε ^ 2 := fun j ↦ by
    have hk_ge : M ≤ φ j + M := Nat.le_add_left M (φ j)
    have hgt := (hM_gt (φ j + M) hk_ge).le
    have hsq : ε ^ 2 ≤ ‖G (x (φ j + M))‖ ^ 2 := pow_le_pow_left₀ hε.le hgt 2
    nlinarith [hdesc (φ j + M)]
  have hlim_neg : ⟪G xBar, pBar⟫_ℝ ≤ -cDesc * ε ^ 2 := le_of_tendsto' hdesc_sub hdesc_le
  have hce_pos : 0 < cDesc * ε ^ 2 := mul_pos hc (sq_pos_of_pos hε)
  linarith

private lemma gmop_bounded_dir_of_secant_nonneg
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G)
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hx0 : x 0 ∈ Γ)
    (hsec : ∀ k, 0 ≤ ⟪stepDiff (z k) (x k), gradDiff (G (x (k + 1))) (G (x k))⟫_ℝ) :
    ∃ C_p, ∀ k, ‖p k‖ ≤ C_p := by
  obtain ⟨cDesc, hc, hdesc⟩ := gmop_uniform_descent hrun
  obtain ⟨M_G, hMG_pos, hMG⟩ := exists_bound_norm_op_of_isAlgProjSequence
    hrun.toIsAlgProjSequence hsol hmono hL.continuous ⟨cDesc, hc, hdesc⟩
  set κ := gmopTrustKappa L γ τ αMax
  have hκ_pos : 0 < κ := by
    have hα_max : 0 < αMax := lt_of_lt_of_le hrun.αMin_pos hrun.αMin_le_αMax
    have hnum : 0 ≤ L * γ + τ := by
      have := hL.pos; have := hrun.γ_pos; have := hrun.τ_pos; positivity
    have hdiv : 0 ≤ (L * γ + τ) / τ := div_nonneg hnum hrun.τ_pos.le
    dsimp only [κ]
    exact add_pos_of_pos_of_nonneg hα_max (by positivity)
  refine ⟨max ‖p 0‖ (κ * M_G), fun k ↦ ?_⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    have hxk : x k ∈ Γ := by
      cases k with
      | zero => exact hx0
      | succ k => exact hrun.toIsAlgProjSequence.x_succ_mem k
    have htr := (trustRegion_gmopDir hL hrun hxk (hsec k)).2
    have hmul : κ * ‖G (x (k + 1))‖ ≤ κ * M_G :=
      mul_le_mul_of_nonneg_left (hMG (k + 1)) hκ_pos.le
    exact (htr.trans hmul).trans (le_max_right _ _)

/-- Trust-region corollary of Theorem 1: when `G` is `L`-Lipschitz,
`x 0 ∈ Γ`, and `0 ≤ ⟪s_k, y_k⟫_ℝ` for all `k`, boundedness of `{p k}` holds automatically via
`trustRegion_gmopDir` and `Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0`. -/
theorem liminf_norm_gmop_eq_zero_of_secant_nonneg
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G)
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hx0 : x 0 ∈ Γ)
    (hsec : ∀ k, 0 ≤ ⟪stepDiff (z k) (x k), gradDiff (G (x (k + 1))) (G (x k))⟫_ℝ) :
    Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0 :=
  liminf_norm_gmop_eq_zero hsol hmono hL.continuous hrun
    (gmop_bounded_dir_of_secant_nonneg hL hsol hmono hrun hx0 hsec)

private lemma liminf_norm_eq_zero_of_lipschitz_of_isAlgProjSequence
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G)
    {cDesc : ℝ} (hc : 0 < cDesc) (hdesc : ∀ k, ⟪G (x k), p k⟫_ℝ ≤ -cDesc * ‖G (x k)‖ ^ 2)
    (hγ : ∃ γMin γMax, 0 < γMin ∧ γMax < 2 ∧ ∀ k, γSeq k ∈ Icc γMin γMax)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0 := by
  obtain ⟨M_G, _, hMG⟩ :=
    exists_bound_norm_op_of_isAlgProjSequence hrun hsol hmono hL.continuous ⟨cDesc, hc, hdesc⟩
  have hnonneg : 0 ≤ Filter.liminf (fun k ↦ ‖G (x k)‖) atTop :=
    liminf_nonneg_of_bounded_above (fun k ↦ norm_nonneg _) ⟨M_G, hMG⟩
  refine le_antisymm ?_ hnonneg
  by_contra! hpos
  set ε : ℝ := Filter.liminf (fun k ↦ ‖G (x k)‖) atTop / 2
  have hε : 0 < ε := half_pos hpos
  have hlb : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ ‖G (x k)‖) :=
    ⟨0, Eventually.of_forall (p := fun k : ℕ ↦ 0 ≤ ‖G (x k)‖) fun k ↦ norm_nonneg (G (x k))⟩
  have hev : ∀ᶠ k in atTop, ε < ‖G (x k)‖ :=
    Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hlb
  rw [Filter.eventually_atTop] at hev
  have hstep_lim := tendsto_step_mul_norm_of_bounded_dir hrun hsol hmono hL.continuous
    ⟨cDesc, hc, hdesc⟩ hγ hp_bdd
  obtain ⟨M, hM_gt, hM_lt, -⟩ :=
    eventually_step_lt_init_of_liminf_pos hrun hL.continuous hc hdesc hstep_lim hε hev
  obtain ⟨C_p, hCp⟩ := hp_bdd
  set C_p' : ℝ := max 0 C_p
  have hζ₂_nonneg : 0 ≤ ζ₂ := le_trans hrun.ζ₁_pos.le hrun.ζ₁_le_ζ₂
  set cLip : ℝ := ((L + ζ * ζ₂) / (ρ * cDesc)) * C_p'
  have hcLip_nonneg : 0 ≤ cLip := by
    have := hL.pos; have := hrun.ζ_pos; have := hrun.ρ_pos; positivity
  have hdec := strict_descent_forall hrun.gx_ne_zero hc hdesc
  have hsq_le : ∀ k ≥ M, ‖G (x k)‖ ^ 2 ≤ cLip * (α k * ‖p k‖) := by
    intro k hk
    have hlt_β : armijoStep G ρ β ζ ζ₁ ζ₂ (x k) (p k) < β := by
      rw [← hrun.α_eq k]; exact hM_lt k hk
    have hviol := lipschitz_violated_linesearch_bound hL hrun.ρ_pos hrun.ρ_lt_one hrun.β_pos
      hrun.ζ_pos hrun.ζ₁_le_ζ₂ hc (hrun.gx_ne_zero k) (hdesc k) hlt_β
    rw [← hrun.α_eq k] at hviol
    have hα_pos : 0 < α k := (hrun.step_properties hL.continuous hdec k).1
    have hp_le : ‖p k‖ ≤ C_p' := (hCp k).trans (le_max_right 0 C_p)
    have hquad : ((L + ζ * ζ₂) / ρ) * α k * ‖p k‖ ^ 2 ≤
        ((L + ζ * ζ₂) / ρ) * C_p' * (α k * ‖p k‖) := by
      have hcoef : 0 ≤ ((L + ζ * ζ₂) / ρ) * (α k * ‖p k‖) := by
        have := hL.pos; have := hrun.ζ_pos; have := hrun.ρ_pos; positivity
      calc ((L + ζ * ζ₂) / ρ) * α k * ‖p k‖ ^ 2
          = (((L + ζ * ζ₂) / ρ) * (α k * ‖p k‖)) * ‖p k‖ := by ring
        _ ≤ (((L + ζ * ζ₂) / ρ) * (α k * ‖p k‖)) * C_p' :=
            mul_le_mul_of_nonneg_left hp_le hcoef
        _ = ((L + ζ * ζ₂) / ρ) * C_p' * (α k * ‖p k‖) := by ring
    have hdiv := div_le_div_of_nonneg_right (hviol.trans hquad) hc.le
    calc ‖G (x k)‖ ^ 2
        = (cDesc * ‖G (x k)‖ ^ 2) / cDesc := by field_simp [hc.ne']
      _ ≤ (((L + ζ * ζ₂) / ρ) * C_p' * (α k * ‖p k‖)) / cDesc := hdiv
      _ = cLip * (α k * ‖p k‖) := by dsimp [cLip]; ring
  have hrhs_lim : Tendsto (fun k ↦ cLip * (α (k + M) * ‖p (k + M)‖)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hstep_lim.comp (tendsto_add_atTop_nat M))
  have hrhs_ev := (tendsto_order.mp hrhs_lim).2 (ε ^ 2) (sq_pos_of_pos hε)
  rw [Filter.eventually_atTop] at hrhs_ev
  obtain ⟨K, hK⟩ := hrhs_ev
  specialize hK K le_rfl
  have hk_ge : M ≤ K + M := Nat.le_add_left M K
  have hgt_sq : ε ^ 2 ≤ ‖G (x (K + M))‖ ^ 2 :=
    pow_le_pow_left₀ hε.le (hM_gt (K + M) hk_ge).le 2
  linarith [hsq_le (K + M) hk_ge]

/-- **Theorem 2 — Alternative global convergence proof for
`GMOPCGM` under Lipschitz continuity**: via the Lipschitz Armijo step-size inequality. -/
theorem liminf_norm_gmop_eq_zero_of_lipschitz
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G)
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0 := by
  obtain ⟨cDesc, hc, hdesc⟩ := gmop_uniform_descent hrun
  exact liminf_norm_eq_zero_of_lipschitz_of_isAlgProjSequence hL hrun.toIsAlgProjSequence
    hsol hmono hc hdesc ⟨γ, γ, hrun.γ_pos, hrun.γ_lt_two, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩ hp_bdd

/-- Trust-region corollary of Theorem 2. -/
theorem liminf_norm_gmop_eq_zero_of_lipschitz_of_secant_nonneg
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G)
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hx0 : x 0 ∈ Γ)
    (hsec : ∀ k, 0 ≤ ⟪stepDiff (z k) (x k), gradDiff (G (x (k + 1))) (G (x k))⟫_ℝ) :
    Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0 :=
  liminf_norm_gmop_eq_zero_of_lipschitz hL hsol hmono hrun
    (gmop_bounded_dir_of_secant_nonneg hL hsol hmono hrun hx0 hsec)

/-- **Theorem 3 — Global convergence of `GCGPM`**: under
`HasNonemptySolutionSet Γ G`, `IsMonotoneOperator G`, `IsLipschitzMapping L G`,
`(1 + τ) / 2 < αMin`, and uniform boundedness of `{p k}`,
`Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0`. -/
theorem liminf_norm_gcgpm_eq_zero
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty} {hclosed : IsClosed Γ}
    {hconv : Convex ℝ Γ} {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hL : IsLipschitzMapping L G) {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hsol : HasNonemptySolutionSet Γ G) (hmono : IsMonotoneOperator G)
    (hα : (1 + τ) / 2 < αMin)
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Filter.liminf (fun k ↦ ‖G (x k)‖) atTop = 0 := by
  obtain ⟨cDesc, hc, hdesc⟩ := gcgpm_uniform_descent hrun hα
  exact liminf_norm_eq_zero_of_lipschitz_of_isAlgProjSequence hL hrun.toIsAlgProjSequence
    hsol hmono hc hdesc ⟨γ, γ, hrun.γ_pos, hrun.γ_lt_two, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩ hp_bdd

end Papers.arxiv_2605_15570
