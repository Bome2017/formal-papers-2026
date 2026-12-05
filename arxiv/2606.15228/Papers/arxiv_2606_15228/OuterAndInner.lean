module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael C. Dallaston, "Self-similar smoothing of a discontinuity by degenerate cross-diffusion",
arXiv:2606.15228 (2026), https://arxiv.org/abs/2606.15228. Original paper copyright (c) 2026
Michael C. Dallaston, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_15228.Defs
public import Papers.arxiv_2606_15228.MatchingAndSeries
public import Papers.arxiv_2606_15228.NegativeAsymptotics

/-!
# Outer and Inner Asymptotic Regions and Matched Series (`arXiv:2606.15228`, Sections 3.2–3.4)

Formalization of the outer rescaled hierarchy (Section 3.2), the inner autonomous problem and its
implicit logarithmic-integral solution (Section 3.3), and the combined two-term logarithmic series
and numerical-fit relations (Sections 3.3–3.4) for Michael C. Dallaston's analysis of degenerate
cross-diffusion (`arXiv:2606.15228`).

## Main declarations

- **Outer scaling and perturbation hierarchy (Section 3.2)**:
  - `CrossDiffusion.IsOuterRescaledSolOn`, `CrossDiffusion.isOuterRescaledSolOn_def`,
    `CrossDiffusion.isOuterRescaledSolOn_iff`, `CrossDiffusion.IsOuterRescaledSolOn.mono`.
  - `CrossDiffusion.isSimilarityOdeSolOn_iff_isOuterRescaledSolOn`,
    `CrossDiffusion.isIdealizedCrossDiffusionSol_iff_isOuterRescaledSolOn`: exact equivalence
    between the similarity ODE (and PDE) on `δ '' S` and the outer rescaled ODE system on `S`.
  - `CrossDiffusion.outerG0`, `CrossDiffusion.outerG1`, `CrossDiffusion.outerF0`,
    `CrossDiffusion.outerF1`, `CrossDiffusion.outerG2`, `CrossDiffusion.outerG3`, together with
    `_def` and `_apply` APIs.
  - `CrossDiffusion.outer_first_ode_and_bc`, `CrossDiffusion.outer_next_ode_and_bc`: ODE and
    boundary-condition verification for `(f₀, g₀, f₁, g₁)` and `(g₂, g₃)`.
  - `CrossDiffusion.eq_outerF0_of_ode`, `CrossDiffusion.eq_outerF1_of_ode`,
    `CrossDiffusion.eq_outerG2_of_ode`, `CrossDiffusion.eq_outerG3_of_ode`: uniqueness on `[0, ξ₀)`.
- **Inner scaling, reduction, and global `li`/`Ei` solution (Section 3.3)**:
  - `CrossDiffusion.IsInnerOdeSolOn`, `CrossDiffusion.isInnerOdeSolOn_def`,
    `CrossDiffusion.isInnerOdeSolOn_iff`, `CrossDiffusion.IsInnerOdeSolOn.mono`.
  - `CrossDiffusion.inner_rescaling_exact`: exact ODE transformation under
    `ξ = ξ* + δ⁻² ε z`, `f(δ ξ) = ε fHat(z)`, `g(δ ξ) = δ² gHat(z)`.
  - `CrossDiffusion.isInnerOdeSol_reduction`: exact first integration reducing any positive global
    inner ODE solution with `fHat → 1` and `fHat' → 0` at `+∞` to `gHat = ξ*² log fHat` and
    `fHat' = -ξ* log fHat`.
  - `CrossDiffusion.innerPhi`, `CrossDiffusion.strictAntiOn_innerPhi`,
    `CrossDiffusion.tendsto_innerPhi_nhdsGT_one`, `CrossDiffusion.tendsto_innerPhi_atTop`,
    `CrossDiffusion.existsUnique_innerPhi`.
  - `CrossDiffusion.innerF`, `CrossDiffusion.innerG`, `CrossDiffusion.one_lt_innerF`,
    `CrossDiffusion.innerPhi_innerF`, `CrossDiffusion.innerPhi_innerF_cauchyExpIntegral`,
    `CrossDiffusion.innerF_eq_iff`, `CrossDiffusion.continuous_innerF`,
    `CrossDiffusion.hasDerivAt_innerF`, `CrossDiffusion.isInnerOdeSolOn_innerF_innerG`,
    `CrossDiffusion.tendsto_innerF_atTop`, `CrossDiffusion.tendsto_deriv_innerF_atTop`,
    `CrossDiffusion.tendsto_innerG_atTop`, `CrossDiffusion.isInnerOdeSol_reduction_innerF`.
- **Combined explicit two-term series and numerical fit (Sections 3.3–3.4)**:
  - `CrossDiffusion.deltaTwoTerm_explicit`, `CrossDiffusion.deltaTwoTerm_repaired_ne_printed`,
    `CrossDiffusion.etaStarTwoTerm_explicit`, `CrossDiffusion.a1TwoTerm_explicit`,
    `CrossDiffusion.exists_twoTerm_explicit_witness`.
  - `CrossDiffusion.outerNumericalFit_eq`, `CrossDiffusion.outerNumericalFit_g_ne_printed`.

## Source correspondence

- `article.tex`:
  - Section 3.2 (`\label{eq:odeInXi}`, `\label{eq:outerProblemFirst}`,
    `\label{eq:outerSolutionFirst}`, `\label{eq:outerProblemNext}`, `\label{eq:outerSolutionNext}`,
    lines 290–347): Eq. (22)–(26).
  - Section 3.3 (`\label{eq:innerProblem1}`, `\label{eq:innerProblem2}`,
    `\label{eq:innerSolution}`, `\label{eq:finalSeries}`, lines 348–423): Eq. (27)–(29), (33a–c).
  - Section 3.4 (`\label{eq:outerNumericalFit}`, lines 438–442): Eq. (35).

-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2606_15228

/-! ### 1. Outer Scaling and Perturbation Hierarchy (Section 3.2) -/

section OuterRescaling

/-- Outer rescaled ODE system `F - ξ F' = G`, `(F G')' = -δ² ξ G'` on `S ⊆ ℝ` under the scaling
`η = δ ξ`, `F(ξ) = f(δ ξ)`, `G(ξ) = g(δ ξ)`. -/
def IsOuterRescaledSolOn (δ : ℝ) (F G : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ξ ∈ S,
    DifferentiableAt ℝ F ξ ∧
      DifferentiableAt ℝ G ξ ∧
      DifferentiableAt ℝ (fun ζ ↦ F ζ * deriv G ζ) ξ ∧
      F ξ - ξ * deriv F ξ = G ξ ∧
      deriv (fun ζ ↦ F ζ * deriv G ζ) ξ = -(δ ^ 2 * ξ * deriv G ξ)

/-- Definitional equality for `CrossDiffusion.IsOuterRescaledSolOn`. -/
theorem isOuterRescaledSolOn_def (δ : ℝ) (F G : ℝ → ℝ) (S : Set ℝ) :
    IsOuterRescaledSolOn δ F G S =
      (∀ ξ ∈ S,
        DifferentiableAt ℝ F ξ ∧
          DifferentiableAt ℝ G ξ ∧
          DifferentiableAt ℝ (fun ζ ↦ F ζ * deriv G ζ) ξ ∧
          F ξ - ξ * deriv F ξ = G ξ ∧
          deriv (fun ζ ↦ F ζ * deriv G ζ) ξ = -(δ ^ 2 * ξ * deriv G ξ)) :=
  rfl

/-- Characterization of `CrossDiffusion.IsOuterRescaledSolOn`. -/
@[simp, grind =]
theorem isOuterRescaledSolOn_iff {δ : ℝ} {F G : ℝ → ℝ} {S : Set ℝ} :
    IsOuterRescaledSolOn δ F G S ↔
      ∀ ξ ∈ S,
        DifferentiableAt ℝ F ξ ∧
          DifferentiableAt ℝ G ξ ∧
          DifferentiableAt ℝ (fun ζ ↦ F ζ * deriv G ζ) ξ ∧
          F ξ - ξ * deriv F ξ = G ξ ∧
          deriv (fun ζ ↦ F ζ * deriv G ζ) ξ = -(δ ^ 2 * ξ * deriv G ξ) :=
  Iff.rfl

/-- Domain monotonicity for outer rescaled ODE solutions. -/
theorem IsOuterRescaledSolOn.mono {δ : ℝ} {F G : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsOuterRescaledSolOn δ F G S₂) (hsub : S₁ ⊆ S₂) : IsOuterRescaledSolOn δ F G S₁ :=
  fun ξ hξ ↦ h ξ (hsub hξ)

private lemma hasDerivAt_affine_comp {φ : ℝ → ℝ} {a b x d : ℝ}
    (hφ : HasDerivAt φ d (a + b * x)) :
    HasDerivAt (fun ζ : ℝ ↦ φ (a + b * ζ)) (d * b) x := by
  have hlin : HasDerivAt (fun ζ : ℝ ↦ a + b * ζ) b x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul b).const_add a
  exact hφ.comp x hlin

private lemma isOpen_affine_image {S : Set ℝ} (hS : IsOpen S) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    IsOpen ((fun z : ℝ ↦ a + b * z) '' S) := by
  have heq : (fun z : ℝ ↦ a + b * z) '' S = (fun ξ : ℝ ↦ (ξ - a) / b) ⁻¹' S := by
    ext ξ
    refine ⟨?_, fun hξ ↦ ⟨(ξ - a) / b, hξ, by field_simp [hb]; ring⟩⟩
    rintro ⟨z, hz, rfl⟩
    simpa [Set.mem_preimage, add_sub_cancel_left, mul_div_cancel_left₀ _ hb] using hz
  rw [heq]
  exact hS.preimage ((continuous_id.sub continuous_const).div_const b)

private lemma hasDerivAt_affine_pullback {S : Set ℝ} (hS : IsOpen S) {a b s z : ℝ} (hs : s ≠ 0)
    {φ ψ : ℝ → ℝ} (hz : z ∈ S) (hrel : ∀ w ∈ S, φ (a + b * w) = s * ψ w)
    (hφ : DifferentiableAt ℝ φ (a + b * z)) :
    HasDerivAt ψ (s⁻¹ * (deriv φ (a + b * z) * b)) z := by
  have hev : ψ =ᶠ[𝓝 z] fun w ↦ s⁻¹ * φ (a + b * w) := by
    filter_upwards [hS.mem_nhds hz] with w hw
    rw [hrel w hw]; field_simp [hs]
  exact ((hasDerivAt_affine_comp hφ.hasDerivAt).const_mul s⁻¹).congr_of_eventuallyEq hev

private lemma hasDerivAt_affine_pushforward {S : Set ℝ} (hS : IsOpen S) {a b s z : ℝ}
    (hb : b ≠ 0) {φ ψ : ℝ → ℝ} (hz : z ∈ S) (hrel : ∀ w ∈ S, φ (a + b * w) = s * ψ w)
    (hψ : DifferentiableAt ℝ ψ z) :
    HasDerivAt φ (s * (deriv ψ z * b⁻¹)) (a + b * z) := by
  have hT := isOpen_affine_image hS a hb
  have hev : φ =ᶠ[𝓝 (a + b * z)] fun ξ ↦ s * ψ ((ξ - a) / b) := by
    filter_upwards [hT.mem_nhds ⟨z, hz, rfl⟩] with ξ ⟨w, hw, hξ⟩
    rw [← hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ hb, hrel w hw]
  have hbase : HasDerivAt ψ (deriv ψ z) ((a + b * z - a) / b) := by
    simpa [add_sub_cancel_left, mul_div_cancel_left₀ _ hb] using hψ.hasDerivAt
  have hlin : HasDerivAt (fun τ : ℝ ↦ (τ - a) / b) b⁻¹ (a + b * z) := by
    simpa only [one_div] using ((hasDerivAt_id' (a + b * z)).sub_const a).div_const b
  exact ((hbase.comp (a + b * z) hlin).const_mul s).congr_of_eventuallyEq hev

/-- Exact equivalence between the similarity ODE system on `δ '' S` and the outer rescaled ODE
system on `S` for `δ > 0` and an open set `S` (in particular for `S ⊆ (0, ∞)`). -/
theorem isSimilarityOdeSolOn_iff_isOuterRescaledSolOn {f g : ℝ → ℝ} {S : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hS : IsOpen S) :
    IsSimilarityOdeSolOn f g ((fun ξ ↦ δ * ξ) '' S) ↔
      IsOuterRescaledSolOn δ (fun ξ ↦ f (δ * ξ)) (fun ξ ↦ g (δ * ξ)) S := by
  rw [isSimilarityOdeSolOn_iff, isOuterRescaledSolOn_iff]
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hf_rel : ∀ z ∈ S, f (0 + δ * z) = 1 * f (δ * z) := fun z _ ↦ by simp
  have hg_rel : ∀ z ∈ S, g (0 + δ * z) = 1 * g (δ * z) := fun z _ ↦ by simp
  constructor
  · intro hSim ξ hξ
    obtain ⟨hf_at, hg_at, hfg_at, heq1, heq2⟩ := hSim (δ * ξ) ⟨ξ, hξ, rfl⟩
    have hF_hd := hasDerivAt_affine_pullback hS one_ne_zero hξ hf_rel (by simpa using hf_at)
    have hG_hd_all : ∀ ζ ∈ S, HasDerivAt (fun τ ↦ g (δ * τ)) (1⁻¹ * (deriv g (0 + δ * ζ) * δ)) ζ :=
      fun ζ hζ ↦ hasDerivAt_affine_pullback hS one_ne_zero hζ hg_rel
        (by simpa using (hSim (δ * ζ) ⟨ζ, hζ, rfl⟩).2.1)
    have hG_hd := hG_hd_all ξ hξ
    have hflux_rel :
        ∀ ζ ∈ S, (fun τ ↦ f τ * deriv g τ) (0 + δ * ζ) =
          δ⁻¹ * (f (δ * ζ) * deriv (fun τ ↦ g (δ * τ)) ζ) := by
      intro ζ hζ
      dsimp only
      rw [(hG_hd_all ζ hζ).deriv, zero_add, inv_one, one_mul]
      field_simp [hδ0]
    have hflux_hd := hasDerivAt_affine_pullback hS (a := 0) (b := δ) (inv_ne_zero hδ0) hξ
      hflux_rel (by simpa using hfg_at)
    refine ⟨hF_hd.differentiableAt, hG_hd.differentiableAt, hflux_hd.differentiableAt, ?_, ?_⟩
    · rw [hF_hd.deriv]; simp only [zero_add, inv_one, one_mul]; linarith [heq1]
    · rw [hflux_hd.deriv, hG_hd.deriv]
      simp only [zero_add, inv_one, one_mul, inv_inv] at heq2 ⊢
      calc δ * (deriv (fun τ ↦ f τ * deriv g τ) (δ * ξ) * δ)
        _ = δ ^ 2 * deriv (fun τ ↦ f τ * deriv g τ) (δ * ξ) := by ring
        _ = -(δ ^ 2 * ξ * (deriv g (δ * ξ) * δ)) := by rw [← heq2]; ring
  · intro hOut η ⟨ξ, hξ, hη⟩
    subst hη
    obtain ⟨hF_at, hG_at, hFG_at, heq1, heq2⟩ := hOut ξ hξ
    have hf_hd := hasDerivAt_affine_pushforward hS hδ0 hξ hf_rel hF_at
    have hg_hd_all : ∀ ζ ∈ S, HasDerivAt g (1 * (deriv (fun τ ↦ g (δ * τ)) ζ * δ⁻¹)) (0 + δ * ζ) :=
      fun ζ hζ ↦ hasDerivAt_affine_pushforward hS hδ0 hζ hg_rel (hOut ζ hζ).2.1
    have hg_hd := hg_hd_all ξ hξ
    have hflux_rel :
        ∀ ζ ∈ S, (fun τ ↦ f τ * deriv g τ) (0 + δ * ζ) =
          δ⁻¹ * (f (δ * ζ) * deriv (fun τ ↦ g (δ * τ)) ζ) := by
      intro ζ hζ
      have hdg := (hg_hd_all ζ hζ).deriv
      dsimp only at hdg ⊢
      rw [zero_add] at hdg
      rw [zero_add, hdg]; ring
    have hflux_hd := hasDerivAt_affine_pushforward (φ := fun τ ↦ f τ * deriv g τ)
      hS (a := 0) hδ0 hξ hflux_rel hFG_at
    simp only [zero_add, one_mul] at hf_hd hg_hd hflux_hd
    refine ⟨hf_hd.differentiableAt, hg_hd.differentiableAt, hflux_hd.differentiableAt, ?_, ?_⟩
    · rw [hf_hd.deriv, ← heq1]; field_simp [hδ0]
    · rw [hg_hd.deriv, hflux_hd.deriv, heq2]; field_simp [hδ0]

/-- Direct PDE-to-outer-ODE equivalence for `δ > 0` and open `S ⊆ (0, ∞)`, combining
`CrossDiffusion.isIdealizedCrossDiffusionSol_similarity_iff` with
`CrossDiffusion.isSimilarityOdeSolOn_iff_isOuterRescaledSolOn`. -/
theorem isIdealizedCrossDiffusionSol_iff_isOuterRescaledSolOn {f g : ℝ → ℝ} {S : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hS : IsOpen S) (hsub : S ⊆ Ioi 0) (x₀ : ℝ) :
    IsIdealizedCrossDiffusionSol (fun x t ↦ t * f ((x - x₀) / t))
        (fun x t ↦ g ((x - x₀) / t))
        {p | 0 < p.2 ∧ (p.1 - x₀) / p.2 ∈ (fun ξ ↦ δ * ξ) '' S} ↔
      IsOuterRescaledSolOn δ (fun ξ ↦ f (δ * ξ)) (fun ξ ↦ g (δ * ξ)) S := by
  have h0 : (0 : ℝ) ∉ (fun ξ ↦ δ * ξ) '' S := by
    rintro ⟨ξ, hξ, hzero⟩
    have hξ0 : 0 < ξ := hsub hξ
    linarith [mul_pos hδ hξ0]
  have hT : IsOpen ((fun ξ ↦ δ * ξ) '' S) := by
    simpa only [zero_add] using isOpen_affine_image hS 0 hδ.ne'
  rw [isIdealizedCrossDiffusionSol_similarity_iff hT h0 x₀]
  exact isSimilarityOdeSolOn_iff_isOuterRescaledSolOn hδ hS

end OuterRescaling

section OuterHierarchy

/-- Leading-order outer velocity profile `g₀(ξ) = 1`. -/
def outerG0 : ℝ → ℝ := fun _ ↦ 1

/-- Definitional equality for `CrossDiffusion.outerG0`. -/
theorem outerG0_def : outerG0 = fun _ : ℝ ↦ (1 : ℝ) := rfl

/-- Pointwise evaluation of `CrossDiffusion.outerG0`. -/
@[simp, grind =]
theorem outerG0_apply (ξ : ℝ) : outerG0 ξ = 1 := rfl

/-- First-order outer velocity profile `g₁(ξ) = -1`. -/
def outerG1 : ℝ → ℝ := fun _ ↦ -1

/-- Definitional equality for `CrossDiffusion.outerG1`. -/
theorem outerG1_def : outerG1 = fun _ : ℝ ↦ (-1 : ℝ) := rfl

/-- Pointwise evaluation of `CrossDiffusion.outerG1`. -/
@[simp, grind =]
theorem outerG1_apply (ξ : ℝ) : outerG1 ξ = -1 := rfl

/-- Leading-order outer diffusivity profile `f₀(ξ) = 1 - ξ / ξ₀`. -/
noncomputable def outerF0 (ξ₀ ξ : ℝ) : ℝ := 1 - ξ / ξ₀

/-- Definitional equality for `CrossDiffusion.outerF0`. -/
theorem outerF0_def (ξ₀ : ℝ) : outerF0 ξ₀ = fun ξ : ℝ ↦ 1 - ξ / ξ₀ := rfl

/-- Pointwise evaluation of `CrossDiffusion.outerF0`. -/
@[simp, grind =]
theorem outerF0_apply (ξ₀ ξ : ℝ) : outerF0 ξ₀ ξ = 1 - ξ / ξ₀ := rfl

/-- First-order outer diffusivity profile `f₁(ξ) = -1 + (ξ₀ + ξ₁) / ξ₀² * ξ`. -/
noncomputable def outerF1 (ξ₀ ξ₁ ξ : ℝ) : ℝ := -1 + (ξ₀ + ξ₁) / ξ₀ ^ 2 * ξ

/-- Definitional equality for `CrossDiffusion.outerF1`. -/
theorem outerF1_def (ξ₀ ξ₁ : ℝ) :
    outerF1 ξ₀ ξ₁ = fun ξ : ℝ ↦ -1 + (ξ₀ + ξ₁) / ξ₀ ^ 2 * ξ := rfl

/-- Pointwise evaluation of `CrossDiffusion.outerF1`. -/
@[simp, grind =]
theorem outerF1_apply (ξ₀ ξ₁ ξ : ℝ) :
    outerF1 ξ₀ ξ₁ ξ = -1 + (ξ₀ + ξ₁) / ξ₀ ^ 2 * ξ := rfl

/-- Second-order outer velocity profile `g₂(ξ) = a₁₁ ξ₀ log(1 - ξ / ξ₀)`. -/
noncomputable def outerG2 (a₁₁ ξ₀ ξ : ℝ) : ℝ := a₁₁ * ξ₀ * Real.log (1 - ξ / ξ₀)

/-- Definitional equality for `CrossDiffusion.outerG2`. -/
theorem outerG2_def (a₁₁ ξ₀ : ℝ) :
    outerG2 a₁₁ ξ₀ = fun ξ : ℝ ↦ a₁₁ * ξ₀ * Real.log (1 - ξ / ξ₀) := rfl

/-- Pointwise evaluation of `CrossDiffusion.outerG2`. -/
@[simp, grind =]
theorem outerG2_apply (a₁₁ ξ₀ ξ : ℝ) :
    outerG2 a₁₁ ξ₀ ξ = a₁₁ * ξ₀ * Real.log (1 - ξ / ξ₀) := rfl

/-- Third-order outer velocity profile
`g₃(ξ) = a₁₁ ξ₁ ξ / (ξ₀ - ξ) + (a₁₂ ξ₀ + a₁₁ ξ₁) log(1 - ξ / ξ₀)`. -/
noncomputable def outerG3 (a₁₁ a₁₂ ξ₀ ξ₁ ξ : ℝ) : ℝ :=
  a₁₁ * (ξ₁ * ξ / (ξ₀ - ξ)) + (a₁₂ * ξ₀ + a₁₁ * ξ₁) * Real.log (1 - ξ / ξ₀)

/-- Definitional equality for `CrossDiffusion.outerG3`. -/
theorem outerG3_def (a₁₁ a₁₂ ξ₀ ξ₁ : ℝ) :
    outerG3 a₁₁ a₁₂ ξ₀ ξ₁ = fun ξ : ℝ ↦
      a₁₁ * (ξ₁ * ξ / (ξ₀ - ξ)) + (a₁₂ * ξ₀ + a₁₁ * ξ₁) * Real.log (1 - ξ / ξ₀) := rfl

/-- Pointwise evaluation of `CrossDiffusion.outerG3`. -/
@[simp, grind =]
theorem outerG3_apply (a₁₁ a₁₂ ξ₀ ξ₁ ξ : ℝ) :
    outerG3 a₁₁ a₁₂ ξ₀ ξ₁ ξ =
      a₁₁ * (ξ₁ * ξ / (ξ₀ - ξ)) + (a₁₂ * ξ₀ + a₁₁ * ξ₁) * Real.log (1 - ξ / ξ₀) := rfl

private lemma hasDerivAt_outerF0 (ξ₀ ξ : ℝ) : HasDerivAt (outerF0 ξ₀) (-ξ₀⁻¹) ξ := by
  have hd := (hasDerivAt_const ξ (1 : ℝ)).sub ((hasDerivAt_id' ξ).div_const ξ₀)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ (outerF0_apply ξ₀ ζ).symm)
    |>.congr_deriv (by ring)

private lemma hasDerivAt_outerF1 (ξ₀ ξ₁ ξ : ℝ) :
    HasDerivAt (outerF1 ξ₀ ξ₁) ((ξ₀ + ξ₁) / ξ₀ ^ 2) ξ := by
  have hd := ((hasDerivAt_id' ξ).const_mul ((ξ₀ + ξ₁) / ξ₀ ^ 2)).const_add (-1 : ℝ)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ (outerF1_apply ξ₀ ξ₁ ζ).symm)
    |>.congr_deriv (by ring)

private lemma one_sub_div_pos {ξ₀ ξ : ℝ} (hξ₀ : 0 < ξ₀) (hξ : ξ < ξ₀) : 0 < 1 - ξ / ξ₀ := by
  rw [sub_pos, div_lt_one hξ₀]; exact hξ

private lemma hasDerivAt_log_one_sub_div {ξ₀ ξ : ℝ} (hξ₀ : 0 < ξ₀) (hξ : ξ < ξ₀) :
    HasDerivAt (fun ζ : ℝ ↦ Real.log (1 - ζ / ξ₀)) (-(ξ₀ - ξ)⁻¹) ξ := by
  have harg : HasDerivAt (fun ζ : ℝ ↦ 1 - ζ / ξ₀) (-ξ₀⁻¹) ξ := by
    simpa only [one_div] using ((hasDerivAt_id' ξ).div_const ξ₀).const_sub 1
  refine (harg.log (one_sub_div_pos hξ₀ hξ).ne').congr_deriv ?_
  have hdiff : ξ₀ - ξ ≠ 0 := (sub_pos.mpr hξ).ne'
  field_simp [hξ₀.ne', hdiff]

private lemma hasDerivAt_outerG2 (a₁₁ : ℝ) {ξ₀ ξ : ℝ} (hξ₀ : 0 < ξ₀) (hξ : ξ < ξ₀) :
    HasDerivAt (outerG2 a₁₁ ξ₀) (-(a₁₁ * ξ₀ / (ξ₀ - ξ))) ξ :=
  ((hasDerivAt_log_one_sub_div hξ₀ hξ).const_mul (a₁₁ * ξ₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun ζ ↦ (outerG2_apply a₁₁ ξ₀ ζ).symm) |>.congr_deriv (by ring)

private lemma hasDerivAt_outerG3 (a₁₁ a₁₂ : ℝ) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (ξ₁ : ℝ) {ξ : ℝ}
    (hξ : ξ < ξ₀) :
    HasDerivAt (outerG3 a₁₁ a₁₂ ξ₀ ξ₁)
      (a₁₁ * (ξ₁ * ξ₀ / (ξ₀ - ξ) ^ 2) - (a₁₂ * ξ₀ + a₁₁ * ξ₁) / (ξ₀ - ξ)) ξ := by
  have hdiff : ξ₀ - ξ ≠ 0 := (sub_pos.mpr hξ).ne'
  have hrat : HasDerivAt (fun ζ : ℝ ↦ ξ₁ * ζ / (ξ₀ - ζ)) (ξ₁ * ξ₀ / (ξ₀ - ξ) ^ 2) ξ := by
    have hq := ((hasDerivAt_id' ξ).const_mul ξ₁).div ((hasDerivAt_id' ξ).const_sub ξ₀) hdiff
    exact hq.congr_deriv (by field_simp [hdiff]; ring)
  have h1 := hrat.const_mul a₁₁
  have h2 := (hasDerivAt_log_one_sub_div hξ₀ hξ).const_mul (a₁₂ * ξ₀ + a₁₁ * ξ₁)
  exact (h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun ζ ↦ (outerG3_apply a₁₁ a₁₂ ξ₀ ξ₁ ζ).symm) |>.congr_deriv (by ring)

/-- Verification of the leading- and first-order outer ODE hierarchy and boundary conditions at
`ξ = 0` and `ξ = ξ₀` for `CrossDiffusion.outerF0`, `CrossDiffusion.outerG0`,
`CrossDiffusion.outerF1`, and `CrossDiffusion.outerG1`. -/
theorem outer_first_ode_and_bc {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (ξ₁ : ℝ) :
    (∀ ξ : ℝ,
      DifferentiableAt ℝ (outerF0 ξ₀) ξ ∧
        DifferentiableAt ℝ outerG0 ξ ∧
        DifferentiableAt ℝ (outerF1 ξ₀ ξ₁) ξ ∧
        DifferentiableAt ℝ outerG1 ξ ∧
        DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv outerG0 ζ) ξ ∧
        DifferentiableAt ℝ (fun ζ ↦
          outerF0 ξ₀ ζ * deriv outerG1 ζ + outerF1 ξ₀ ξ₁ ζ * deriv outerG0 ζ) ξ ∧
        outerF0 ξ₀ ξ - ξ * deriv (outerF0 ξ₀) ξ = outerG0 ξ ∧
        deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv outerG0 ζ) ξ = 0 ∧
        outerF1 ξ₀ ξ₁ ξ - ξ * deriv (outerF1 ξ₀ ξ₁) ξ = outerG1 ξ ∧
        deriv (fun ζ ↦
          outerF0 ξ₀ ζ * deriv outerG1 ζ + outerF1 ξ₀ ξ₁ ζ * deriv outerG0 ζ) ξ = 0) ∧
      outerG0 0 = 1 ∧ outerG1 0 = -1 ∧ deriv outerG0 0 = 0 ∧ deriv outerG1 0 = 0 ∧
      outerF0 ξ₀ ξ₀ = 0 ∧ outerF1 ξ₀ ξ₁ ξ₀ + deriv (outerF0 ξ₀) ξ₀ * ξ₁ = 0 := by
  have hξ₀0 : ξ₀ ≠ 0 := hξ₀.ne'
  have hflux0 : (fun ζ ↦ outerF0 ξ₀ ζ * deriv outerG0 ζ) = fun _ ↦ 0 := by
    ext ζ; rw [outerG0_def, deriv_const, mul_zero]
  have hflux1 :
      (fun ζ ↦ outerF0 ξ₀ ζ * deriv outerG1 ζ + outerF1 ξ₀ ξ₁ ζ * deriv outerG0 ζ) =
        fun _ ↦ 0 := by
    ext ζ; rw [outerG0_def, outerG1_def, deriv_const, deriv_const, mul_zero, mul_zero, add_zero]
  refine ⟨fun ξ ↦ ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hdf0 := hasDerivAt_outerF0 ξ₀ ξ
    have hdf1 := hasDerivAt_outerF1 ξ₀ ξ₁ ξ
    refine ⟨hdf0.differentiableAt, ?_, hdf1.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [outerG0_def]; exact differentiableAt_const 1
    · rw [outerG1_def]; exact differentiableAt_const (-1)
    · rw [hflux0]; exact differentiableAt_const 0
    · rw [hflux1]; exact differentiableAt_const 0
    · rw [hdf0.deriv, outerF0_apply, outerG0_apply]; field_simp [hξ₀0]; ring
    · rw [hflux0, deriv_const]
    · rw [hdf1.deriv, outerF1_apply, outerG1_apply]; ring
    · rw [hflux1, deriv_const]
  · rw [outerG0_def, deriv_const]
  · rw [outerG1_def, deriv_const]
  · rw [outerF0_apply, div_self hξ₀0, sub_self]
  · rw [(hasDerivAt_outerF0 ξ₀ ξ₀).deriv, outerF1_apply]; field_simp [hξ₀0]; ring

/-- Verification of the next-order outer ODE hierarchy and boundary conditions at `ξ = 0` on
`(-∞, ξ₀)` for `CrossDiffusion.outerG2` and `CrossDiffusion.outerG3`. -/
theorem outer_next_ode_and_bc (a₁₁ a₁₂ : ℝ) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (ξ₁ : ℝ) :
    (∀ ξ ∈ Iio ξ₀,
      DifferentiableAt ℝ (outerG2 a₁₁ ξ₀) ξ ∧
        DifferentiableAt ℝ (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) ξ ∧
        DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ ∧
        DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) ζ) ξ ∧
        DifferentiableAt ℝ (fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ ∧
        deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ = 0 ∧
        deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) ζ) ξ =
          -deriv (fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ) ∧
      outerG2 a₁₁ ξ₀ 0 = 0 ∧ outerG3 a₁₁ a₁₂ ξ₀ ξ₁ 0 = 0 ∧
      deriv (outerG2 a₁₁ ξ₀) 0 = -a₁₁ ∧ deriv (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) 0 = -a₁₂ := by
  have hξ₀0 : ξ₀ ≠ 0 := hξ₀.ne'
  refine ⟨fun ξ (hξ : ξ < ξ₀) ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hdg2 := hasDerivAt_outerG2 a₁₁ hξ₀ hξ
    have hdg3 := hasDerivAt_outerG3 a₁₁ a₁₂ hξ₀ ξ₁ hξ
    have hev_f0g2 :
        (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) =ᶠ[𝓝 ξ] fun _ ↦ -a₁₁ := by
      filter_upwards [Iio_mem_nhds hξ] with ζ (hζ : ζ < ξ₀)
      rw [(hasDerivAt_outerG2 a₁₁ hξ₀ hζ).deriv, outerF0_apply]
      have hdiff : ξ₀ - ζ ≠ 0 := (sub_pos.mpr hζ).ne'
      field_simp [hξ₀0, hdiff]
    have hev_comb :
        (fun ζ ↦
          outerF0 ξ₀ ζ * deriv (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) ζ +
            outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) =ᶠ[𝓝 ξ]
          fun _ ↦ a₁₁ - a₁₂ := by
      filter_upwards [Iio_mem_nhds hξ] with ζ (hζ : ζ < ξ₀)
      rw [(hasDerivAt_outerG3 a₁₁ a₁₂ hξ₀ ξ₁ hζ).deriv, (hasDerivAt_outerG2 a₁₁ hξ₀ hζ).deriv,
        outerF0_apply, outerF1_apply]
      have hdiff : ξ₀ - ζ ≠ 0 := (sub_pos.mpr hζ).ne'
      field_simp [hξ₀0, hdiff]; ring
    have hfg2_hd : HasDerivAt (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) 0 ξ :=
      (hasDerivAt_const ξ (-a₁₁)).congr_of_eventuallyEq hev_f0g2
    have hdiff_sub : ξ₀ - ξ ≠ 0 := (sub_pos.mpr hξ).ne'
    have hf1g2_ev :
        (fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) =ᶠ[𝓝 ξ]
          fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * (-(a₁₁ * ξ₀ / (ξ₀ - ζ))) := by
      filter_upwards [Iio_mem_nhds hξ] with ζ (hζ : ζ < ξ₀)
      rw [(hasDerivAt_outerG2 a₁₁ hξ₀ hζ).deriv]
    have hf1g2_at : DifferentiableAt ℝ (fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ := by
      have hrat : DifferentiableAt ℝ (fun ζ : ℝ ↦ -(a₁₁ * ξ₀ / (ξ₀ - ζ))) ξ :=
        ((differentiableAt_const _).div ((differentiableAt_const ξ₀).sub differentiableAt_id)
          hdiff_sub).neg
      exact ((hasDerivAt_outerF1 ξ₀ ξ₁ ξ).differentiableAt.mul hrat).congr_of_eventuallyEq
        hf1g2_ev
    have hcomb_hd := (hasDerivAt_const ξ (a₁₁ - a₁₂)).congr_of_eventuallyEq hev_comb
    have hf0g3_hd :
        HasDerivAt (fun ζ ↦ outerF0 ξ₀ ζ * deriv (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) ζ)
          (-deriv (fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ) ξ := by
      have hsub := hcomb_hd.sub hf1g2_at.hasDerivAt
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_) |>.congr_deriv (by ring)
      simp only [Pi.sub_apply]; ring
    exact ⟨hdg2.differentiableAt, hdg3.differentiableAt, hfg2_hd.differentiableAt,
      hf0g3_hd.differentiableAt, hf1g2_at, hfg2_hd.deriv, hf0g3_hd.deriv⟩
  · simp [outerG2_apply]
  · simp [outerG3_apply]
  · rw [(hasDerivAt_outerG2 a₁₁ hξ₀ hξ₀).deriv]; field_simp [hξ₀0]; ring
  · rw [(hasDerivAt_outerG3 a₁₁ a₁₂ hξ₀ ξ₁ hξ₀).deriv]; field_simp [hξ₀0]; ring

private lemma eq_const_add_mul_of_euler_ode {ξ₀ c : ℝ} (hξ₀ : 0 < ξ₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 ξ₀)) (hf_diff : DifferentiableOn ℝ f (Ioo 0 ξ₀))
    (hf_ode : ∀ ξ ∈ Ioo 0 ξ₀, f ξ - ξ * deriv f ξ = c) :
    ∃ C : ℝ, ∀ ξ ∈ Icc 0 ξ₀, f ξ = c + C * ξ := by
  let φ : ℝ → ℝ := fun ξ ↦ (f ξ - c) / ξ
  have hφ_hd : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, HasDerivAt φ 0 ξ := fun ξ hξ ↦ by
    have hf_at : DifferentiableAt ℝ f ξ := hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hξ)
    refine ((hf_at.hasDerivAt.sub_const c).div (hasDerivAt_id' ξ) hξ.1.ne').congr_deriv ?_
    have hnum : deriv f ξ * ξ - (f ξ - c) * 1 = 0 := by linarith [hf_ode ξ hξ]
    rw [hnum, zero_div]
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 ξ₀).isPreconnected
    (fun ξ hξ ↦ (hφ_hd ξ hξ).differentiableAt.differentiableWithinAt)
    (fun ξ hξ ↦ (hφ_hd ξ hξ).deriv)
  have hIoo : ∀ ξ ∈ Ioo 0 ξ₀, f ξ = c + C * ξ := fun ξ hξ ↦ by
    have hval : (f ξ - c) / ξ = C := hC ξ hξ
    have hξ0 : ξ ≠ 0 := hξ.1.ne'
    calc f ξ = c + ((f ξ - c) / ξ) * ξ := by field_simp [hξ0]; ring
      _ = c + C * ξ := by rw [hval]
  have haff_cont : Continuous (fun ξ : ℝ ↦ c + C * ξ) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have h0_val : f 0 = c + C * 0 := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 ξ₀] 0 := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hξ₀) Ioo_subset_Icc_self))
    have h1 := (hf_cont 0 ⟨le_rfl, hξ₀.le⟩).mono_left hle
    have h2 := (haff_cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact tendsto_nhds_unique
      (h1.congr' (by filter_upwards [Ioo_mem_nhdsGT hξ₀] with ξ h; exact hIoo ξ h)) h2
  have hξ₀_val : f ξ₀ = c + C * ξ₀ := by
    have hle : 𝓝[<] ξ₀ ≤ 𝓝[Icc 0 ξ₀] ξ₀ := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hξ₀) Ioo_subset_Icc_self))
    have h1 := (hf_cont ξ₀ ⟨hξ₀.le, le_rfl⟩).mono_left hle
    have h2 := (haff_cont.continuousAt (x := ξ₀)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio ξ₀))
    exact tendsto_nhds_unique
      (h1.congr' (by filter_upwards [Ioo_mem_nhdsLT hξ₀] with ξ h; exact hIoo ξ h)) h2
  refine ⟨C, fun ξ hξ ↦ ?_⟩
  rcases eq_or_lt_of_le hξ.1 with rfl | h0
  · exact h0_val
  · rcases eq_or_lt_of_le hξ.2 with rfl | h1
    · exact hξ₀_val
    · exact hIoo ξ ⟨h0, h1⟩

/-- Uniqueness of `CrossDiffusion.outerF0` on `[0, ξ₀)` from its Euler ODE and vanishing at `ξ₀`. -/
theorem eq_outerF0_of_ode {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {f₀ : ℝ → ℝ}
    (hf₀_cont : ContinuousOn f₀ (Icc 0 ξ₀)) (hf₀_diff : DifferentiableOn ℝ f₀ (Ioo 0 ξ₀))
    (hf₀_ode : ∀ ξ ∈ Ioo 0 ξ₀, f₀ ξ - ξ * deriv f₀ ξ = outerG0 ξ) (hf₀_end : f₀ ξ₀ = 0) :
    EqOn f₀ (outerF0 ξ₀) (Ico 0 ξ₀) := by
  obtain ⟨C, hC⟩ := eq_const_add_mul_of_euler_ode hξ₀ hf₀_cont hf₀_diff
    (fun ξ hξ ↦ by simpa [outerG0_apply] using hf₀_ode ξ hξ)
  have hC_eq : C = -ξ₀⁻¹ := by
    have h0 : 1 + C * ξ₀ = 0 := by linarith [hC ξ₀ ⟨hξ₀.le, le_rfl⟩, hf₀_end]
    have hξ₀0 : ξ₀ ≠ 0 := hξ₀.ne'
    field_simp [hξ₀0]; linarith
  intro ξ hξ
  rw [hC ξ ⟨hξ.1, hξ.2.le⟩, hC_eq, outerF0_apply]; ring

/-- Uniqueness of `CrossDiffusion.outerF1` on `[0, ξ₀)` from its Euler ODE and the shifted
interface condition `f₁(ξ₀) + f₀'(ξ₀) ξ₁ = 0`. -/
theorem eq_outerF1_of_ode {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (ξ₁ : ℝ) {f₁ : ℝ → ℝ}
    (hf₁_cont : ContinuousOn f₁ (Icc 0 ξ₀)) (hf₁_diff : DifferentiableOn ℝ f₁ (Ioo 0 ξ₀))
    (hf₁_ode : ∀ ξ ∈ Ioo 0 ξ₀, f₁ ξ - ξ * deriv f₁ ξ = outerG1 ξ)
    (hf₁_end : f₁ ξ₀ + deriv (outerF0 ξ₀) ξ₀ * ξ₁ = 0) :
    EqOn f₁ (outerF1 ξ₀ ξ₁) (Ico 0 ξ₀) := by
  obtain ⟨C, hC⟩ := eq_const_add_mul_of_euler_ode hξ₀ hf₁_cont hf₁_diff
    (fun ξ hξ ↦ by simpa [outerG1_apply] using hf₁_ode ξ hξ)
  have hξ₀0 : ξ₀ ≠ 0 := hξ₀.ne'
  have hC_eq : C = (ξ₀ + ξ₁) / ξ₀ ^ 2 := by
    rw [(hasDerivAt_outerF0 ξ₀ ξ₀).deriv] at hf₁_end
    have hend : -1 + C * ξ₀ + (-ξ₀⁻¹) * ξ₁ = 0 := by linarith [hC ξ₀ ⟨hξ₀.le, le_rfl⟩, hf₁_end]
    have hclear : (-1 + C * ξ₀ + -ξ₀⁻¹ * ξ₁) * ξ₀ = 0 := by rw [hend, zero_mul]
    field_simp [hξ₀0] at hclear
    exact eq_div_of_mul_eq (pow_ne_zero 2 hξ₀0) (by linarith)
  intro ξ hξ
  rw [hC ξ ⟨hξ.1, hξ.2.le⟩, hC_eq, outerF1_apply]

private lemma eq_zero_on_Ico_of_deriv_eq_zero {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {ψ : ℝ → ℝ}
    (hψ_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ ψ ξ)
    (hψ_deriv : ∀ ξ ∈ Ico 0 ξ₀, deriv ψ ξ = 0) (hψ_zero : ψ 0 = 0) :
    ∀ ξ ∈ Ico 0 ξ₀, ψ ξ = 0 := by
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 ξ₀).isPreconnected
    (fun ξ hξ ↦ (hψ_diff ξ ⟨hξ.1.le, hξ.2⟩).differentiableWithinAt)
    (fun ξ hξ ↦ hψ_deriv ξ ⟨hξ.1.le, hξ.2⟩)
  have hlim1 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
    (hψ_diff 0 ⟨le_rfl, hξ₀⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ψ =ᶠ[𝓝[>] 0] fun _ ↦ C := by
    filter_upwards [Ioo_mem_nhdsGT hξ₀] with ξ hξ; exact hC ξ hξ
  have hC0 : C = 0 := by
    have h := tendsto_nhds_unique (hlim1.congr' hev) tendsto_const_nhds
    linarith [hψ_zero]
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with rfl | hpos
  · exact hψ_zero
  · rw [hC ξ ⟨hpos, hξ.2⟩, hC0]

private lemma eq_outerG_of_flux_ode {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {g gRef : ℝ → ℝ}
    (hg_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ g ξ)
    (hgRef_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ gRef ξ)
    (hg_flux_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv g ζ) ξ)
    (hgRef_flux_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv gRef ζ) ξ)
    (hflux_eq_deriv : ∀ ξ ∈ Ico 0 ξ₀,
      deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv g ζ) ξ =
        deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv gRef ζ) ξ)
    (hg_zero : g 0 = gRef 0) (hg'_zero : deriv g 0 = deriv gRef 0) :
    EqOn g gRef (Ico 0 ξ₀) := by
  let ψ : ℝ → ℝ := fun ζ ↦ outerF0 ξ₀ ζ * deriv g ζ - outerF0 ξ₀ ζ * deriv gRef ζ
  have hψ_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ ψ ξ := fun ξ hξ ↦
    ((hg_flux_diff ξ hξ).sub (hgRef_flux_diff ξ hξ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hψ_deriv : ∀ ξ ∈ Ico 0 ξ₀, deriv ψ ξ = 0 := fun ξ hξ ↦ by
    have hd := ((hg_flux_diff ξ hξ).hasDerivAt.sub (hgRef_flux_diff ξ hξ).hasDerivAt).deriv
    change deriv ψ ξ = deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv g ζ) ξ -
        deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv gRef ζ) ξ at hd
    rw [hd, hflux_eq_deriv ξ hξ, sub_self]
  have hψ_eq0 := eq_zero_on_Ico_of_deriv_eq_zero hξ₀ hψ_diff hψ_deriv (by simp [ψ, hg'_zero])
  have hd_zero : ∀ ξ ∈ Ico 0 ξ₀, deriv (fun ζ ↦ g ζ - gRef ζ) ξ = 0 := fun ξ hξ ↦ by
    have hf0_pos : 0 < outerF0 ξ₀ ξ := by rw [outerF0_apply]; exact one_sub_div_pos hξ₀ hξ.2
    have hψ_fac : ψ ξ = outerF0 ξ₀ ξ * (deriv g ξ - deriv gRef ξ) := by dsimp [ψ]; ring
    have hmul : outerF0 ξ₀ ξ * (deriv g ξ - deriv gRef ξ) = 0 := by linarith [hψ_eq0 ξ hξ]
    have hsub := (mul_eq_zero.1 hmul).resolve_left hf0_pos.ne'
    have hd := ((hg_diff ξ hξ).hasDerivAt.sub (hgRef_diff ξ hξ).hasDerivAt).deriv
    change deriv (fun ζ ↦ g ζ - gRef ζ) ξ = deriv g ξ - deriv gRef ξ at hd
    rw [hd, hsub]
  have hsub_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ (fun ζ ↦ g ζ - gRef ζ) ξ := fun ξ hξ ↦
    ((hg_diff ξ hξ).sub (hgRef_diff ξ hξ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hsub_zero := eq_zero_on_Ico_of_deriv_eq_zero hξ₀ hsub_diff hd_zero (sub_eq_zero.2 hg_zero)
  intro ξ hξ; have hz : g ξ - gRef ξ = 0 := hsub_zero ξ hξ; linarith

/-- Uniqueness of `CrossDiffusion.outerG2` on `[0, ξ₀)` from `(f₀ g₂')' = 0` and the initial
conditions `g₂(0) = 0`, `g₂'(0) = -a₁₁`. -/
theorem eq_outerG2_of_ode (a₁₁ : ℝ) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) {g₂ : ℝ → ℝ}
    (hg₂_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ g₂ ξ)
    (hflux_diff : ∀ ξ ∈ Ico 0 ξ₀,
      DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv g₂ ζ) ξ)
    (hg₂_ode : ∀ ξ ∈ Ico 0 ξ₀, deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv g₂ ζ) ξ = 0)
    (hg₂_zero : g₂ 0 = 0) (hg₂'_zero : deriv g₂ 0 = -a₁₁) :
    EqOn g₂ (outerG2 a₁₁ ξ₀) (Ico 0 ξ₀) := by
  have hnext := outer_next_ode_and_bc a₁₁ 0 hξ₀ 0
  exact eq_outerG_of_flux_ode hξ₀ hg₂_diff (fun ξ hξ ↦ (hnext.1 ξ hξ.2).1)
    hflux_diff (fun ξ hξ ↦ (hnext.1 ξ hξ.2).2.2.1)
    (fun ξ hξ ↦ by rw [hg₂_ode ξ hξ, (hnext.1 ξ hξ.2).2.2.2.2.2.1])
    (hg₂_zero.trans hnext.2.1.symm) (hg₂'_zero.trans hnext.2.2.2.1.symm)

/-- Uniqueness of `CrossDiffusion.outerG3` on `[0, ξ₀)` from `(f₀ g₃')' = -(f₁ g₂')'` and the
initial conditions `g₃(0) = 0`, `g₃'(0) = -a₁₂`. -/
theorem eq_outerG3_of_ode (a₁₁ a₁₂ : ℝ) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (ξ₁ : ℝ) {g₃ : ℝ → ℝ}
    (hg₃_diff : ∀ ξ ∈ Ico 0 ξ₀, DifferentiableAt ℝ g₃ ξ)
    (hflux_diff : ∀ ξ ∈ Ico 0 ξ₀,
      DifferentiableAt ℝ (fun ζ ↦ outerF0 ξ₀ ζ * deriv g₃ ζ) ξ)
    (hg₃_ode : ∀ ξ ∈ Ico 0 ξ₀,
      deriv (fun ζ ↦ outerF0 ξ₀ ζ * deriv g₃ ζ) ξ =
        -deriv (fun ζ ↦ outerF1 ξ₀ ξ₁ ζ * deriv (outerG2 a₁₁ ξ₀) ζ) ξ)
    (hg₃_zero : g₃ 0 = 0) (hg₃'_zero : deriv g₃ 0 = -a₁₂) :
    EqOn g₃ (outerG3 a₁₁ a₁₂ ξ₀ ξ₁) (Ico 0 ξ₀) := by
  have hnext := outer_next_ode_and_bc a₁₁ a₁₂ hξ₀ ξ₁
  exact eq_outerG_of_flux_ode hξ₀ hg₃_diff (fun ξ hξ ↦ (hnext.1 ξ hξ.2).2.1)
    hflux_diff (fun ξ hξ ↦ (hnext.1 ξ hξ.2).2.2.2.1)
    (fun ξ hξ ↦ by rw [hg₃_ode ξ hξ, (hnext.1 ξ hξ.2).2.2.2.2.2.2])
    (hg₃_zero.trans hnext.2.2.1.symm) (hg₃'_zero.trans hnext.2.2.2.2.symm)

end OuterHierarchy

/-! ### 2. Inner Scaling, Autonomous ODE, and First-Integral Reduction (Section 3.3) -/

section InnerOde

/-- Leading-order autonomous inner ODE system `-ξ* fHat' = gHat`, `-ξ* gHat' = (fHat gHat')'`
on `S ⊆ ℝ`. -/
def IsInnerOdeSolOn (ξStar : ℝ) (fHat gHat : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ z ∈ S,
    DifferentiableAt ℝ fHat z ∧
      DifferentiableAt ℝ gHat z ∧
      DifferentiableAt ℝ (fun w ↦ fHat w * deriv gHat w) z ∧
      -(ξStar * deriv fHat z) = gHat z ∧
      -(ξStar * deriv gHat z) = deriv (fun w ↦ fHat w * deriv gHat w) z

/-- Definitional equality for `CrossDiffusion.IsInnerOdeSolOn`. -/
theorem isInnerOdeSolOn_def (ξStar : ℝ) (fHat gHat : ℝ → ℝ) (S : Set ℝ) :
    IsInnerOdeSolOn ξStar fHat gHat S =
      (∀ z ∈ S,
        DifferentiableAt ℝ fHat z ∧
          DifferentiableAt ℝ gHat z ∧
          DifferentiableAt ℝ (fun w ↦ fHat w * deriv gHat w) z ∧
          -(ξStar * deriv fHat z) = gHat z ∧
          -(ξStar * deriv gHat z) = deriv (fun w ↦ fHat w * deriv gHat w) z) :=
  rfl

/-- Characterization of `CrossDiffusion.IsInnerOdeSolOn`. -/
@[simp, grind =]
theorem isInnerOdeSolOn_iff {ξStar : ℝ} {fHat gHat : ℝ → ℝ} {S : Set ℝ} :
    IsInnerOdeSolOn ξStar fHat gHat S ↔
      ∀ z ∈ S,
        DifferentiableAt ℝ fHat z ∧
          DifferentiableAt ℝ gHat z ∧
          DifferentiableAt ℝ (fun w ↦ fHat w * deriv gHat w) z ∧
          -(ξStar * deriv fHat z) = gHat z ∧
          -(ξStar * deriv gHat z) = deriv (fun w ↦ fHat w * deriv gHat w) z :=
  Iff.rfl

/-- Domain monotonicity for inner ODE solutions. -/
theorem IsInnerOdeSolOn.mono {ξStar : ℝ} {fHat gHat : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsInnerOdeSolOn ξStar fHat gHat S₂) (hsub : S₁ ⊆ S₂) :
    IsInnerOdeSolOn ξStar fHat gHat S₁ :=
  fun z hz ↦ h z (hsub hz)

/-- Exact transformation of the outer rescaled ODE system under the inner change of variables
`ξ = ξ* + δ⁻² ε z`, `f(δ ξ) = ε fHat(z)`, `g(δ ξ) = δ² gHat(z)` for `δ ≠ 0`, `ε ≠ 0`, showing
the `O(δ⁻² ε)` remainder terms omitted in the leading-order autonomous system. -/
theorem inner_rescaling_exact {δ ε ξStar : ℝ} (hδ : δ ≠ 0) (hε : ε ≠ 0)
    {f g fHat gHat : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hf_eq : ∀ z ∈ S, f (δ * (ξStar + δ⁻¹ ^ 2 * ε * z)) = ε * fHat z)
    (hg_eq : ∀ z ∈ S, g (δ * (ξStar + δ⁻¹ ^ 2 * ε * z)) = δ ^ 2 * gHat z) :
    IsOuterRescaledSolOn δ (fun ξ ↦ f (δ * ξ)) (fun ξ ↦ g (δ * ξ))
        ((fun z ↦ ξStar + δ⁻¹ ^ 2 * ε * z) '' S) ↔
      ∀ z ∈ S,
        DifferentiableAt ℝ fHat z ∧
          DifferentiableAt ℝ gHat z ∧
          DifferentiableAt ℝ (fun w ↦ fHat w * deriv gHat w) z ∧
          -(ξStar * deriv fHat z) + δ⁻¹ ^ 2 * ε * (fHat z - z * deriv fHat z) = gHat z ∧
          -(ξStar * deriv gHat z) - δ⁻¹ ^ 2 * ε * (z * deriv gHat z) =
            deriv (fun w ↦ fHat w * deriv gHat w) z := by
  rw [isOuterRescaledSolOn_iff]
  set α : ℝ := δ⁻¹ ^ 2 * ε
  have hα : α ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hδ)) hε
  constructor
  · intro hOut z hz
    obtain ⟨hF_at, hG_at, hFG_at, heq1, heq2⟩ := hOut (ξStar + α * z) ⟨z, hz, rfl⟩
    have hfHat_hd := hasDerivAt_affine_pullback hS hε hz hf_eq hF_at
    have hgHat_hd_all :
        ∀ w ∈ S,
          HasDerivAt gHat ((δ ^ 2)⁻¹ * (deriv (fun ζ ↦ g (δ * ζ)) (ξStar + α * w) * α)) w :=
      fun w hw ↦ hasDerivAt_affine_pullback hS (pow_ne_zero 2 hδ) hw hg_eq
        (hOut (ξStar + α * w) ⟨w, hw, rfl⟩).2.1
    have hgHat_hd := hgHat_hd_all z hz
    have hflux_rel :
        ∀ w ∈ S, f (δ * (ξStar + α * w)) * deriv (fun ζ ↦ g (δ * ζ)) (ξStar + α * w) =
          δ ^ 4 * (fHat w * deriv gHat w) := fun w hw ↦ by
      rw [(hgHat_hd_all w hw).deriv, hf_eq w hw]
      dsimp only [α]; field_simp [hδ, hε]
    have hflux_hd := hasDerivAt_affine_pullback hS (pow_ne_zero 4 hδ) hz hflux_rel hFG_at
    refine ⟨hfHat_hd.differentiableAt, hgHat_hd.differentiableAt, hflux_hd.differentiableAt,
      ?_, ?_⟩
    · have h1 : ε * fHat z - (ξStar + α * z) * deriv (fun ξ ↦ f (δ * ξ)) (ξStar + α * z) =
          δ ^ 2 * gHat z := by
        have h1' := heq1; dsimp only [α] at *; rwa [hf_eq z hz, hg_eq z hz] at h1'
      rw [hfHat_hd.deriv]
      set D := deriv (fun ξ ↦ f (δ * ξ)) (ξStar + α * z)
      have hsub_eq :
          -(ξStar * (ε⁻¹ * (D * α))) + δ⁻¹ ^ 2 * ε * (fHat z - z * (ε⁻¹ * (D * α))) =
            δ⁻¹ ^ 2 * (ε * fHat z - (ξStar + α * z) * D) := by
        dsimp only [α]; field_simp [hδ, hε]; ring
      rw [hsub_eq, h1]; field_simp [hδ]
    · rw [hflux_hd.deriv, hgHat_hd.deriv, heq2]
      dsimp only [α]; field_simp [hδ, hε]; ring
  · intro hIn ξ ⟨z, hz, hξ⟩
    subst hξ
    obtain ⟨hf_at, hg_at, hfg_at, heq1, heq2⟩ := hIn z hz
    have hF_hd := hasDerivAt_affine_pushforward (φ := fun ζ ↦ f (δ * ζ)) hS hα hz hf_eq hf_at
    have hG_hd_all :
        ∀ w ∈ S, HasDerivAt (fun ζ ↦ g (δ * ζ)) (δ ^ 2 * (deriv gHat w * α⁻¹)) (ξStar + α * w) :=
      fun w hw ↦ hasDerivAt_affine_pushforward (φ := fun ζ ↦ g (δ * ζ)) hS hα hw hg_eq
        (hIn w hw).2.1
    have hG_hd := hG_hd_all z hz
    have hflux_rel :
        ∀ w ∈ S, (fun ζ ↦ f (δ * ζ) * deriv (fun τ ↦ g (δ * τ)) ζ) (ξStar + α * w) =
          δ ^ 4 * (fHat w * deriv gHat w) := fun w hw ↦ by
      dsimp only; rw [(hG_hd_all w hw).deriv, hf_eq w hw]
      dsimp only [α]; field_simp [hδ, hε]
    have hflux_hd := hasDerivAt_affine_pushforward
      (φ := fun ζ ↦ f (δ * ζ) * deriv (fun τ ↦ g (δ * τ)) ζ) hS hα hz hflux_rel hfg_at
    refine ⟨hF_hd.differentiableAt, hG_hd.differentiableAt, hflux_hd.differentiableAt, ?_, ?_⟩
    · rw [hF_hd.deriv]; dsimp only [α] at *; rw [hf_eq z hz, hg_eq z hz, ← heq1]
      field_simp [hδ, hε]; ring
    · rw [hflux_hd.deriv, hG_hd.deriv, ← heq2]; dsimp only [α]; field_simp [hδ, hε]; ring

/-- First-integral reduction of the autonomous inner ODE system: any positive global solution on
`ℝ` with `ξ* ≠ 0`, `fHat(z) → 1`, and `fHat'(z) → 0` as `z → +∞` satisfies `gHat = ξ*² log fHat`
and `fHat' = -ξ* log fHat` everywhere. -/
theorem isInnerOdeSol_reduction {ξStar : ℝ} (hξ : ξStar ≠ 0) {fHat gHat : ℝ → ℝ}
    (hsol : IsInnerOdeSolOn ξStar fHat gHat Set.univ) (hf_pos : ∀ z : ℝ, 0 < fHat z)
    (hf_top : Tendsto fHat atTop (𝓝 1)) (hf'_top : Tendsto (deriv fHat) atTop (𝓝 0)) :
    ∀ z : ℝ,
      gHat z = ξStar ^ 2 * Real.log (fHat z) ∧
        deriv fHat z = -ξStar * Real.log (fHat z) := by
  have hg_top : Tendsto gHat atTop (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ -(ξStar * deriv fHat z)) atTop (𝓝 0) := by
      simpa using (hf'_top.const_mul ξStar).neg
    exact hlim.congr fun z ↦ (hsol z (Set.mem_univ z)).2.2.2.1
  let φ : ℝ → ℝ := fun z ↦ fHat z * deriv gHat z + ξStar * gHat z
  have hφ_hd : ∀ z : ℝ, HasDerivAt φ 0 z := fun z ↦ by
    obtain ⟨_, hg_at, hfg_at, _, heq2⟩ := hsol z (Set.mem_univ z)
    exact (hfg_at.hasDerivAt.add (hg_at.hasDerivAt.const_mul ξStar)).congr_deriv (by linarith)
  have hC := is_const_of_deriv_eq_zero
    (fun z ↦ (hφ_hd z).differentiableAt) (fun z ↦ (hφ_hd z).deriv)
  set C : ℝ := φ 0
  have hC_eq : ∀ z : ℝ, fHat z * deriv gHat z + ξStar * gHat z = C := fun z ↦ hC z 0
  have hC_zero : C = 0 := by
    have hslope : ∀ z : ℝ, ∃ c ∈ Ioo z (z + 1), deriv gHat c = gHat (z + 1) - gHat z := fun z ↦ by
      have hg_cont : ContinuousOn gHat (Icc z (z + 1)) :=
        fun w _ ↦ (hsol w (Set.mem_univ w)).2.1.continuousAt.continuousWithinAt
      have hg_diff : DifferentiableOn ℝ gHat (Ioo z (z + 1)) :=
        fun w _ ↦ (hsol w (Set.mem_univ w)).2.1.differentiableWithinAt
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope gHat (by linarith : z < z + 1) hg_cont hg_diff
      exact ⟨c, hc, by simpa using hderiv⟩
    choose c hc_mem hc_slope using hslope
    have hc_top : Tendsto c atTop atTop :=
      tendsto_atTop_mono (fun z ↦ (hc_mem z).1.le) tendsto_id
    have hdiff_lim : Tendsto (fun z : ℝ ↦ gHat (z + 1) - gHat z) atTop (𝓝 0) := by
      simpa using (hg_top.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hg_top
    have hrhs_lim :
        Tendsto (fun z : ℝ ↦ (C - ξStar * gHat (c z)) / fHat (c z)) atTop (𝓝 C) := by
      have hnum : Tendsto (fun z : ℝ ↦ C - ξStar * gHat (c z)) atTop (𝓝 C) := by
        simpa using tendsto_const_nhds.sub ((hg_top.comp hc_top).const_mul ξStar)
      have hdiv := hnum.div (hf_top.comp hc_top) one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have heq_lim :
        (fun z : ℝ ↦ gHat (z + 1) - gHat z) =
          fun z : ℝ ↦ (C - ξStar * gHat (c z)) / fHat (c z) := by
      ext z; rw [← hc_slope z]
      have hfpos : fHat (c z) ≠ 0 := (hf_pos (c z)).ne'
      have hCz := hC_eq (c z); field_simp [hfpos]; linarith
    rw [heq_lim] at hdiff_lim
    exact tendsto_nhds_unique hrhs_lim hdiff_lim
  let ψ : ℝ → ℝ := fun z ↦ gHat z - ξStar ^ 2 * Real.log (fHat z)
  have hψ_hd : ∀ z : ℝ, HasDerivAt ψ 0 z := fun z ↦ by
    obtain ⟨hf_at, hg_at, _, heq1, _⟩ := hsol z (Set.mem_univ z)
    have hf_ne : fHat z ≠ 0 := (hf_pos z).ne'
    refine (hg_at.hasDerivAt.sub ((hf_at.hasDerivAt.log hf_ne).const_mul (ξStar ^ 2))).congr_deriv
      ?_
    have hCz : fHat z * deriv gHat z + ξStar * gHat z = 0 := by linarith [hC_eq z, hC_zero]
    have h2 : ξStar * (ξStar * deriv fHat z + gHat z) = 0 := by rw [← heq1]; ring
    field_simp [hf_ne]; linarith
  have hK := is_const_of_deriv_eq_zero
    (fun z ↦ (hψ_hd z).differentiableAt) (fun z ↦ (hψ_hd z).deriv)
  have hK_zero : ψ 0 = 0 := by
    have hlog_top : Tendsto (fun z : ℝ ↦ Real.log (fHat z)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hf_top; rwa [Real.log_one] at h
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun z ↦ (hK z 0).symm)
      (by simpa [ψ] using hg_top.sub (hlog_top.const_mul (ξStar ^ 2)))
  intro z
  have hg_log : gHat z = ξStar ^ 2 * Real.log (fHat z) := by
    have hz : ψ z = 0 := (hK z 0).trans hK_zero
    dsimp only [ψ] at hz; linarith
  refine ⟨hg_log, mul_left_cancel₀ hξ ?_⟩
  linarith [(hsol z (Set.mem_univ z)).2.2.2.1]

end InnerOde

/-! ### 3. Global Implicit `li` / `Ei` Inner Solution -/

section InnerImplicitSolution

/-- Implicit inner coordinate map `Φ(y) = z₀ - ξ*⁻¹ li(y)` for `y > 1`. -/
noncomputable def innerPhi (ξStar z₀ y : ℝ) : ℝ :=
  z₀ - ξStar⁻¹ * Real.pvLogIntegral y

/-- Definitional equality for `CrossDiffusion.innerPhi`. -/
theorem innerPhi_def (ξStar z₀ : ℝ) :
    innerPhi ξStar z₀ = fun y : ℝ ↦ z₀ - ξStar⁻¹ * Real.pvLogIntegral y := rfl

/-- Pointwise evaluation of `CrossDiffusion.innerPhi`. -/
@[simp, grind =]
theorem innerPhi_apply (ξStar z₀ y : ℝ) :
    innerPhi ξStar z₀ y = z₀ - ξStar⁻¹ * Real.pvLogIntegral y := rfl

/-- Strict antitonicity of `CrossDiffusion.innerPhi` on `(1, ∞)` for `ξ* > 0`. -/
theorem strictAntiOn_innerPhi {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    StrictAntiOn (innerPhi ξStar z₀) (Ioi 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hmono := Real.strictMonoOn_pvLogIntegral_Ioi_one hy₁ hy₂ hlt
  simp only [innerPhi_apply]
  linarith [mul_lt_mul_of_pos_left hmono (inv_pos.mpr hξ)]

/-- Right-hand boundary divergence `Φ(y) → +∞` as `y → 1⁺` for `ξ* > 0`. -/
theorem tendsto_innerPhi_nhdsGT_one {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Tendsto (innerPhi ξStar z₀) (𝓝[>] 1) atTop := by
  have hlog_nhds : Tendsto Real.log (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc := (Real.continuousAt_log one_ne_zero).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
      rwa [Real.log_one] at hc
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y); exact Real.log_pos hy
  have hloglog : Tendsto (fun y : ℝ ↦ Real.log (Real.log y)) (𝓝[>] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hlog_nhds
  have hseries : Tendsto (fun y : ℝ ↦ Real.expIntegralSeries (Real.log y)) (𝓝[>] 1) (𝓝 0) := by
    have hS := Real.differentiable_expIntegralSeries.continuous.continuousAt.tendsto.comp
      (hlog_nhds.mono_right nhdsWithin_le_nhds)
    rwa [Real.expIntegralSeries_zero] at hS
  have hpv : Tendsto Real.pvLogIntegral (𝓝[>] 1) atBot := by
    have hsum := ((tendsto_const_nhds (x := Real.eulerMascheroniConstant)).add_atBot hloglog)
      |>.atBot_add hseries
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    exact (Real.pvLogIntegral_eq_series hy).symm
  have hneg := tendsto_neg_atBot_atTop.comp (hpv.const_mul_atBot (inv_pos.mpr hξ))
  exact ((tendsto_const_nhds (x := z₀)).add_atTop hneg).congr fun y ↦ by
    simp only [innerPhi_apply, Function.comp_def]; ring

/-- Far-field divergence `Φ(y) → -∞` as `y → +∞` for `ξ* > 0`. -/
theorem tendsto_innerPhi_atTop {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Tendsto (innerPhi ξStar z₀) atTop atBot := by
  have hlog_div :
      Tendsto (fun y : ℝ ↦ (y - 2) / Real.log y + Real.pvLogIntegral 2) atTop atTop := by
    have htail : Tendsto (fun y : ℝ ↦ -(2 / Real.log y) + Real.pvLogIntegral 2)
        atTop (𝓝 (Real.pvLogIntegral 2)) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_log_atTop).neg.add
        tendsto_const_nhds
    exact (TauCeti.Real.tendsto_div_log_atTop.atTop_add htail).congr fun y ↦ by ring
  have hli_atTop : Tendsto Real.pvLogIntegral atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog_div
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    linarith [TauCeti.Real.le_logIntegral hy,
      Real.pvLogIntegral_sub_logIntegral_eq (lt_of_lt_of_le one_lt_two hy)]
  have hneg := tendsto_neg_atTop_atBot.comp (hli_atTop.const_mul_atTop (inv_pos.mpr hξ))
  exact ((tendsto_const_nhds (x := z₀)).add_atBot hneg).congr fun y ↦ by
    simp only [innerPhi_apply, Function.comp_def]; ring

/-- Existence and uniqueness of `y > 1` solving `z₀ - ξ*⁻¹ li(y) = z` for every `z : ℝ` when
`ξ* > 0`. -/
theorem existsUnique_innerPhi {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ z : ℝ) :
    ∃! y : ℝ, 1 < y ∧ innerPhi ξStar z₀ y = z := by
  obtain ⟨a, ha_val, ha_gt⟩ := (((tendsto_innerPhi_nhdsGT_one hξ z₀).eventually_gt_atTop z).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  obtain ⟨b, hb_gt, hb_val⟩ := ((eventually_gt_atTop a).and
    ((tendsto_innerPhi_atTop hξ z₀).eventually_lt_atBot z)).exists
  have hcont : ContinuousOn (innerPhi ξStar z₀) (Icc a b) := fun y hy ↦ by
    have hy1 : 1 < y := lt_of_lt_of_le ha_gt hy.1
    have hpv := (Real.hasDerivAt_pvLogIntegral (zero_lt_one.trans hy1) hy1.ne').const_mul ξStar⁻¹
    exact (((hasDerivAt_const y z₀).sub hpv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (innerPhi_apply ξStar z₀ w).symm)).continuousAt
      |>.continuousWithinAt
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hb_gt.le hcont ⟨hb_val.le, ha_val.le⟩
  have hy1 : 1 < y := lt_of_lt_of_le ha_gt hy_mem.1
  exact ⟨y, ⟨hy1, hy_eq⟩, fun y' ⟨hy'1, hy'eq⟩ ↦
    (strictAntiOn_innerPhi hξ z₀).injOn hy'1 hy1 (hy'eq.trans hy_eq.symm)⟩

/-- Global inner diffusivity profile `fHat(z)` defined implicitly by `z = z₀ - ξ*⁻¹ li(fHat(z))`
with `fHat(z) > 1` for `ξ* > 0` (totalized to `1` for `ξ* ≤ 0`). -/
noncomputable def innerF (ξStar z₀ z : ℝ) : ℝ :=
  if h : 0 < ξStar then Classical.choose (existsUnique_innerPhi h z₀ z).exists else 1

/-- Definitional equality for `CrossDiffusion.innerF`. -/
theorem innerF_def (ξStar z₀ z : ℝ) :
    innerF ξStar z₀ z =
      if h : 0 < ξStar then Classical.choose (existsUnique_innerPhi h z₀ z).exists else 1 := rfl

/-- Global inner velocity profile `gHat(z) = ξ*² log(fHat(z))`. -/
noncomputable def innerG (ξStar z₀ z : ℝ) : ℝ :=
  ξStar ^ 2 * Real.log (innerF ξStar z₀ z)

/-- Definitional equality for `CrossDiffusion.innerG`. -/
theorem innerG_def (ξStar z₀ : ℝ) :
    innerG ξStar z₀ = fun z : ℝ ↦ ξStar ^ 2 * Real.log (innerF ξStar z₀ z) := rfl

/-- Pointwise evaluation of `CrossDiffusion.innerG`. -/
@[simp, grind =]
theorem innerG_apply (ξStar z₀ z : ℝ) :
    innerG ξStar z₀ z = ξStar ^ 2 * Real.log (innerF ξStar z₀ z) := rfl

/-- Lower bound `1 < innerF ξ* z₀ z` for every `z : ℝ` when `ξ* > 0`. -/
theorem one_lt_innerF {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ z : ℝ) :
    1 < innerF ξStar z₀ z := by
  simp only [innerF_def, hξ, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_innerPhi hξ z₀ z).exists).1

/-- Implicit `pvLogIntegral` relation `z₀ - ξ*⁻¹ li(innerF ξ* z₀ z) = z` for `ξ* > 0`. -/
theorem innerPhi_innerF {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ z : ℝ) :
    z₀ - ξStar⁻¹ * Real.pvLogIntegral (innerF ξStar z₀ z) = z := by
  have hspec : innerPhi ξStar z₀ (innerF ξStar z₀ z) = z := by
    simp only [innerF_def, hξ, ↓reduceDIte]
    exact (Classical.choose_spec (existsUnique_innerPhi hξ z₀ z).exists).2
  simpa [innerPhi_apply] using hspec

/-- Equivalent `cauchyExpIntegral` form `z₀ - ξ*⁻¹ Ei(log(innerF ξ* z₀ z)) = z` for `ξ* > 0`. -/
theorem innerPhi_innerF_cauchyExpIntegral {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ z : ℝ) :
    z₀ - ξStar⁻¹ * Real.cauchyExpIntegral (Real.log (innerF ξStar z₀ z)) = z := by
  simpa only [Real.pvLogIntegral_eq_cauchyExpIntegral_log] using innerPhi_innerF hξ z₀ z

/-- Uniqueness characterization of `CrossDiffusion.innerF` for `y > 1` and `ξ* > 0`. -/
theorem innerF_eq_iff {ξStar : ℝ} (hξ : 0 < ξStar) {z₀ z y : ℝ} (hy : 1 < y) :
    innerF ξStar z₀ z = y ↔ innerPhi ξStar z₀ y = z := by
  constructor
  · rintro rfl; simpa [innerPhi_apply] using innerPhi_innerF hξ z₀ z
  · intro hphi
    exact (existsUnique_innerPhi hξ z₀ z).unique
      ⟨one_lt_innerF hξ z₀ z, by simpa [innerPhi_apply] using innerPhi_innerF hξ z₀ z⟩
      ⟨hy, hphi⟩

private lemma innerF_lt_iff {ξStar : ℝ} (hξ : 0 < ξStar) {z₀ z b : ℝ} (hb : 1 < b) :
    innerF ξStar z₀ z < b ↔ innerPhi ξStar z₀ b < z := by
  have hphi : innerPhi ξStar z₀ (innerF ξStar z₀ z) = z := by
    simpa [innerPhi_apply] using innerPhi_innerF hξ z₀ z
  have h := (strictAntiOn_innerPhi hξ z₀).lt_iff_gt hb (one_lt_innerF hξ z₀ z)
  rw [hphi] at h; exact h.symm

private lemma lt_innerF_iff {ξStar : ℝ} (hξ : 0 < ξStar) {z₀ z a : ℝ} (ha : 1 < a) :
    a < innerF ξStar z₀ z ↔ z < innerPhi ξStar z₀ a := by
  have hphi : innerPhi ξStar z₀ (innerF ξStar z₀ z) = z := by
    simpa [innerPhi_apply] using innerPhi_innerF hξ z₀ z
  have h := (strictAntiOn_innerPhi hξ z₀).lt_iff_gt (one_lt_innerF hξ z₀ z) ha
  rw [hphi] at h; exact h.symm

/-- Continuity of `CrossDiffusion.innerF` on `ℝ` for `ξ* > 0`. -/
theorem continuous_innerF {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Continuous (innerF ξStar z₀) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  let y : ℝ := innerF ξStar z₀ z
  have hy1 : 1 < y := one_lt_innerF hξ z₀ z
  have hy_phi : innerPhi ξStar z₀ y = z := by
    simpa [innerPhi_apply] using innerPhi_innerF hξ z₀ z
  let y₁ : ℝ := max ((1 + y) / 2) (y - ε / 2)
  let y₂ : ℝ := y + ε / 2
  have hy₁_gt1 : 1 < y₁ := lt_max_of_lt_left (by linarith)
  have hy₂_gt1 : 1 < y₂ := hy1.trans (by dsimp [y₂]; linarith)
  have hz₁_gt : z < innerPhi ξStar z₀ y₁ := by
    rw [← hy_phi]
    exact strictAntiOn_innerPhi hξ z₀ hy₁_gt1 hy1 (max_lt (by linarith) (by linarith))
  have hz₂_lt : innerPhi ξStar z₀ y₂ < z := by
    rw [← hy_phi]; exact strictAntiOn_innerPhi hξ z₀ hy1 hy₂_gt1 (by dsimp [y₂]; linarith)
  let δ : ℝ := min (innerPhi ξStar z₀ y₁ - z) (z - innerPhi ξStar z₀ y₂)
  refine ⟨δ, lt_min (sub_pos.mpr hz₁_gt) (sub_pos.mpr hz₂_lt), fun w hw ↦ ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have hlo : innerPhi ξStar z₀ y₂ < w := by
    linarith [(abs_lt.mp hw).1, min_le_right (innerPhi ξStar z₀ y₁ - z) (z - innerPhi ξStar z₀ y₂)]
  have hhi : w < innerPhi ξStar z₀ y₁ := by
    linarith [(abs_lt.mp hw).2, min_le_left (innerPhi ξStar z₀ y₁ - z) (z - innerPhi ξStar z₀ y₂)]
  have hyw_gt : y₁ < innerF ξStar z₀ w := (lt_innerF_iff hξ hy₁_gt1).mpr hhi
  have hyw_lt : innerF ξStar z₀ w < y₂ := (innerF_lt_iff hξ hy₂_gt1).mpr hlo
  have h1 : y - ε < innerF ξStar z₀ w :=
    lt_of_le_of_lt (by linarith [le_max_right ((1 + y) / 2) (y - ε / 2)]) hyw_gt
  have h2 : innerF ξStar z₀ w < y + ε := lt_trans hyw_lt (by dsimp [y₂]; linarith)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Exact ODE derivative of the implicit inner solution:
`fHat'(z) = -ξ* log(fHat(z))` at every `z : ℝ` for `ξ* > 0`. -/
theorem hasDerivAt_innerF {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ z : ℝ) :
    HasDerivAt (innerF ξStar z₀) (-ξStar * Real.log (innerF ξStar z₀ z)) z := by
  set y : ℝ := innerF ξStar z₀ z
  have hy1 : 1 < y := one_lt_innerF hξ z₀ z
  have hlog_pos : 0 < Real.log y := Real.log_pos hy1
  have hphi_hd : HasDerivAt (innerPhi ξStar z₀) (-ξStar⁻¹ * (Real.log y)⁻¹) y := by
    have hpv := (Real.hasDerivAt_pvLogIntegral (zero_lt_one.trans hy1) hy1.ne').const_mul ξStar⁻¹
    exact ((hasDerivAt_const y z₀).sub hpv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (innerPhi_apply ξStar z₀ w).symm) |>.congr_deriv (by ring)
  have hderiv_ne : -ξStar⁻¹ * (Real.log y)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hξ.ne')) (inv_ne_zero hlog_pos.ne')
  have hinv_eq : ∀ᶠ w in 𝓝 z, innerPhi ξStar z₀ (innerF ξStar z₀ w) = w :=
    Eventually.of_forall fun w ↦ by simpa [innerPhi_apply] using innerPhi_innerF hξ z₀ w
  have hd := HasDerivAt.of_local_left_inverse (continuous_innerF hξ z₀).continuousAt hphi_hd
    hderiv_ne hinv_eq
  refine hd.congr_deriv ?_
  have hξ_ne : ξStar ≠ 0 := hξ.ne'
  have hlog_ne : Real.log y ≠ 0 := hlog_pos.ne'
  field_simp [hξ_ne, hlog_ne]

/-- The pair `(innerF ξ* z₀, innerG ξ* z₀)` is an exact global solution of the autonomous inner
ODE system on `ℝ` for every `ξ* > 0` and `z₀ : ℝ`. -/
theorem isInnerOdeSolOn_innerF_innerG {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    IsInnerOdeSolOn ξStar (innerF ξStar z₀) (innerG ξStar z₀) Set.univ := by
  intro z _
  have hf_hd : ∀ w : ℝ, HasDerivAt (innerF ξStar z₀)
      (-ξStar * Real.log (innerF ξStar z₀ w)) w := hasDerivAt_innerF hξ z₀
  have hf_pos : ∀ w : ℝ, 0 < innerF ξStar z₀ w := fun w ↦ zero_lt_one.trans (one_lt_innerF hξ z₀ w)
  have hg_hd : ∀ w : ℝ, HasDerivAt (innerG ξStar z₀)
      (ξStar ^ 2 * (-ξStar * Real.log (innerF ξStar z₀ w) / innerF ξStar z₀ w)) w := fun w ↦
    (((hf_hd w).log (hf_pos w).ne').const_mul (ξStar ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (innerG_apply ξStar z₀ u).symm)
  have hev_flux :
      (fun w ↦ innerF ξStar z₀ w * deriv (innerG ξStar z₀) w) =
        fun w ↦ -ξStar * innerG ξStar z₀ w := by
    ext w; rw [(hg_hd w).deriv, innerG_apply]
    have hne : innerF ξStar z₀ w ≠ 0 := (hf_pos w).ne'
    field_simp [hne]
  have hflux_hd : HasDerivAt (fun w ↦ innerF ξStar z₀ w * deriv (innerG ξStar z₀) w)
      (-ξStar * deriv (innerG ξStar z₀) z) z := by
    rw [hev_flux]
    exact ((hg_hd z).const_mul (-ξStar)).congr_deriv (by rw [(hg_hd z).deriv])
  refine ⟨(hf_hd z).differentiableAt, (hg_hd z).differentiableAt, hflux_hd.differentiableAt,
    ?_, ?_⟩
  · rw [(hf_hd z).deriv, innerG_apply]; ring
  · rw [hflux_hd.deriv]; ring

/-- Far-field limit `innerF ξ* z₀ z → 1` as `z → +∞` for `ξ* > 0`. -/
theorem tendsto_innerF_atTop {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Tendsto (innerF ξStar z₀) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨innerPhi ξStar z₀ (1 + ε) + 1, fun z hz ↦ ?_⟩
  have hy1 : 1 < innerF ξStar z₀ z := one_lt_innerF hξ z₀ z
  have hlt : innerF ξStar z₀ z < 1 + ε := (innerF_lt_iff hξ (by linarith)).mpr (by linarith)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]
  linarith

private lemma tendsto_log_innerF_atTop {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Tendsto (fun z ↦ Real.log (innerF ξStar z₀ z)) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_innerF_atTop hξ z₀)
  rwa [Real.log_one] at h

/-- Derivative far-field limit `(innerF ξ* z₀)'(z) → 0` as `z → +∞` for `ξ* > 0`. -/
theorem tendsto_deriv_innerF_atTop {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Tendsto (deriv (innerF ξStar z₀)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun z ↦ -ξStar * Real.log (innerF ξStar z₀ z)) atTop (𝓝 0) := by
    simpa using (tendsto_log_innerF_atTop hξ z₀).const_mul (-ξStar)
  exact hlim.congr fun z ↦ (hasDerivAt_innerF hξ z₀ z).deriv.symm

/-- Far-field limit `innerG ξ* z₀ z → 0` as `z → +∞` for `ξ* > 0`. -/
theorem tendsto_innerG_atTop {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ : ℝ) :
    Tendsto (innerG ξStar z₀) atTop (𝓝 0) := by
  have hlim : Tendsto (fun z ↦ ξStar ^ 2 * Real.log (innerF ξStar z₀ z)) atTop (𝓝 0) := by
    simpa using (tendsto_log_innerF_atTop hξ z₀).const_mul (ξStar ^ 2)
  exact hlim.congr fun z ↦ (innerG_apply ξStar z₀ z).symm

/-- Non-vacuity check: applying `CrossDiffusion.isInnerOdeSol_reduction` to the global implicit
solution `(innerF ξ* z₀, innerG ξ* z₀)` recovers `gHat = ξ*² log fHat` and `fHat' = -ξ* log fHat`
for `ξ* > 0`. -/
theorem isInnerOdeSol_reduction_innerF {ξStar : ℝ} (hξ : 0 < ξStar) (z₀ z : ℝ) :
    innerG ξStar z₀ z = ξStar ^ 2 * Real.log (innerF ξStar z₀ z) ∧
      deriv (innerF ξStar z₀) z = -ξStar * Real.log (innerF ξStar z₀ z) :=
  isInnerOdeSol_reduction hξ.ne' (isInnerOdeSolOn_innerF_innerG hξ z₀)
    (fun w ↦ zero_lt_one.trans (one_lt_innerF hξ z₀ w))
    (tendsto_innerF_atTop hξ z₀) (tendsto_deriv_innerF_atTop hξ z₀) z

end InnerImplicitSolution

/-! ### 4. Combined Two-Term Series and Numerical Fit (Sections 3.3–3.4) -/

section CombinedSeriesAndFit

private lemma a11Const_pos : 0 < a11Const := by
  rw [a11Const_def]; exact Real.sqrt_pos.2 (div_pos zero_lt_two Real.pi_pos)

private lemma ell0Const_a11Const : ell0Const a11Const = Real.pi / 2 := by
  rw [ell0Const_apply, a11Const_def, Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le),
    one_div, inv_div]

private lemma ell1Const_a11Const_a12Const :
    ell1Const a11Const a12Const = -((4 * Real.pi - 1 + Real.log 2) / 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (√(2 / Real.pi)) ^ 2 = 2 / Real.pi := Real.sq_sqrt (div_nonneg zero_le_two hpi.le)
  have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hcub : (√(2 / Real.pi)) ^ 3 = 2 * √2 / Real.pi ^ (3 / 2 : ℝ) := by
    calc (√(2 / Real.pi)) ^ 3
      _ = (√(2 / Real.pi)) ^ 2 * √(2 / Real.pi) := by ring
      _ = (2 / Real.pi) * (√2 / √Real.pi) := by rw [hsq, Real.sqrt_div zero_le_two]
      _ = 2 * √2 / (Real.pi * √Real.pi) := by ring
      _ = 2 * √2 / Real.pi ^ (3 / 2 : ℝ) := by rw [hpi32]
  rw [ell1Const_apply, a11Const_def, a12Const_def, hsq, hcub]
  have hpi32_ne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hrt2_ne : √2 ≠ 0 := by positivity
  field_simp [hpi.ne', hpi32_ne, hrt2_ne]; rw [h2sq]; ring

/-- Non-equality between the second-order coefficient `ell1Const a11Const a12Const / 2` computed
from `CrossDiffusion.a12Const` and the variant `-((4π - 1 - log 2) / 6)`. -/
theorem deltaTwoTerm_repaired_ne_printed :
    ell1Const a11Const a12Const / 2 ≠ -((4 * Real.pi - 1 - Real.log 2) / 6) := by
  rw [ell1Const_a11Const_a12Const]; intro heq; linarith [Real.log_pos one_lt_two]

/-- Explicit two-term asymptotic series for `δ(ε)` as `ε → 0⁺` using
`CrossDiffusion.a11Const` and `CrossDiffusion.a12Const`. -/
theorem deltaTwoTerm_explicit {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) -
      (ell0Const a11Const * (δ ε)⁻¹ ^ 2 + ell1Const a11Const a12Const * (δ ε)⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (δ ε)⁻¹) :
    (fun ε ↦ δ ε - (√(Real.pi / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) -
      ((4 * Real.pi - 1 + Real.log 2) / 6) * (Real.log (1 / ε))⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hℓ₀_pos : 0 < ell0Const a11Const := by
    rw [ell0Const_a11Const]; exact half_pos Real.pi_pos
  have hinv := isLittleO_twoTerm_inversion_delta hℓ₀_pos hδ_pos hδ_zero hL
  rw [ell0Const_a11Const, ell1Const_a11Const_a12Const] at hinv
  exact hinv.congr' (Eventually.of_forall fun ε ↦ by ring) EventuallyEq.rfl

private lemma inv_two_mul_sqrt_two_div_pi :
    1 / (2 * √(2 / Real.pi)) = √Real.pi / (2 * √2) := by
  linarith [etaTwoTermCoeff2_a11_eq]

/-- Explicit two-term asymptotic series for the apparent interface speed `η*(ε) = δ(ε) ξ*(ε)`
as `ε → 0⁺`. -/
theorem etaStarTwoTerm_explicit {δ ξStar : ℝ → ℝ}
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) -
      (ell0Const a11Const * (δ ε)⁻¹ ^ 2 + ell1Const a11Const a12Const * (δ ε)⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (δ ε)⁻¹)
    (hξ : (fun ε ↦ ξStar ε - (a11Const + a12Const * δ ε)) =o[𝓝[>] 0] δ) :
    (fun ε ↦ δ ε * ξStar ε - ((Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) -
      (√Real.pi / (2 * √2)) * (Real.log (1 / ε))⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hinv := isLittleO_twoTerm_inversion_etaStar a11Const_pos rfl rfl hδ_pos hδ_zero hL hξ
  rwa [a11Const_def, inv_two_mul_sqrt_two_div_pi] at hinv

/-- Explicit two-term asymptotic series for the origin slope `a₁(ε)` as `ε → 0⁺`. -/
theorem a1TwoTerm_explicit {δ a₁ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) -
      (ell0Const a11Const * (δ ε)⁻¹ ^ 2 + ell1Const a11Const a12Const * (δ ε)⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (δ ε)⁻¹)
    (ha₁ : (fun ε ↦ a₁ ε - (a11Const * δ ε + a12Const * δ ε ^ 2)) =o[𝓝[>] 0]
      fun ε ↦ δ ε ^ 2) :
    (fun ε ↦ a₁ ε - ((Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) -
      (√Real.pi / (2 * √2)) * (Real.log (1 / ε))⁻¹))
      =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hinv := isLittleO_twoTerm_inversion_a1 a11Const_pos rfl rfl hδ_pos hδ_zero hL ha₁
  have hcoeff : 1 / (2 * a11Const) = √Real.pi / (2 * √2) := by
    rw [a11Const_def, inv_two_mul_sqrt_two_div_pi]
  rwa [hcoeff] at hinv

/-- Joint non-vacuity check for `CrossDiffusion.deltaTwoTerm_explicit`,
`CrossDiffusion.etaStarTwoTerm_explicit`, and `CrossDiffusion.a1TwoTerm_explicit` specialized to
`a11Const` and `a12Const`. -/
theorem exists_twoTerm_explicit_witness :
    let δ : ℝ → ℝ := fun ε ↦
      √(ell0Const a11Const) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
        (ell1Const a11Const a12Const / 2) * (Real.log (1 / ε))⁻¹
    let ξStar : ℝ → ℝ := fun ε ↦ a11Const + a12Const * δ ε
    let a₁ : ℝ → ℝ := fun ε ↦ a11Const * δ ε + a12Const * δ ε ^ 2
    (∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ((fun ε ↦ Real.log (1 / ε) -
        (ell0Const a11Const * (δ ε)⁻¹ ^ 2 + ell1Const a11Const a12Const * (δ ε)⁻¹))
        =o[𝓝[>] 0] fun ε ↦ (δ ε)⁻¹) ∧
      ((fun ε ↦ ξStar ε - (a11Const + a12Const * δ ε)) =o[𝓝[>] 0] δ) ∧
      ((fun ε ↦ a₁ ε - (a11Const * δ ε + a12Const * δ ε ^ 2)) =o[𝓝[>] 0] fun ε ↦ δ ε ^ 2) :=
  (exists_twoTerm_inversion_witness a11Const a12Const a11Const_pos).2

/-- Exact relation between the outer approximations at `ξ = η / δ`, `ξ₀ = η* / δ`, `ξ₁ = 0` and
the numerical-fit formulas: `f₀ + δ f₁` equals `(1 - δ)(1 - η / η*)` identically, while
`g₀ + δ g₁ + δ² g₂` equals `1 - δ + δ η* √(2/π) log(1 - η / η*)`, differing from
`1 - δ + δ² √(2/π) log(1 - η / η*)` by `δ (η* - δ) √(2/π) log(1 - η / η*)`. -/
theorem outerNumericalFit_eq {δ ηStar : ℝ} (hδ : δ ≠ 0) (hηStar : ηStar ≠ 0) (η : ℝ) :
    outerF0 (ηStar / δ) (η / δ) + δ * outerF1 (ηStar / δ) 0 (η / δ) =
        (1 - δ) * (1 - η / ηStar) ∧
      outerG0 (η / δ) + δ * outerG1 (η / δ) +
          δ ^ 2 * outerG2 a11Const (ηStar / δ) (η / δ) =
        1 - δ + δ * ηStar * √(2 / Real.pi) * Real.log (1 - η / ηStar) ∧
      (outerG0 (η / δ) + δ * outerG1 (η / δ) +
          δ ^ 2 * outerG2 a11Const (ηStar / δ) (η / δ)) -
          (1 - δ + δ ^ 2 * √(2 / Real.pi) * Real.log (1 - η / ηStar)) =
        δ * (ηStar - δ) * √(2 / Real.pi) * Real.log (1 - η / ηStar) := by
  have hdiv : (η / δ) / (ηStar / δ) = η / ηStar := div_div_div_cancel_right₀ hδ η ηStar
  have hg :
      outerG0 (η / δ) + δ * outerG1 (η / δ) +
          δ ^ 2 * outerG2 a11Const (ηStar / δ) (η / δ) =
        1 - δ + δ * ηStar * √(2 / Real.pi) * Real.log (1 - η / ηStar) := by
    rw [outerG0_apply, outerG1_apply, outerG2_apply, a11Const_def, hdiv]
    field_simp [hδ]; ring
  refine ⟨?_, hg, ?_⟩
  · rw [outerF0_apply, outerF1_apply, hdiv]; field_simp [hδ, hηStar]; ring
  · rw [hg]; ring

/-- Strict inequality between `g₀ + δ g₁ + δ² g₂` at `ξ = η / δ`, `ξ₀ = η* / δ` and
`1 - δ + δ² √(2/π) log(1 - η/η*)` whenever `0 < δ`, `0 < η < η*`, and `η* ≠ δ`. -/
theorem outerNumericalFit_g_ne_printed {δ ηStar η : ℝ} (hδ : 0 < δ) (hη0 : 0 < η)
    (hη : η < ηStar) (hne : ηStar ≠ δ) :
    outerG0 (η / δ) + δ * outerG1 (η / δ) +
        δ ^ 2 * outerG2 a11Const (ηStar / δ) (η / δ) ≠
      1 - δ + δ ^ 2 * √(2 / Real.pi) * Real.log (1 - η / ηStar) := by
  have hηStar : 0 < ηStar := hη0.trans hη
  have hfit := (outerNumericalFit_eq hδ.ne' hηStar.ne' η).2.2
  have hlog_ne : Real.log (1 - η / ηStar) ≠ 0 :=
    (Real.log_neg (one_sub_div_pos hηStar hη) (by linarith [div_pos hη0 hηStar])).ne
  have hsqrt_ne : √(2 / Real.pi) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos zero_lt_two Real.pi_pos)).ne'
  have hdiff_ne : δ * (ηStar - δ) * √(2 / Real.pi) * Real.log (1 - η / ηStar) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ.ne' (sub_ne_zero.2 hne)) hsqrt_ne) hlog_ne
  intro heq
  rw [heq, sub_self] at hfit
  exact hdiff_ne hfit.symm

end CombinedSeriesAndFit

end Papers.arxiv_2606_15228
