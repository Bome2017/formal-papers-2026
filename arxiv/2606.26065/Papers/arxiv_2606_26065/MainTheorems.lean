module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.DyadicAssembly
public import Papers.arxiv_2606_26065.DyadicSpaces
public import Papers.arxiv_2606_26065.FiniteShellRandom
public import Papers.arxiv_2606_26065.LpAssembly
public import Papers.arxiv_2606_26065.ParacontrolledBridge
public import Papers.arxiv_2606_26065.PathwiseConvergence
public import Papers.arxiv_2606_26065.PowerLawSummability
public import Papers.arxiv_2606_26065.SecondChaosClosure
public import Papers.arxiv_2606_26065.TimeLiftBlock
public import Papers.arxiv_2606_26065.TimeLiftPaths
public import Papers.arxiv_2606_26065.TimeLiftSetup

/-!
# Main Theorems and Near-Output Paracontrolled Application (`thm:final`, `thm:intro-main`,
# `cor:paracontrolled-app`)

Combines the power-law summability window (`prop:power-law`, `cor:lambda-window`), uniform `L^p`
boundedness and `L^p` operator-norm cutoff convergence (`thm:Lp-assembly`), full-probability
pathwise uniform control and full-sequence cutoff convergence (`thm:pathwise`), second Wiener
chaos closure, and the localized Bony near-output paracontrolled interpretation
(`cor:paracontrolled-app`) of `arXiv:2606.26065` ("Localized Centered Second-Chaos Operators").

## Main declarations

* `Papers.arxiv_2606_26065.decoupledLocalizedChaos_final`,
  `Papers.arxiv_2606_26065.wickLocalizedChaos_final`: Theorem `thm:final` (`(i)` and `(ii)`)
  for independent Gaussian legs and for completely Wick-centered same-family blocks.
* `Papers.arxiv_2606_26065.decoupledLocalizedChaos_intro_main`,
  `Papers.arxiv_2606_26065.wickLocalizedChaos_intro_main`: condensed main theorem
  (`thm:intro-main`).
* `Papers.arxiv_2606_26065.paracontrolled_nearOutput_decoupled`,
  `Papers.arxiv_2606_26065.paracontrolled_nearOutput_wick`,
  `Papers.arxiv_2606_26065.paracontrolled_nearOutput_model_gains`,
  `Papers.arxiv_2606_26065.paracontrolled_nearOutput_equal_gain`: Corollary
  `cor:paracontrolled-app` (`\eqref{eq:pc-operator-formal}`–`\eqref{eq:pc-equal-gain}`).
* `Papers.arxiv_2606_26065.exists_nondegenerate_localizedTimeModel_witness`: unconditional
  non-degenerate joint-hypothesis witness for `LocalizedTimeModel`, `TimeRegularityAssumption`,
  `GalerkinFiniteStateCondition`, and the strict power-law window.

## Source correspondence

Formalizes Section 1.2 and Sections 3.4–3.5 (`\label{thm:final}`,
`\eqref{eq:pc-operator-formal}`–`\eqref{eq:pc-equal-gain}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26065

open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap Topology
open Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace (SeparableSpace)

/-! ### 1. Main Theorem (`thm:final`) -/

section FinalTheorem

/-- Transparent shorthand for uniform `L^p` (`2 ≤ p`) operator-norm boundedness (with explicit
`MemLp` guard so `ENNReal.toReal` never totalizes `⊤`), `L^p` cutoff convergence (`jL → ∞`), and
conditional full-probability pathwise cutoff convergence with `P`-a.e. agreement between the
pathwise and `L^p` assemblies under `GalerkinFiniteStateCondition`. -/
abbrev HasUniformLpAndPathwiseConvergence {d K : ℕ} {T σ β ζ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] (P : Measure Ω) (M : LocalizedTimeModel d K T ℋ₁ ℋ₂)
    (B_Lp B_path : GalerkinCutoff → Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :
    Prop :=
  (∀ {p : ℝ}, 2 ≤ p →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : GalerkinCutoff),
      MemLp (B_Lp Λ) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun x ↦ ‖B_Lp Λ x‖) (ENNReal.ofReal p) P).toReal ≤ C) ∧
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun x ↦ ‖B_Lp (jL : GalerkinCutoff) x - B_Lp ⊤ x‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0)) ∧
  (GalerkinFiniteStateCondition M →
    ∃ Ω_star : Set Ω, (∀ᵐ x ∂P, x ∈ Ω_star) ∧ P Ω_star = 1 ∧
      (∀ x, x ∈ Ω_star →
        Tendsto (fun jL : ℕ ↦ B_path (jL : GalerkinCutoff) x) atTop (𝓝 (B_path ⊤ x))) ∧
      (∀ Λ : GalerkinCutoff, B_path Λ =ᵐ[P] B_Lp Λ))

/-- Theorem `thm:final` (decoupled independent Gaussian legs): under the continuous Gaussian setup
of Section `sec:setup`, order-zero symbol bound `\eqref{eq:m-size}`, covariance bounds
`\eqref{eq:S-size}`, time-regularity and cutoff-convergence hypotheses in `ass:time`, and the
power-law envelope `\eqref{eq:power-envelope}` `𝒢(N) ≤ C_G N^{-Γ}` with `Γ > d / 2`, for every
reparametrization `λ ∈ ℝ` (in particular `λ > 0`) and strict regularity exponents
`s < λ + Γ - d`, `max{0, d - Γ} < σ < λ + Γ - d`, setting `β = s - λ` and `ζ = σ - λ`, there
exists `ε > 0` below the strict margins such that:
1. `(i)` (independent of `GalerkinFiniteStateCondition`): for every finite `p ≥ 2`, the localized
   centered Galerkin operators `decoupledAssembledOp ... Λ : 𝕏_T^σ →L[ℝ] 𝕐_T^{s-λ,σ-λ}` are
   uniformly bounded in `L^p(Ω)` across `Λ ∈ 𝔻 ∪ {∞}`, converge in `L^p(Ω)` operator norm as
   `jL → ∞` to the `Λ = ⊤` limit, and have scalar pairings in the closed centered second Wiener
   chaos subspace;
2. `(ii)` under `gal : GalerkinFiniteStateCondition M`, there is a single full-probability event
   `Ω_*` (`P Ω_* = 1`) on which all dyadic blocks satisfy the simultaneous bound,
   `sup_Λ ‖ℬ^∘_Λ(ω)‖ < ∞`, the full Galerkin sequence `jL ↦ ℬ^∘_{2^{jL}}(ω)` converges
   pathwise in `𝕏_T^σ →L[ℝ] 𝕐_T^{s-λ,σ-λ}` operator norm to `ℬ^∘_∞(ω)`, and `ℬ^∘_Λ` agrees
   `P`-a.e. with the `L^p` assembly. -/
theorem decoupledLocalizedChaos_final {d K : ℕ} {T C_G Γ lam s σ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun x (h : ℋ₁) ↦ W1 h x) (fun x (h : ℋ₂) ↦ W2 h x) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hCG : 0 < C_G) (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ)
    (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ)
    (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    let _ := hW1.isProbabilityMeasure
    ∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      (∀ {p : ℝ}, 2 ≤ p →
        (∃ C : ℝ, 0 ≤ C ∧
          ∀ (Λ : GalerkinCutoff),
            let B_Λ := decoupledAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
              heps hW1 hW2 hindep M ass hMaj Λ
            MemLp B_Λ (ENNReal.ofReal p) P ∧
            (eLpNorm (fun x ↦ ‖B_Λ x‖) (ENNReal.ofReal p) P).toReal ≤
              C * M.C_m * M.C_S ^ 2 * M.sk.const *
                (T * (sobolevMajorant d M.adm M.gEnv eps (s - lam) σ).toReal +
                  T ^ 2 * (besovMajorant d M.adm M.gEnv eps (σ - lam) σ).toReal)) ∧
        Tendsto (fun jL : ℕ ↦
          (eLpNorm (fun x ↦
            ‖decoupledAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                heps hW1 hW2 hindep M ass hMaj (jL : GalerkinCutoff) x -
              decoupledAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                heps hW1 hW2 hindep M ass hMaj ⊤ x‖)
            (ENNReal.ofReal p) P).toReal) atTop (𝓝 0)) ∧
      (∀ (Λ : GalerkinCutoff) (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ},
        t ∈ Icc (0 : ℝ) T → ∀ g : L2Freq d,
          ∃ hInt : MemLp (fun x ↦
              ⟪(decoupledAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                heps hW1 hW2 hindep M ass hMaj Λ x w).toSeq jM t, g⟫) 2 P,
            hInt.toLp _ ∈ decoupledSecondChaosSubmodule hW1 hW2) ∧
      (GalerkinFiniteStateCondition M →
        ∃ Ω_star : Set Ω, (∀ᵐ x ∂P, x ∈ Ω_star) ∧ P Ω_star = 1 ∧
          ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ x, 0 ≤ C_star x) ∧
            (∀ x, x ∈ Ω_star → ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
              IsAdmissibleTriad M.adm jN jQ jM →
              ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM x‖ ≤
                C_star x * blockProfile d M.gEnv eps jN jQ jM) ∧
            (∀ x, x ∈ Ω_star →
              (⨆ Λ : GalerkinCutoff,
                ‖decoupledPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  hW1 hW2 hindep M ass Λ x‖) ≤
                C_star x * (T * (sobolevMajorant d M.adm M.gEnv eps (s - lam) σ).toReal +
                  T ^ 2 * (besovMajorant d M.adm M.gEnv eps (σ - lam) σ).toReal)) ∧
            (∀ x, x ∈ Ω_star →
              Tendsto (fun jL : ℕ ↦
                decoupledPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  hW1 hW2 hindep M ass (jL : GalerkinCutoff) x)
                atTop (𝓝 (decoupledPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  hW1 hW2 hindep M ass ⊤ x))) ∧
            (∀ Λ : GalerkinCutoff,
              decoupledPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                hW1 hW2 hindep M ass Λ =ᵐ[P]
                decoupledAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  heps hW1 hW2 hindep M ass hMaj Λ)) := by
  let _ := hW1.isProbabilityMeasure
  obtain ⟨eps, heps, hMaj⟩ :=
    exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window
      d M.adm M.gEnv C_G Γ lam s σ hCG hg hΓ hs hσ_lo hσ_hi
  refine ⟨eps, heps, hMaj, ?_, ?_, ?_⟩
  · intro p hp
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    obtain ⟨C, hC, hLp⟩ :=
      decoupledAssembledOp_Lp_assembly (σ := σ) (β := s - lam) (ζ := σ - lam)
        heps hW1 hW2 hindep M ass hMaj hp
    exact ⟨⟨C, hC, fun Λ ↦ ⟨(hLp Λ).1, (hLp Λ).2.1⟩⟩,
      decoupledAssembledOp_tendsto_cutoff (σ := σ) (β := s - lam) (ζ := σ - lam)
        heps hW1 hW2 hindep M ass hMaj hp⟩
  · intro Λ w jM t ht g
    exact decoupledAssembledOp_eval_mem_secondChaos (σ := σ) (β := s - lam) (ζ := σ - lam)
      heps hW1 hW2 hindep M ass hMaj Λ w jM ht g
  · intro gal
    obtain ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hblk, _, hsup, hconv, hae, _⟩ :=
      decoupledPathwiseOp_pathwise_convergence (σ := σ) (β := s - lam) (ζ := σ - lam)
        heps hW1 hW2 hindep M ass gal hMaj
    exact ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn,
      fun x hx ↦ hblk x hx, fun x hx ↦ hsup x hx, fun x hx ↦ hconv x hx, hae⟩

/-- Theorem `thm:final` (completely Wick-centered same-family case): identical `L^p` uniform
boundedness, `L^p` operator-norm cutoff convergence, second Wiener chaos closure, and conditional
full-probability pathwise uniform bound and cutoff convergence for same-family Wick squares
`wickAssembledOp` / `wickPathwiseOp`. -/
theorem wickLocalizedChaos_final {d K : ℕ} {T C_G Γ lam s σ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (hCG : 0 < C_G) (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ)
    (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ)
    (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    let _ := hW.isProbabilityMeasure
    ∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      (∀ {p : ℝ}, 2 ≤ p →
        (∃ C : ℝ, 0 ≤ C ∧
          ∀ (Λ : GalerkinCutoff),
            let B_Λ := wickAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
              heps hW M ass hMaj Λ
            MemLp B_Λ (ENNReal.ofReal p) P ∧
            (eLpNorm (fun x ↦ ‖B_Λ x‖) (ENNReal.ofReal p) P).toReal ≤
              C * M.C_m * M.C_S ^ 2 * M.sk.const *
                (T * (sobolevMajorant d M.adm M.gEnv eps (s - lam) σ).toReal +
                  T ^ 2 * (besovMajorant d M.adm M.gEnv eps (σ - lam) σ).toReal)) ∧
        Tendsto (fun jL : ℕ ↦
          (eLpNorm (fun x ↦
            ‖wickAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                heps hW M ass hMaj (jL : GalerkinCutoff) x -
              wickAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                heps hW M ass hMaj ⊤ x‖)
            (ENNReal.ofReal p) P).toReal) atTop (𝓝 0)) ∧
      (∀ (Λ : GalerkinCutoff) (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ},
        t ∈ Icc (0 : ℝ) T → ∀ g : L2Freq d,
          ∃ hInt : MemLp (fun x ↦
              ⟪(wickAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                heps hW M ass hMaj Λ x w).toSeq jM t, g⟫) 2 P,
            hInt.toLp _ ∈ wickSecondChaosSubmodule hW) ∧
      (GalerkinFiniteStateCondition M →
        ∃ Ω_star : Set Ω, (∀ᵐ x ∂P, x ∈ Ω_star) ∧ P Ω_star = 1 ∧
          ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ x, 0 ≤ C_star x) ∧
            (∀ x, x ∈ Ω_star → ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
              IsAdmissibleTriad M.adm jN jQ jM →
              ‖wickBlockPath hW M ass Λ jN jQ jM x‖ ≤
                C_star x * blockProfile d M.gEnv eps jN jQ jM) ∧
            (∀ x, x ∈ Ω_star →
              (⨆ Λ : GalerkinCutoff,
                ‖wickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  hW M ass Λ x‖) ≤
                C_star x * (T * (sobolevMajorant d M.adm M.gEnv eps (s - lam) σ).toReal +
                  T ^ 2 * (besovMajorant d M.adm M.gEnv eps (σ - lam) σ).toReal)) ∧
            (∀ x, x ∈ Ω_star →
              Tendsto (fun jL : ℕ ↦
                wickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  hW M ass (jL : GalerkinCutoff) x)
                atTop (𝓝 (wickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  hW M ass ⊤ x))) ∧
            (∀ Λ : GalerkinCutoff,
              wickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                hW M ass Λ =ᵐ[P]
                wickAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
                  heps hW M ass hMaj Λ)) := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨eps, heps, hMaj⟩ :=
    exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window
      d M.adm M.gEnv C_G Γ lam s σ hCG hg hΓ hs hσ_lo hσ_hi
  refine ⟨eps, heps, hMaj, ?_, ?_, ?_⟩
  · intro p hp
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    obtain ⟨C, hC, hLp⟩ :=
      wickAssembledOp_Lp_assembly (σ := σ) (β := s - lam) (ζ := σ - lam)
        heps hW M ass hMaj hp
    exact ⟨⟨C, hC, fun Λ ↦ ⟨(hLp Λ).1, (hLp Λ).2.1⟩⟩,
      wickAssembledOp_tendsto_cutoff (σ := σ) (β := s - lam) (ζ := σ - lam)
        heps hW M ass hMaj hp⟩
  · intro Λ w jM t ht g
    exact wickAssembledOp_eval_mem_secondChaos (σ := σ) (β := s - lam) (ζ := σ - lam)
      heps hW M ass hMaj Λ w jM ht g
  · intro gal
    obtain ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hblk, _, hsup, hconv, hae, _⟩ :=
      wickPathwiseOp_pathwise_convergence (σ := σ) (β := s - lam) (ζ := σ - lam)
        heps hW M ass gal hMaj
    exact ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn,
      fun x hx ↦ hblk x hx, fun x hx ↦ hsup x hx, fun x hx ↦ hconv x hx, hae⟩

end FinalTheorem

/-! ### 2. Condensed Main Theorem (`thm:intro-main`) -/

section IntroMainTheorem

private lemma model_majorant_const_nonneg {d K : ℕ} {T eps β ζ σ : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ C * M.C_m * M.C_S ^ 2 * M.sk.const *
      (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
        T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) := by
  have hsk : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hT := M.hT
  have hS := ENNReal.toReal_nonneg (a := sobolevMajorant d M.adm M.gEnv eps β σ)
  have hB := ENNReal.toReal_nonneg (a := besovMajorant d M.adm M.gEnv eps ζ σ)
  have hCm := M.hC_m_nonneg
  positivity

/-- Theorem `thm:intro-main` (condensed form, decoupled independent Gaussian legs): uniform `L^p`
(`2 ≤ p`) boundedness and `L^p` operator-norm cutoff convergence of the localized centered
Galerkin operators `𝕏_T^σ →L[ℝ] 𝕐_T^{s-λ,σ-λ}` in the strict power-law window
`Γ > d / 2`, `s < λ + Γ - d`, `max{0, d - Γ} < σ < λ + Γ - d`, together with full-probability
pathwise cutoff convergence under `GalerkinFiniteStateCondition`. -/
theorem decoupledLocalizedChaos_intro_main {d K : ℕ} {T C_G Γ lam s σ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun x (h : ℋ₁) ↦ W1 h x) (fun x (h : ℋ₂) ↦ W2 h x) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (hCG : 0 < C_G) (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ)
    (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ)
    (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    let _ := hW1.isProbabilityMeasure
    ∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      HasUniformLpAndPathwiseConvergence P M
        (decoupledAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          heps hW1 hW2 hindep M ass hMaj)
        (decoupledPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          hW1 hW2 hindep M ass) := by
  let _ := hW1.isProbabilityMeasure
  obtain ⟨eps, heps, hMaj, hLp, _, hpath⟩ :=
    decoupledLocalizedChaos_final hW1 hW2 hindep M ass hCG hg hΓ hs hσ_lo hσ_hi
  refine ⟨eps, heps, hMaj, fun {p} hp ↦ ?_, fun gal ↦ ?_⟩
  · obtain ⟨⟨C, hC, hbd⟩, hconv⟩ := hLp hp
    exact ⟨⟨_, model_majorant_const_nonneg M hC, fun Λ ↦ hbd Λ⟩, hconv⟩
  · obtain ⟨Ω_star, hΩ_ae, hP_star, _, _, _, _, _, hconv, hae⟩ := hpath gal
    exact ⟨Ω_star, hΩ_ae, hP_star, hconv, hae⟩

/-- Theorem `thm:intro-main` (condensed form, same-family Wick squares after complete Wick
centering). -/
theorem wickLocalizedChaos_intro_main {d K : ℕ} {T C_G Γ lam s σ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (hCG : 0 < C_G) (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ)
    (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ)
    (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    let _ := hW.isProbabilityMeasure
    ∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      HasUniformLpAndPathwiseConvergence P M
        (wickAssembledOp (σ := σ) (β := s - lam) (ζ := σ - lam) heps hW M ass hMaj)
        (wickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam) hW M ass) := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨eps, heps, hMaj, hLp, _, hpath⟩ :=
    wickLocalizedChaos_final hW M ass hCG hg hΓ hs hσ_lo hσ_hi
  refine ⟨eps, heps, hMaj, fun {p} hp ↦ ?_, fun gal ↦ ?_⟩
  · obtain ⟨⟨C, hC, hbd⟩, hconv⟩ := hLp hp
    exact ⟨⟨_, model_majorant_const_nonneg M hC, fun Λ ↦ hbd Λ⟩, hconv⟩
  · obtain ⟨Ω_star, hΩ_ae, hP_star, _, _, _, _, _, hconv, hae⟩ := hpath gal
    exact ⟨Ω_star, hΩ_ae, hP_star, hconv, hae⟩

end IntroMainTheorem

/-! ### 3. Near-Output Wick-Centered Paracontrolled Application (`cor:paracontrolled-app`) -/

section ParacontrolledApplication

/-- Replace the soft-incidence kernel of a `LocalizedTimeModel` without changing any other field
(used to form the real and imaginary components `k = k_Re + i k_Im` of `k = \widehat{\varphi}` for
an arbitrary smooth compactly supported physical cutoff `φ ∈ C_c^∞(ℝ^d)`). -/
def LocalizedTimeModel.withSoftIncidence {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (sk' : SoftIncidenceKernel d) :
    LocalizedTimeModel d K T ℋ₁ ℋ₂ :=
  { M with sk := sk' }

@[simp]
lemma LocalizedTimeModel.withSoftIncidence_adm {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (sk' : SoftIncidenceKernel d) :
    (M.withSoftIncidence sk').adm = M.adm := by
  unfold LocalizedTimeModel.withSoftIncidence
  rfl

@[simp]
lemma LocalizedTimeModel.withSoftIncidence_gEnv {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (sk' : SoftIncidenceKernel d) :
    (M.withSoftIncidence sk').gEnv = M.gEnv := by
  funext jN
  rw [LocalizedTimeModel.gEnv_apply, LocalizedTimeModel.gEnv_apply]
  unfold LocalizedTimeModel.withSoftIncidence
  rfl

lemma blockTimeTriple_withSoftIncidence {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (sk' : SoftIncidenceKernel d)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    blockTimeTriple (M.withSoftIncidence sk') Λ jN jQ jM =
      blockTimeTriple M Λ jN jQ jM := by
  rw [blockTimeTriple_apply, blockTimeTriple_apply]
  unfold LocalizedTimeModel.withSoftIncidence
  rfl

/-- Transport `TimeRegularityAssumption` across `LocalizedTimeModel.withSoftIncidence`. -/
def TimeRegularityAssumption.withSoftIncidence {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} (ass : TimeRegularityAssumption M)
    (sk' : SoftIncidenceKernel d) :
    TimeRegularityAssumption (M.withSoftIncidence sk') where
  theta0 := ass.theta0
  htheta0_pos := ass.htheta0_pos
  Theta0 := ass.Theta0
  Theta1 := ass.Theta1
  Theta2 := ass.Theta2
  hTheta0_nonneg := ass.hTheta0_nonneg
  hTheta1_nonneg := ass.hTheta1_nonneg
  hTheta2_nonneg := ass.hTheta2_nonneg
  C_theta := ass.C_theta
  hC_theta_nonneg := ass.hC_theta_nonneg
  m_inc := ass.m_inc
  S1_inc := ass.S1_inc
  S2_inc := ass.S2_inc
  time_absorb := ass.time_absorb
  m_conv_unif := ass.m_conv_unif
  m_conv_holder := ass.m_conv_holder
  S1_conv_unif := ass.S1_conv_unif
  S1_conv_holder := ass.S1_conv_holder
  S2_conv_unif := ass.S2_conv_unif
  S2_conv_holder := ass.S2_conv_holder

/-- Transport `GalerkinFiniteStateCondition` across `LocalizedTimeModel.withSoftIncidence`. -/
def GalerkinFiniteStateCondition.withSoftIncidence {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} (gal : GalerkinFiniteStateCondition M)
    (sk' : SoftIncidenceKernel d) :
    GalerkinFiniteStateCondition (M.withSoftIncidence sk') where
  lCut := gal.lCut
  hlCut_pos := gal.hlCut_pos
  finite_states := by
    simpa only [blockTimeTriple_withSoftIncidence] using gal.finite_states
  eventually_top := by
    simpa only [blockTimeTriple_withSoftIncidence] using gal.eventually_top

/-- Complexified (real-and-imaginary) near-output paracontrolled operator
`𝒯^{∘,near}_Λ = (ℬ^{∘,Re}_Λ, ℬ^{∘,Im}_Λ)` for independent Gaussian legs and an arbitrary
`φ ∈ C_c^∞(ℝ^d)` (`zgq123456.tex:260, 1273-1310`), representing `k = k_Re + i k_Im` on the
underlying real Banach space `(𝕏_T^σ →L[ℝ] 𝕐_T^{β,ζ}) × (𝕏_T^σ →L[ℝ] 𝕐_T^{β,ζ})`. -/
def paracontrolledNearOutputDecoupledOp {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun x (h : ℋ₁) ↦ W1 h x) (fun x (h : ℋ₂) ↦ W2 h x) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) (ω : Ω) :
    (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) ×
      (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
  (decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep
      (M.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp)) (by simpa using hMaj) Λ ω,
   decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep
      (M.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp)) (by simpa using hMaj) Λ ω)

/-- Pathwise version of `paracontrolledNearOutputDecoupledOp` (`\eqref{eq:pc-operator-formal}`). -/
def paracontrolledNearOutputDecoupledPathwiseOp {d K : ℕ} {T σ β ζ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun x (h : ℋ₁) ↦ W1 h x) (fun x (h : ℋ₂) ↦ W2 h x) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (Λ : GalerkinCutoff) (ω : Ω) :
    (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) ×
      (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
  (decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep
      (M.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp)) Λ ω,
   decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep
      (M.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp)) Λ ω)

/-- Complexified (real-and-imaginary) near-output Wick-centered paracontrolled operator
`𝒯^{∘,near}_Λ = (ℬ^{∘,Re}_Λ, ℬ^{∘,Im}_Λ)` for same-family Wick squares and an arbitrary
`φ ∈ C_c^∞(ℝ^d)` (`\eqref{eq:pc-operator-formal}`--`\eqref{eq:pc-equals-B}`). -/
def paracontrolledNearOutputWickOp {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps) (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤)
    (Λ : GalerkinCutoff) (ω : Ω) :
    (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) ×
      (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
  (wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW
      (M.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp)) (by simpa using hMaj) Λ ω,
   wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW
      (M.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp)) (by simpa using hMaj) Λ ω)

/-- Pathwise version of `paracontrolledNearOutputWickOp` (`\eqref{eq:pc-operator-formal}`). -/
def paracontrolledNearOutputWickPathwiseOp {d K : ℕ} {T σ β ζ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (Λ : GalerkinCutoff) (ω : Ω) :
    (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) ×
      (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) :=
  (wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW
      (M.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelRe φ hφ_diff hφ_supp)) Λ ω,
   wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW
      (M.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp))
      (ass.withSoftIncidence (softIncidenceKernelIm φ hφ_diff hφ_supp)) Λ ω)

/-- Transparent shorthand for uniform `L^p` (`2 ≤ p`) boundedness (with `MemLp` guard), `L^p`
cutoff convergence, and conditional single-event pathwise convergence + `P`-a.e. agreement for a
complexified (real-and-imaginary product) operator family. -/
abbrev HasUniformComplexLpAndPathwiseConvergence {d K : ℕ} {T σ β ζ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] (P : Measure Ω) (M : LocalizedTimeModel d K T ℋ₁ ℋ₂)
    (T_Lp T_path : GalerkinCutoff → Ω →
      (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ) ×
        (DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ)) :
    Prop :=
  (∀ {p : ℝ}, 2 ≤ p →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : GalerkinCutoff),
      MemLp (T_Lp Λ) (ENNReal.ofReal p) P ∧
      (eLpNorm (fun x ↦ ‖T_Lp Λ x‖) (ENNReal.ofReal p) P).toReal ≤ C) ∧
    Tendsto (fun jL : ℕ ↦
      (eLpNorm (fun x ↦ ‖T_Lp (jL : GalerkinCutoff) x - T_Lp ⊤ x‖)
        (ENNReal.ofReal p) P).toReal) atTop (𝓝 0)) ∧
  (GalerkinFiniteStateCondition M →
    ∃ Ω_star : Set Ω, (∀ᵐ x ∂P, x ∈ Ω_star) ∧ P Ω_star = 1 ∧
      (∀ x, x ∈ Ω_star →
        Tendsto (fun jL : ℕ ↦ T_path (jL : GalerkinCutoff) x) atTop (𝓝 (T_path ⊤ x))) ∧
      (∀ Λ : GalerkinCutoff, T_path Λ =ᵐ[P] T_Lp Λ))

private lemma eLpNorm_prod_le_add {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 2 ≤ p)
    {f g : Ω → E} (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ ‖(f ω, g ω)‖) (ENNReal.ofReal p) P ≤
      eLpNorm (fun ω ↦ ‖f ω‖) (ENNReal.ofReal p) P +
        eLpNorm (fun ω ↦ ‖g ω‖) (ENNReal.ofReal p) P := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  refine (eLpNorm_mono_real (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable).norm
    fun ω ↦ ?_).trans (eLpNorm_add_le hp1)
  rw [Real.norm_of_nonneg (norm_nonneg _), Prod.norm_def, Pi.add_apply]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

private lemma memLp_prodMk {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    {f g : Ω → E} (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ (f ω, g ω)) (ENNReal.ofReal p) P := by
  exact (hf.norm.add hg.norm).of_le (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by
      rw [Prod.norm_def, Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

private lemma eLpNorm_prod_norm_le_add {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 2 ≤ p)
    {f g : Ω → E} (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
    (eLpNorm (fun ω ↦ ‖(f ω, g ω)‖) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (fun ω ↦ ‖f ω‖) (ENNReal.ofReal p) P).toReal +
        (eLpNorm (fun ω ↦ ‖g ω‖) (ENNReal.ofReal p) P).toReal := by
  have hf_ne := hf.norm.eLpNorm_ne_top
  have hg_ne := hg.norm.eLpNorm_ne_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_ne, hg_ne⟩)
    (eLpNorm_prod_le_add hp hf hg)).trans_eq (ENNReal.toReal_add hf_ne hg_ne)

private lemma prod_hasUniformComplexLpAndPathwiseConvergence {d K : ℕ} {T σ β ζ : ℝ}
    {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {sk₁ sk₂ : SoftIncidenceKernel d}
    {B1_Lp B1_path B2_Lp B2_path :
      GalerkinCutoff → Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ}
    (h1 : HasUniformLpAndPathwiseConvergence P (M.withSoftIncidence sk₁) B1_Lp B1_path)
    (h2 : HasUniformLpAndPathwiseConvergence P (M.withSoftIncidence sk₂) B2_Lp B2_path) :
    HasUniformComplexLpAndPathwiseConvergence P M
      (fun Λ ω ↦ (B1_Lp Λ ω, B2_Lp Λ ω))
      (fun Λ ω ↦ (B1_path Λ ω, B2_path Λ ω)) := by
  refine ⟨fun {p} hp ↦ ?_, fun gal ↦ ?_⟩
  · obtain ⟨⟨C1, hC1, hbd1⟩, hconv1⟩ := h1.1 hp
    obtain ⟨⟨C2, hC2, hbd2⟩, hconv2⟩ := h2.1 hp
    refine ⟨⟨C1 + C2, add_nonneg hC1 hC2, fun Λ ↦ ?_⟩, ?_⟩
    · refine ⟨memLp_prodMk (hbd1 Λ).1 (hbd2 Λ).1, ?_⟩
      exact (eLpNorm_prod_norm_le_add hp (hbd1 Λ).1 (hbd2 Λ).1).trans
        (add_le_add (hbd1 Λ).2 (hbd2 Λ).2)
    · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun jL ↦ ?_)
        (by simpa using hconv1.add hconv2)
      have hsub1 := (hbd1 (jL : GalerkinCutoff)).1.sub (hbd1 ⊤).1
      have hsub2 := (hbd2 (jL : GalerkinCutoff)).1.sub (hbd2 ⊤).1
      simpa [Prod.fst_sub, Prod.snd_sub] using eLpNorm_prod_norm_le_add hp hsub1 hsub2
  · obtain ⟨Ω1, hΩ1, _, hconv1, hae1⟩ := h1.2 (gal.withSoftIncidence sk₁)
    obtain ⟨Ω2, hΩ2, _, hconv2, hae2⟩ := h2.2 (gal.withSoftIncidence sk₂)
    have h_ae : ∀ᵐ x ∂P, x ∈ Ω1 ∩ Ω2 := hΩ1.and hΩ2
    have hP_inter : P (Ω1 ∩ Ω2) = 1 := by
      have h_eq : P (Ω1 ∩ Ω2) = P Set.univ :=
        measure_congr (Filter.eventuallyEqSet_iff.mpr (by simpa using h_ae))
      rw [h_eq, measure_univ]
    refine ⟨Ω1 ∩ Ω2, h_ae, hP_inter,
      fun x hx ↦ (hconv1 x hx.1).prodMk_nhds (hconv2 x hx.2), fun Λ ↦ ?_⟩
    filter_upwards [hae1 Λ, hae2 Λ] with ω hω1 hω2
    exact Prod.ext hω1 hω2

private lemma decoupled_withSoftIncidence_conv {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps) (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun x (h : ℋ₁) ↦ W1 h x) (fun x (h : ℋ₂) ↦ W2 h x) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (sk' : SoftIncidenceKernel d)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤) :
    HasUniformLpAndPathwiseConvergence P (M.withSoftIncidence sk')
      (decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk') (by simpa using hMaj))
      (decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk')) := by
  let _ := hW1.isProbabilityMeasure
  have hMaj' : sobolevMajorant d (M.withSoftIncidence sk').adm (M.withSoftIncidence sk').gEnv eps
      β σ + besovMajorant d (M.withSoftIncidence sk').adm (M.withSoftIncidence sk').gEnv eps ζ σ <
      ⊤ := by
    simpa using hMaj
  refine ⟨fun {p} hp ↦ ?_, fun gal ↦ ?_⟩
  · let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    obtain ⟨C, hC, hLp⟩ := decoupledAssembledOp_Lp_assembly (σ := σ) (β := β) (ζ := ζ)
      heps hW1 hW2 hindep (M.withSoftIncidence sk') (ass.withSoftIncidence sk') hMaj' hp
    exact ⟨⟨_, model_majorant_const_nonneg _ hC, fun Λ ↦ ⟨(hLp Λ).1, (hLp Λ).2.1⟩⟩,
      decoupledAssembledOp_tendsto_cutoff (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk') hMaj' hp⟩
  · obtain ⟨Ω_star, hΩ_ae, hP_star, _, _, _, _, _, _, hconv, hae, _⟩ :=
      decoupledPathwiseOp_pathwise_convergence (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk') gal hMaj'
    exact ⟨Ω_star, hΩ_ae, hP_star, hconv, hae⟩

private lemma wick_withSoftIncidence_conv {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps) (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (sk' : SoftIncidenceKernel d)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤) :
    HasUniformLpAndPathwiseConvergence P (M.withSoftIncidence sk')
      (wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk') (by simpa using hMaj))
      (wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk')) := by
  let _ := hW.isProbabilityMeasure
  have hMaj' : sobolevMajorant d (M.withSoftIncidence sk').adm (M.withSoftIncidence sk').gEnv eps
      β σ + besovMajorant d (M.withSoftIncidence sk').adm (M.withSoftIncidence sk').gEnv eps ζ σ <
      ⊤ := by
    simpa using hMaj
  refine ⟨fun {p} hp ↦ ?_, fun gal ↦ ?_⟩
  · let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
      ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)⟩
    obtain ⟨C, hC, hLp⟩ := wickAssembledOp_Lp_assembly (σ := σ) (β := β) (ζ := ζ)
      heps hW (M.withSoftIncidence sk') (ass.withSoftIncidence sk') hMaj' hp
    exact ⟨⟨_, model_majorant_const_nonneg _ hC, fun Λ ↦ ⟨(hLp Λ).1, (hLp Λ).2.1⟩⟩,
      wickAssembledOp_tendsto_cutoff (σ := σ) (β := β) (ζ := ζ) heps hW
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk') hMaj' hp⟩
  · obtain ⟨Ω_star, hΩ_ae, hP_star, _, _, _, _, _, _, hconv, hae, _⟩ :=
      wickPathwiseOp_pathwise_convergence (σ := σ) (β := β) (ζ := ζ) heps hW
        (M.withSoftIncidence sk') (ass.withSoftIncidence sk') gal hMaj'
    exact ⟨Ω_star, hΩ_ae, hP_star, hconv, hae⟩

/-- Corollary `cor:paracontrolled-app` (near-output localized Bony block equivalence and
`L^p`/pathwise operator bounds, decoupled Gaussian legs): for an **arbitrary** smooth compactly
supported physical cutoff `φ ∈ C_c^∞(ℝ^d)` (no symmetry assumption on `φ`, decomposing
`k = \widehat{\varphi} = k_Re + i k_Im` on the underlying real Banach spaces per
`zgq123456.tex:260`):
1. Every localized Volterra cutoff block with bounded continuous Fourier multiplier `m_I` realized
   by `M.m` (`M.m Λ jN jQ jM u (ℓ, η, q, n) = m_I (q + ℓ)`) agrees identically on the Fourier side
   with `baseKernel ... k_Re M.m + i · baseKernel ... k_Im M.m` (`\eqref{eq:pc-equals-B}`);
2. `DyadicSourceSpace` and `DyadicTargetSpace` match the Littlewood--Paley Besov/Sobolev norms
   `L_T^∞ L² + L_T^∞ B^σ_{2,∞}` and `L_T^∞ H^{s-λ} + L_T^1 B^{σ-λ}_{2,∞}` (`\eqref{eq:Xspace}`,
   `\eqref{eq:Yspace}`), with `B^{s-λ}_{2,2} ≃L[ℂ] H^{s-λ}(ℝ^d)` (`BesselPotentialSpace`);
3. The complexified near-output paracontrolled operator `paracontrolledNearOutputDecoupledOp`
   (`\eqref{eq:pc-operator-formal}`) is uniformly bounded (with `MemLp`) and convergent in
   `L^p(Ω)` operator norm (`2 ≤ p`), and converges pathwise on a single full-probability event
   `Ω_*` under `GalerkinFiniteStateCondition`. -/
theorem paracontrolled_nearOutput_decoupled {d K : ℕ} {T C_G Γ lam s σ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun x (h : ℋ₁) ↦ W1 h x) (fun x (h : ℋ₂) ↦ W2 h x) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hCG : 0 < C_G) (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ)
    (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ)
    (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    let _ := hW1.isProbabilityMeasure
    (∀ (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ)
      {m_I : FreqSpace d → ℝ} {C_I : ℝ}, Continuous m_I → (∀ ξ, |m_I ξ| ≤ C_I) →
      (∀ ℓ η q n, M.m Λ jN jQ jM u (ℓ, η, q, n) = m_I (q + ℓ)) →
      ∀ {f_q g_1 g_2 : FreqSpace d → ℂ},
        Integrable f_q volume → Integrable g_1 volume → Integrable g_2 volume →
        ∀ n : FreqSpace d,
          (M.kDet jN : ℂ) * (chiOutScale M.cs jM n : ℂ) *
              FourierTransform.fourier (fun x ↦ (φ x : ℂ) *
                FourierTransform.fourierInv (fun ξ ↦ (m_I ξ : ℂ) *
                  ∫ q : FreqSpace d,
                    ((chiInScale M.cs jQ q : ℂ) * f_q q) *
                    ((rhoGalerkin1 M.cs M.gm Λ jN (ξ - q) : ℂ) * g_1 (ξ - q)) ∂volume) x *
                FourierTransform.fourierInv
                  (fun η ↦ (rhoGalerkin2 M.cs M.gm Λ jN η : ℂ) * g_2 η) x) n =
            ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
              ((baseKernel M.kDet M.cs M.gm (softIncidenceKernelRe φ hφ_diff hφ_supp) M.m
                  Λ jN jQ jM u (ℓ, η, q, n) : ℂ) +
                Complex.I *
                  (baseKernel M.kDet M.cs M.gm (softIncidenceKernelIm φ hφ_diff hφ_supp) M.m
                    Λ jN jQ jM u (ℓ, η, q, n) : ℂ)) *
                (f_q q * g_1 ℓ * g_2 η) ∂volume ∂volume ∂volume) ∧
    (∀ (ψ : ContDiffBump (0 : FreqSpace d)) (w : ℕ → ℝ → L2Freq d)
        (u₀ : ℝ → TauCeti.BesovSpace ℂ ψ 0 2 2) (uσ : ℝ → TauCeti.BesovSpace ℂ ψ σ 2 ⊤),
      (∀ j t, ‖w j t‖ₑ = ‖(u₀ t).block j‖ₑ) →
      (∀ j t, ‖w j t‖ₑ = ‖(uσ t).block j‖ₑ) →
      dyadicSourceENorm T σ w =
        (⨆ t ∈ Icc (0 : ℝ) T, ‖u₀ t‖ₑ) + ⨆ t ∈ Icc (0 : ℝ) T, ‖uσ t‖ₑ) ∧
    (∀ (ψ : ContDiffBump (0 : FreqSpace d)) (v : ℕ → ℝ → L2Freq d)
        (vβ : ℝ → TauCeti.BesovSpace ℂ ψ (s - lam) 2 2)
        (vζ : ℝ → TauCeti.BesovSpace ℂ ψ (σ - lam) 2 ⊤),
      (∀ j t, ‖v j t‖ₑ = ‖(vβ t).block j‖ₑ) →
      (∀ j t, ‖v j t‖ₑ = ‖(vζ t).block j‖ₑ) →
      dyadicTargetENorm T (s - lam) (σ - lam) v =
        (⨆ t ∈ Icc (0 : ℝ) T, ‖vβ t‖ₑ) + ∫⁻ t in Ioc (0 : ℝ) T, ‖vζ t‖ₑ) ∧
    (∀ (ψ : ContDiffBump (0 : FreqSpace d)),
      Nonempty (TauCeti.BesovSpace ℂ ψ (s - lam) 2 2 ≃L[ℂ]
        BesselPotentialSpace (FreqSpace d) ℂ (s - lam) 2)) ∧
    (∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      HasUniformComplexLpAndPathwiseConvergence P M
        (paracontrolledNearOutputDecoupledOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          heps hW1 hW2 hindep M ass φ hφ_diff hφ_supp hMaj)
        (paracontrolledNearOutputDecoupledPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          hW1 hW2 hindep M ass φ hφ_diff hφ_supp)) := by
  let _ := hW1.isProbabilityMeasure
  obtain ⟨eps, heps, hMaj⟩ :=
    exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window
      d M.adm M.gEnv C_G Γ lam s σ hCG hg hΓ hs hσ_lo hσ_hi
  refine ⟨fun Λ jN jQ jM u m_I C_I hm_cont hm_bd hm_eq f_q g_1 g_2 hfq hg1 hg2 n ↦
      localized_volterraCutoffBlock_fourier_eq_baseKernel M.kDet M.cs M.gm φ hφ_diff hφ_supp
        M.m Λ jN jQ jM u hm_cont hm_bd hm_eq hfq hg1 hg2 n,
    fun ψ w u₀ uσ h0 hσ ↦ dyadicSourceENorm_eq_besov_sup ψ T σ w u₀ uσ h0 hσ,
    fun ψ v vβ vζ hβ hζ ↦
      dyadicTargetENorm_eq_besov_sup_add_lintegral ψ T (s - lam) (σ - lam) v vβ vζ hβ hζ,
    fun ψ ↦ ⟨besovTwoTwo_equivBesselPotentialSpace ψ (s - lam)⟩,
    eps, heps, hMaj, prod_hasUniformComplexLpAndPathwiseConvergence
      (decoupled_withSoftIncidence_conv (σ := σ) (β := s - lam) (ζ := σ - lam) heps hW1 hW2
        hindep M ass (softIncidenceKernelRe φ hφ_diff hφ_supp) hMaj)
      (decoupled_withSoftIncidence_conv (σ := σ) (β := s - lam) (ζ := σ - lam) heps hW1 hW2
        hindep M ass (softIncidenceKernelIm φ hφ_diff hφ_supp) hMaj)⟩

/-- Corollary `cor:paracontrolled-app` (same-family Wick-centered near-output paracontrolled block
equivalence, Besov/Sobolev norm identifications, and complexified `L^p`/pathwise operator
convergence for an arbitrary smooth compactly supported physical cutoff `φ ∈ C_c^∞(ℝ^d)`). -/
theorem paracontrolled_nearOutput_wick {d K : ℕ} {T C_G Γ lam s σ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hCG : 0 < C_G) (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ))
    (hΓ : (d : ℝ) / 2 < Γ)
    (hs : s < lam + Γ - (d : ℝ))
    (hσ_lo : max 0 ((d : ℝ) - Γ) < σ)
    (hσ_hi : σ < lam + Γ - (d : ℝ)) :
    let _ := hW.isProbabilityMeasure
    (∀ (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ)
      {m_I : FreqSpace d → ℝ} {C_I : ℝ}, Continuous m_I → (∀ ξ, |m_I ξ| ≤ C_I) →
      (∀ ℓ η q n, M.m Λ jN jQ jM u (ℓ, η, q, n) = m_I (q + ℓ)) →
      ∀ {f_q g_1 g_2 : FreqSpace d → ℂ},
        Integrable f_q volume → Integrable g_1 volume → Integrable g_2 volume →
        ∀ n : FreqSpace d,
          (M.kDet jN : ℂ) * (chiOutScale M.cs jM n : ℂ) *
              FourierTransform.fourier (fun x ↦ (φ x : ℂ) *
                FourierTransform.fourierInv (fun ξ ↦ (m_I ξ : ℂ) *
                  ∫ q : FreqSpace d,
                    ((chiInScale M.cs jQ q : ℂ) * f_q q) *
                    ((rhoGalerkin1 M.cs M.gm Λ jN (ξ - q) : ℂ) * g_1 (ξ - q)) ∂volume) x *
                FourierTransform.fourierInv
                  (fun η ↦ (rhoGalerkin2 M.cs M.gm Λ jN η : ℂ) * g_2 η) x) n =
            ∫ q : FreqSpace d, ∫ ℓ : FreqSpace d, ∫ η : FreqSpace d,
              ((baseKernel M.kDet M.cs M.gm (softIncidenceKernelRe φ hφ_diff hφ_supp) M.m
                  Λ jN jQ jM u (ℓ, η, q, n) : ℂ) +
                Complex.I *
                  (baseKernel M.kDet M.cs M.gm (softIncidenceKernelIm φ hφ_diff hφ_supp) M.m
                    Λ jN jQ jM u (ℓ, η, q, n) : ℂ)) *
                (f_q q * g_1 ℓ * g_2 η) ∂volume ∂volume ∂volume) ∧
    (∀ (ψ : ContDiffBump (0 : FreqSpace d)) (w : ℕ → ℝ → L2Freq d)
        (u₀ : ℝ → TauCeti.BesovSpace ℂ ψ 0 2 2) (uσ : ℝ → TauCeti.BesovSpace ℂ ψ σ 2 ⊤),
      (∀ j t, ‖w j t‖ₑ = ‖(u₀ t).block j‖ₑ) →
      (∀ j t, ‖w j t‖ₑ = ‖(uσ t).block j‖ₑ) →
      dyadicSourceENorm T σ w =
        (⨆ t ∈ Icc (0 : ℝ) T, ‖u₀ t‖ₑ) + ⨆ t ∈ Icc (0 : ℝ) T, ‖uσ t‖ₑ) ∧
    (∀ (ψ : ContDiffBump (0 : FreqSpace d)) (v : ℕ → ℝ → L2Freq d)
        (vβ : ℝ → TauCeti.BesovSpace ℂ ψ (s - lam) 2 2)
        (vζ : ℝ → TauCeti.BesovSpace ℂ ψ (σ - lam) 2 ⊤),
      (∀ j t, ‖v j t‖ₑ = ‖(vβ t).block j‖ₑ) →
      (∀ j t, ‖v j t‖ₑ = ‖(vζ t).block j‖ₑ) →
      dyadicTargetENorm T (s - lam) (σ - lam) v =
        (⨆ t ∈ Icc (0 : ℝ) T, ‖vβ t‖ₑ) + ∫⁻ t in Ioc (0 : ℝ) T, ‖vζ t‖ₑ) ∧
    (∀ (ψ : ContDiffBump (0 : FreqSpace d)),
      Nonempty (TauCeti.BesovSpace ℂ ψ (s - lam) 2 2 ≃L[ℂ]
        BesselPotentialSpace (FreqSpace d) ℂ (s - lam) 2)) ∧
    (∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      HasUniformComplexLpAndPathwiseConvergence P M
        (paracontrolledNearOutputWickOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          heps hW M ass φ hφ_diff hφ_supp hMaj)
        (paracontrolledNearOutputWickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          hW M ass φ hφ_diff hφ_supp)) := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨eps, heps, hMaj⟩ :=
    exists_eps_sobolevMajorant_add_besovMajorant_lt_top_of_lambda_window
      d M.adm M.gEnv C_G Γ lam s σ hCG hg hΓ hs hσ_lo hσ_hi
  refine ⟨fun Λ jN jQ jM u m_I C_I hm_cont hm_bd hm_eq f_q g_1 g_2 hfq hg1 hg2 n ↦
      localized_volterraCutoffBlock_fourier_eq_baseKernel M.kDet M.cs M.gm φ hφ_diff hφ_supp
        M.m Λ jN jQ jM u hm_cont hm_bd hm_eq hfq hg1 hg2 n,
    fun ψ w u₀ uσ h0 hσ ↦ dyadicSourceENorm_eq_besov_sup ψ T σ w u₀ uσ h0 hσ,
    fun ψ v vβ vζ hβ hζ ↦
      dyadicTargetENorm_eq_besov_sup_add_lintegral ψ T (s - lam) (σ - lam) v vβ vζ hβ hζ,
    fun ψ ↦ ⟨besovTwoTwo_equivBesselPotentialSpace ψ (s - lam)⟩,
    eps, heps, hMaj, prod_hasUniformComplexLpAndPathwiseConvergence
      (wick_withSoftIncidence_conv (σ := σ) (β := s - lam) (ζ := σ - lam) heps hW
        M ass (softIncidenceKernelRe φ hφ_diff hφ_supp) hMaj)
      (wick_withSoftIncidence_conv (σ := σ) (β := s - lam) (ζ := σ - lam) heps hW
        M ass (softIncidenceKernelIm φ hφ_diff hφ_supp) hMaj)⟩

/-- Corollary `cor:paracontrolled-app` (`\eqref{eq:pc-gamma-model}`,
`\eqref{eq:pc-model-interval}`): for an arbitrary `φ ∈ C_c^∞(ℝ^d)`, when the Volterra multiplier
contributes `N^{-λ}` and the two Gaussian covariance envelopes contribute `N^{-α₁}` and
`N^{-α₂}`, setting `Γ = λ + α₁ + α₂ > d / 2`, the complexified near-output Wick-centered
paracontrolled operator `paracontrolledNearOutputWickOp` maps `𝕏_T^σ → 𝕐_T^{s-λ,σ-λ}` with
uniform `L^p` and conditional pathwise cutoff convergence across the strict model window
`max{0, d - λ - α₁ - α₂} < σ < 2λ + α₁ + α₂ - d` and `s < 2λ + α₁ + α₂ - d`. -/
theorem paracontrolled_nearOutput_model_gains {d K : ℕ} {T C_G lam α₁ α₂ s σ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hCG : 0 < C_G)
    (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-(lam + α₁ + α₂)))
    (hΓ : (d : ℝ) / 2 < lam + α₁ + α₂)
    (hσ_lo : max 0 ((d : ℝ) - (lam + α₁ + α₂)) < σ)
    (hσ_hi : σ < 2 * lam + α₁ + α₂ - (d : ℝ))
    (hs : s < 2 * lam + α₁ + α₂ - (d : ℝ)) :
    let _ := hW.isProbabilityMeasure
    ∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - lam) σ +
        besovMajorant d M.adm M.gEnv eps (σ - lam) σ < ⊤),
      HasUniformComplexLpAndPathwiseConvergence P M
        (paracontrolledNearOutputWickOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          heps hW M ass φ hφ_diff hφ_supp hMaj)
        (paracontrolledNearOutputWickPathwiseOp (σ := σ) (β := s - lam) (ζ := σ - lam)
          hW M ass φ hφ_diff hφ_supp) :=
  (paracontrolled_nearOutput_wick hW M ass φ hφ_diff hφ_supp hCG hg hΓ (by linarith) hσ_lo
    (by linarith)).2.2.2.2

/-- Corollary `cor:paracontrolled-app` (`\eqref{eq:pc-equal-gain}`): for an arbitrary
`φ ∈ C_c^∞(ℝ^d)` in the equal-gain specialization `λ = α₁ = α₂ = α`, the input interval
`(max{0, d - 3α}, 4α - d)` is nonempty iff `α > 2d / 7` (for `d = 3`, `α > 6 / 7`; when `α = 1`,
the window is `0 < σ < 1` and `s < 1`), and throughout `max{0, d - 3α} < σ < 4α - d`,
`s < 4α - d`, the complexified near-output Wick-centered paracontrolled operator
`paracontrolledNearOutputWickOp` is uniformly bounded and convergent in `L^p(Ω)` and pathwise on
`Ω_*` under `GalerkinFiniteStateCondition`. -/
theorem paracontrolled_nearOutput_equal_gain {d K : ℕ} {T C_G α s σ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (φ : FreqSpace d → ℝ) (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hCG : 0 < C_G)
    (hg : ∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-(3 * α)))
    (hα : 2 * (d : ℝ) / 7 < α)
    (hσ_lo : max 0 ((d : ℝ) - 3 * α) < σ)
    (hσ_hi : σ < 4 * α - (d : ℝ))
    (hs : s < 4 * α - (d : ℝ)) :
    let _ := hW.isProbabilityMeasure
    (Set.Nonempty {σ' : ℝ | max 0 ((d : ℝ) - 3 * α) < σ' ∧ σ' < 4 * α - (d : ℝ)} ↔
      2 * (d : ℝ) / 7 < α) ∧
    (∃ (eps : ℝ) (heps : 0 < eps)
      (hMaj : sobolevMajorant d M.adm M.gEnv eps (s - α) σ +
        besovMajorant d M.adm M.gEnv eps (σ - α) σ < ⊤),
      HasUniformComplexLpAndPathwiseConvergence P M
        (paracontrolledNearOutputWickOp (σ := σ) (β := s - α) (ζ := σ - α)
          heps hW M ass φ hφ_diff hφ_supp hMaj)
        (paracontrolledNearOutputWickPathwiseOp (σ := σ) (β := s - α) (ζ := σ - α)
          hW M ass φ hφ_diff hφ_supp)) := by
  let _ := hW.isProbabilityMeasure
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨paracontrolled_equal_gain_nonempty_iff d α,
    paracontrolled_nearOutput_model_gains hW M ass φ hφ_diff hφ_supp hCG
      (fun jN ↦ by rw [show -(α + α + α) = -(3 * α) by ring]; exact hg jN)
      (by linarith)
      (by simpa [show α + α + α = 3 * α by ring] using hσ_lo)
      (by linarith) (by linarith)⟩

end ParacontrolledApplication

/-! ### 4. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section NonDegenerateWitness

private def witnessBumpUnit (d : ℕ) : ContDiffBump (0 : FreqSpace d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def witnessBumpInner (d : ℕ) : ContDiffBump (0 : FreqSpace d) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def witnessBumpOuter (d : ℕ) : ContDiffBump (0 : FreqSpace d) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def witnessBumpGalerkin (d : ℕ) (jL : ℕ) : ContDiffBump (0 : FreqSpace d) where
  rIn := dyadicScale jL
  rOut := 2 * dyadicScale jL
  rIn_pos := dyadicScale_pos jL
  rIn_lt_rOut := by linarith [dyadicScale_pos jL]

private def witnessCutoffSystem (d : ℕ) : CutoffSystem d where
  rho ξ := witnessBumpOuter d ξ - witnessBumpInner d ξ
  chiIn := witnessBumpUnit d
  chiOut := witnessBumpUnit d
  r0 := 1 / 2
  r1 := 2
  hr0_pos := by norm_num
  hr0_lt_r1 := by norm_num
  smooth_rho := (witnessBumpOuter d).contDiff.sub (witnessBumpInner d).contDiff
  smooth_chiIn := (witnessBumpUnit d).contDiff
  smooth_chiOut := (witnessBumpUnit d).contDiff
  compactSupport_rho :=
    (witnessBumpOuter d).hasCompactSupport.sub (witnessBumpInner d).hasCompactSupport
  compactSupport_chiIn := (witnessBumpUnit d).hasCompactSupport
  compactSupport_chiOut := (witnessBumpUnit d).hasCompactSupport
  linfty_bound ξ q n := by
    have ho0 : 0 ≤ witnessBumpOuter d ξ := (witnessBumpOuter d).nonneg
    have ho1 : witnessBumpOuter d ξ ≤ 1 := (witnessBumpOuter d).le_one
    have hi0 : 0 ≤ witnessBumpInner d ξ := (witnessBumpInner d).nonneg
    have hi1 : witnessBumpInner d ξ ≤ 1 := (witnessBumpInner d).le_one
    have hq0 : 0 ≤ witnessBumpUnit d q := (witnessBumpUnit d).nonneg
    have hq1 : witnessBumpUnit d q ≤ 1 := (witnessBumpUnit d).le_one
    have hn0 : 0 ≤ witnessBumpUnit d n := (witnessBumpUnit d).nonneg
    have hn1 : witnessBumpUnit d n ≤ 1 := (witnessBumpUnit d).le_one
    have hrho : |witnessBumpOuter d ξ - witnessBumpInner d ξ| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hq0, abs_of_nonneg hn0]
    linarith
  tsupport_rho_subset := by
    intro ξ hξ
    have hdiff : ∀ η ∈ ({η : FreqSpace d | 1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}ᶜ),
        witnessBumpOuter d η - witnessBumpInner d η = 0 := by
      intro η hη
      simp only [mem_compl_iff] at hη
      change ¬ (1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2) at hη
      rw [not_and_or, not_le, not_le] at hη
      rcases hη with hlt | hgt
      · have h1 : η ∈ Metric.closedBall (0 : FreqSpace d) (witnessBumpOuter d).rIn := by
          simp [witnessBumpOuter]; linarith
        have h2 : η ∈ Metric.closedBall (0 : FreqSpace d) (witnessBumpInner d).rIn := by
          simp [witnessBumpInner]; linarith
        rw [(witnessBumpOuter d).one_of_mem_closedBall h1,
          (witnessBumpInner d).one_of_mem_closedBall h2, sub_self]
      · have h1 : (witnessBumpOuter d).rOut ≤ dist η 0 := by
          simp [witnessBumpOuter, dist_zero_right]; linarith
        have h2 : (witnessBumpInner d).rOut ≤ dist η 0 := by
          simp [witnessBumpInner, dist_zero_right]; linarith
        rw [(witnessBumpOuter d).zero_of_le_dist h1,
          (witnessBumpInner d).zero_of_le_dist h2, sub_zero]
    by_contra hnot
    have hopen : IsOpen ({η : FreqSpace d | 1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}ᶜ) := by
      rw [← isClosed_compl_iff]
      have heq : {η : FreqSpace d | 1 / 2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2} =
          {η : FreqSpace d | 1 / 2 ≤ ‖η‖} ∩ {η : FreqSpace d | ‖η‖ ≤ 2} := rfl
      rw [heq, compl_compl]
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hnot_supp : ξ ∉ tsupport (fun η ↦ witnessBumpOuter d η - witnessBumpInner d η) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hnot) hdiff
    exact hnot_supp hξ

private def witnessGalerkinMultipliers (d : ℕ) : GalerkinMultipliers d where
  mult1 Λ ξ := match Λ with
    | some jL => witnessBumpGalerkin d jL ξ
    | none => 1
  mult2 Λ ξ := match Λ with
    | some jL => witnessBumpGalerkin d jL ξ
    | none => 1
  smooth1 Λ := by
    cases Λ with
    | none => exact contDiff_const
    | some jL => exact (witnessBumpGalerkin d jL).contDiff
  smooth2 Λ := by
    cases Λ with
    | none => exact contDiff_const
    | some jL => exact (witnessBumpGalerkin d jL).contDiff
  abs_le_one1 Λ ξ := by
    cases Λ with
    | none => norm_num
    | some jL =>
      rw [abs_of_nonneg (witnessBumpGalerkin d jL).nonneg]
      exact (witnessBumpGalerkin d jL).le_one
  abs_le_one2 Λ ξ := by
    cases Λ with
    | none => norm_num
    | some jL =>
      rw [abs_of_nonneg (witnessBumpGalerkin d jL).nonneg]
      exact (witnessBumpGalerkin d jL).le_one
  one_of_le1 jL ξ hξ :=
    (witnessBumpGalerkin d jL).one_of_mem_closedBall (by simpa [witnessBumpGalerkin] using hξ)
  one_of_le2 jL ξ hξ :=
    (witnessBumpGalerkin d jL).one_of_mem_closedBall (by simpa [witnessBumpGalerkin] using hξ)
  zero_of_ge1 jL ξ hξ :=
    (witnessBumpGalerkin d jL).zero_of_le_dist
      (by simpa [witnessBumpGalerkin, dist_zero_right] using hξ)
  zero_of_ge2 jL ξ hξ :=
    (witnessBumpGalerkin d jL).zero_of_le_dist
      (by simpa [witnessBumpGalerkin, dist_zero_right] using hξ)
  top_eq_one1 _ := rfl
  top_eq_one2 _ := rfl

private def witnessModel : LocalizedTimeModel 3 13 1 (L2Freq 3) (L2Freq 3) where
  hK := by norm_num
  hT := zero_le_one
  adm := ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num⟩
  cs := witnessCutoffSystem 3
  gm := witnessGalerkinMultipliers 3
  sk := softIncidenceKernelRe (witnessBumpUnit 3) (witnessBumpUnit 3).contDiff
    (witnessBumpUnit 3).hasCompactSupport
  kDet jN := (dyadicScale jN) ^ (-(1 : ℝ))
  hkDet_pos jN := Real.rpow_pos_of_pos (dyadicScale_pos jN) _
  m _ _ _ _ _ _ := 1
  hm_smooth _ _ _ _ _ _ := contDiff_const
  hm_bdd _ jN jQ jM _ _ k := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hconst : rescaledAmplitude jN jQ jM (fun _ : JointFreq 3 ↦ (1 : ℝ)) = fun _ ↦ 1 :=
      funext fun z ↦ rescaledAmplitude_apply _ _ _ _ z
    rw [hconst]
    cases h : (k : ℕ) with
    | zero =>
      have hk0 : k = 0 := Fin.ext h
      subst hk0
      simp
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
  C_m := 1
  hC_m_nonneg := zero_le_one
  hm_size _ jN jQ jM _ _ := by
    rw [symbolNorm_def]
    refine ciSup_le fun k ↦ ciSup_le fun y ↦ ?_
    have hconst : rescaledAmplitude jN jQ jM (fun _ : JointFreq 3 ↦ (1 : ℝ)) = fun _ ↦ 1 :=
      funext fun z ↦ rescaledAmplitude_apply _ _ _ _ z
    rw [hconst]
    cases h : (k : ℕ) with
    | zero =>
      have hk0 : k = 0 := Fin.ext h
      subst hk0
      simp
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp
  S1 _ jN s := ((dyadicScale jN) ^ (-(1 : ℝ)) * Real.cos s) • ContinuousLinearMap.id ℝ (L2Freq 3)
  S2 _ jN t := ((dyadicScale jN) ^ (-(1 : ℝ)) * Real.sin t) • ContinuousLinearMap.id ℝ (L2Freq 3)
  amp1 jN := (dyadicScale jN) ^ (-(1 : ℝ))
  amp2 jN := (dyadicScale jN) ^ (-(1 : ℝ))
  hamp1_pos jN := Real.rpow_pos_of_pos (dyadicScale_pos jN) _
  hamp2_pos jN := Real.rpow_pos_of_pos (dyadicScale_pos jN) _
  C_S := 1
  hC_S_nonneg := zero_le_one
  hS1_size _ jN s _ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (dyadicScale_pos jN) _), one_mul]
    have h1 : (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.cos s| ≤ (dyadicScale jN) ^ (-(1 : ℝ)) :=
      mul_le_of_le_one_right (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
        (Real.abs_cos_le_one s)
    exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
      (abs_nonneg _)) ContinuousLinearMap.norm_id_le |>.trans h1
  hS2_size _ jN t _ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (dyadicScale_pos jN) _), one_mul]
    have h1 : (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.sin t| ≤ (dyadicScale jN) ^ (-(1 : ℝ)) :=
      mul_le_of_le_one_right (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
        (Real.abs_sin_le_one t)
    exact mul_le_of_le_one_right (mul_nonneg (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
      (abs_nonneg _)) ContinuousLinearMap.norm_id_le |>.trans h1

private lemma witness_symbolNorm_zero (jN jQ jM : ℕ) :
    symbolNorm 13 jN jQ jM (fun _ : JointFreq 3 ↦ (0 : ℝ)) = 0 := by
  rw [symbolNorm_def]
  have hconst : rescaledAmplitude jN jQ jM (fun _ : JointFreq 3 ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext fun z ↦ rescaledAmplitude_apply _ _ _ _ z
  simp [hconst]

private def witnessTimeAssumption : TimeRegularityAssumption witnessModel where
  theta0 := 1
  htheta0_pos := zero_lt_one
  Theta0 _ := 0
  Theta1 _ := 1
  Theta2 _ := 1
  hTheta0_nonneg _ := le_rfl
  hTheta1_nonneg _ := zero_le_one
  hTheta2_nonneg _ := zero_le_one
  C_theta _ := 2
  hC_theta_nonneg _ := zero_le_two
  m_inc _ _ Λ jN jQ jM u _ v _ := by
    have hdiff : (fun x : JointFreq 3 ↦
        witnessModel.m Λ jN jQ jM u x - witnessModel.m Λ jN jQ jM v x) =
        fun _ ↦ 0 := by ext; simp [witnessModel]
    rw [hdiff, witness_symbolNorm_zero, simplexDist_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg le_rfl _))
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
  S1_inc {θ} hθ0 hθ1 Λ jN s _ s' _ := by
    have hsub : witnessModel.S1 Λ jN s - witnessModel.S1 Λ jN s' =
        ((dyadicScale jN) ^ (-(1 : ℝ)) * (Real.cos s - Real.cos s')) •
          ContinuousLinearMap.id ℝ (L2Freq 3) := by
      simp [witnessModel, ← sub_smul, mul_sub]
    change ‖witnessModel.S1 Λ jN s - witnessModel.S1 Λ jN s'‖ ≤ _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (dyadicScale_pos jN) _), Real.one_rpow, mul_one]
    have hcos : |Real.cos s - Real.cos s'| ≤ 2 * |s - s'| ^ θ := by
      by_cases hle : |s - s'| ≤ 1
      · have hlip : |Real.cos s - Real.cos s'| ≤ |s - s'| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul s s'
        have hp : |s - s'| ^ (1 : ℝ) ≤ |s - s'| ^ θ :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle hθ0.le hθ1
        rw [Real.rpow_one] at hp
        linarith [abs_nonneg (s - s')]
      · push Not at hle
        have h1 : |Real.cos s - Real.cos s'| ≤ 2 := by
          calc |Real.cos s - Real.cos s'|
              ≤ |Real.cos s| + |Real.cos s'| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one s) (Real.abs_cos_le_one s')
            _ = 2 := by norm_num
        have hp : 1 ≤ |s - s'| ^ θ := Real.one_le_rpow hle.le hθ0.le
        linarith
    have h2 : (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.cos s - Real.cos s'| ≤
        (dyadicScale jN) ^ (-(1 : ℝ)) * (2 * |s - s'| ^ θ) :=
      mul_le_mul_of_nonneg_left hcos (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
    calc (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.cos s - Real.cos s'| *
          ‖ContinuousLinearMap.id ℝ (L2Freq 3)‖
        ≤ (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.cos s - Real.cos s'| :=
          mul_le_of_le_one_right (mul_nonneg (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
            (abs_nonneg _)) ContinuousLinearMap.norm_id_le
      _ ≤ (dyadicScale jN) ^ (-(1 : ℝ)) * (2 * |s - s'| ^ θ) := h2
      _ = 2 * (dyadicScale jN) ^ (-(1 : ℝ)) * |s - s'| ^ θ := by ring
  S2_inc {θ} hθ0 hθ1 Λ jN t _ t' _ := by
    have hsub : witnessModel.S2 Λ jN t - witnessModel.S2 Λ jN t' =
        ((dyadicScale jN) ^ (-(1 : ℝ)) * (Real.sin t - Real.sin t')) •
          ContinuousLinearMap.id ℝ (L2Freq 3) := by
      simp [witnessModel, ← sub_smul, mul_sub]
    change ‖witnessModel.S2 Λ jN t - witnessModel.S2 Λ jN t'‖ ≤ _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (dyadicScale_pos jN) _), Real.one_rpow, mul_one]
    have hsin : |Real.sin t - Real.sin t'| ≤ 2 * |t - t'| ^ θ := by
      by_cases hle : |t - t'| ≤ 1
      · have hlip : |Real.sin t - Real.sin t'| ≤ |t - t'| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul t t'
        have hp : |t - t'| ^ (1 : ℝ) ≤ |t - t'| ^ θ :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle hθ0.le hθ1
        rw [Real.rpow_one] at hp
        linarith [abs_nonneg (t - t')]
      · push Not at hle
        have h1 : |Real.sin t - Real.sin t'| ≤ 2 := by
          calc |Real.sin t - Real.sin t'|
              ≤ |Real.sin t| + |Real.sin t'| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one t) (Real.abs_sin_le_one t')
            _ = 2 := by norm_num
        have hp : 1 ≤ |t - t'| ^ θ := Real.one_le_rpow hle.le hθ0.le
        linarith
    have h2 : (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.sin t - Real.sin t'| ≤
        (dyadicScale jN) ^ (-(1 : ℝ)) * (2 * |t - t'| ^ θ) :=
      mul_le_mul_of_nonneg_left hsin (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
    calc (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.sin t - Real.sin t'| *
          ‖ContinuousLinearMap.id ℝ (L2Freq 3)‖
        ≤ (dyadicScale jN) ^ (-(1 : ℝ)) * |Real.sin t - Real.sin t'| :=
          mul_le_of_le_one_right (mul_nonneg (Real.rpow_pos_of_pos (dyadicScale_pos jN) _).le
            (abs_nonneg _)) ContinuousLinearMap.norm_id_le
      _ ≤ (dyadicScale jN) ^ (-(1 : ℝ)) * (2 * |t - t'| ^ θ) := h2
      _ = 2 * (dyadicScale jN) ^ (-(1 : ℝ)) * |t - t'| ^ θ := by ring
  time_absorb eps heps := by
    refine ⟨min 1 eps, lt_min zero_lt_one heps, min_le_left _ _, 3, by norm_num, fun jN ↦ ?_⟩
    have hsum : (1 + (0 : ℝ) + 1 + 1) = 3 := by norm_num
    rw [hsum]
    have hpow3 : (3 : ℝ) ^ min 1 eps ≤ (3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_left _ _)
    have hpowN : (1 : ℝ) ≤ (dyadicScale jN) ^ eps :=
      Real.one_le_rpow (one_le_dyadicScale jN) heps.le
    rw [Real.rpow_one] at hpow3
    linarith
  m_conv_unif jN jQ jM δ hδ :=
    Filter.Eventually.of_forall fun jL u _ ↦ by
      have hdiff : (fun x : JointFreq 3 ↦
          witnessModel.m (jL : GalerkinCutoff) jN jQ jM u x -
            witnessModel.m ⊤ jN jQ jM u x) = fun _ ↦ 0 := by ext; simp [witnessModel]
      rw [hdiff, witness_symbolNorm_zero]
      exact hδ.le
  m_conv_holder _ _ jN jQ jM δ hδ :=
    Filter.Eventually.of_forall fun jL u _ v _ ↦ by
      have hdiff : (fun x : JointFreq 3 ↦
          (witnessModel.m (jL : GalerkinCutoff) jN jQ jM u x -
              witnessModel.m ⊤ jN jQ jM u x) -
            (witnessModel.m (jL : GalerkinCutoff) jN jQ jM v x -
              witnessModel.m ⊤ jN jQ jM v x)) = fun _ ↦ 0 := by ext; simp [witnessModel]
      rw [hdiff, witness_symbolNorm_zero, simplexDist_apply]
      exact mul_nonneg hδ.le
        (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
  S1_conv_unif _ δ hδ :=
    Filter.Eventually.of_forall fun _ _ _ ↦ by simp [witnessModel, hδ.le]
  S1_conv_holder _ _ _ δ hδ :=
    Filter.Eventually.of_forall fun _ _ _ _ _ ↦ by
      simp only [witnessModel, sub_self, norm_zero]
      exact mul_nonneg hδ.le (Real.rpow_nonneg (abs_nonneg _) _)
  S2_conv_unif _ δ hδ :=
    Filter.Eventually.of_forall fun _ _ _ ↦ by simp [witnessModel, hδ.le]
  S2_conv_holder _ _ _ δ hδ :=
    Filter.Eventually.of_forall fun _ _ _ _ _ ↦ by
      simp only [witnessModel, sub_self, norm_zero]
      exact mul_nonneg hδ.le (Real.rpow_nonneg (abs_nonneg _) _)

private def witnessFiniteState : GalerkinFiniteStateCondition witnessModel where
  lCut := 1
  hlCut_pos := zero_lt_one
  finite_states _ _ _ := ⟨{⊤}, by simp, fun _ ↦
    ⟨⊤, Finset.mem_singleton_self ⊤, by
      rw [blockTimeTriple_apply, blockTimeTriple_apply]
      dsimp [witnessModel]⟩⟩
  eventually_top _ _ _ :=
    Filter.Eventually.of_forall fun _ ↦ by
      rw [blockTimeTriple_apply, blockTimeTriple_apply]
      dsimp [witnessModel]

/-- Reference unit-norm frequency vector `(1, 0, 0) ∈ ℝ³` used in the joint-hypothesis witness. -/
def witnessUnitFreq : FreqSpace 3 :=
  WithLp.toLp 2 ![1, 0, 0]

private lemma norm_witnessUnitFreq : ‖witnessUnitFreq‖ = 1 := by
  have hsq : ‖witnessUnitFreq‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [witnessUnitFreq, Fin.sum_univ_three]
  nlinarith [norm_nonneg witnessUnitFreq]

private def witnessUnitL2 : L2Freq 3 :=
  MeasureTheory.indicatorConstLp 2 measurableSet_ball
    (measure_ball_lt_top (x := (0 : FreqSpace 3)) (r := 1)).ne (1 : ℝ)

private lemma witnessUnitL2_ne_zero : witnessUnitL2 ≠ 0 := by
  intro h0
  have hnorm : ‖witnessUnitL2‖ = 0 := by rw [h0, norm_zero]
  dsimp [witnessUnitL2] at hnorm
  rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)] at hnorm
  simp only [ENNReal.toReal_ofNat, norm_one, one_mul] at hnorm
  have hpos_vol : 0 < (volume (Metric.ball (0 : FreqSpace 3) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (measure_ball_lt_top (x := (0 : FreqSpace 3)) (r := 1)).ne
  have hpos : 0 < (volume (Metric.ball (0 : FreqSpace 3) 1)).toReal ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos hpos_vol _
  exact hpos.ne' hnorm

/-- Unconditional non-degenerate joint-hypothesis witness for `thm:final`, `thm:intro-main`, and
`cor:paracontrolled-app` in dimension `d = 3` (`K = 13`, `T = 1`, `Γ = 3`, `λ = 1`, `s = 1/2`,
`σ = 1/2`): constructs explicit smooth compactly supported annular cutoffs (`rho ≠ 0`),
non-trivial Galerkin cutoffs, a nonzero `L¹ ∩ L²` soft-incidence kernel, time-varying covariance
synthesis operators (`S₁`, `S₂ ≠ 0`), `TimeRegularityAssumption`, `GalerkinFiniteStateCondition`,
and the power-law envelope `𝒢(N) ≤ N^{-3}`. -/
theorem exists_nondegenerate_localizedTimeModel_witness :
    ∃ (M : LocalizedTimeModel 3 13 1 (L2Freq 3) (L2Freq 3))
      (_ : TimeRegularityAssumption M)
      (_ : GalerkinFiniteStateCondition M)
      (C_G Γ lam s σ : ℝ),
      0 < C_G ∧
      (∀ jN : ℕ, M.gEnv jN ≤ C_G * (dyadicScale jN) ^ (-Γ)) ∧
      0 < lam ∧ (3 : ℝ) / 2 < Γ ∧
      s < lam + Γ - (3 : ℝ) ∧
      max 0 ((3 : ℝ) - Γ) < σ ∧ σ < lam + Γ - (3 : ℝ) ∧
      IsAdmissibleTriad M.adm 1 0 0 ∧
      M.cs.rho witnessUnitFreq ≠ 0 ∧
      M.gm.mult1 (0 : GalerkinCutoff) 0 = 1 ∧
      M.gm.mult1 (0 : GalerkinCutoff) ((2 : ℝ) • witnessUnitFreq) = 0 ∧
      M.S1 ⊤ 0 0 ≠ 0 ∧ M.S2 ⊤ 0 1 ≠ 0 := by
  refine ⟨witnessModel, witnessTimeAssumption, witnessFiniteState, 1, 3, 1, 1 / 2, 1 / 2,
    zero_lt_one, fun jN ↦ ?_, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LocalizedTimeModel.gEnv_apply, totalCenteredEnvelope_apply, one_mul]
    change (dyadicScale jN) ^ (-(1 : ℝ)) * (dyadicScale jN) ^ (-(1 : ℝ)) *
        (dyadicScale jN) ^ (-(1 : ℝ)) ≤ (dyadicScale jN) ^ (-(3 : ℝ))
    have hd := dyadicScale_pos jN
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    norm_num
  · rw [isAdmissibleTriad_iff]
    dsimp [witnessModel]
    norm_num
  · have h1 : witnessUnitFreq ∈
        Metric.closedBall (0 : FreqSpace 3) (witnessBumpOuter 3).rIn := by
      simp [witnessBumpOuter, norm_witnessUnitFreq]
    have h2 : (witnessBumpInner 3).rOut ≤ dist witnessUnitFreq 0 := by
      simp [witnessBumpInner, dist_zero_right, norm_witnessUnitFreq]; norm_num
    change witnessBumpOuter 3 witnessUnitFreq - witnessBumpInner 3 witnessUnitFreq ≠ 0
    rw [(witnessBumpOuter 3).one_of_mem_closedBall h1, (witnessBumpInner 3).zero_of_le_dist h2]
    norm_num
  · exact (witnessGalerkinMultipliers 3).one_of_le1 0 0 (by simp [dyadicScale_apply])
  · exact (witnessGalerkinMultipliers 3).zero_of_ge1 0 ((2 : ℝ) • witnessUnitFreq)
      (by simp [dyadicScale_apply, norm_smul, norm_witnessUnitFreq])
  · intro h0
    have h1 : witnessModel.S1 ⊤ 0 0 = ContinuousLinearMap.id ℝ (L2Freq 3) := by
      simp [witnessModel, dyadicScale_apply]
    rw [h1] at h0
    exact witnessUnitL2_ne_zero (congrArg (fun f : L2Freq 3 →L[ℝ] L2Freq 3 ↦ f witnessUnitL2) h0)
  · intro h0
    have h1 : witnessModel.S2 ⊤ 0 1 = Real.sin 1 • ContinuousLinearMap.id ℝ (L2Freq 3) := by
      simp [witnessModel, dyadicScale_apply]
    rw [h1] at h0
    have hsin : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
    have happ : (Real.sin 1 • ContinuousLinearMap.id ℝ (L2Freq 3)) witnessUnitL2 = 0 := by
      rw [h0]; rfl
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_zero] at happ
    rcases happ with hs0 | hf0
    · exact hsin hs0
    · exact witnessUnitL2_ne_zero hf0

end NonDegenerateWitness

end Papers.arxiv_2606_26065
