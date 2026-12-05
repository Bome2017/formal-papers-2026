module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.BackwardBifurcation
public import Papers.arxiv_2601_07403.OneStrainEquilibria

/-!
# Table 1 and Section 4 Analytical Parameter Regimes (`arXiv:2601.07403`, Section 4)

This module verifies all exact analytical equilibrium, stability, and bifurcation claims associated
with the concrete Table 1 parameter bundles in Section 4 (`\label{Sec:NumSim}`, lines 790–860),
together with the genuine positive-equilibrium disproof of the line-651 $S^{**}$ denominator formula
from Section 3.4:

1. **Critical branching value `BP` (`alphaStar_baselineParams`)**: $\alpha^* = 3127 / 9375 \in
   (0.33354, 0.33355)$, matching $\alpha \approx 0.33355$ on line 849.
2. **Baseline Section 4 coexistence regime (`baselineParams_regime`)**: $\mathcal{R}_0^2 = 14625 /
   12508 > 1$, forward bifurcation (`exactBifA baselineParams 1 1 1 1 < 0`), and simultaneous
   admissibility of $E_1$, $E_2$, and a strictly positive $\mathbb{Z}_2$-symmetric two-strain
   equilibrium.
3. **$\nu$/$\sigma$-invariance of $E_1$ (`oneStrainEquilibrium1_nu_sigma_indep`)**: total human
   infection at $E_1$ equals $I_1^*$ and is invariant under positive changes of $\nu$ and $\sigma$
   (explaining the horizontal branch in Fig. 2(a), lines 847–849).
4. **Subthreshold test point `P1` (`testPointP1_regime`)**: $\mathcal{R}_0^2 = 5625 / 12508 < 1$,
   locally asymptotically stable DFE (`ODE.IsAsympStableOn`), and absence of positive one-strain
   equilibria.
5. **Subthreshold ADE bistability (`backwardBifParams_bistability`)**: at $\sigma = 0.8, \delta =
   0.01, \alpha = 0.332 < \alpha^*$, $\mathcal{R}_0^2 = 6225 / 6254 < 1$ so `dfe` is locally
   asymptotically stable while two distinct strictly positive $\mathbb{Z}_2$-symmetric endemic
   equilibria coexist.
6. **Line-651 $S^{**}$ disproof (`printedSymmS_ne_at_backwardBif_equilibrium`)**: at a genuine
   positive symmetric equilibrium of `backwardBifParams`, $S^{**} \neq \Lambda_N / (\mu + y_1 +
   y_2 + y_{12})$.

## Main declarations

- `Papers.arxiv_2601_07403.alphaStar_baselineParams`,
  `Papers.arxiv_2601_07403.baselineParams_regime`,
  `Papers.arxiv_2601_07403.oneStrainEquilibrium1_nu_sigma_indep`,
  `Papers.arxiv_2601_07403.testPointP1_regime`,
  `Papers.arxiv_2601_07403.backwardBifParams_bistability`,
  `Papers.arxiv_2601_07403.printedSymmS_ne_at_backwardBif_equilibrium`.

## Source correspondence

Corresponds to `twostrainbg.tex`:
- Table `\label{tab:params_values}` and Section 4 (`\label{Sec:NumSim}`, lines 790–860).
- Section 3.4 line 651 ($S^{**}$ denominator disproof).

## Formalization Notes

Documents the compiling counterexample `printedSymmS_ne_at_backwardBif_equilibrium` for line 651
(`README.md#formalization-notes` Item 2).
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Topology

/-- Exact critical value $\alpha^* = 3127 / 9375 \in (0.33354, 0.33355)$ for `baselineParams`,
matching the branching bifurcation point `BP` ($\alpha \approx 0.33355$) in Fig. 2(a) and
Section 4 (`twostrainbg.tex`, line 849). -/
theorem alphaStar_baselineParams :
    alphaStar baselineParams = 3127 / 9375 ∧
    (33354 / 100000 : ℝ) < alphaStar baselineParams ∧
    alphaStar baselineParams < 33355 / 100000 := by
  rcases baselineParams_eq with ⟨_, _, hμ, hκ, _, _, hγ, _, _, hβ⟩
  have heq : alphaStar baselineParams = 3127 / 9375 := by
    rw [alphaStar_def, ModelParams.γbar_def, hκ, hγ, hμ, hβ]
    norm_num
  refine ⟨heq, ?_, ?_⟩ <;> linarith

/-- **Baseline Section 4 regime (`baselineParams`, Table 1 with $\sigma = 0.45$, $\delta = 0$,
$\alpha = 0.39$)**:
1. `1 < baselineParams.R0` (specifically `R0Sq = 14625 / 12508 > 1`).
2. `exactBifA baselineParams 1 1 1 1 < 0` (forward bifurcation at $\alpha^* \approx 0.33355$).
3. Both `oneStrainEquilibrium1 baselineParams`, `oneStrainEquilibrium2 baselineParams`,
   and at least one strictly positive $\mathbb{Z}_2$-symmetric two-strain equilibrium exist as
   admissible steady states (explaining the Section 4 bistability in Fig. 1 between one-strain and
   two-strain endemic states). -/
theorem baselineParams_regime :
    baselineParams.R0Sq = 14625 / 12508 ∧
    1 < baselineParams.R0 ∧
    exactBifA baselineParams 1 1 1 1 < 0 ∧
    IsAdmissibleState (oneStrainEquilibrium1 baselineParams) ∧
    vectorField baselineParams (oneStrainEquilibrium1 baselineParams) = 0 ∧
    IsAdmissibleState (oneStrainEquilibrium2 baselineParams) ∧
    vectorField baselineParams (oneStrainEquilibrium2 baselineParams) = 0 ∧
    ∃ E : DengueState, IsAdmissibleState E ∧ z2Swap E = E ∧
      (∀ i : Fin 14, 0 < E i) ∧ vectorField baselineParams E = 0 := by
  rcases baselineParams_eq with ⟨hLN, _, hμ, hκ, hα, hσ, hγ, hν, hδ, hβ⟩
  have hsq : baselineParams.R0Sq = 14625 / 12508 := by
    rw [ModelParams.R0Sq_def, ModelParams.γbar_def, hα, hβ, hκ, hγ, hμ]
    norm_num
  have hR0 : 1 < baselineParams.R0 := by
    rw [baselineParams.one_lt_R0_iff, ModelParams.γbar_def, hκ, hγ, hμ, hα, hβ]
    norm_num
  have hforw : exactBifA baselineParams 1 1 1 1 < 0 := by
    rw [exactBifA_def, bifA2_def, alphaStar_def, ModelParams.dfeS_def, ModelParams.γbar_def,
      ModelParams.νbar_def, ModelParams.δbar_def, hLN, hμ, hκ, hσ, hγ, hν, hδ, hβ]
    norm_num
  obtain ⟨x, _, _, hadm, hsymm, hpos, hvF⟩ :=
    exists_positive_symmetric_equilibrium_of_one_lt_R0 baselineParams hR0
  exact ⟨hsq, hR0, hforw,
    isAdmissibleState_oneStrainEquilibrium1 hR0,
    vectorField_oneStrainEquilibrium1 baselineParams,
    isAdmissibleState_oneStrainEquilibrium2 hR0,
    vectorField_oneStrainEquilibrium2 baselineParams,
    ⟨symmTwoStrainState baselineParams x, hadm, hsymm, hpos, hvF⟩⟩

/-- **Invariance of the one-strain endemic infection level under $\nu$ and $\sigma$ (`Section 4`,
lines 847, 849)**: for `oneStrainEquilibrium1 p`, total infections `E 1 + E 2 + E 7 + E 8` equal
`E 1`, secondary infections `E 7 + E 8` vanish, and `E 1` is invariant under arbitrary positive
changes of $\nu$ or $\sigma$ (accounting for the horizontal red branch in Fig. 2(a)). -/
theorem oneStrainEquilibrium1_nu_sigma_indep (p : ModelParams) {ν' σ' : ℝ}
    (hν' : 0 < ν') (hσ' : 0 < σ') :
    oneStrainEquilibrium1 p 1 + oneStrainEquilibrium1 p 2 +
        oneStrainEquilibrium1 p 7 + oneStrainEquilibrium1 p 8 = oneStrainEquilibrium1 p 1 ∧
    oneStrainEquilibrium1 p 7 + oneStrainEquilibrium1 p 8 = 0 ∧
    oneStrainEquilibrium1 (p.withSigma σ' hσ') 1 = oneStrainEquilibrium1 p 1 ∧
    oneStrainEquilibrium1 { p with ν := ν', ν_pos := hν' } 1 = oneStrainEquilibrium1 p 1 := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [oneStrainEquilibrium1_1, oneStrainPhi_eq, oneStrainDenom_eq]
  · simp [oneStrainEquilibrium1_1, oneStrainPhi_eq, oneStrainDenom_eq]

/-- **Section 4 test point `P1` ($\alpha = 0.15$, Fig. 2(b))**:
`testPointP1.R0 < 1` (`R0Sq = 5625 / 12508 < 1`), so `testPointP1.dfe` is locally asymptotically
stable on `admissibleSet` (`ODE.IsAsympStableOn` and explicit trajectory form) and no positive
one-strain equilibria exist. -/
theorem testPointP1_regime :
    testPointP1.R0Sq = 5625 / 12508 ∧
    testPointP1.R0 < 1 ∧
    ¬ (0 < oneStrainEquilibrium1 testPointP1 1) ∧
    ODE.IsAsympStableOn (vectorField testPointP1) admissibleSet testPointP1.dfe ∧
    ((∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → DengueState,
        (∀ t ≥ 0, HasDerivAt γ (vectorField testPointP1 (γ t)) t) →
        (∀ t ≥ 0, IsAdmissibleState (γ t)) →
        ‖γ 0 - testPointP1.dfe‖ < δ → ∀ t ≥ 0, ‖γ t - testPointP1.dfe‖ < ε) ∧
      (∃ δ₀ > 0, ∀ γ : ℝ → DengueState,
        (∀ t ≥ 0, HasDerivAt γ (vectorField testPointP1 (γ t)) t) →
        (∀ t ≥ 0, IsAdmissibleState (γ t)) →
        ‖γ 0 - testPointP1.dfe‖ < δ₀ → Tendsto γ atTop (𝓝 testPointP1.dfe))) := by
  rcases baselineParams_eq with ⟨_, _, hμ, hκ, _, _, hγ, _, _, hβ⟩
  have hsq : testPointP1.R0Sq = 5625 / 12508 := by
    rw [testPointP1_def, ModelParams.R0Sq_def, ModelParams.γbar_def]
    simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γ, ModelParams.withAlpha_μ]
    rw [hβ, hκ, hγ, hμ]
    norm_num
  have hR0 : testPointP1.R0 < 1 := by
    rw [testPointP1.R0_lt_one_iff, testPointP1_def, ModelParams.γbar_def]
    simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γ, ModelParams.withAlpha_μ]
    rw [hβ, hκ, hγ, hμ]
    norm_num
  have hno1 : ¬ (0 < oneStrainEquilibrium1 testPointP1 1) := by
    intro hpos
    have hgt : 1 < testPointP1.R0 := (oneStrainEquilibrium1_pos_iff testPointP1).1
      ⟨by rw [oneStrainEquilibrium1_0]
          exact div_pos (mul_pos testPointP1.ΛN_pos (kappa_add_oneStrainPhi_pos _))
            (oneStrainDenom_pos _),
       hpos,
       by rw [oneStrainEquilibrium1_3]
          exact mul_pos (div_pos testPointP1.γ_pos testPointP1.νbar_pos) hpos,
       by rw [oneStrainEquilibrium1_5]
          exact mul_pos (div_pos (mul_pos testPointP1.ν_pos testPointP1.γ_pos)
            (mul_pos testPointP1.νbar_pos testPointP1.μ_pos)) hpos,
       by rw [oneStrainEquilibrium1_10]
          exact div_pos testPointP1.ΛM_pos (kappa_add_oneStrainPhi_pos _),
       by have hφ : 0 < oneStrainPhi testPointP1 := by
            rw [oneStrainEquilibrium1_1] at hpos
            have hd := mul_pos testPointP1.γbar_pos (oneStrainDenom_pos testPointP1)
            have hnum := (div_pos_iff_of_pos_right hd).1 hpos
            exact (mul_pos_iff_of_pos_left
              (mul_pos testPointP1.ΛN_pos testPointP1.α_pos)).1 hnum
          rw [oneStrainEquilibrium1_11]
          exact div_pos (mul_pos testPointP1.ΛM_pos hφ)
            (mul_pos testPointP1.κ_pos (kappa_add_oneStrainPhi_pos _))⟩
    linarith
  exact ⟨hsq, hR0, hno1, isAsympStableOn_dfe_of_R0_lt_one testPointP1 hR0,
    dfe_locally_asymptotically_stable_of_R0_lt_one testPointP1 hR0⟩

/-- **Subthreshold bistability at `backwardBifParams` (Table 1 ADE regime: $\sigma = 0.8$,
$\delta = 0.01$, $\alpha = 0.332 < \alpha^*$)**:
`backwardBifParams.R0 < 1` (`R0Sq = 6225 / 6254`), so the DFE is locally asymptotically stable on
`admissibleSet` (`ODE.IsAsympStableOn` and explicit trajectory form), yet
`vectorField backwardBifParams` simultaneously admits two distinct strictly positive, admissible,
$\mathbb{Z}_2$-symmetric two-strain endemic equilibria $E_1 \neq E_2$. -/
theorem backwardBifParams_bistability :
    backwardBifParams.R0Sq = 6225 / 6254 ∧
    backwardBifParams.R0 < 1 ∧
    ODE.IsAsympStableOn (vectorField backwardBifParams) admissibleSet backwardBifParams.dfe ∧
    ((∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → DengueState,
        (∀ t ≥ 0, HasDerivAt γ (vectorField backwardBifParams (γ t)) t) →
        (∀ t ≥ 0, IsAdmissibleState (γ t)) →
        ‖γ 0 - backwardBifParams.dfe‖ < δ → ∀ t ≥ 0, ‖γ t - backwardBifParams.dfe‖ < ε) ∧
      (∃ δ₀ > 0, ∀ γ : ℝ → DengueState,
        (∀ t ≥ 0, HasDerivAt γ (vectorField backwardBifParams (γ t)) t) →
        (∀ t ≥ 0, IsAdmissibleState (γ t)) →
        ‖γ 0 - backwardBifParams.dfe‖ < δ₀ → Tendsto γ atTop (𝓝 backwardBifParams.dfe))) ∧
    ∃ (E₁ E₂ : DengueState), E₁ ≠ E₂ ∧
      IsAdmissibleState E₁ ∧ IsAdmissibleState E₂ ∧
      z2Swap E₁ = E₁ ∧ z2Swap E₂ = E₂ ∧
      (∀ i : Fin 14, 0 < E₁ i) ∧ (∀ i : Fin 14, 0 < E₂ i) ∧
      vectorField backwardBifParams E₁ = 0 ∧ vectorField backwardBifParams E₂ = 0 := by
  rcases baselineParamsWithMort_eq with ⟨hLN, _, hμ, hκ, _, _, hγ, hν, hδ, hβ⟩
  have hsq : backwardBifParams.R0Sq = 6225 / 6254 := by
    rw [backwardBifParams_def, ModelParams.R0Sq_def, ModelParams.γbar_def]
    simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γ, ModelParams.withAlpha_μ, ModelParams.withSigma_β,
      ModelParams.withSigma_κ, ModelParams.withSigma_γ, ModelParams.withSigma_μ]
    rw [hβ, hκ, hγ, hμ]
    norm_num
  have hR0 : backwardBifParams.R0 < 1 := by
    rw [backwardBifParams.R0_lt_one_iff, backwardBifParams_def, ModelParams.γbar_def]
    simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γ, ModelParams.withAlpha_μ, ModelParams.withSigma_β,
      ModelParams.withSigma_κ, ModelParams.withSigma_γ, ModelParams.withSigma_μ]
    rw [hβ, hκ, hγ, hμ]
    norm_num
  have hx₁_pos : (0 : ℝ) < 45 / 1000000 := by norm_num
  have hx₁_lt : (45 / 1000000 : ℝ) < backwardBifParams.α := by
    rw [backwardBifParams_def, ModelParams.withAlpha_α]
    norm_num
  have hx₁_res : 0 < symmResidual backwardBifParams (45 / 1000000) := by
    rw [symmResidual_def, symmReducedG_def, symmHumanPop_def, symmI12_def, symmP_def, symmQ_def,
      backwardBifParams_def, ModelParams.γbar_def, ModelParams.νbar_def, ModelParams.δbar_def]
    simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γ, ModelParams.withAlpha_μ, ModelParams.withAlpha_ν,
      ModelParams.withAlpha_δ, ModelParams.withAlpha_σ, ModelParams.withAlpha_ΛN,
      ModelParams.withSigma_σ, ModelParams.withSigma_ΛN, ModelParams.withSigma_μ,
      ModelParams.withSigma_κ, ModelParams.withSigma_γ, ModelParams.withSigma_ν,
      ModelParams.withSigma_δ, ModelParams.withSigma_β]
    rw [hLN, hμ, hκ, hγ, hν, hδ, hβ]
    norm_num
  exact ⟨hsq, hR0, isAsympStableOn_dfe_of_R0_lt_one backwardBifParams hR0,
    dfe_locally_asymptotically_stable_of_R0_lt_one backwardBifParams hR0,
    two_equilibria_of_symmResidual_sign_change backwardBifParams hx₁_pos hx₁_lt hR0 hx₁_res⟩

/-- **Disproof of line 651 ($S^{**} = \Lambda_N / (\mu + y_1 + y_2 + y_{12})$) at a genuine
positive equilibrium (`Section 3.4`)**: at a strictly positive symmetric two-strain equilibrium `E`
of `backwardBifParams`, $S^{**}$ cannot equal $\Lambda_N / (\mu + y_1 + y_2 + y_{12})$ because
$y_{12} = (\alpha / M^{**}) V_{12}^{**} > 0$ contributes $2 y_{12}$ to the depletion rate in
`\eqref{Eq:S}`. -/
theorem printedSymmS_ne_at_backwardBif_equilibrium :
    ∃ E : DengueState, IsAdmissibleState E ∧ z2Swap E = E ∧
      (∀ i : Fin 14, 0 < E i) ∧ vectorField backwardBifParams E = 0 ∧
      E 0 ≠ backwardBifParams.ΛN /
        (backwardBifParams.μ +
          (backwardBifParams.α / vectorPop E) * (E 11 + E 12 + E 13)) := by
  obtain ⟨_, _, _, _, E₁, _, _, hAdm, _, hsymm, _, hpos, _, hvF, _⟩ :=
    backwardBifParams_bistability
  refine ⟨E₁, hAdm, hsymm, hpos, hvF, ?_⟩
  intro hEq
  have hf0 : vectorField backwardBifParams E₁ 0 = 0 := by rw [hvF]; rfl
  rw [vectorField_0] at hf0
  have hM_pos : 0 < vectorPop E₁ := hAdm.2.2
  have hα_pos : 0 < backwardBifParams.α := backwardBifParams.α_pos
  have hy12_pos : 0 < (backwardBifParams.α / vectorPop E₁) * E₁ 13 :=
    mul_pos (div_pos hα_pos hM_pos) (hpos 13)
  have hE0_pos : 0 < E₁ 0 := hpos 0
  let rate1 : ℝ := (backwardBifParams.α / vectorPop E₁) * (E₁ 11 + E₁ 12 + E₁ 13)
  have hrate1_nn : 0 ≤ rate1 := by
    dsimp [rate1]
    have h11 := (hpos 11).le; have h12 := (hpos 12).le; have h13 := (hpos 13).le
    exact mul_nonneg (div_nonneg hα_pos.le hM_pos.le) (by linarith)
  have hden_pos : 0 < backwardBifParams.μ + rate1 := by
    linarith [backwardBifParams.μ_pos]
  have hmul : (backwardBifParams.μ + rate1) * E₁ 0 = backwardBifParams.ΛN := by
    change E₁ 0 = backwardBifParams.ΛN / (backwardBifParams.μ + rate1) at hEq
    rw [hEq, mul_div_cancel₀ _ hden_pos.ne']
  have hrate2 : (backwardBifParams.α / vectorPop E₁) * E₁ 0 * (E₁ 11 + E₁ 12 + 2 * E₁ 13) +
      backwardBifParams.μ * E₁ 0 =
      (backwardBifParams.μ + rate1) * E₁ 0 +
        (backwardBifParams.α / vectorPop E₁) * E₁ 13 * E₁ 0 := by
    dsimp [rate1]; ring
  have hlt : backwardBifParams.ΛN <
      (backwardBifParams.α / vectorPop E₁) * E₁ 0 * (E₁ 11 + E₁ 12 + 2 * E₁ 13) +
        backwardBifParams.μ * E₁ 0 := by
    rw [hrate2, hmul]
    linarith [mul_pos hy12_pos hE0_pos]
  linarith

end Papers.arxiv_2601_07403
