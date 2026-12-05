module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.ShockWavefronts
public import Papers.arxiv_2604_19595.InvasionParameters

/-!
# Section 2: Isolated–Grouped Biological Invasion Model and Prop. 5.1(ii) Counterexample

This module formalizes in Lean with standard axioms all lemmas, propositions, and remarks of
Section 2 of the paper for the isolated–grouped invasion model:
- Lemma 2.1: `lemma_invasion_conditions`, `lemma_invasion_conditions_potential`.
- Proposition 2.1: `prop_A`.
- Remark 2.1: `remark_P1_le_Palpha`.
- Proposition 2.2: `prop_emm`.
- Proposition 2.3 and Remark 2.2: `prop_jump`, `remark_jump_critical_omega`.
- Proposition 2.4: `prop_interval_c`.
- Concrete counterexample to the Proposition 5.1(ii) typographical interval `[0, α] × [0, β]` on
  Figure 2 parameters (`D_i = 35`, `D_g = 8`, `ω = 1/3`): `prop_necess_erratum_counterexample`.

## Source correspondence

- Lemma 2.1 (`\label{l:la}`, lines 519–529): `lemma_invasion_conditions`,
  `lemma_invasion_conditions_potential`.
- Proposition 2.1 (`\label{prop:A}`, lines 534–557): `prop_A`.
- Remark 2.1 (`\label{r:P1alpha}`, lines 651–664): `remark_P1_le_Palpha`.
- Proposition 2.2 (`\label{p:emm}`, lines 672–694): `prop_emm`.
- Proposition 2.3 (`\label{p:jump}`, lines 716–737): `prop_jump`.
- Remark 2.2 (lines 739–743): `remark_jump_critical_omega`.
- Proposition 2.4 (`\label{p:interval-c}`, lines 756–784): `prop_interval_c`.
- Proposition 5.1(ii) (`\label{prop:necess}`, line 1238) erratum witness:
  `prop_necess_erratum_counterexample`.

## Formalization Notes

- `prop_necess_erratum_counterexample` constructs an explicit shock wavefront of the biological
  invasion model (`D_i = 35, D_g = 8, λ_i = 1/2, λ_g = 1/2, k_i = 3/2, k_g = 0`, `ω = 1/3`,
  `α = 5/9`, `β = 7/9`) with non-piecewise-constant derivative (`φ' ≢ 0` a.e.) whose single jump
  from `φ_r = 8/9` to `φ_l = 5/9` violates the typographical range `[0, α] × [0, β]` printed in
  Proposition 5.1(ii) (`BCM6_78.tex:1238`) while satisfying `[0, α] × [β, 1] \ {(0, 1)}`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section Section2Model

/-- Lemma 2.1 for any $C^2$ antiderivative $P$ of `invasionDiffusivity D_i D_g`
on $[0, 1]$: `(P)` holds iff $0 < D_g$ and $4D_g < D_i$, in which case $\alpha = 2/3 - \omega/3$,
$\beta = 2/3 + \omega/3$, $\omega \in (0, 1)$, and `(g)` with $0 < \alpha < \gamma < \beta < 1$
holds iff `IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g`. -/
theorem lemma_invasion_conditions {P : ℝ → ℝ} (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1))
    (D_i D_g lam_i lam_g k_i k_g : ℝ)
    (hD : EqOn (diffusivity P) (invasionDiffusivity D_i D_g) (Icc 0 1)) :
    ((∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ IsConditionP P α β) ↔
        0 < D_g ∧ 4 * D_g < D_i) ∧
      (0 < D_g → 4 * D_g < D_i →
        (∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ IsConditionP P α β ∧
          α = 2 / 3 - invasionOmega D_i D_g / 3 ∧
          β = 2 / 3 + invasionOmega D_i D_g / 3) ∧
        invasionOmega D_i D_g ∈ Ioo 0 1 ∧
        ((∃ γ : ℝ, IsOrderedThresholds (invasionAlpha D_i D_g) γ (invasionBeta D_i D_g) ∧
            IsConditionG (invasionReaction lam_i lam_g k_i k_g) γ) ↔
          IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g)) := by
  refine ⟨isConditionP_of_eqOn_invasionDiffusivity_iff hP_reg hD, fun hDg hDi ↦ ?_⟩
  obtain ⟨α, β, hα, hαβ, hβ, hP⟩ :=
    (isConditionP_of_eqOn_invasionDiffusivity_iff hP_reg hD).mpr ⟨hDg, hDi⟩
  obtain ⟨rfl, rfl⟩ := eq_invasionAlpha_invasionBeta_of_isConditionP hP_reg hD hα hαβ hβ hP
  exact ⟨⟨invasionAlpha D_i D_g, invasionBeta D_i D_g, hα, hαβ, hβ, hP,
      invasionAlpha_apply D_i D_g, invasionBeta_apply D_i D_g⟩,
    invasionOmega_mem_Ioo hDg hDi, invasion_isConditionG_iff hDg hDi lam_i lam_g k_i k_g⟩

/-- Specialization of Lemma 2.1 to the canonical cubic potential
`invasionPotential D_i D_g`. -/
theorem lemma_invasion_conditions_potential (D_i D_g lam_i lam_g k_i k_g : ℝ) :
    ((∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧
        IsConditionP (invasionPotential D_i D_g) α β) ↔ 0 < D_g ∧ 4 * D_g < D_i) ∧
      (0 < D_g → 4 * D_g < D_i →
        IsConditionP (invasionPotential D_i D_g)
          (invasionAlpha D_i D_g) (invasionBeta D_i D_g) ∧
        invasionOmega D_i D_g ∈ Ioo 0 1 ∧
        ((∃ γ : ℝ, IsOrderedThresholds (invasionAlpha D_i D_g) γ (invasionBeta D_i D_g) ∧
            IsConditionG (invasionReaction lam_i lam_g k_i k_g) γ) ↔
          IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g)) :=
  ⟨invasion_isConditionP_iff D_i D_g, fun hDg hDi ↦
    ⟨isConditionP_invasionPotential hDg hDi, invasionOmega_mem_Ioo hDg hDi,
      invasion_isConditionG_iff hDg hDi lam_i lam_g k_i k_g⟩⟩

private lemma invasion_setup {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let α := invasionAlpha D_i D_g
    let γ := invasionGamma lam_i lam_g k_i
    let β := invasionBeta D_i D_g
    IsConditionR P g ∧ IsOrderedThresholds α γ β ∧ IsConditionP P α β ∧ IsConditionG g γ ∧
      P 0 < P 1 ∧ invasionOmega D_i D_g ∈ Ioo 0 1 ∧
      admissibleInterval P α β = invasionInterval (invasionOmega D_i D_g) ∧
      EqOn (admissibleMap P β) (invasionEta (invasionOmega D_i D_g))
        (invasionInterval (invasionOmega D_i D_g)) :=
  ⟨invasion_isConditionR hDg hDi hadm,
    (isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm).1,
    isConditionP_invasionPotential hDg hDi,
    (isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm).2,
    @invasionPotential_zero_lt_one D_i D_g hDg,
    invasionOmega_mem_Ioo hDg hDi,
    admissibleInterval_invasionPotential hDg hDi,
    eqOn_admissibleMap_invasionEta hDg hDi⟩

/-- Proposition 2.1: complete characterization of admissible left/right jump
intervals $\mathcal{I}_\omega$ and $\eta(\mathcal{I}_\omega)$ in both regimes $\omega \in
(0, 1/2]$ and $\omega \in (1/2, 1)$, existence and uniqueness (up to shift) of shock wavefronts,
continuity and strict antitonicity of $c^*(\varphi_\ell)$, and nonexistence of any other shock or
regular wavefront connecting $1$ to $0$. -/
theorem prop_A {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let om := invasionOmega D_i D_g
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    let I := admissibleInterval P α β
    (om ≤ 1 / 2 →
      I = Icc (α - om / 3) α ∧ admissibleRightInterval P α β = Icc β (β + om / 3)) ∧
    (1 / 2 < om →
      I = Icc (α - om / 3) (1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)) ∧
      I ⊆ Ioo 0 α ∧ admissibleRightInterval P α β = Icc β 1) ∧
    EqOn (admissibleMap P β) (invasionEta om) I ∧
    (∀ φ_l ∈ I,
      (∃! p : ℝ × ℝ, p.1 ∈ Icc β 1 ∧ ∃ φ : ℝ → ℝ,
        IsShockWavefront10 P g p.2 φ ∧ HasSingleJumpFromTo φ p.1 φ_l) ∧
      IsShockWavefront10 P g (shockSpeed P g α β φ_l)
        (gluedShockProfile P g α β φ_l (invasionEta om φ_l) (shockSpeed P g α β φ_l) 0) ∧
      HasSingleJumpFromTo
        (gluedShockProfile P g α β φ_l (invasionEta om φ_l) (shockSpeed P g α β φ_l) 0)
        (invasionEta om φ_l) φ_l ∧
      (∀ ψ : ℝ → ℝ, IsShockWavefront10 P g (shockSpeed P g α β φ_l) ψ →
        HasSingleJumpFromTo ψ (invasionEta om φ_l) φ_l →
        ShiftEquiv
          (gluedShockProfile P g α β φ_l (invasionEta om φ_l) (shockSpeed P g α β φ_l) 0) ψ)) ∧
    ContinuousOn (shockSpeed P g α β) I ∧
    StrictAntiOn (shockSpeed P g α β) I ∧
    (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
      ∃ φ_l ∈ I, c = shockSpeed P g α β φ_l ∧
        HasSingleJumpFromTo φ (invasionEta om φ_l) φ_l ∧
        ShiftEquiv
          (gluedShockProfile P g α β φ_l (invasionEta om φ_l) (shockSpeed P g α β φ_l) 0) φ) ∧
    (∀ (c : ℝ) (φ : ℝ → ℝ), ¬ IsRegularWavefront10 P g c φ) := by
  obtain ⟨hR, hord, hcondP, hG, hP01, _, heq_I, heq_η⟩ := invasion_setup hDg hDi hadm
  have hmain := theorem_main_part1 hR hord hcondP hG hP01
  refine ⟨fun hle ↦ admissibleIntervals_invasion_of_omega_le_half hDg hDi hle,
    fun hgt ↦ admissibleIntervals_invasion_of_half_lt_omega hDg hDi hgt,
    fun φ_l hφl ↦ heq_η (heq_I ▸ hφl), fun φ_l hφl ↦ ?_, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1,
    fun c φ hwf ↦ ?_, fun c φ hreg ↦ not_isRegularWavefront10 hR hord hcondP hG c φ hreg⟩
  · have hη_eq : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g) φ_l =
        invasionEta (invasionOmega D_i D_g) φ_l := heq_η (heq_I ▸ hφl)
    have hpt := hmain.2.2.2.1 φ_l hφl
    rw [hη_eq] at hpt
    exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.2⟩
  · obtain ⟨φ_l, hφl, rfl, hjump, hsh⟩ := hmain.2.2.2.2.2.2 c φ hwf
    have hη_eq : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g) φ_l =
        invasionEta (invasionOmega D_i D_g) φ_l := heq_η (heq_I ▸ hφl)
    rw [hη_eq] at hjump hsh
    exact ⟨φ_l, hφl, rfl, hjump, hsh⟩

/-- Remark 2.1: explicit formula for $P(1) - P(\alpha)$, equivalence
$P(\alpha) \le P(1) \iff \omega \le 1/2$, positivity $P(0) < P(\beta)$, and applicability of the
integral-supremum speed bounds of Proposition 5.3 whenever $\omega \le 1/2$. -/
theorem remark_P1_le_Palpha {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    let om := invasionOmega D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    (P 1 - P α = -(D_i - D_g) * (1 + om) * (2 * om ^ 2 + om - 1) / 27) ∧
      (P α ≤ P 1 ↔ om ≤ 1 / 2) ∧
      (P 0 < P β) ∧
      (om ≤ 1 / 2 → ∀ φ_l ∈ admissibleInterval P α β,
        -2 * Real.sqrt (lowerSpeedIntegralSup P g α) < shockSpeed P g α β φ_l ∧
          shockSpeed P g α β φ_l < 2 * Real.sqrt (upperSpeedIntegralSup P g β)) := by
  obtain ⟨hR, hord, hcondP, hG, _, _, _, _⟩ := invasion_setup hDg hDi hadm
  have h0β := invasionPotential_zero_lt_beta hDg hDi
  refine ⟨invasionPotential_one_sub_alpha hDg hDi,
    invasionPotential_alpha_le_one_iff hDg hDi, h0β, fun hom φ_l hφl ↦ ?_⟩
  have hPα1 := (invasionPotential_alpha_le_one_iff hDg hDi).mpr hom
  exact prop_cStar_bounds hR hord hcondP hG h0β.le hPα1 φ_l hφl

private lemma jump_pair_eq_of_isShockWavefront10 {P g : ℝ → ℝ} {α γ β c : ℝ}
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (hP01 : P 0 < P 1) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) {φ_r φ_l : ℝ} (hjump : HasSingleJumpFromTo φ φ_r φ_l) :
    φ_l ∈ admissibleInterval P α β ∧ φ_r = admissibleMap P β φ_l ∧
      c = shockSpeed P g α β φ_l ∧
      ShiftEquiv (gluedShockProfile P g α β φ_l φ_r c 0) φ := by
  have hmain := theorem_main_part1 hR hord hP hG hP01
  obtain ⟨φ_l', hφl', rfl, hjump', hsh⟩ := hmain.2.2.2.2.2.2 c φ hwf
  obtain ⟨ξ₁, hjp₁, hl₁, hr₁⟩ := hjump
  obtain ⟨ξ₂, hjp₂, hl₂, hr₂⟩ := hjump'
  have hξ : ξ₁ = ξ₂ := mem_singleton_iff.mp (by rw [← hjp₂, hjp₁]; exact mem_singleton ξ₁)
  subst hξ
  have hleq : φ_l = φ_l' := hr₁.symm.trans hr₂
  have hreq : φ_r = admissibleMap P β φ_l' := hl₁.symm.trans hl₂
  subst hleq
  refine ⟨hφl', hreq, rfl, ?_⟩
  rwa [hreq]

/-- Proposition 2.2: for the invasion model with $0 < D_g$, $4D_g < D_i$, and
`IsInvasionReactionAdmissible`, a shock wavefront connecting $1$ to $0$ satisfying the continuous
diffusivity condition $D(\varphi_\ell) = D(\varphi_r)$ exists (and is unique up to shift, with
$\varphi_\ell = 2/3 - \omega/\sqrt{3}$ and $\varphi_r = 2/3 + \omega/\sqrt{3}$) if $\omega \in
(0, 1/\sqrt{3}]$, whereas no such shock wavefront exists when $\omega \in (1/\sqrt{3}, 1)$. -/
theorem prop_emm {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let om := invasionOmega D_i D_g
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    (om ≤ 1 / Real.sqrt 3 →
      let φ_l := 2 / 3 - om / Real.sqrt 3
      let φ_r := 2 / 3 + om / Real.sqrt 3
      let c_star := shockSpeed P g α β φ_l
      let φ_star := gluedShockProfile P g α β φ_l φ_r c_star 0
      IsShockWavefront10 P g c_star φ_star ∧
        HasSingleJumpFromTo φ_star φ_r φ_l ∧
        diffusivity P φ_l = diffusivity P φ_r ∧
        (∀ (c : ℝ) (φ : ℝ → ℝ) (φ_r' φ_l' : ℝ),
          IsShockWavefront10 P g c φ → HasSingleJumpFromTo φ φ_r' φ_l' →
          diffusivity P φ_l' = diffusivity P φ_r' →
          c = c_star ∧ φ_l' = φ_l ∧ φ_r' = φ_r ∧ ShiftEquiv φ_star φ)) ∧
    (1 / Real.sqrt 3 < om →
      ∀ (c : ℝ) (φ : ℝ → ℝ) (φ_r' φ_l' : ℝ),
        IsShockWavefront10 P g c φ → HasSingleJumpFromTo φ φ_r' φ_l' →
        diffusivity P φ_l' ≠ diffusivity P φ_r') := by
  obtain ⟨hR, hord, hcondP, hG, hP01, hom, heq_I, _⟩ := invasion_setup hDg hDi hadm
  have hmain := theorem_main_part1 hR hord hcondP hG hP01
  refine ⟨fun hle ↦ ?_, fun hgt c φ φ_r' φ_l' hwf hjump hD ↦ ?_⟩
  · set φ_l := 2 / 3 - invasionOmega D_i D_g / Real.sqrt 3
    set φ_r := 2 / 3 + invasionOmega D_i D_g / Real.sqrt 3
    have hmem_inv : φ_l ∈ invasionInterval (invasionOmega D_i D_g) :=
      (continuousDiffusivityRoot_mem_invasionInterval_iff hom).mpr hle
    have hmem : φ_l ∈ admissibleInterval (invasionPotential D_i D_g)
        (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := heq_I ▸ hmem_inv
    have hη_eq : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g) φ_l = φ_r :=
      admissibleMap_continuousDiffusivityRoot hDg hDi hle
    have hD_eq : diffusivity (invasionPotential D_i D_g) φ_l =
        diffusivity (invasionPotential D_i D_g) φ_r := by
      rw [← hη_eq]
      exact (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem_inv).mpr rfl
    have hpt := hmain.2.2.2.1 φ_l hmem
    rw [hη_eq] at hpt
    refine ⟨hpt.2.1, hpt.2.2.1, hD_eq, fun c φ φ_r' φ_l' hwf' hjump' hD' ↦ ?_⟩
    obtain ⟨hφl', rfl, rfl, hsh⟩ :=
      jump_pair_eq_of_isShockWavefront10 hR hord hcondP hG hP01 hwf' hjump'
    have hmem_inv' : φ_l' ∈ invasionInterval (invasionOmega D_i D_g) := heq_I ▸ hφl'
    have hl_eq : φ_l' = φ_l := (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem_inv').mp hD'
    subst hl_eq
    refine ⟨rfl, rfl, hη_eq, ?_⟩
    rwa [hη_eq] at hsh
  · obtain ⟨hφl', rfl, _, _⟩ :=
      jump_pair_eq_of_isShockWavefront10 hR hord hcondP hG hP01 hwf hjump
    have hmem_inv' : φ_l' ∈ invasionInterval (invasionOmega D_i D_g) := heq_I ▸ hφl'
    have hl_eq := (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem_inv').mp hD
    have hle := (continuousDiffusivityRoot_mem_invasionInterval_iff hom).mp (hl_eq ▸ hmem_inv')
    exact hgt.not_ge hle

/-- Proposition 2.3: maximization of the shock jump amplitude $\varphi_r -
\varphi_\ell$ over all shock wavefronts connecting $1$ to $0$:
- for $\omega \in (0, 1/\sqrt{3}]$, the unique maximizer is the continuous-diffusivity state
  $\varphi_\ell = 2/3 - \omega/\sqrt{3}$ where $D(\varphi_\ell) = D(\varphi_r)$;
- for $\omega \in (1/\sqrt{3}, 1)$, the unique maximizer is the minimal-speed state
  $\varphi_\ell^* = \max \mathcal{I}_\omega$. -/
theorem prop_jump {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    let om := invasionOmega D_i D_g
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    (om ≤ 1 / Real.sqrt 3 →
      let u_star := 2 / 3 - om / Real.sqrt 3
      let r_star := 2 / 3 + om / Real.sqrt 3
      let c_star := shockSpeed P g α β u_star
      let φ_star := gluedShockProfile P g α β u_star r_star c_star 0
      IsShockWavefront10 P g c_star φ_star ∧
        HasSingleJumpFromTo φ_star r_star u_star ∧
        diffusivity P u_star = diffusivity P r_star ∧
        ∀ (c : ℝ) (φ : ℝ → ℝ) (φ_r φ_l : ℝ),
          IsShockWavefront10 P g c φ → HasSingleJumpFromTo φ φ_r φ_l →
          φ_r - φ_l ≤ r_star - u_star ∧ (φ_l ≠ u_star → φ_r - φ_l < r_star - u_star)) ∧
    (1 / Real.sqrt 3 < om →
      let u_star := minSpeedLeftState P α β
      let r_star := admissibleMap P β u_star
      let c_star := shockSpeed P g α β u_star
      let φ_star := gluedShockProfile P g α β u_star r_star c_star 0
      IsShockWavefront10 P g c_star φ_star ∧
        HasSingleJumpFromTo φ_star r_star u_star ∧
        (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ → c_star ≤ c) ∧
        ∀ (c : ℝ) (φ : ℝ → ℝ) (φ_r φ_l : ℝ),
          IsShockWavefront10 P g c φ → HasSingleJumpFromTo φ φ_r φ_l →
          φ_r - φ_l ≤ r_star - u_star ∧ (φ_l ≠ u_star → φ_r - φ_l < r_star - u_star)) := by
  obtain ⟨hR, hord, hcondP, hG, hP01, hom, heq_I, heq_η⟩ := invasion_setup hDg hDi hadm
  have hmain := theorem_main_part1 hR hord hcondP hG hP01
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · set u_star := 2 / 3 - invasionOmega D_i D_g / Real.sqrt 3
    set r_star := 2 / 3 + invasionOmega D_i D_g / Real.sqrt 3
    obtain ⟨hwf_star, hjump_star, hD_star, _⟩ := (prop_emm hDg hDi hadm).1 hle
    obtain ⟨hmem_star, hmax⟩ := invasionJump_lt_of_ne ⟨hom.1, hle⟩
    have hη_star : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g) u_star =
        r_star := admissibleMap_continuousDiffusivityRoot hDg hDi hle
    have hr_eq : r_star - u_star = invasionJump (invasionOmega D_i D_g) u_star := by
      rw [invasionJump_apply, ← hη_star, heq_η hmem_star]
    refine ⟨hwf_star, hjump_star, hD_star, fun c φ φ_r φ_l hwf hjump ↦ ?_⟩
    obtain ⟨hφl, rfl, _, _⟩ :=
      jump_pair_eq_of_isShockWavefront10 hR hord hcondP hG hP01 hwf hjump
    have hφl_inv : φ_l ∈ invasionInterval (invasionOmega D_i D_g) := heq_I ▸ hφl
    have hj_eq : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g) φ_l - φ_l =
        invasionJump (invasionOmega D_i D_g) φ_l := by
      rw [invasionJump_apply, heq_η hφl_inv]
    rw [hr_eq, hj_eq]
    refine ⟨?_, fun hne ↦ hmax φ_l hφl_inv hne⟩
    rcases eq_or_ne φ_l u_star with rfl | hne
    · exact le_rfl
    · exact (hmax φ_l hφl_inv hne).le
  · have hαβ := hord.2.1.trans hord.2.2.1
    have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hhalf_lt : (1 / 2 : ℝ) < invasionOmega D_i D_g := by
      have h12 : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
        rw [div_lt_div_iff₀ (by norm_num) hpos3]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact h12.trans hgt
    obtain ⟨hmem_right, hmax⟩ := invasionJump_lt_rightEndpoint_of_ne ⟨hgt, hom.2⟩
    have hI_eq := (admissibleIntervals_invasion_of_half_lt_omega hDg hDi hhalf_lt).1
    have hbds : 2 / 3 - 2 * invasionOmega D_i D_g / 3 ≤
        invasionRightEndpoint (invasionOmega D_i D_g) := (mem_invasionInterval_iff.mp hmem_right).1
    have hR_eq : invasionRightEndpoint (invasionOmega D_i D_g) =
        1 / 2 - Real.sqrt (4 * invasionOmega D_i D_g ^ 2 - 1) / (2 * Real.sqrt 3) := by
      rw [invasionRightEndpoint_apply, ite_eq_right hhalf_lt.not_ge]
    have hmin_eq : minSpeedLeftState (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
        (invasionBeta D_i D_g) = invasionRightEndpoint (invasionOmega D_i D_g) := by
      rw [minSpeedLeftState_def, hI_eq, invasionAlpha_apply, hR_eq]
      rw [hR_eq] at hbds
      exact csSup_Icc (by linarith)
    have hmin_mem := minSpeedLeftState_mem hR.1 hord.1 hαβ hord.2.2.2 hcondP hP01
    have hpt := hmain.2.2.2.1 _ hmin_mem
    refine ⟨hpt.2.1, hpt.2.2.1, fun c φ hwf ↦ ?_, fun c φ φ_r φ_l hwf hjump ↦ ?_⟩
    · obtain ⟨φ_l, hφl, rfl, _, _⟩ := hmain.2.2.2.2.2.2 c φ hwf
      exact shockSpeed_minSpeedLeftState_le hR hord hcondP hG hP01 hφl
    · obtain ⟨hφl, rfl, _, _⟩ :=
        jump_pair_eq_of_isShockWavefront10 hR hord hcondP hG hP01 hwf hjump
      have hφl_inv : φ_l ∈ invasionInterval (invasionOmega D_i D_g) := heq_I ▸ hφl
      have hj1 : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g) φ_l - φ_l =
          invasionJump (invasionOmega D_i D_g) φ_l := by
        rw [invasionJump_apply, heq_η hφl_inv]
      have hj2 : admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g)
            (minSpeedLeftState (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
              (invasionBeta D_i D_g)) -
            minSpeedLeftState (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
              (invasionBeta D_i D_g) =
          invasionJump (invasionOmega D_i D_g)
            (invasionRightEndpoint (invasionOmega D_i D_g)) := by
        rw [invasionJump_apply, hmin_eq, heq_η hmem_right]
      rw [hj1, hj2, hmin_eq]
      refine ⟨?_, fun hne ↦ hmax φ_l hφl_inv hne⟩
      rcases eq_or_ne φ_l (invasionRightEndpoint (invasionOmega D_i D_g)) with rfl | hne
      · exact le_rfl
      · exact (hmax φ_l hφl_inv hne).le

/-- Remark 2.2:
- if $\omega \in (0, 1/\sqrt{3})$, the unique state $\varphi_\ell = 2/3 - \omega/\sqrt{3}$ where
  $D(\varphi_\ell) = D(\varphi_r)$ maximizes the jump amplitude, while its speed strictly exceeds
  the minimal shock speed $c^*(\varphi_\ell^*)$;
- if $\omega = 1/\sqrt{3}$, the state $\varphi_\ell = 1/3$ simultaneously satisfies $D(\varphi_\ell)
  = D(\varphi_r)$, maximizes the jump amplitude, and minimizes the shock speed. -/
theorem remark_jump_critical_omega {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let g := invasionReaction lam_i lam_g k_i k_g
    let P := invasionPotential D_i D_g
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    let om := invasionOmega D_i D_g
    (om < 1 / Real.sqrt 3 →
      let u_star := 2 / 3 - om / Real.sqrt 3
      u_star ∈ admissibleInterval P α β ∧
        diffusivity P u_star = diffusivity P (admissibleMap P β u_star) ∧
        (∀ u ∈ admissibleInterval P α β, u ≠ u_star →
          admissibleMap P β u - u < admissibleMap P β u_star - u_star) ∧
        shockSpeed P g α β (minSpeedLeftState P α β) < shockSpeed P g α β u_star) ∧
    (om = 1 / Real.sqrt 3 →
      (1 / 3 : ℝ) ∈ admissibleInterval P α β ∧
        (1 / 3 : ℝ) = minSpeedLeftState P α β ∧
        diffusivity P (1 / 3) = diffusivity P (admissibleMap P β (1 / 3)) ∧
        (∀ u ∈ admissibleInterval P α β, u ≠ 1 / 3 →
          admissibleMap P β u - u < admissibleMap P β (1 / 3) - 1 / 3) ∧
        (∀ u ∈ admissibleInterval P α β, u ≠ 1 / 3 →
          shockSpeed P g α β (1 / 3) < shockSpeed P g α β u)) := by
  obtain ⟨hR, hord, hcondP, hG, hP01, hom, heq_I, heq_η⟩ := invasion_setup hDg hDi hadm
  have hαβ := hord.2.1.trans hord.2.2.1
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · set u_star := 2 / 3 - invasionOmega D_i D_g / Real.sqrt 3
    have hmem_inv := (continuousDiffusivityRoot_mem_invasionInterval_iff hom).mpr hlt.le
    have hmem : u_star ∈ admissibleInterval (invasionPotential D_i D_g)
        (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := heq_I ▸ hmem_inv
    have hD_eq := (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem_inv).mpr rfl
    have hmax := (invasionJump_lt_of_ne ⟨hom.1, hlt.le⟩).2
    have hne_min : u_star ≠ minSpeedLeftState (invasionPotential D_i D_g)
        (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := by
      by_cases hhalf : invasionOmega D_i D_g ≤ 1 / 2
      · have hPα1 := (invasionPotential_alpha_le_one_iff hDg hDi).mpr hhalf
        rw [minSpeedLeftState_eq_alpha hR.1 hord.1 hαβ hord.2.2.2 hcondP hPα1,
          invasionAlpha_apply]
        have hlt_s3 : Real.sqrt 3 < 3 := by nlinarith
        have hdiv : invasionOmega D_i D_g / 3 < invasionOmega D_i D_g / Real.sqrt 3 := by
          rw [div_lt_div_iff₀ (by norm_num) hpos3]; nlinarith [hom.1]
        intro h
        dsimp only [u_star] at h
        linarith
      · push Not at hhalf
        have hI_eq := (admissibleIntervals_invasion_of_half_lt_omega hDg hDi hhalf).1
        have hR_eq : invasionRightEndpoint (invasionOmega D_i D_g) =
            1 / 2 - Real.sqrt (4 * invasionOmega D_i D_g ^ 2 - 1) / (2 * Real.sqrt 3) := by
          rw [invasionRightEndpoint_apply, ite_eq_right hhalf.not_ge]
        have hmin_eq : minSpeedLeftState (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
            (invasionBeta D_i D_g) = invasionRightEndpoint (invasionOmega D_i D_g) := by
          rw [minSpeedLeftState_def, hI_eq, invasionAlpha_apply, hR_eq]
          have ha_lt := (mem_invasionInterval_iff.mp hmem_inv).1.trans
            (mem_invasionInterval_iff.mp hmem_inv).2
          rw [hR_eq] at ha_lt
          exact csSup_Icc (by linarith)
        rw [hmin_eq, hR_eq]
        intro heq_u
        dsimp only [u_star] at heq_u
        set om := invasionOmega D_i D_g
        have h4om : 0 < 4 * om ^ 2 - 1 := by nlinarith
        have h1 : Real.sqrt (4 * om ^ 2 - 1) = 2 * om - Real.sqrt 3 / 3 := by
          have hdiff : Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) - om / Real.sqrt 3 =
              -(1 / 6) := by linarith
          field_simp [hpos3.ne'] at hdiff ⊢
          linarith
        have hsq_eq : Real.sqrt (4 * om ^ 2 - 1) ^ 2 = (2 * om - Real.sqrt 3 / 3) ^ 2 := by
          rw [h1]
        rw [Real.sq_sqrt h4om.le] at hsq_eq
        have hrhs : (2 * om - Real.sqrt 3 / 3) ^ 2 =
            4 * om ^ 2 - 4 / 3 * (om * Real.sqrt 3) + 1 / 3 := by
          ring_nf; rw [hsq3]; ring
        rw [hrhs] at hsq_eq
        have hom_eq : om = 1 / Real.sqrt 3 := by
          have : om * Real.sqrt 3 = 1 := by linarith
          field_simp [hpos3.ne']; exact this
        exact hlt.ne hom_eq
    refine ⟨hmem, hD_eq, fun u hu hne ↦ ?_,
      shockSpeed_minSpeedLeftState_lt hR hord hcondP hG hP01 hmem hne_min⟩
    have hu_inv : u ∈ invasionInterval (invasionOmega D_i D_g) := heq_I ▸ hu
    rw [heq_η hu_inv, heq_η hmem_inv, ← invasionJump_apply, ← invasionJump_apply]
    exact hmax u hu_inv hne
  · obtain ⟨_, h13_end, h13_mem, h13_D, h13_jump⟩ :=
      invasion_critical_omega_summary hDg hDi heq
    have h13_adm : (1 / 3 : ℝ) ∈ admissibleInterval (invasionPotential D_i D_g)
        (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := heq_I ▸ h13_mem
    have hhalf_lt : (1 / 2 : ℝ) < invasionOmega D_i D_g := by
      rw [heq, div_lt_div_iff₀ (by norm_num) hpos3]; nlinarith
    have hI_eq := (admissibleIntervals_invasion_of_half_lt_omega hDg hDi hhalf_lt).1
    have hR_eq : invasionRightEndpoint (invasionOmega D_i D_g) =
        1 / 2 - Real.sqrt (4 * invasionOmega D_i D_g ^ 2 - 1) / (2 * Real.sqrt 3) := by
      rw [invasionRightEndpoint_apply, ite_eq_right hhalf_lt.not_ge]
    have hmin_eq : minSpeedLeftState (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
        (invasionBeta D_i D_g) = 1 / 3 := by
      rw [minSpeedLeftState_def, hI_eq, invasionAlpha_apply, ← hR_eq, ← h13_end]
      have ha_le : 2 / 3 - invasionOmega D_i D_g / 3 - invasionOmega D_i D_g / 3 ≤ 1 / 3 := by
        have h := (mem_invasionInterval_iff.mp h13_mem).1
        linarith
      exact csSup_Icc ha_le
    refine ⟨h13_adm, hmin_eq.symm, h13_D, fun u hu hne ↦ ?_, fun u hu hne ↦ ?_⟩
    · have hu_inv : u ∈ invasionInterval (invasionOmega D_i D_g) := heq_I ▸ hu
      rw [heq_η hu_inv, heq_η h13_mem, ← invasionJump_apply, ← invasionJump_apply]
      exact h13_jump u hu_inv hne
    · rw [← hmin_eq]
      exact shockSpeed_minSpeedLeftState_lt hR hord hcondP hG hP01 hu (by rwa [hmin_eq])

/-- Proposition 2.4: every admissible shock wavefront speed $c^*$ in the
biological invasion model satisfies
$$-2\sqrt{D_i(k_i - \lambda_i)} < c^* < 2\sqrt{\lambda_g D_g}.$$ -/
theorem prop_interval_c {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    0 < k_i - lam_i ∧
      (∀ φ_l ∈ admissibleInterval P α β,
        -2 * Real.sqrt (D_i * (k_i - lam_i)) < shockSpeed P g α β φ_l ∧
          shockSpeed P g α β φ_l < 2 * Real.sqrt (lam_g * D_g)) ∧
      (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
        -2 * Real.sqrt (D_i * (k_i - lam_i)) < c ∧ c < 2 * Real.sqrt (lam_g * D_g)) := by
  have hki := sub_pos_of_isInvasionReactionAdmissible hDg hDi hadm
  obtain ⟨hR, hord, hcondP, hG, hP01, _, _, _⟩ := invasion_setup hDg hDi hadm
  have hbds := (shockSpeed_bounds_of_lt hR hord hcondP hG hP01).2
  have hcrit_r := criticalFluxSpeed_invasion_right_lt hDg hDi hadm
  have hcrit_l := criticalFluxSpeed_invasion_left_lt hDg hDi hadm
  have hpt : ∀ φ_l ∈ admissibleInterval (invasionPotential D_i D_g)
        (invasionAlpha D_i D_g) (invasionBeta D_i D_g),
      -2 * Real.sqrt (D_i * (k_i - lam_i)) <
          shockSpeed (invasionPotential D_i D_g) (invasionReaction lam_i lam_g k_i k_g)
            (invasionAlpha D_i D_g) (invasionBeta D_i D_g) φ_l ∧
        shockSpeed (invasionPotential D_i D_g) (invasionReaction lam_i lam_g k_i k_g)
            (invasionAlpha D_i D_g) (invasionBeta D_i D_g) φ_l <
          2 * Real.sqrt (lam_g * D_g) := fun φ_l hφl ↦ by
    have hc := (hbds φ_l hφl).1
    rw [criticalRightSpeed_def, criticalLeftSpeed_def] at hc
    have hcrit_r' : criticalFluxSpeed (invasionBeta D_i D_g)
          (rightFluxKernel (invasionPotential D_i D_g)
            (invasionReaction lam_i lam_g k_i k_g)) <
        2 * Real.sqrt (lam_g * D_g) := by
      simpa only [← rightFluxKernel_def] using hcrit_r
    refine ⟨?_, hc.2.trans hcrit_r'⟩
    have hneg_lt : -2 * Real.sqrt (D_i * (k_i - lam_i)) <
        -criticalFluxSpeed (1 - invasionAlpha D_i D_g)
          (leftReflectedKernel (invasionPotential D_i D_g)
            (invasionReaction lam_i lam_g k_i k_g)) := by
      have hcrit_l' : criticalFluxSpeed (1 - invasionAlpha D_i D_g)
            (leftReflectedKernel (invasionPotential D_i D_g)
              (invasionReaction lam_i lam_g k_i k_g)) <
          2 * Real.sqrt (D_i * (k_i - lam_i)) := by
        simpa only [← leftReflectedKernel_def] using hcrit_l
      linarith
    exact hneg_lt.trans hc.1
  refine ⟨hki, hpt, fun c φ hwf ↦ ?_⟩
  obtain ⟨φ_l, hφl, rfl, _, _⟩ :=
    (theorem_main_part1 hR hord hcondP hG hP01).2.2.2.2.2.2 c φ hwf
  exact hpt φ_l hφl

end Section2Model

section PropNecessErratum

/-- Concrete counterexample to the typographical range `[0, α] × [0, β]` printed in Proposition
5.1(ii) (`BCM6_78.tex:1238`) using the biological invasion model parameters from Figure 2 (left):
$D_i = 35$, $D_g = 8$ ($\omega = 1/3$, $\alpha = 5/9$, $\beta = 7/9$), $\lambda_i = 1/2$,
$\lambda_g = 1/2$, $k_i = 3/2$, $k_g = 0$ ($\gamma = 2/3$). The admissible shock wavefront with
$\varphi_\ell = \alpha = 5/9$ and $\varphi_r = \eta(\alpha) = 8/9 > \beta$ satisfies all standing
hypotheses `(R)`, `(P)`, `(g)`, is not piecewise constant ($\varphi' \not\equiv 0$ a.e.), and has
$(\varphi_\ell, \varphi_r) \in ([0, \alpha] \times [\beta, 1]) \setminus ([0, \alpha] \times
[0, \beta])$. -/
theorem prop_necess_erratum_counterexample :
    let D_i : ℝ := 35
    let D_g : ℝ := 8
    let lam_i : ℝ := 1 / 2
    let lam_g : ℝ := 1 / 2
    let k_i : ℝ := 3 / 2
    let k_g : ℝ := 0
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let α := invasionAlpha D_i D_g
    let γ := invasionGamma lam_i lam_g k_i
    let β := invasionBeta D_i D_g
    let φ_l : ℝ := 5 / 9
    let φ_r : ℝ := 8 / 9
    let c_star := shockSpeed P g α β φ_l
    let φ := gluedShockProfile P g α β φ_l φ_r c_star 0
    IsConditionR P g ∧
      IsOrderedThresholds α γ β ∧
      IsConditionP P α β ∧
      IsConditionG g γ ∧
      α = 5 / 9 ∧ β = 7 / 9 ∧
      IsShockWavefront10 P g c_star φ ∧
      (¬ ∀ᵐ ξ : ℝ, deriv φ ξ = 0) ∧
      HasSingleJumpFromTo φ φ_r φ_l ∧
      φ_l ∈ Icc 0 α ∧ φ_r ∈ Icc β 1 ∧ ¬ φ_r ∈ Icc 0 β := by
  have hDg : (0 : ℝ) < 8 := by norm_num
  have hDi : (4 : ℝ) * 8 < 35 := by norm_num
  have hom_eq : invasionOmega 35 8 = 1 / 3 := by
    rw [invasionOmega_apply, show (35 - 4 * (8 : ℝ)) / (35 - 8) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hα_eq : invasionAlpha 35 8 = 5 / 9 := by rw [invasionAlpha_apply, hom_eq]; norm_num
  have hβ_eq : invasionBeta 35 8 = 7 / 9 := by rw [invasionBeta_apply, hom_eq]; norm_num
  have hadm : IsInvasionReactionAdmissible 35 8 (1 / 2) (1 / 2) (3 / 2) 0 := by
    rw [isInvasionReactionAdmissible_iff, hom_eq]
    norm_num
  obtain ⟨hR, hord, hcondP, hG, hP01, _, _, _⟩ := invasion_setup hDg hDi hadm
  have hα_mem : (5 / 9 : ℝ) ∈ admissibleInterval (invasionPotential 35 8)
      (invasionAlpha 35 8) (invasionBeta 35 8) := by
    rw [(admissibleIntervals_invasion_of_omega_le_half hDg hDi (by rw [hom_eq]; norm_num)).1,
      hα_eq, hom_eq]
    exact right_mem_Icc.mpr (by norm_num)
  have hη_eq : invasionEta (invasionOmega 35 8) (5 / 9) = 8 / 9 := by
    rw [hom_eq, invasionEta_apply,
      show invasionDiscriminant (1 / 3) (5 / 9) = (1 / 3) ^ 2 by
        rw [invasionDiscriminant_apply]; norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hA := (prop_A hDg hDi hadm).2.2.2.1 (5 / 9) hα_mem
  rw [hη_eq] at hA
  have hne_ae : ¬ ∀ᵐ ξ : ℝ, deriv
      (gluedShockProfile (invasionPotential 35 8) (invasionReaction (1 / 2) (1 / 2) (3 / 2) 0)
        (invasionAlpha 35 8) (invasionBeta 35 8) (5 / 9) (8 / 9)
        (shockSpeed (invasionPotential 35 8) (invasionReaction (1 / 2) (1 / 2) (3 / 2) 0)
          (invasionAlpha 35 8) (invasionBeta 35 8) (5 / 9)) 0) ξ = 0 := by
    intro hae
    rcases (remark_2jumps hR hord hG).mp ⟨hA.2.1, hae⟩ with ⟨_, ⟨h01, _⟩ | ⟨h0γ, hγ1, _⟩⟩
    · exact hP01.ne h01
    · exact hP01.ne (h0γ.trans hγ1)
  refine ⟨hR, hord, hcondP, hG, hα_eq, hβ_eq, hA.2.1, hne_ae, hA.2.2.1,
    ⟨by norm_num, hα_eq.symm.le⟩, ⟨by rw [hβ_eq]; norm_num, by norm_num⟩, fun hmem ↦ ?_⟩
  rw [hβ_eq] at hmem
  norm_num at hmem

end PropNecessErratum

end

end Papers.arxiv_2604_19595
