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

public import Papers.arxiv_2604_19595.RightSemiWavefront
public import Papers.arxiv_2604_19595.SpeedBounds

/-!
# Left Semi-Wavefronts, Proposition 4.1, Proposition 4.2, and Nonexistence of Regular Wavefronts

This module defines the canonical left semi-wavefront to $0$ from $\alpha$ on $(0, \infty)$ and
its shifted reachability profiles from $\sigma \in (0, \alpha]$ via the space-state reflection
symmetry, packages both parts of Proposition 4.1, proves Proposition 4.2 on the speed sign of
semi-wavefronts reaching $\sigma \in (\alpha, \beta)$, and
proves nonexistence of global regular wavefronts connecting $1$ to $0$ under `(R)`, `(P)`, `(g)`.

## Main declarations

- `leftSemiWavefrontProfile`, `leftSemiWavefrontShifted`: canonical and shifted regular
  semi-wavefronts to $0$ from $\sigma \in (0, \alpha]$ on $(a, \infty)$.
- `isRegularSemiWavefrontTo0From_leftSemiWavefrontProfile`,
  `isRegularSemiWavefrontTo0From_shifted`, `eqOn_shifted_of_isRegularSemiWavefrontTo0From`,
  `eq_shift_of_isRegularSemiWavefrontTo0From_alpha`: existence, reachability, and shift uniqueness.
- `prop_twins_right`, `prop_twins_left`: Proposition 4.1.
- `pos_speed_of_isRegularSemiWavefrontFrom1To`, `neg_speed_of_isRegularSemiWavefrontTo0From`,
  `prop_2eta`: Proposition 4.2.
- `not_isRegularWavefront10`: nonexistence of regular global wavefronts connecting $1$ to $0$.

## Source correspondence

- Proposition 4.1: `prop_twins_right`, `prop_twins_left`.
- Proposition 4.2: `prop_2eta`.
- Introduction (`\label{e:KR-cn1}`, line 232) and Proposition 2.1 (`\label{prop:A}`, line 555):
  `not_isRegularWavefront10`.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section LeftSemiWavefront

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

/-- Canonical regular semi-wavefront profile to $0$ from $\alpha$ on $(0, \infty)$, defined by
reflecting `rightSemiWavefrontProfile (tildeFun P) (tildeFun g) (1 - α) (-c)`. -/
def leftSemiWavefrontProfile (P g : ℝ → ℝ) (α c ξ : ℝ) : ℝ :=
  reflectProfile (rightSemiWavefrontProfile (tildeFun P) (tildeFun g) (1 - α) (-c)) ξ

theorem leftSemiWavefrontProfile_def (P g : ℝ → ℝ) (α c : ℝ) :
    leftSemiWavefrontProfile P g α c =
      reflectProfile (rightSemiWavefrontProfile (tildeFun P) (tildeFun g) (1 - α) (-c)) := by
  rfl

@[simp, grind =]
theorem leftSemiWavefrontProfile_apply (P g : ℝ → ℝ) (α c ξ : ℝ) :
    leftSemiWavefrontProfile P g α c ξ =
      1 - rightSemiWavefrontProfile (tildeFun P) (tildeFun g) (1 - α) (-c) (-ξ) := by
  rfl

@[simp]
theorem reflectProfile_leftSemiWavefrontProfile (P g : ℝ → ℝ) (α c : ℝ) :
    reflectProfile (leftSemiWavefrontProfile P g α c) =
      rightSemiWavefrontProfile (tildeFun P) (tildeFun g) (1 - α) (-c) := by
  rw [leftSemiWavefrontProfile_def]
  exact reflectProfile_reflectProfile _

/-- Shifted canonical left semi-wavefront reaching $\sigma \in (0, \alpha]$ as $\xi \to a^+$ on
$(a, \infty)$. -/
def leftSemiWavefrontShifted (P g : ℝ → ℝ) (α σ c a ξ : ℝ) : ℝ :=
  reflectProfile
    (rightSemiWavefrontShifted (tildeFun P) (tildeFun g) (1 - α) (1 - σ) (-c) (-a)) ξ

theorem leftSemiWavefrontShifted_def (P g : ℝ → ℝ) (α σ c a : ℝ) :
    leftSemiWavefrontShifted P g α σ c a =
      reflectProfile
        (rightSemiWavefrontShifted (tildeFun P) (tildeFun g) (1 - α) (1 - σ) (-c) (-a)) := by
  rfl

@[simp, grind =]
theorem leftSemiWavefrontShifted_apply (P g : ℝ → ℝ) (α σ c a ξ : ℝ) :
    leftSemiWavefrontShifted P g α σ c a ξ =
      1 - rightSemiWavefrontShifted (tildeFun P) (tildeFun g) (1 - α) (1 - σ) (-c) (-a) (-ξ) := by
  rfl

@[simp]
theorem reflectProfile_leftSemiWavefrontShifted (P g : ℝ → ℝ) (α σ c a : ℝ) :
    reflectProfile (leftSemiWavefrontShifted P g α σ c a) =
      rightSemiWavefrontShifted (tildeFun P) (tildeFun g) (1 - α) (1 - σ) (-c) (-a) := by
  rw [leftSemiWavefrontShifted_def]
  exact reflectProfile_reflectProfile _

theorem leftSemiWavefrontShifted_alpha (P g : ℝ → ℝ) (α c a ξ : ℝ) :
    leftSemiWavefrontShifted P g α α c a ξ = leftSemiWavefrontProfile P g α c (ξ - a) := by
  simp only [leftSemiWavefrontShifted_apply, rightSemiWavefrontShifted_beta,
    leftSemiWavefrontProfile_apply]
  congr 2
  ring

theorem isRegularSemiWavefrontTo0From_leftSemiWavefrontProfile (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) :
    IsRegularSemiWavefrontTo0From P g 0 α c (leftSemiWavefrontProfile P g α c) := by
  rw [isRegularSemiWavefrontTo0From_iff_reflect, neg_zero,
    reflectProfile_leftSemiWavefrontProfile]
  exact isRegularSemiWavefrontFrom1To_rightSemiWavefrontProfile hR.tilde hord.tilde
    (hP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hG.tilde (-c)

theorem isRegularSemiWavefrontTo0From_shifted (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a σ : ℝ} (hσ : σ ∈ Ioc 0 α) (c : ℝ) :
    IsRegularSemiWavefrontTo0From P g a σ c (leftSemiWavefrontShifted P g α σ c a) := by
  rw [isRegularSemiWavefrontTo0From_iff_reflect, reflectProfile_leftSemiWavefrontShifted]
  have h1σ : 1 - σ ∈ Ico (1 - α) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  exact isRegularSemiWavefrontFrom1To_shifted hR.tilde hord.tilde
    (hP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hG.tilde h1σ (-c)

theorem eqOn_shifted_of_isRegularSemiWavefrontTo0From (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a σ : ℝ} (hσ : σ ∈ Ioc 0 α) {φ : ℝ → ℝ}
    (hsw : IsRegularSemiWavefrontTo0From P g a σ c φ) :
    EqOn φ (leftSemiWavefrontShifted P g α σ c a) (Ioi a) := by
  have hsw' := isRegularSemiWavefrontTo0From_iff_reflect.mp hsw
  have h1σ : 1 - σ ∈ Ico (1 - α) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have heq := eqOn_shifted_of_isRegularSemiWavefrontFrom1To hR.tilde hord.tilde
    (hP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hG.tilde h1σ hsw'
  intro ξ hξ
  have hmem : -ξ ∈ Iio (-a) := neg_lt_neg hξ
  have h1 := heq hmem
  rw [reflectProfile_apply, neg_neg] at h1
  rw [leftSemiWavefrontShifted_apply, ← h1]
  ring

theorem eq_shift_of_isRegularSemiWavefrontTo0From_alpha (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a₁ a₂ c : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hsw₁ : IsRegularSemiWavefrontTo0From P g a₁ α c φ₁)
    (hsw₂ : IsRegularSemiWavefrontTo0From P g a₂ α c φ₂) :
    ∀ ξ ∈ Ioi a₂, φ₂ ξ = φ₁ (ξ - (a₂ - a₁)) := by
  have h1 := isRegularSemiWavefrontTo0From_iff_reflect.mp hsw₁
  have h2 := isRegularSemiWavefrontTo0From_iff_reflect.mp hsw₂
  have hsh := eq_shift_of_isRegularSemiWavefrontFrom1To_beta hR.tilde hord.tilde
    (hP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hG.tilde h1 h2
  intro ξ hξ
  have h := hsh (-ξ) (neg_lt_neg hξ)
  simp only [reflectProfile_apply, neg_neg, sub_right_inj] at h
  have harg : -(-ξ - (-a₂ - -a₁)) = ξ - (a₂ - a₁) := by ring
  rwa [harg] at h

end LeftSemiWavefront

section TwinsAndSpeedSign

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

/-- Proposition 4.1, part (1): for every $c \in \mathbb{R}$, there exists a
unique (up to shift) regular semi-wavefront from $1$ connecting $1$ to $\beta$, its flux profile
equals `rightFluxSol P g β c` on $[\beta, 1]$, and $c_1 < c_2$ implies $z_{c_1} < z_{c_2}$ on
$(\beta, 1)$ with $z_{c_1}(\beta) \le z_{c_2}(\beta)$ (and $z_c(\beta) = 0$ for
$c \ge c^*_{1\beta}$). -/
theorem prop_twins_right (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    (∀ c : ℝ,
      IsRegularSemiWavefrontFrom1To P g 0 β c (rightSemiWavefrontProfile P g β c) ∧
      (∀ (a₁ a₂ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
        IsRegularSemiWavefrontFrom1To P g a₁ β c φ₁ →
        IsRegularSemiWavefrontFrom1To P g a₂ β c φ₂ →
        ∀ ξ ∈ Iio a₂, φ₂ ξ = φ₁ (ξ - (a₂ - a₁))) ∧
      (∀ (a : ℝ) (φ : ℝ → ℝ), IsRegularSemiWavefrontFrom1To P g a β c φ →
        EqOn (extendedFluxProfile P g (Iio a) c φ) (rightFluxSol P g β c) (Icc β 1))) ∧
    (∀ {c₁ c₂ : ℝ}, c₁ < c₂ →
      (∀ lam ∈ Ioo β 1, rightFluxSol P g β c₁ lam < rightFluxSol P g β c₂ lam) ∧
      rightFluxSol P g β c₁ β ≤ rightFluxSol P g β c₂ β) ∧
    (∀ c : ℝ, rightFluxSol P g β c β = 0 ↔ criticalRightSpeed P g β ≤ c) := by
  refine ⟨fun c ↦ ⟨isRegularSemiWavefrontFrom1To_rightSemiWavefrontProfile hR hord hP hG c,
      fun a₁ a₂ φ₁ φ₂ h₁ h₂ ↦ eq_shift_of_isRegularSemiWavefrontFrom1To_beta hR hord hP hG h₁ h₂,
      fun a φ h ↦ (h.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG
        (left_mem_Ico.mpr hord.2.2.2)).1⟩,
    fun {c₁ c₂} hc ↦ ⟨rightFluxSol_lt_of_lt hR hord hP hG hc,
      rightFluxSol_le_of_le hR hord hP hG hc.le β (left_mem_Icc.mpr hord.2.2.2.le)⟩,
    fun c ↦ rightFluxSol_beta_eq_zero_iff hR hord hP hG⟩

/-- Proposition 4.1, part (2): for every $c \in \mathbb{R}$, there exists a
unique (up to shift) regular semi-wavefront to $0$ connecting $\alpha$ to $0$, its flux profile
equals `leftFluxSol P g α c` on $[0, \alpha]$, and $c_1 < c_2$ implies $z_{c_1} > z_{c_2}$ on
$(0, \alpha)$ with $z_{c_1}(\alpha) \ge z_{c_2}(\alpha)$ (and $z_c(\alpha) = 0$ for
$c \le -c^*_{\alpha 0}$). -/
theorem prop_twins_left (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    (∀ c : ℝ,
      IsRegularSemiWavefrontTo0From P g 0 α c (leftSemiWavefrontProfile P g α c) ∧
      (∀ (a₁ a₂ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
        IsRegularSemiWavefrontTo0From P g a₁ α c φ₁ →
        IsRegularSemiWavefrontTo0From P g a₂ α c φ₂ →
        ∀ ξ ∈ Ioi a₂, φ₂ ξ = φ₁ (ξ - (a₂ - a₁))) ∧
      (∀ (a : ℝ) (φ : ℝ → ℝ), IsRegularSemiWavefrontTo0From P g a α c φ →
        EqOn (extendedFluxProfile P g (Ioi a) c φ) (leftFluxSol P g α c) (Icc 0 α))) ∧
    (∀ {c₁ c₂ : ℝ}, c₁ < c₂ →
      (∀ mu ∈ Ioo 0 α, leftFluxSol P g α c₂ mu < leftFluxSol P g α c₁ mu) ∧
      leftFluxSol P g α c₂ α ≤ leftFluxSol P g α c₁ α) ∧
    (∀ c : ℝ, leftFluxSol P g α c α = 0 ↔ c ≤ -criticalLeftSpeed P g α) := by
  refine ⟨fun c ↦ ⟨isRegularSemiWavefrontTo0From_leftSemiWavefrontProfile hR hord hP hG c,
      fun a₁ a₂ φ₁ φ₂ h₁ h₂ ↦ eq_shift_of_isRegularSemiWavefrontTo0From_alpha hR hord hP hG h₁ h₂,
      fun a φ h ↦ (h.extendedFluxProfile_eqOn_leftFluxSol hR hord hP hG
        (right_mem_Ioc.mpr hord.1)).1⟩,
    fun {c₁ c₂} hc ↦ ⟨leftFluxSol_lt_of_lt hR hord hP hG hc,
      leftFluxSol_le_of_le hR hord hP hG hc.le α (right_mem_Icc.mpr hord.1.le)⟩,
    fun c ↦ leftFluxSol_alpha_eq_zero_iff hR hord hP hG⟩

/-- Proposition 4.2, part (1): if $\sigma \in (\alpha, \beta)$ and there exists
a regular semi-wavefront from $1$ to $\sigma$ on $(-\infty, a)$, then $c > 0$ (indeed
$c^*_{1\beta} \le c$). -/
theorem pos_speed_of_isRegularSemiWavefrontFrom1To (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a σ c : ℝ} (hσ : σ ∈ Ioo α β) {φ : ℝ → ℝ}
    (hsw : IsRegularSemiWavefrontFrom1To P g a σ c φ) : 0 < c := by
  obtain ⟨ξ₁, hξ₁⟩ :=
    ((hsw.1.2.2.2.eventually (Ioi_mem_nhds hord.2.2.2)).and (eventually_lt_atBot a)).exists
  obtain ⟨ξ₂, hξ₂⟩ :=
    ((hsw.2.eventually (Iio_mem_nhds hσ.2)).and (Ioo_mem_nhdsLT hξ₁.2)).exists
  have h12 : ξ₁ ≤ ξ₂ := hξ₂.2.1.le
  have hcont_sub : ContinuousOn φ (Icc ξ₁ ξ₂) :=
    hsw.1.1.2.mono fun x hx ↦ hx.2.trans_lt hξ₂.2.2
  have hβ_mem : β ∈ Icc (φ ξ₂) (φ ξ₁) := ⟨hξ₂.1.le, hξ₁.1.le⟩
  obtain ⟨ξ_β, hξβ_Icc, hφξβ⟩ := intermediate_value_Icc' h12 hcont_sub hβ_mem
  have hξβ_lt : ξ_β < a := hξβ_Icc.2.trans_lt hξ₂.2.2
  have hanti : AntitoneOn φ (Iio a) := hsw.1.antitoneOn
  have htw_sub : IsRegularTravelingWave P g (Iio ξ_β) c φ :=
    hsw.1.1.mono (isOpenInterval_Iio ξ_β) (Iio_subset_Iio hξβ_lt.le)
  have hcont_at : ContinuousAt φ ξ_β := hsw.1.1.2.continuousAt (isOpen_Iio.mem_nhds hξβ_lt)
  have htend_β : Tendsto φ (𝓝[<] ξ_β) (𝓝 β) :=
    hφξβ ▸ hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hnc : ∃ η₁ ∈ Iio ξ_β, ∃ η₂ ∈ Iio ξ_β, φ η₁ ≠ φ η₂ := by
    let mid : ℝ := (β + 1) / 2
    have hlt_mid : β < mid := by dsimp [mid]; linarith [hord.2.2.2]
    have hmid_lt : mid < 1 := by dsimp [mid]; linarith [hord.2.2.2]
    obtain ⟨η₁, hη₁⟩ :=
      ((hsw.1.2.2.2.eventually (Ioi_mem_nhds hmid_lt)).and (eventually_lt_atBot ξ_β)).exists
    obtain ⟨η₂, hη₂⟩ :=
      ((htend_β.eventually (Iio_mem_nhds hlt_mid)).and (Ioo_mem_nhdsLT hη₁.2)).exists
    exact ⟨η₁, hη₁.2, η₂, hη₂.2.2, (hη₂.1.trans hη₁.1).ne'⟩
  have hsw_β : IsRegularSemiWavefrontFrom1To P g ξ_β β c φ :=
    ⟨⟨htw_sub, Or.inr (hanti.mono (Iio_subset_Iio hξβ_lt.le)), hnc, hsw.1.2.2.2⟩, htend_β⟩
  have hten_z := (hsw_β.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG
    (left_mem_Ico.mpr hord.2.2.2)).2
  have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (Iio a) := by
    have hcl := contLocus_eq_of_isRegularTravelingWave hsw.1.1
    simpa [hcl] using hsw.1.1.1.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
  have hd_cont : ContinuousOn (deriv (P ∘ φ)) (Iio a) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio] at hPφ_c1
    simpa [contDiffOn_zero] using hPφ_c1.2.2
  have hten_zero : Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ_β) (𝓝 0) := by
    have hd_val : deriv (P ∘ φ) ξ_β = 0 := by
      rw [← hsw.1.1.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 (Or.inr hanti) hξβ_lt,
        hφξβ]
      exact hsw.1.1.extendedFluxProfile_beta_eq_zero hR hord hP (Or.inr hanti) hξβ_lt hφξβ
    have hc := (hd_cont.continuousAt (isOpen_Iio.mem_nhds hξβ_lt)).tendsto
    rw [hd_val] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hzβ : rightFluxSol P g β c β = 0 := tendsto_nhds_unique hten_z hten_zero
  exact (criticalRightSpeed_pos hR hord hP hG).trans_le
    ((rightFluxSol_beta_eq_zero_iff hR hord hP hG).mp hzβ)

/-- Proposition 4.2, part (2): if $\sigma \in (\alpha, \beta)$ and there exists
a regular semi-wavefront to $0$ from $\sigma$ on $(a, \infty)$, then $c < 0$. -/
theorem neg_speed_of_isRegularSemiWavefrontTo0From (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {a σ c : ℝ} (hσ : σ ∈ Ioo α β) {φ : ℝ → ℝ}
    (hsw : IsRegularSemiWavefrontTo0From P g a σ c φ) : c < 0 := by
  have hsw' := isRegularSemiWavefrontTo0From_iff_reflect.mp hsw
  have h1σ : 1 - σ ∈ Ioo (1 - β) (1 - α) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hpos := pos_speed_of_isRegularSemiWavefrontFrom1To hR.tilde hord.tilde
    (hP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hG.tilde h1σ hsw'
  linarith

/-- Proposition 4.2: regular semi-wavefronts from $1$ reaching
$\sigma \in (\alpha, \beta)$ require $c > 0$, while regular semi-wavefronts to $0$ starting from
$\sigma \in (\alpha, \beta)$ require $c < 0$. -/
theorem prop_2eta (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {σ : ℝ} (hσ : σ ∈ Ioo α β) :
    (∀ {a c : ℝ} {φ : ℝ → ℝ}, IsRegularSemiWavefrontFrom1To P g a σ c φ → 0 < c) ∧
      (∀ {a c : ℝ} {φ : ℝ → ℝ}, IsRegularSemiWavefrontTo0From P g a σ c φ → c < 0) :=
  ⟨fun hsw ↦ pos_speed_of_isRegularSemiWavefrontFrom1To hR hord hP hG hσ hsw,
    fun hsw ↦ neg_speed_of_isRegularSemiWavefrontTo0From hR hord hP hG hσ hsw⟩

/-- Nonexistence of regular global wavefronts connecting $1$ to $0$ under `(R)`, `(P)`, `(g)` and
$0 < \alpha < \gamma < \beta < 1$ (Introduction `\label{e:KR-cn1}` and Proposition 2.1
`\label{prop:A}`). -/
theorem not_isRegularWavefront10 (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) (φ : ℝ → ℝ) :
    ¬ IsRegularWavefront10 P g c φ := by
  intro hwf
  have hanti : Antitone φ := hwf.1.antitone
  have hγ0 : 0 < γ := hord.1.trans hord.2.1
  have hγ1 : γ < 1 := hord.2.2.1.trans hord.2.2.2
  obtain ⟨ξ₁, hξ₁⟩ := (hwf.1.2.2.1.eventually (Ioi_mem_nhds hγ1)).exists
  obtain ⟨ξ₂, hξ₂⟩ := (hwf.1.2.2.2.eventually (Iio_mem_nhds hγ0)).exists
  have hle : ξ₁ ≤ ξ₂ := by
    by_contra! hgt
    have hmono_pt := hanti hgt.le
    linarith
  obtain ⟨ξ_γ, _, hφξγ⟩ :=
    intermediate_value_Icc' hle hwf.2.continuousOn ⟨hξ₂.le, hξ₁.le⟩
  have hreg : IsRegularTravelingWave P g univ c φ := hwf.isRegularTravelingWave
  have hlim_lt : Tendsto φ (𝓝[<] ξ_γ) (𝓝 γ) :=
    hφξγ ▸ hwf.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_gt : Tendsto φ (𝓝[>] ξ_γ) (𝓝 γ) :=
    hφξγ ▸ hwf.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnc_l : ∃ x₁ ∈ Iio ξ_γ, ∃ x₂ ∈ Iio ξ_γ, φ x₁ ≠ φ x₂ := by
    have hlt1 : (γ + 1) / 2 < 1 := by linarith [hγ1]
    have hgt1 : γ < (γ + 1) / 2 := by linarith [hγ1]
    obtain ⟨x₁, hx₁⟩ :=
      ((hwf.1.2.2.1.eventually (Ioi_mem_nhds hlt1)).and (eventually_lt_atBot ξ_γ)).exists
    obtain ⟨x₂, hx₂⟩ :=
      ((hlim_lt.eventually (Iio_mem_nhds hgt1)).and (Ioo_mem_nhdsLT hx₁.2)).exists
    exact ⟨x₁, hx₁.2, x₂, hx₂.2.2, (hx₂.1.trans hx₁.1).ne'⟩
  have hnc_r : ∃ x₁ ∈ Ioi ξ_γ, ∃ x₂ ∈ Ioi ξ_γ, φ x₁ ≠ φ x₂ := by
    have hgt0 : 0 < γ / 2 := half_pos hγ0
    have hlt0 : γ / 2 < γ := half_lt_self hγ0
    obtain ⟨x₁, hx₁⟩ :=
      ((hwf.1.2.2.2.eventually (Iio_mem_nhds hgt0)).and (eventually_gt_atTop ξ_γ)).exists
    obtain ⟨x₂, hx₂⟩ :=
      ((hlim_gt.eventually (Ioi_mem_nhds hlt0)).and (Ioo_mem_nhdsGT hx₁.2)).exists
    exact ⟨x₁, hx₁.2, x₂, hx₂.2.1, (hx₁.1.trans hx₂.1).ne⟩
  have hsw_l : IsRegularSemiWavefrontFrom1To P g ξ_γ γ c φ :=
    ⟨⟨hreg.mono (isOpenInterval_Iio ξ_γ) (subset_univ _),
      Or.inr (fun _ _ _ _ hxy ↦ hanti hxy), hnc_l, hwf.1.2.2.1⟩, hlim_lt⟩
  have hsw_r : IsRegularSemiWavefrontTo0From P g ξ_γ γ c φ :=
    ⟨⟨hreg.mono (isOpenInterval_Ioi ξ_γ) (subset_univ _),
      Or.inr (fun _ _ _ _ hxy ↦ hanti hxy), hnc_r, hwf.1.2.2.2⟩, hlim_gt⟩
  have hc_pos :=
    pos_speed_of_isRegularSemiWavefrontFrom1To hR hord hP hG ⟨hord.2.1, hord.2.2.1⟩ hsw_l
  have hc_neg :=
    neg_speed_of_isRegularSemiWavefrontTo0From hR hord hP hG ⟨hord.2.1, hord.2.2.1⟩ hsw_r
  linarith

end TwinsAndSpeedSign

end

end Papers.arxiv_2604_19595
