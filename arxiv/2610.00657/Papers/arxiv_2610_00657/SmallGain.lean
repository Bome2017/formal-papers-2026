module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00657.LyapunovSufficiency

/-!
# Extinction-Based Fixed-Time Small-Gain Theorem

This module formalizes the fixed-time input-to-state stability (FxT-ISS) small-gain theorem for
interconnected discrete-time systems on the Euclidean product space `WithLp 2 (X₁ × X₂)` with
input space `WithLp 2 (U₁ × U₂)`.

## Main declarations

- `interconnectedMap`: coupled discrete-time dynamics
  $(x_1, x_2)^+ = (g_1(x_1, x_2, u_1), g_2(x_2, x_1, u_2))$ on `WithLp 2 (X₁ × X₂)`.
- `subsystem_gain_iff_max_form`: algebraic equivalence between the incremental subsystem
  dissipation inequality and its max-form upper bound.
- `scaledDecay`, `scaledGain`: scaled subsystem decay maps
  $a_i(s) = \sigma_i^{-1}(h_{\psi_i}(\sigma_i(s)))$ and scaled internal gains
  $b_{ij}(s) = \sigma_i^{-1}(\gamma_{ij}(\sigma_j(s)))$.
- `cyclic_smallGain_of_strict_contraction`: pointwise strict contraction of both scaled internal
  gains implies the cyclic small-gain inequalities $b_{12}(b_{21}(s)) < s$ and
  $b_{21}(b_{12}(s)) < s$ for $s > 0$.
- `compositeLyapunov_isFxTISSLyapunov`: construction of the max-type composite extinction-based
  FxT-ISS Lyapunov function $W(x) = \max\{\sigma_1^{-1}(V_1(x_1)), \sigma_2^{-1}(V_2(x_2))\}$.
- `isFxTISS_interconnected_of_smallGain`: FxT-ISS of the interconnected system relative to
  $\{0\}$.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Section IV: `interconnectedMap`.
- Section IV.A, Remark 2: `subsystem_gain_iff_max_form`.
- Section IV.A: `scaledDecay`, `scaledGain`.
- Section IV.A, Remark 3: `cyclic_smallGain_of_strict_contraction`.
- Section IV.A, Theorem 2 (, Assumptions 2–3, Eq. (18)) and
  Section V.F (Proof of Theorem 2): `compositeLyapunov_isFxTISSLyapunov`,
  `isFxTISS_interconnected_of_smallGain`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_00657

/-! ## Interconnected Dynamics and Max-Form Subsystem Inequality -/

/-- Interconnected discrete-time dynamics
$(x_1, x_2)^+ = (g_1(x_1, x_2, u_1), g_2(x_2, x_1, u_2))$ on the $\ell^2$-product state space
`WithLp 2 (X₁ × X₂)` with $\ell^2$-product input space `WithLp 2 (U₁ × U₂)`. -/
def interconnectedMap {X₁ X₂ U₁ U₂ : Type*}
    (g₁ : X₁ → X₂ → U₁ → X₁) (g₂ : X₂ → X₁ → U₂ → X₂)
    (x : WithLp 2 (X₁ × X₂)) (u : WithLp 2 (U₁ × U₂)) : WithLp 2 (X₁ × X₂) :=
  WithLp.toLp 2 (g₁ x.fst x.snd u.fst, g₂ x.snd x.fst u.snd)

theorem interconnectedMap_def {X₁ X₂ U₁ U₂ : Type*}
    (g₁ : X₁ → X₂ → U₁ → X₁) (g₂ : X₂ → X₁ → U₂ → X₂)
    (x : WithLp 2 (X₁ × X₂)) (u : WithLp 2 (U₁ × U₂)) :
    interconnectedMap g₁ g₂ x u =
      WithLp.toLp 2 (g₁ x.fst x.snd u.fst, g₂ x.snd x.fst u.snd) := by
  rfl

@[simp]
theorem interconnectedMap_fst {X₁ X₂ U₁ U₂ : Type*}
    (g₁ : X₁ → X₂ → U₁ → X₁) (g₂ : X₂ → X₁ → U₂ → X₂)
    (x : WithLp 2 (X₁ × X₂)) (u : WithLp 2 (U₁ × U₂)) :
    (interconnectedMap g₁ g₂ x u).fst = g₁ x.fst x.snd u.fst := by
  rfl

@[simp]
theorem interconnectedMap_snd {X₁ X₂ U₁ U₂ : Type*}
    (g₁ : X₁ → X₂ → U₁ → X₁) (g₂ : X₂ → X₁ → U₂ → X₂)
    (x : WithLp 2 (X₁ × X₂)) (u : WithLp 2 (U₁ × U₂)) :
    (interconnectedMap g₁ g₂ x u).snd = g₂ x.snd x.fst u.snd := by
  rfl

/-- Algebraic equivalence between the incremental subsystem dissipation inequality and its
max-form upper bound, obtained by adding $v$ to both sides and using
$v - \min(\psi, v) = [v - \psi]_+$. -/
theorem subsystem_gain_iff_max_form (v_next v ψ g_val χ_val : ℝ) :
    v_next - v ≤ max (-min ψ v) (g_val - v) + χ_val ↔
      v_next ≤ max (max (v - ψ) 0) g_val + χ_val := by
  have hsub : v - min ψ v = max (v - ψ) 0 := sub_min_eq_posPart v ψ
  have hmax : v + max (-min ψ v) (g_val - v) = max (max (v - ψ) 0) g_val := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · rcases max_choice (-min ψ v) (g_val - v) with h | h
      · rw [h]
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [h]
        exact le_trans (by linarith) (le_max_right _ _)
    · linarith [le_max_left (-min ψ v) (g_val - v)]
    · linarith [le_max_right (-min ψ v) (g_val - v)]
  constructor <;> intro h <;> linarith

/-! ## Scaled Decay Maps, Scaled Gains, and Cyclic Small-Gain Implication -/

/-- Scaled subsystem decay map $a_i(s) = \sigma_i^{-1}(h_{\psi_i}(\sigma_i(s)))$. -/
noncomputable def scaledDecay (σ : ℝ → ℝ) (hσ : ODE.IsClassKInf σ) (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Dynamics.invClassKInf σ hσ (monotoneEnvelope ψ (σ s))

theorem scaledDecay_def (σ : ℝ → ℝ) (hσ : ODE.IsClassKInf σ) (ψ : ℝ → ℝ) (s : ℝ) :
    scaledDecay σ hσ ψ s = Dynamics.invClassKInf σ hσ (monotoneEnvelope ψ (σ s)) := by
  rfl

@[simp]
theorem scaledDecay_apply (σ : ℝ → ℝ) (hσ : ODE.IsClassKInf σ) (ψ : ℝ → ℝ) (s : ℝ) :
    scaledDecay σ hσ ψ s = Dynamics.invClassKInf σ hσ (monotoneEnvelope ψ (σ s)) := by
  rfl

/-- Scaled internal interconnection gain $b_{ij}(s) = \sigma_i^{-1}(\gamma_{ij}(\sigma_j(s)))$. -/
noncomputable def scaledGain (σ₁ : ℝ → ℝ) (hσ₁ : ODE.IsClassKInf σ₁)
    (γ₁₂ σ₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Dynamics.invClassKInf σ₁ hσ₁ (γ₁₂ (σ₂ s))

theorem scaledGain_def (σ₁ : ℝ → ℝ) (hσ₁ : ODE.IsClassKInf σ₁)
    (γ₁₂ σ₂ : ℝ → ℝ) (s : ℝ) :
    scaledGain σ₁ hσ₁ γ₁₂ σ₂ s = Dynamics.invClassKInf σ₁ hσ₁ (γ₁₂ (σ₂ s)) := by
  rfl

@[simp]
theorem scaledGain_apply (σ₁ : ℝ → ℝ) (hσ₁ : ODE.IsClassKInf σ₁)
    (γ₁₂ σ₂ : ℝ → ℝ) (s : ℝ) :
    scaledGain σ₁ hσ₁ γ₁₂ σ₂ s = Dynamics.invClassKInf σ₁ hσ₁ (γ₁₂ (σ₂ s)) := by
  rfl

/-- Pointwise strict contraction of both scaled internal gains implies the cyclic small-gain
inequalities $b_{12}(b_{21}(s)) < s$ and $b_{21}(b_{12}(s)) < s$ for every $s > 0$. -/
theorem cyclic_smallGain_of_strict_contraction {b₁₂ b₂₁ : ℝ → ℝ}
    (hb₁₂_zero : b₁₂ 0 = 0) (hb₂₁_zero : b₂₁ 0 = 0)
    (hnonneg : ∀ s, 0 ≤ s → 0 ≤ b₁₂ s ∧ 0 ≤ b₂₁ s)
    (hstrict : ∀ s, 0 < s → b₁₂ s < s ∧ b₂₁ s < s) :
    ∀ s, 0 < s → b₁₂ (b₂₁ s) < s ∧ b₂₁ (b₁₂ s) < s := by
  intro s hs
  obtain ⟨h12_lt, h21_lt⟩ := hstrict s hs
  obtain ⟨h12_nonneg, h21_nonneg⟩ := hnonneg s hs.le
  constructor
  · rcases eq_or_lt_of_le h21_nonneg with h0 | hpos
    · rwa [← h0, hb₁₂_zero]
    · exact (hstrict (b₂₁ s) hpos).1.trans h21_lt
  · rcases eq_or_lt_of_le h12_nonneg with h0 | hpos
    · rwa [← h0, hb₂₁_zero]
    · exact (hstrict (b₁₂ s) hpos).2.trans h12_lt

/-! ## Structural Lemmas for Product Norms, Scaled Maps, and Transformed Input Gains -/

private lemma prod_L2_norm_fst_le {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] (x : WithLp 2 (E₁ × E₂)) :
    ‖x.fst‖ ≤ ‖x‖ := by
  have hsq : ‖x.fst‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.snd‖]
  nlinarith [norm_nonneg x.fst, norm_nonneg x]

private lemma prod_L2_norm_snd_le {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] (x : WithLp 2 (E₁ × E₂)) :
    ‖x.snd‖ ≤ ‖x‖ := by
  have hsq : ‖x.snd‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖x.fst‖]
  nlinarith [norm_nonneg x.snd, norm_nonneg x]

private lemma prod_L2_div_sqrt_two_le_max {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] (x : WithLp 2 (E₁ × E₂)) :
    ‖x‖ / Real.sqrt 2 ≤ max ‖x.fst‖ ‖x.snd‖ := by
  set m : ℝ := max ‖x.fst‖ ‖x.snd‖
  have hm : 0 ≤ m := (norm_nonneg x.fst).trans (le_max_left _ _)
  have h1 : ‖x.fst‖ ≤ m := le_max_left _ _
  have h2 : ‖x.snd‖ ≤ m := le_max_right _ _
  have hsq1 : ‖x.fst‖ ^ 2 ≤ m ^ 2 := by nlinarith [norm_nonneg x.fst]
  have hsq2 : ‖x.snd‖ ^ 2 ≤ m ^ 2 := by nlinarith [norm_nonneg x.snd]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * m) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hle : ‖x‖ ≤ Real.sqrt 2 * m := by
    nlinarith [norm_nonneg x, mul_nonneg hsqrt_pos.le hm]
  exact (div_le_iff₀ hsqrt_pos).mpr (by linarith)

private lemma continuous_prod_L2_fst {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] :
    Continuous (fun x : WithLp 2 (E₁ × E₂) ↦ x.fst) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  exact lt_of_le_of_lt (prod_L2_norm_fst_le (y - x)) hy

private lemma continuous_prod_L2_snd {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] :
    Continuous (fun x : WithLp 2 (E₁ × E₂) ↦ x.snd) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  exact lt_of_le_of_lt (prod_L2_norm_snd_le (y - x)) hy

private lemma scaledDecay_properties {M : ℕ} {σ ψ : ℝ → ℝ}
    (hσ : ODE.IsClassKInf σ) (hψ : MemFxTExtinction M ψ) :
    ContinuousOn (scaledDecay σ hσ ψ) (Ici 0) ∧
      (∀ s, 0 ≤ s → 0 ≤ scaledDecay σ hσ ψ s) ∧
      MonotoneOn (scaledDecay σ hσ ψ) (Ici 0) ∧
      (∀ s, 0 < s → scaledDecay σ hσ ψ s < s) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ s, 0 ≤ s → s ≤ ε → scaledDecay σ hσ ψ s = 0) ∧
      (∃ B : ℝ, 0 < B ∧ ∀ s, 0 ≤ s → scaledDecay σ hσ ψ s ≤ B) := by
  obtain ⟨_, hpd, _⟩ := memFxTExtinction_iff.mp hψ
  obtain ⟨ε_ψ, hε_ψ, hdead_ψ, _⟩ := hψ.exists_deadZone
  obtain ⟨H_ψ, hH_ψ, hbdd_ψ, _⟩ := hψ.exists_envelope_upperBound
  have hσinv := Dynamics.isClassKInf_invClassKInf hσ
  have hcont : ContinuousOn (scaledDecay σ hσ ψ) (Ici 0) := by
    have hcomp : ContinuousOn (monotoneEnvelope ψ ∘ σ) (Ici 0) :=
      (monotoneEnvelope_continuousOn hpd.1).comp hσ.isClassK.continuousOn
        fun _ hs ↦ hσ.isClassK.nonneg hs
    have hfull : ContinuousOn (Dynamics.invClassKInf σ hσ ∘ (monotoneEnvelope ψ ∘ σ)) (Ici 0) :=
      hσinv.isClassK.continuousOn.comp hcomp fun _ _ ↦ monotoneEnvelope_nonneg hpd.1 _
    have heq : scaledDecay σ hσ ψ = Dynamics.invClassKInf σ hσ ∘ (monotoneEnvelope ψ ∘ σ) := rfl
    rw [heq]
    exact hfull
  have hnonneg : ∀ s, 0 ≤ s → 0 ≤ scaledDecay σ hσ ψ s := fun s _ ↦ by
    rw [scaledDecay_apply]
    exact hσinv.isClassK.nonneg (monotoneEnvelope_nonneg hpd.1 (σ s))
  have hmono : MonotoneOn (scaledDecay σ hσ ψ) (Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    rw [scaledDecay_apply, scaledDecay_apply]
    have h1 : σ s₁ ≤ σ s₂ := hσ.isClassK.monotoneOn hs₁ hs₂ hle
    have h2 : monotoneEnvelope ψ (σ s₁) ≤ monotoneEnvelope ψ (σ s₂) :=
      monotoneEnvelope_monotoneOn hpd.1 (hσ.isClassK.nonneg hs₁) (hσ.isClassK.nonneg hs₂) h1
    exact hσinv.isClassK.monotoneOn (monotoneEnvelope_nonneg hpd.1 _)
      (monotoneEnvelope_nonneg hpd.1 _) h2
  have hlt : ∀ s, 0 < s → scaledDecay σ hσ ψ s < s := fun s hs ↦ by
    rw [scaledDecay_apply]
    have hσs_pos : 0 < σ s := hσ.isClassK.pos hs
    have henv_lt : monotoneEnvelope ψ (σ s) < σ s := hψ.monotoneEnvelope_lt_self hσs_pos
    calc Dynamics.invClassKInf σ hσ (monotoneEnvelope ψ (σ s))
        < Dynamics.invClassKInf σ hσ (σ s) :=
          Dynamics.invClassKInf_strictMonoOn hσ (monotoneEnvelope_nonneg hpd.1 _)
            hσs_pos.le henv_lt
      _ = s := Dynamics.invClassKInf_apply hσ hs.le
  have hdead : ∃ ε : ℝ, 0 < ε ∧ ∀ s, 0 ≤ s → s ≤ ε → scaledDecay σ hσ ψ s = 0 := by
    refine ⟨Dynamics.invClassKInf σ hσ ε_ψ, hσinv.isClassK.pos hε_ψ, fun s hs hsε ↦ ?_⟩
    rw [scaledDecay_apply]
    have hσs_le : σ s ≤ ε_ψ := by
      calc σ s ≤ σ (Dynamics.invClassKInf σ hσ ε_ψ) :=
            hσ.isClassK.monotoneOn hs (hσinv.isClassK.nonneg hε_ψ.le) hsε
        _ = ε_ψ := Dynamics.apply_invClassKInf hσ hε_ψ.le
    rw [hdead_ψ (σ s) (hσ.isClassK.nonneg hs) hσs_le, Dynamics.invClassKInf_zero hσ]
  have hbdd : ∃ B : ℝ, 0 < B ∧ ∀ s, 0 ≤ s → scaledDecay σ hσ ψ s ≤ B := by
    refine ⟨Dynamics.invClassKInf σ hσ H_ψ, hσinv.isClassK.pos hH_ψ, fun s hs ↦ ?_⟩
    rw [scaledDecay_apply]
    exact hσinv.isClassK.monotoneOn (monotoneEnvelope_nonneg hpd.1 _) hH_ψ.le
      (hbdd_ψ (σ s) (hσ.isClassK.nonneg hs))
  exact ⟨hcont, hnonneg, hmono, hlt, hdead, hbdd⟩

private lemma scaledGain_properties {σ₁ σ₂ γ : ℝ → ℝ}
    (hσ₁ : ODE.IsClassKInf σ₁) (hσ₂ : ODE.IsClassKInf σ₂)
    (hγ_cont : ContinuousOn γ (Ici 0)) (hγ_mono : MonotoneOn γ (Ici 0))
    (hγ_zero : γ 0 = 0) :
    ContinuousOn (scaledGain σ₁ hσ₁ γ σ₂) (Ici 0) ∧
      (∀ s, 0 ≤ s → 0 ≤ scaledGain σ₁ hσ₁ γ σ₂ s) ∧
      MonotoneOn (scaledGain σ₁ hσ₁ γ σ₂) (Ici 0) := by
  have hσ₁inv := Dynamics.isClassKInf_invClassKInf hσ₁
  have hγ_nonneg : ∀ s, 0 ≤ s → 0 ≤ γ s := fun s hs ↦ hγ_zero ▸ hγ_mono le_rfl hs hs
  have hcont : ContinuousOn (scaledGain σ₁ hσ₁ γ σ₂) (Ici 0) := by
    have hcomp : ContinuousOn (γ ∘ σ₂) (Ici 0) :=
      hγ_cont.comp hσ₂.isClassK.continuousOn fun _ hs ↦ hσ₂.isClassK.nonneg hs
    have hfull : ContinuousOn (Dynamics.invClassKInf σ₁ hσ₁ ∘ (γ ∘ σ₂)) (Ici 0) :=
      hσ₁inv.isClassK.continuousOn.comp hcomp fun _ hs ↦ hγ_nonneg _ (hσ₂.isClassK.nonneg hs)
    have heq : scaledGain σ₁ hσ₁ γ σ₂ = Dynamics.invClassKInf σ₁ hσ₁ ∘ (γ ∘ σ₂) := rfl
    rw [heq]
    exact hfull
  have hnonneg : ∀ s, 0 ≤ s → 0 ≤ scaledGain σ₁ hσ₁ γ σ₂ s := fun s hs ↦ by
    rw [scaledGain_apply]
    exact hσ₁inv.isClassK.nonneg (hγ_nonneg _ (hσ₂.isClassK.nonneg hs))
  have hmono : MonotoneOn (scaledGain σ₁ hσ₁ γ σ₂) (Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    rw [scaledGain_apply, scaledGain_apply]
    have h1 : σ₂ s₁ ≤ σ₂ s₂ := hσ₂.isClassK.monotoneOn hs₁ hs₂ hle
    have h2 : γ (σ₂ s₁) ≤ γ (σ₂ s₂) :=
      hγ_mono (hσ₂.isClassK.nonneg hs₁) (hσ₂.isClassK.nonneg hs₂) h1
    exact hσ₁inv.isClassK.monotoneOn
      (hγ_nonneg _ (hσ₂.isClassK.nonneg hs₁)) (hγ_nonneg _ (hσ₂.isClassK.nonneg hs₂)) h2
  exact ⟨hcont, hnonneg, hmono⟩

private noncomputable def transformedInputGain (σ : ℝ → ℝ) (hσ : ODE.IsClassKInf σ)
    (χ : ℝ → ℝ) (B : ℝ) (r : ℝ) : ℝ :=
  sSup ((fun t ↦ Dynamics.invClassKInf σ hσ (t + χ r) - Dynamics.invClassKInf σ hσ t) ''
    Icc 0 (σ B))

private lemma transformedInputGain_isClassKInf_and_bound {σ χ : ℝ → ℝ}
    (hσ : ODE.IsClassKInf σ) (hχ : ODE.IsClassKInf χ) {B : ℝ} (hB : 0 ≤ B) :
    ODE.IsClassKInf (transformedInputGain σ hσ χ B) ∧
      ∀ {t r : ℝ}, 0 ≤ t → t ≤ σ B → 0 ≤ r →
        Dynamics.invClassKInf σ hσ (t + χ r) ≤
          Dynamics.invClassKInf σ hσ t + transformedInputGain σ hσ χ B r := by
  have hσinv := Dynamics.isClassKInf_invClassKInf hσ
  have hσB_nonneg : 0 ≤ σ B := hσ.isClassK.nonneg hB
  have hne : (Icc (0 : ℝ) (σ B)).Nonempty := ⟨0, le_rfl, hσB_nonneg⟩
  let F : ℝ → ℝ → ℝ := fun t r ↦
    Dynamics.invClassKInf σ hσ (t + χ r) - Dynamics.invClassKInf σ hσ t
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 (σ B) ×ˢ Ici 0) := by
    have harg1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + χ p.2) (Icc 0 (σ B) ×ˢ Ici 0) :=
      continuous_fst.continuousOn.add
        (hχ.isClassK.continuousOn.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Dynamics.invClassKInf σ hσ (p.1 + χ p.2))
        (Icc 0 (σ B) ×ˢ Ici 0) :=
      hσinv.isClassK.continuousOn.comp harg1
        fun _ hp ↦ add_nonneg hp.1.1 (hχ.isClassK.nonneg hp.2)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Dynamics.invClassKInf σ hσ p.1)
        (Icc 0 (σ B) ×ˢ Ici 0) :=
      hσinv.isClassK.continuousOn.comp continuous_fst.continuousOn fun _ hp ↦ hp.1.1
    exact h1.sub h2
  have hFt_cont : ∀ {r : ℝ}, 0 ≤ r → ContinuousOn (fun t ↦ F t r) (Icc 0 (σ B)) := fun hr ↦
    hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hr⟩
  have hbdd : ∀ {r : ℝ}, 0 ≤ r → BddAbove ((fun t ↦ F t r) '' Icc 0 (σ B)) := fun hr ↦
    (isCompact_Icc.image_of_continuousOn (hFt_cont hr)).bddAbove
  have hbound : ∀ {t r : ℝ}, 0 ≤ t → t ≤ σ B → 0 ≤ r →
      Dynamics.invClassKInf σ hσ (t + χ r) ≤
        Dynamics.invClassKInf σ hσ t + transformedInputGain σ hσ χ B r := fun {t r} ht htB hr ↦ by
    have hle : F t r ≤ transformedInputGain σ hσ χ B r :=
      le_csSup (hbdd hr) ⟨t, ⟨ht, htB⟩, rfl⟩
    dsimp [F] at hle
    linarith
  have hcont : ContinuousOn (transformedInputGain σ hσ χ B) (Ici 0) :=
    continuousOn_sSup_Icc_param hσB_nonneg hF_cont
  have hzero : transformedInputGain σ hσ χ B 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, _, rfl⟩
      simp [hχ.isClassK.map_zero]
    · have h0 : F 0 0 ≤ transformedInputGain σ hσ χ B 0 :=
        le_csSup (hbdd le_rfl) ⟨0, ⟨le_rfl, hσB_nonneg⟩, rfl⟩
      simpa only [F, hχ.isClassK.map_zero, add_zero, sub_self] using h0
  have hstrict : StrictMonoOn (transformedInputGain σ hσ χ B) (Ici 0) :=
    fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    obtain ⟨tstar, htstar, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hFt_cont hr₁)
    have hχ_lt : χ r₁ < χ r₂ := hχ.isClassK.strictMonoOn hr₁ hr₂ hlt
    have hF_lt : F tstar r₁ < F tstar r₂ := by
      have hinv_lt : Dynamics.invClassKInf σ hσ (tstar + χ r₁) <
          Dynamics.invClassKInf σ hσ (tstar + χ r₂) :=
        Dynamics.invClassKInf_strictMonoOn hσ
          (add_nonneg htstar.1 (hχ.isClassK.nonneg hr₁))
          (add_nonneg htstar.1 (hχ.isClassK.nonneg hr₂))
          (by linarith)
      dsimp [F]
      linarith
    have hsup1 : transformedInputGain σ hσ χ B r₁ ≤ F tstar r₁ := by
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmax ht
    have hsup2 : F tstar r₂ ≤ transformedInputGain σ hσ χ B r₂ :=
      le_csSup (hbdd hr₂) ⟨tstar, htstar, rfl⟩
    linarith
  have htop : Tendsto (transformedInputGain σ hσ χ B) atTop atTop := by
    have hcomp_top : Tendsto (fun r ↦ Dynamics.invClassKInf σ hσ (χ r)) atTop atTop :=
      (hσinv.comp hχ).tendsto_atTop
    refine Filter.tendsto_atTop_mono' atTop ?_ hcomp_top
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have h0 : F 0 r ≤ transformedInputGain σ hσ χ B r :=
      le_csSup (hbdd hr) ⟨0, ⟨le_rfl, hσB_nonneg⟩, rfl⟩
    simpa only [F, zero_add, Dynamics.invClassKInf_zero hσ, sub_zero] using h0
  exact ⟨⟨⟨hcont, hzero, hstrict⟩, htop⟩, hbound⟩

private lemma subsystem_scaled_step_le
    {M : ℕ} {σ₁ σ₂ χ₁ ψ₁ γ₁₂ H : ℝ → ℝ} {B : ℝ}
    (hσ₁ : ODE.IsClassKInf σ₁) (hσ₂ : ODE.IsClassKInf σ₂)
    (hχ₁ : ODE.IsClassKInf χ₁) (hψ₁ : MemFxTExtinction M ψ₁)
    (hγ₁₂_mono : MonotoneOn γ₁₂ (Ici 0)) (hγ₁₂_zero : γ₁₂ 0 = 0)
    (hB : 0 ≤ B)
    (ha_le_H : ∀ s, 0 ≤ s → scaledDecay σ₁ hσ₁ ψ₁ s ≤ H s)
    (hb_le_H : ∀ s, 0 ≤ s → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s ≤ H s)
    (hH_le_B : ∀ s, 0 ≤ s → H s ≤ B)
    (hχhat_bound : ∀ {t r : ℝ}, 0 ≤ t → t ≤ σ₁ B → 0 ≤ r →
      Dynamics.invClassKInf σ₁ hσ₁ (t + χ₁ r) ≤
        Dynamics.invClassKInf σ₁ hσ₁ t + transformedInputGain σ₁ hσ₁ χ₁ B r)
    {v₁_next v₁ v₂ u₁_norm W_val : ℝ}
    (hv₁_next : 0 ≤ v₁_next) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hu₁ : 0 ≤ u₁_norm)
    (hY₁_le : Dynamics.invClassKInf σ₁ hσ₁ v₁ ≤ W_val)
    (hY₂_le : Dynamics.invClassKInf σ₂ hσ₂ v₂ ≤ W_val)
    (hdiss : v₁_next - v₁ ≤ max (-min (ψ₁ v₁) v₁) (γ₁₂ v₂ - v₁) + χ₁ u₁_norm) :
    Dynamics.invClassKInf σ₁ hσ₁ v₁_next ≤
      H W_val + transformedInputGain σ₁ hσ₁ χ₁ B u₁_norm := by
  have hσ₁inv := Dynamics.isClassKInf_invClassKInf hσ₁
  have hσ₂inv := Dynamics.isClassKInf_invClassKInf hσ₂
  have hpd₁ := (memFxTExtinction_iff.mp hψ₁).2.1
  have hγ₁₂_nonneg : ∀ s, 0 ≤ s → 0 ≤ γ₁₂ s := fun s hs ↦ hγ₁₂_zero ▸ hγ₁₂_mono le_rfl hs hs
  have hY₁_nonneg : 0 ≤ Dynamics.invClassKInf σ₁ hσ₁ v₁ := hσ₁inv.isClassK.nonneg hv₁
  have hY₂_nonneg : 0 ≤ Dynamics.invClassKInf σ₂ hσ₂ v₂ := hσ₂inv.isClassK.nonneg hv₂
  have hW_nonneg : 0 ≤ W_val := hY₁_nonneg.trans hY₁_le
  set A : ℝ := max (monotoneEnvelope ψ₁ v₁) (γ₁₂ v₂)
  have hA_nonneg : 0 ≤ A := (monotoneEnvelope_nonneg hpd₁.1 v₁).trans (le_max_left _ _)
  have hv₁_next_le : v₁_next ≤ A + χ₁ u₁_norm := by
    have hmax := (subsystem_gain_iff_max_form v₁_next v₁ (ψ₁ v₁) (γ₁₂ v₂) (χ₁ u₁_norm)).mp hdiss
    have hgap : max (v₁ - ψ₁ v₁) 0 ≤ monotoneEnvelope ψ₁ v₁ := by
      simpa only [posPartGap_apply] using posPartGap_le_monotoneEnvelope hpd₁.1 hv₁ le_rfl
    have hle_A : max (max (v₁ - ψ₁ v₁) 0) (γ₁₂ v₂) ≤ A :=
      max_le (hgap.trans (le_max_left _ _)) (le_max_right _ _)
    linarith
  have hσ₁inv_A_le_H : Dynamics.invClassKInf σ₁ hσ₁ A ≤ H W_val := by
    rcases max_choice (monotoneEnvelope ψ₁ v₁) (γ₁₂ v₂) with hA | hA
    · dsimp only [A]
      rw [hA]
      have hv₁_le : v₁ ≤ σ₁ W_val := by
        calc v₁ = σ₁ (Dynamics.invClassKInf σ₁ hσ₁ v₁) :=
              (Dynamics.apply_invClassKInf hσ₁ hv₁).symm
          _ ≤ σ₁ W_val := hσ₁.isClassK.monotoneOn hY₁_nonneg hW_nonneg hY₁_le
      have henv_le : monotoneEnvelope ψ₁ v₁ ≤ monotoneEnvelope ψ₁ (σ₁ W_val) :=
        monotoneEnvelope_monotoneOn hpd₁.1 hv₁ (hσ₁.isClassK.nonneg hW_nonneg) hv₁_le
      have h1 : Dynamics.invClassKInf σ₁ hσ₁ (monotoneEnvelope ψ₁ v₁) ≤
          scaledDecay σ₁ hσ₁ ψ₁ W_val := by
        rw [scaledDecay_apply]
        exact hσ₁inv.isClassK.monotoneOn (monotoneEnvelope_nonneg hpd₁.1 _)
          (monotoneEnvelope_nonneg hpd₁.1 _) henv_le
      exact h1.trans (ha_le_H W_val hW_nonneg)
    · dsimp only [A]
      rw [hA]
      have hv₂_le : v₂ ≤ σ₂ W_val := by
        calc v₂ = σ₂ (Dynamics.invClassKInf σ₂ hσ₂ v₂) :=
              (Dynamics.apply_invClassKInf hσ₂ hv₂).symm
          _ ≤ σ₂ W_val := hσ₂.isClassK.monotoneOn hY₂_nonneg hW_nonneg hY₂_le
      have hγ_le : γ₁₂ v₂ ≤ γ₁₂ (σ₂ W_val) :=
        hγ₁₂_mono hv₂ (hσ₂.isClassK.nonneg hW_nonneg) hv₂_le
      have h1 : Dynamics.invClassKInf σ₁ hσ₁ (γ₁₂ v₂) ≤ scaledGain σ₁ hσ₁ γ₁₂ σ₂ W_val := by
        rw [scaledGain_apply]
        exact hσ₁inv.isClassK.monotoneOn (hγ₁₂_nonneg v₂ hv₂)
          (hγ₁₂_nonneg _ (hσ₂.isClassK.nonneg hW_nonneg)) hγ_le
      exact h1.trans (hb_le_H W_val hW_nonneg)
  have hA_le_σB : A ≤ σ₁ B := by
    have hle_B : Dynamics.invClassKInf σ₁ hσ₁ A ≤ B :=
      hσ₁inv_A_le_H.trans (hH_le_B W_val hW_nonneg)
    calc A = σ₁ (Dynamics.invClassKInf σ₁ hσ₁ A) :=
          (Dynamics.apply_invClassKInf hσ₁ hA_nonneg).symm
      _ ≤ σ₁ B := hσ₁.isClassK.monotoneOn (hσ₁inv.isClassK.nonneg hA_nonneg) hB hle_B
  calc Dynamics.invClassKInf σ₁ hσ₁ v₁_next
      ≤ Dynamics.invClassKInf σ₁ hσ₁ (A + χ₁ u₁_norm) :=
        hσ₁inv.isClassK.monotoneOn hv₁_next (add_nonneg hA_nonneg (hχ₁.isClassK.nonneg hu₁))
          hv₁_next_le
    _ ≤ Dynamics.invClassKInf σ₁ hσ₁ A + transformedInputGain σ₁ hσ₁ χ₁ B u₁_norm :=
        hχhat_bound hA_nonneg hA_le_σB hu₁
    _ ≤ H W_val + transformedInputGain σ₁ hσ₁ χ₁ B u₁_norm :=
        add_le_add_left hσ₁inv_A_le_H _

/-! ## Main Fixed-Time Small-Gain Theorems -/

/-- Under subsystem extinction-based dissipation inequalities, global boundedness and dead-zone
vanishing of the scaled internal gains $b_{12}, b_{21}$, and the strict contraction condition
$b_{ij}(s) < s$ for $s > 0$, the max-type composite function
$W(x) = \max\{\sigma_1^{-1}(V_1(x_1)), \sigma_2^{-1}(V_2(x_2))\}$ is an extinction-based FxT-ISS
Lyapunov function for the interconnected system relative to $\{0\}$. -/
theorem compositeLyapunov_isFxTISSLyapunov
    {X₁ X₂ U₁ U₂ : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    {g₁ : X₁ → X₂ → U₁ → X₁} {g₂ : X₂ → X₁ → U₂ → X₂}
    {V₁ : X₁ → ℝ} {V₂ : X₂ → ℝ}
    (hV₁_cont : Continuous V₁) (hV₂_cont : Continuous V₂)
    {M₁ M₂ : ℕ}
    {α₁_lo α₁_hi σ₁ χ₁ ψ₁ : ℝ → ℝ}
    {α₂_lo α₂_hi σ₂ χ₂ ψ₂ : ℝ → ℝ}
    {γ₁₂ γ₂₁ : ℝ → ℝ}
    (hα₁_lo : ODE.IsClassKInf α₁_lo) (hα₁_hi : ODE.IsClassKInf α₁_hi)
    (hσ₁ : ODE.IsClassKInf σ₁) (hχ₁ : ODE.IsClassKInf χ₁) (hψ₁ : MemFxTExtinction M₁ ψ₁)
    (hα₂_lo : ODE.IsClassKInf α₂_lo) (hα₂_hi : ODE.IsClassKInf α₂_hi)
    (hσ₂ : ODE.IsClassKInf σ₂) (hχ₂ : ODE.IsClassKInf χ₂) (hψ₂ : MemFxTExtinction M₂ ψ₂)
    (hγ₁₂_cont : ContinuousOn γ₁₂ (Ici 0)) (hγ₁₂_mono : MonotoneOn γ₁₂ (Ici 0))
    (hγ₁₂_zero : γ₁₂ 0 = 0)
    (hγ₂₁_cont : ContinuousOn γ₂₁ (Ici 0)) (hγ₂₁_mono : MonotoneOn γ₂₁ (Ici 0))
    (hγ₂₁_zero : γ₂₁ 0 = 0)
    (hV₁_bounds : ∀ x₁, α₁_lo ‖x₁‖ ≤ V₁ x₁ ∧ V₁ x₁ ≤ α₁_hi ‖x₁‖)
    (hV₂_bounds : ∀ x₂, α₂_lo ‖x₂‖ ≤ V₂ x₂ ∧ V₂ x₂ ≤ α₂_hi ‖x₂‖)
    (hdiss₁ : ∀ x₁ x₂ u₁,
      V₁ (g₁ x₁ x₂ u₁) - V₁ x₁ ≤
        max (-min (ψ₁ (V₁ x₁)) (V₁ x₁)) (γ₁₂ (V₂ x₂) - V₁ x₁) + χ₁ ‖u₁‖)
    (hdiss₂ : ∀ x₂ x₁ u₂,
      V₂ (g₂ x₂ x₁ u₂) - V₂ x₂ ≤
        max (-min (ψ₂ (V₂ x₂)) (V₂ x₂)) (γ₂₁ (V₁ x₁) - V₂ x₂) + χ₂ ‖u₂‖)
    {B₁₂ B₂₁ : ℝ}
    (hb₁₂_bdd : ∀ s, 0 ≤ s → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s ≤ B₁₂)
    (hb₂₁_bdd : ∀ s, 0 ≤ s → scaledGain σ₂ hσ₂ γ₂₁ σ₁ s ≤ B₂₁)
    {ε₁₂ ε₂₁ : ℝ} (hε₁₂ : 0 < ε₁₂) (hε₂₁ : 0 < ε₂₁)
    (hb₁₂_dead : ∀ s, 0 ≤ s → s ≤ ε₁₂ → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s = 0)
    (hb₂₁_dead : ∀ s, 0 ≤ s → s ≤ ε₂₁ → scaledGain σ₂ hσ₂ γ₂₁ σ₁ s = 0)
    (hb₁₂_lt : ∀ s, 0 < s → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s < s)
    (hb₂₁_lt : ∀ s, 0 < s → scaledGain σ₂ hσ₂ γ₂₁ σ₁ s < s) :
    IsFxTISSLyapunov (interconnectedMap g₁ g₂) ({0} : Set (WithLp 2 (X₁ × X₂)))
      (fun x ↦ max (Dynamics.invClassKInf σ₁ hσ₁ (V₁ x.fst))
        (Dynamics.invClassKInf σ₂ hσ₂ (V₂ x.snd))) := by
  -- Step 1: Continuity, nonnegativity, and class-K_∞ bounds for W.
  let Y₁ : X₁ → ℝ := fun x₁ ↦ Dynamics.invClassKInf σ₁ hσ₁ (V₁ x₁)
  let Y₂ : X₂ → ℝ := fun x₂ ↦ Dynamics.invClassKInf σ₂ hσ₂ (V₂ x₂)
  let W : WithLp 2 (X₁ × X₂) → ℝ := fun x ↦ max (Y₁ x.fst) (Y₂ x.snd)
  have hσ₁inv := Dynamics.isClassKInf_invClassKInf hσ₁
  have hσ₂inv := Dynamics.isClassKInf_invClassKInf hσ₂
  have hV₁_nonneg : ∀ x₁, 0 ≤ V₁ x₁ := fun x₁ ↦
    (hα₁_lo.isClassK.nonneg (norm_nonneg x₁)).trans (hV₁_bounds x₁).1
  have hV₂_nonneg : ∀ x₂, 0 ≤ V₂ x₂ := fun x₂ ↦
    (hα₂_lo.isClassK.nonneg (norm_nonneg x₂)).trans (hV₂_bounds x₂).1
  have hY₁_nonneg : ∀ x₁, 0 ≤ Y₁ x₁ := fun x₁ ↦ hσ₁inv.isClassK.nonneg (hV₁_nonneg x₁)
  have hY₂_nonneg : ∀ x₂, 0 ≤ Y₂ x₂ := fun x₂ ↦ hσ₂inv.isClassK.nonneg (hV₂_nonneg x₂)
  have hW_nonneg : ∀ x, 0 ≤ W x := fun x ↦ (hY₁_nonneg x.fst).trans (le_max_left _ _)
  have hW_cont : Continuous W := by
    have h1 : Continuous (fun x : WithLp 2 (X₁ × X₂) ↦ Y₁ x.fst) :=
      hσ₁inv.isClassK.continuousOn.comp_continuous (hV₁_cont.comp continuous_prod_L2_fst)
        fun x ↦ hV₁_nonneg x.fst
    have h2 : Continuous (fun x : WithLp 2 (X₁ × X₂) ↦ Y₂ x.snd) :=
      hσ₂inv.isClassK.continuousOn.comp_continuous (hV₂_cont.comp continuous_prod_L2_snd)
        fun x ↦ hV₂_nonneg x.snd
    exact h1.max h2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hdiv_KInf : ODE.IsClassKInf (fun s : ℝ ↦ s / Real.sqrt 2) := by
    have heq : (fun s : ℝ ↦ s / Real.sqrt 2) = fun s ↦ (1 / Real.sqrt 2) * s := by
      ext s; ring
    rw [heq]
    exact ODE.isClassKInf_mul_left (by positivity)
  let α_lo : ℝ → ℝ := fun s ↦
    min (Dynamics.invClassKInf σ₁ hσ₁ (α₁_lo (s / Real.sqrt 2)))
      (Dynamics.invClassKInf σ₂ hσ₂ (α₂_lo (s / Real.sqrt 2)))
  let α_hi : ℝ → ℝ := fun s ↦
    max (Dynamics.invClassKInf σ₁ hσ₁ (α₁_hi s))
      (Dynamics.invClassKInf σ₂ hσ₂ (α₂_hi s))
  have hα_lo : ODE.IsClassKInf α_lo :=
    isClassKInf_min
      (by simpa [Function.comp_def] using hσ₁inv.comp (hα₁_lo.comp hdiv_KInf))
      (by simpa [Function.comp_def] using hσ₂inv.comp (hα₂_lo.comp hdiv_KInf))
  have hα_hi : ODE.IsClassKInf α_hi :=
    isClassKInf_max
      (by simpa [Function.comp_def] using hσ₁inv.comp hα₁_hi)
      (by simpa [Function.comp_def] using hσ₂inv.comp hα₂_hi)
  have hW_bounds : ∀ x : WithLp 2 (X₁ × X₂),
      α_lo (infDist x {0}) ≤ W x ∧ W x ≤ α_hi (infDist x {0}) := by
    intro x
    rw [Metric.infDist_singleton, dist_zero_right]
    constructor
    · have hnorm_div : ‖x‖ / Real.sqrt 2 ≤ max ‖x.fst‖ ‖x.snd‖ := prod_L2_div_sqrt_two_le_max x
      have hdiv_nonneg : 0 ≤ ‖x‖ / Real.sqrt 2 := div_nonneg (norm_nonneg x) hsqrt_pos.le
      rcases le_max_iff.mp hnorm_div with h1 | h2
      · have hα : α₁_lo (‖x‖ / Real.sqrt 2) ≤ V₁ x.fst :=
          (hα₁_lo.isClassK.monotoneOn hdiv_nonneg (norm_nonneg x.fst) h1).trans
            (hV₁_bounds x.fst).1
        have hinv : Dynamics.invClassKInf σ₁ hσ₁ (α₁_lo (‖x‖ / Real.sqrt 2)) ≤ Y₁ x.fst :=
          hσ₁inv.isClassK.monotoneOn (hα₁_lo.isClassK.nonneg hdiv_nonneg) (hV₁_nonneg x.fst) hα
        exact (min_le_left _ _).trans (hinv.trans (le_max_left _ _))
      · have hα : α₂_lo (‖x‖ / Real.sqrt 2) ≤ V₂ x.snd :=
          (hα₂_lo.isClassK.monotoneOn hdiv_nonneg (norm_nonneg x.snd) h2).trans
            (hV₂_bounds x.snd).1
        have hinv : Dynamics.invClassKInf σ₂ hσ₂ (α₂_lo (‖x‖ / Real.sqrt 2)) ≤ Y₂ x.snd :=
          hσ₂inv.isClassK.monotoneOn (hα₂_lo.isClassK.nonneg hdiv_nonneg) (hV₂_nonneg x.snd) hα
        exact (min_le_right _ _).trans (hinv.trans (le_max_right _ _))
    · refine max_le ?_ ?_
      · have hα : V₁ x.fst ≤ α₁_hi ‖x‖ :=
          (hV₁_bounds x.fst).2.trans
            (hα₁_hi.isClassK.monotoneOn (norm_nonneg x.fst) (norm_nonneg x)
              (prod_L2_norm_fst_le x))
        have hinv : Y₁ x.fst ≤ Dynamics.invClassKInf σ₁ hσ₁ (α₁_hi ‖x‖) :=
          hσ₁inv.isClassK.monotoneOn (hV₁_nonneg x.fst)
            (hα₁_hi.isClassK.nonneg (norm_nonneg x)) hα
        exact hinv.trans (le_max_left _ _)
      · have hα : V₂ x.snd ≤ α₂_hi ‖x‖ :=
          (hV₂_bounds x.snd).2.trans
            (hα₂_hi.isClassK.monotoneOn (norm_nonneg x.snd) (norm_nonneg x)
              (prod_L2_norm_snd_le x))
        have hinv : Y₂ x.snd ≤ Dynamics.invClassKInf σ₂ hσ₂ (α₂_hi ‖x‖) :=
          hσ₂inv.isClassK.monotoneOn (hV₂_nonneg x.snd)
            (hα₂_hi.isClassK.nonneg (norm_nonneg x)) hα
        exact hinv.trans (le_max_right _ _)
  -- Step 2: Composite envelope H and extinction dissipation ψ(s) = s - H(s).
  obtain ⟨ha₁_cont, ha₁_nonneg, ha₁_mono, ha₁_lt, ⟨ε₁, hε₁, ha₁_dead⟩, ⟨B₁, hB₁, ha₁_bdd⟩⟩ :=
    scaledDecay_properties hσ₁ hψ₁
  obtain ⟨ha₂_cont, ha₂_nonneg, ha₂_mono, ha₂_lt, ⟨ε₂, hε₂, ha₂_dead⟩, ⟨B₂, hB₂, ha₂_bdd⟩⟩ :=
    scaledDecay_properties hσ₂ hψ₂
  obtain ⟨hb₁₂_cont, _, hb₁₂_mono⟩ :=
    scaledGain_properties hσ₁ hσ₂ hγ₁₂_cont hγ₁₂_mono hγ₁₂_zero
  obtain ⟨hb₂₁_cont, _, hb₂₁_mono⟩ :=
    scaledGain_properties hσ₂ hσ₁ hγ₂₁_cont hγ₂₁_mono hγ₂₁_zero
  let H : ℝ → ℝ := fun s ↦
    max (max (scaledDecay σ₁ hσ₁ ψ₁ s) (scaledDecay σ₂ hσ₂ ψ₂ s))
      (max (scaledGain σ₁ hσ₁ γ₁₂ σ₂ s) (scaledGain σ₂ hσ₂ γ₂₁ σ₁ s))
  let ε : ℝ := min (min ε₁ ε₂) (min ε₁₂ ε₂₁)
  let B : ℝ := max (max B₁ B₂) (max B₁₂ B₂₁)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₁₂ hε₂₁)
  have hB_pos : 0 < B := lt_of_lt_of_le hB₁ ((le_max_left B₁ B₂).trans (le_max_left _ _))
  have hH_cont : ContinuousOn H (Ici 0) :=
    (ha₁_cont.sup ha₂_cont).sup (hb₁₂_cont.sup hb₂₁_cont)
  have hH_nonneg : ∀ s, 0 ≤ s → 0 ≤ H s := fun s hs ↦
    (ha₁_nonneg s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hH_mono : MonotoneOn H (Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦
    max_le
      (max_le
        ((ha₁_mono hs₁ hs₂ hle).trans ((le_max_left _ _).trans (le_max_left _ _)))
        ((ha₂_mono hs₁ hs₂ hle).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (max_le
        ((hb₁₂_mono hs₁ hs₂ hle).trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((hb₂₁_mono hs₁ hs₂ hle).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hH_lt : ∀ s, 0 < s → H s < s := fun s hs ↦
    max_lt (max_lt (ha₁_lt s hs) (ha₂_lt s hs)) (max_lt (hb₁₂_lt s hs) (hb₂₁_lt s hs))
  have hH_dead : ∀ s, 0 ≤ s → s ≤ ε → H s = 0 := fun s hs hsε ↦ by
    have h1 : scaledDecay σ₁ hσ₁ ψ₁ s = 0 :=
      ha₁_dead s hs (hsε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : scaledDecay σ₂ hσ₂ ψ₂ s = 0 :=
      ha₂_dead s hs (hsε.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 : scaledGain σ₁ hσ₁ γ₁₂ σ₂ s = 0 :=
      hb₁₂_dead s hs (hsε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 : scaledGain σ₂ hσ₂ γ₂₁ σ₁ s = 0 :=
      hb₂₁_dead s hs (hsε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    simp only [H, h1, h2, h3, h4, max_self]
  have hH_bdd : ∀ s, 0 ≤ s → H s ≤ B := fun s hs ↦
    max_le
      (max_le
        ((ha₁_bdd s hs).trans ((le_max_left _ _).trans (le_max_left _ _)))
        ((ha₂_bdd s hs).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (max_le
        ((hb₁₂_bdd s hs).trans ((le_max_left _ _).trans (le_max_right _ _)))
        ((hb₂₁_bdd s hs).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have ⟨_, _, hψ_ext⟩ :=
    hasFxTExtinction_sub_of_envelope hH_cont hH_nonneg hH_mono hH_lt hε_pos hH_dead hH_bdd
  obtain ⟨M, hM_ext⟩ := hasFxTExtinction_iff.mp hψ_ext
  -- Step 3: Transformed input gains χhat_i, composite gain ρ, and dissipation inequality.
  obtain ⟨hχhat₁, hχhat₁_bound⟩ := transformedInputGain_isClassKInf_and_bound hσ₁ hχ₁ hB_pos.le
  obtain ⟨hχhat₂, hχhat₂_bound⟩ := transformedInputGain_isClassKInf_and_bound hσ₂ hχ₂ hB_pos.le
  let ρ : ℝ → ℝ := fun r ↦
    max (transformedInputGain σ₁ hσ₁ χ₁ B r) (transformedInputGain σ₂ hσ₂ χ₂ B r)
  have hρ : ODE.IsClassKInf ρ := isClassKInf_max hχhat₁ hχhat₂
  refine isFxTISSLyapunov_iff.mpr
    ⟨hW_cont, hW_nonneg, M, α_lo, α_hi, ρ, (fun s ↦ s - H s),
      hα_lo, hα_hi, hρ, hM_ext, hW_bounds, fun x u ↦ ?_⟩
  have hstep₁ : Y₁ (g₁ x.fst x.snd u.fst) ≤ H (W x) + ρ ‖u‖ := by
    have h1 := subsystem_scaled_step_le hσ₁ hσ₂ hχ₁ hψ₁ hγ₁₂_mono hγ₁₂_zero hB_pos.le
      (fun s _ ↦ (le_max_left _ _).trans (le_max_left _ _))
      (fun s _ ↦ (le_max_left _ _).trans (le_max_right _ _))
      hH_bdd hχhat₁_bound
      (hV₁_nonneg _) (hV₁_nonneg x.fst) (hV₂_nonneg x.snd) (norm_nonneg u.fst)
      (le_max_left _ _) (le_max_right _ _) (hdiss₁ x.fst x.snd u.fst)
    have h2 : transformedInputGain σ₁ hσ₁ χ₁ B ‖u.fst‖ ≤ ρ ‖u‖ :=
      (hχhat₁.isClassK.monotoneOn (norm_nonneg u.fst) (norm_nonneg u)
        (prod_L2_norm_fst_le u)).trans (le_max_left _ _)
    linarith
  have hstep₂ : Y₂ (g₂ x.snd x.fst u.snd) ≤ H (W x) + ρ ‖u‖ := by
    have h1 := subsystem_scaled_step_le hσ₂ hσ₁ hχ₂ hψ₂ hγ₂₁_mono hγ₂₁_zero hB_pos.le
      (fun s _ ↦ (le_max_right _ _).trans (le_max_left _ _))
      (fun s _ ↦ (le_max_right _ _).trans (le_max_right _ _))
      hH_bdd hχhat₂_bound
      (hV₂_nonneg _) (hV₂_nonneg x.snd) (hV₁_nonneg x.fst) (norm_nonneg u.snd)
      (le_max_right _ _) (le_max_left _ _) (hdiss₂ x.snd x.fst u.snd)
    have h2 : transformedInputGain σ₂ hσ₂ χ₂ B ‖u.snd‖ ≤ ρ ‖u‖ :=
      (hχhat₂.isClassK.monotoneOn (norm_nonneg u.snd) (norm_nonneg u)
        (prod_L2_norm_snd_le u)).trans (le_max_right _ _)
    linarith
  have hW_next : W (interconnectedMap g₁ g₂ x u) ≤ H (W x) + ρ ‖u‖ := by
    change max (Y₁ (interconnectedMap g₁ g₂ x u).fst) (Y₂ (interconnectedMap g₁ g₂ x u).snd) ≤ _
    rw [interconnectedMap_fst, interconnectedMap_snd]
    exact max_le hstep₁ hstep₂
  have hmin_eq : min (W x - H (W x)) (W x) = W x - H (W x) :=
    min_eq_left (by linarith [hH_nonneg (W x) (hW_nonneg x)])
  rw [hmin_eq]
  linarith

/-- Fixed-time small-gain theorem: under subsystem extinction-based dissipation inequalities,
global boundedness and dead-zone vanishing of the scaled internal gains $b_{12}, b_{21}$, and the
strict contraction condition $b_{ij}(s) < s$ for all $s > 0$, the interconnected discrete-time
system renders $\{0\}$ fixed-time input-to-state stable. -/
theorem isFxTISS_interconnected_of_smallGain
    {X₁ X₂ U₁ U₂ : Type*}
    [NormedAddCommGroup X₁] [NormedAddCommGroup X₂]
    [SeminormedAddCommGroup U₁] [SeminormedAddCommGroup U₂]
    {g₁ : X₁ → X₂ → U₁ → X₁} {g₂ : X₂ → X₁ → U₂ → X₂}
    {V₁ : X₁ → ℝ} {V₂ : X₂ → ℝ}
    (hV₁_cont : Continuous V₁) (hV₂_cont : Continuous V₂)
    {M₁ M₂ : ℕ}
    {α₁_lo α₁_hi σ₁ χ₁ ψ₁ : ℝ → ℝ}
    {α₂_lo α₂_hi σ₂ χ₂ ψ₂ : ℝ → ℝ}
    {γ₁₂ γ₂₁ : ℝ → ℝ}
    (hα₁_lo : ODE.IsClassKInf α₁_lo) (hα₁_hi : ODE.IsClassKInf α₁_hi)
    (hσ₁ : ODE.IsClassKInf σ₁) (hχ₁ : ODE.IsClassKInf χ₁) (hψ₁ : MemFxTExtinction M₁ ψ₁)
    (hα₂_lo : ODE.IsClassKInf α₂_lo) (hα₂_hi : ODE.IsClassKInf α₂_hi)
    (hσ₂ : ODE.IsClassKInf σ₂) (hχ₂ : ODE.IsClassKInf χ₂) (hψ₂ : MemFxTExtinction M₂ ψ₂)
    (hγ₁₂_cont : ContinuousOn γ₁₂ (Ici 0)) (hγ₁₂_mono : MonotoneOn γ₁₂ (Ici 0))
    (hγ₁₂_zero : γ₁₂ 0 = 0)
    (hγ₂₁_cont : ContinuousOn γ₂₁ (Ici 0)) (hγ₂₁_mono : MonotoneOn γ₂₁ (Ici 0))
    (hγ₂₁_zero : γ₂₁ 0 = 0)
    (hV₁_bounds : ∀ x₁, α₁_lo ‖x₁‖ ≤ V₁ x₁ ∧ V₁ x₁ ≤ α₁_hi ‖x₁‖)
    (hV₂_bounds : ∀ x₂, α₂_lo ‖x₂‖ ≤ V₂ x₂ ∧ V₂ x₂ ≤ α₂_hi ‖x₂‖)
    (hdiss₁ : ∀ x₁ x₂ u₁,
      V₁ (g₁ x₁ x₂ u₁) - V₁ x₁ ≤
        max (-min (ψ₁ (V₁ x₁)) (V₁ x₁)) (γ₁₂ (V₂ x₂) - V₁ x₁) + χ₁ ‖u₁‖)
    (hdiss₂ : ∀ x₂ x₁ u₂,
      V₂ (g₂ x₂ x₁ u₂) - V₂ x₂ ≤
        max (-min (ψ₂ (V₂ x₂)) (V₂ x₂)) (γ₂₁ (V₁ x₁) - V₂ x₂) + χ₂ ‖u₂‖)
    {B₁₂ B₂₁ : ℝ}
    (hb₁₂_bdd : ∀ s, 0 ≤ s → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s ≤ B₁₂)
    (hb₂₁_bdd : ∀ s, 0 ≤ s → scaledGain σ₂ hσ₂ γ₂₁ σ₁ s ≤ B₂₁)
    {ε₁₂ ε₂₁ : ℝ} (hε₁₂ : 0 < ε₁₂) (hε₂₁ : 0 < ε₂₁)
    (hb₁₂_dead : ∀ s, 0 ≤ s → s ≤ ε₁₂ → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s = 0)
    (hb₂₁_dead : ∀ s, 0 ≤ s → s ≤ ε₂₁ → scaledGain σ₂ hσ₂ γ₂₁ σ₁ s = 0)
    (hb₁₂_lt : ∀ s, 0 < s → scaledGain σ₁ hσ₁ γ₁₂ σ₂ s < s)
    (hb₂₁_lt : ∀ s, 0 < s → scaledGain σ₂ hσ₂ γ₂₁ σ₁ s < s) :
    IsFxTISS (interconnectedMap g₁ g₂) ({0} : Set (WithLp 2 (X₁ × X₂))) :=
  isFxTISS_of_isFxTISSLyapunov
    (compositeLyapunov_isFxTISSLyapunov hV₁_cont hV₂_cont hα₁_lo hα₁_hi hσ₁ hχ₁ hψ₁
      hα₂_lo hα₂_hi hσ₂ hχ₂ hψ₂ hγ₁₂_cont hγ₁₂_mono hγ₁₂_zero hγ₂₁_cont hγ₂₁_mono hγ₂₁_zero
      hV₁_bounds hV₂_bounds hdiss₁ hdiss₂ hb₁₂_bdd hb₂₁_bdd hε₁₂ hε₂₁ hb₁₂_dead hb₂₁_dead
      hb₁₂_lt hb₂₁_lt)

end Papers.arxiv_2610_00657
