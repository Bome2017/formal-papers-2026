module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2602_16172.WaveExistence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.Basic

/-!
# Lyapunov Functional, Barbalat Convergence, and Traveling Wave Existence (Theorem 3.1)

Formalizes Section 3.2 Step 4 and Theorem 3.1 (`ll. 723–732` and `ll. 871–946`) of
Ran Zhang, Shunchang Su, and Xue Ren, *Traveling waves for SIR model on two-dimensional lattice*
(`arXiv:2602.16172v1`):

- **Volterra kernel (`volterraG`)**: `g(x) = x - 1 - ln x` on `(0, ∞)`, with `volterraG_nonneg`,
  `volterraG_eq_zero_iff`, strict monotonicity away from `1`, and `hasDerivAt_volterraG`.
- **Lyapunov functional `lyapunovL` and dissipation identity (`ll. 873–945`)**:
  `L(ξ) = W(ξ) + d₁ S* (V_{sin θ}(S)(ξ) + V_{cos θ}(S)(ξ)) +`
  `d₂ I* (V_{sin θ}(I)(ξ) + V_{cos θ}(I)(ξ))` and `lyapunovDissipation`, satisfying
  `hasDerivAt_lyapunovL`.
- **Positive floor bounds and Barbalat convergence (`tendsto_atTop_endemic_of_lyapunov`)**:
  Harnack differential inequality `S'(η) ≥ -K_S S(η)` with `S(-∞) = S₀` gives `s_floor ≤ S(ξ)` on
  `ℝ`; together with `waveProfile_deriv_I_div_bdd`, this bounds `lyapunovV`, gives `i_floor ≤ I(ξ)`
  on `[0, ∞)`, uniform continuity of `lyapunovDissipation` on `[0, ∞)`, and convergence
  `(S(ξ), I(ξ)) → (S*, I*)` as `ξ → +∞`.
- **Theorem 3.1 (`exists_travelingWave_of_critWaveSpeed_lt`, `ll. 723–732`)**: for `1 < ℜ₀`,
  `θ ∈ ℝ`, and `c > critWaveSpeed P θ`, there exists a traveling wave `(S, I)` connecting
  `(S₀, 0)` at `-∞` to `(S*, I*)` at `+∞` with `0 < S(ξ) < S₀` and
  `0 < I(ξ) < (β S₀ - μ₂) / (α μ₂)` everywhere on `ℝ`.

## Main declarations

- `volterraG`, `volterraG_nonneg`, `volterraG_pos_of_ne_one`, `volterraG_eq_zero_iff`,
  `hasDerivAt_volterraG`.
- `lyapunovW`, `lyapunovV`, `lyapunovL`, `lyapunovDissipation`, `lyapunovDissipation_nonneg`,
  `hasDerivAt_lyapunovL`, `waveProfile_S_pos_floor`, `tendsto_atTop_endemic_of_lyapunov`,
  `exists_travelingWave_of_critWaveSpeed_lt`.

## Formalization Notes

- Section 3.2 Step 4 (`ll. 906, 910, 932–939, 942–944`): line 906 prints
  `Λ = β S* I* / (1 + α I*) - μ₁ S*` in place of `+ μ₁ S*`, and lines 910 and 942 omit the
  resulting nonnegative susceptible dissipation term `-μ₁ (S(ξ) - S*)^2 / S(ξ)` in `dL/dξ`;
  lines 932–939 and 943–944 also omit the positive constant prefactors `d₁ S*` and `d₂ I*` in
  front of the eight directional shift Volterra terms. `lyapunovDissipation` includes both
  `P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ` and the corrected `P.d₁ * P.sStar` and `P.d₂ * P.iStar`
  prefactors so `hasDerivAt_lyapunovL` holds as an exact identity.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Papers.arxiv_2602_16172

/-! ### 1. Volterra Lyapunov function `g(x) = x - 1 - ln x` -/

/-- Volterra Lyapunov kernel `g(x) = x - 1 - ln x` on `(0, ∞)`. -/
noncomputable def volterraG (x : ℝ) : ℝ :=
  x - 1 - Real.log x

lemma volterraG_def : volterraG = fun x ↦ x - 1 - Real.log x := rfl

@[simp, grind =]
lemma volterraG_apply (x : ℝ) : volterraG x = x - 1 - Real.log x := rfl

lemma volterraG_one : volterraG 1 = 0 := by simp [volterraG_apply]

/-- Nonnegativity of the Volterra function `g(x) ≥ 0` for all `x > 0`. -/
theorem volterraG_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ volterraG x := by
  rw [volterraG_apply]; linarith [Real.log_le_sub_one_of_pos hx]

/-- Strict positivity `g(x) > 0` for `x > 0` with `x ≠ 1`. -/
theorem volterraG_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : 0 < volterraG x := by
  rw [volterraG_apply]
  have hlog_ne : Real.log x ≠ 0 := fun h0 ↦
    hne ((Real.log_eq_zero.mp h0).resolve_left hx.ne' |>.resolve_right (by linarith))
  have hexp := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at hexp
  linarith

/-- Characterization of the unique root of the Volterra function on `(0, ∞)`:
`g(x) = 0 ↔ x = 1`. -/
theorem volterraG_eq_zero_iff {x : ℝ} (hx : 0 < x) : volterraG x = 0 ↔ x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ volterraG_one⟩
  by_contra hne
  exact (volterraG_pos_of_ne_one hx hne).ne' h0

/-- Pointwise derivative `g'(x) = 1 - 1 / x` for `x > 0`. -/
theorem hasDerivAt_volterraG {x : ℝ} (hx : 0 < x) : HasDerivAt volterraG (1 - 1 / x) x := by
  rw [volterraG_def, one_div]
  exact ((hasDerivAt_id x).sub_const (1 : ℝ)).sub (Real.hasDerivAt_log hx.ne')

private lemma continuousOn_volterraG_Ioi : ContinuousOn volterraG (Set.Ioi (0 : ℝ)) :=
  fun _ hx ↦ (hasDerivAt_volterraG hx).continuousAt.continuousWithinAt

private lemma strictAntiOn_volterraG_Ioc : StrictAntiOn volterraG (Set.Ioc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_volterraG_Ioi.mono Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_volterraG hx.1).deriv, sub_neg, one_lt_div hx.1]
  exact hx.2

private lemma strictMonoOn_volterraG_Ici : StrictMonoOn volterraG (Set.Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_volterraG_Ioi.mono (Set.Ici_subset_Ioi.mpr zero_lt_one)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [(hasDerivAt_volterraG hx_pos).deriv, sub_pos, div_lt_one hx_pos]
  exact hx

private lemma tendsto_one_of_tendsto_volterraG {f : ℝ → ℝ}
    (hf_pos : ∀ᶠ ξ in atTop, 0 < f ξ)
    (hlim : Tendsto (fun ξ ↦ volterraG (f ξ)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  set δ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  set η := min (volterraG (1 - δ)) (volterraG (1 + δ))
  have hη_pos : 0 < η := lt_min
    (volterraG_pos_of_ne_one h1m_pos (by linarith)) (volterraG_pos_of_ne_one h1p_pos (by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hf_pos
  obtain ⟨N₂, hN₂⟩ := hlim η hη_pos
  refine ⟨max N₁ N₂, fun ξ hξ ↦ ?_⟩
  have hpos : 0 < f ξ := hN₁ ξ ((le_max_left _ _).trans hξ)
  have hval : volterraG (f ξ) < η := by
    have hd := hN₂ ξ ((le_max_right _ _).trans hξ)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (volterraG_nonneg hpos)] at hd
  have hlow : 1 - δ < f ξ := by
    by_contra hle; push Not at hle
    have hge := strictAntiOn_volterraG_Ioc.antitoneOn ⟨hpos, hle.trans (by linarith)⟩
      ⟨h1m_pos, by linarith⟩ hle
    linarith [min_le_left (volterraG (1 - δ)) (volterraG (1 + δ))]
  have hhigh : f ξ < 1 + δ := by
    by_contra hge; push Not at hge
    have hge' := strictMonoOn_volterraG_Ici.monotoneOn
      (by simp only [Set.mem_Ici]; linarith)
      (by simp only [Set.mem_Ici]; linarith) hge
    linarith [min_le_right (volterraG (1 - δ)) (volterraG (1 + δ))]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left ε (1 / 2)], by linarith [min_le_left ε (1 / 2)]⟩

/-! ### 2. Lyapunov functional `lyapunovL` and exact dissipation identity -/

/-- Instantaneous Volterra energy `W(ξ) = c S* g(S(ξ)/S*) + c I* g(I(ξ)/I*)`. -/
noncomputable def lyapunovW (P : SIRWaveParams) (c : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  c * P.sStar * volterraG (S ξ / P.sStar) + c * P.iStar * volterraG (I ξ / P.iStar)

lemma lyapunovW_def (P : SIRWaveParams) (c : ℝ) (S I : ℝ → ℝ) :
    lyapunovW P c S I = fun ξ ↦
      c * P.sStar * volterraG (S ξ / P.sStar) + c * P.iStar * volterraG (I ξ / P.iStar) := rfl

@[simp, grind =]
lemma lyapunovW_apply (P : SIRWaveParams) (c : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) :
    lyapunovW P c S I ξ =
      c * P.sStar * volterraG (S ξ / P.sStar) + c * P.iStar * volterraG (I ξ / P.iStar) := rfl

/-- Directional Volterra delay integral
`V_h(f)(ξ) = ∫_0^h g(f(ξ - τ)/s*) dτ - ∫_{-h}^0 g(f(ξ - τ)/s*) dτ`. -/
noncomputable def lyapunovV (f : ℝ → ℝ) (sStar h ξ : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..h, volterraG (f (ξ - τ) / sStar)) -
    (∫ τ in (-h)..(0 : ℝ), volterraG (f (ξ - τ) / sStar))

lemma lyapunovV_def (f : ℝ → ℝ) (sStar h : ℝ) :
    lyapunovV f sStar h = fun ξ ↦
      (∫ τ in (0 : ℝ)..h, volterraG (f (ξ - τ) / sStar)) -
        (∫ τ in (-h)..(0 : ℝ), volterraG (f (ξ - τ) / sStar)) := rfl

@[simp, grind =]
lemma lyapunovV_apply (f : ℝ → ℝ) (sStar h ξ : ℝ) :
    lyapunovV f sStar h ξ =
      (∫ τ in (0 : ℝ)..h, volterraG (f (ξ - τ) / sStar)) -
        (∫ τ in (-h)..(0 : ℝ), volterraG (f (ξ - τ) / sStar)) := rfl

/-- Total Lyapunov functional `L(ξ) = W(ξ) + d₁ S* (V_{sin θ}(S)(ξ) + V_{cos θ}(S)(ξ)) +
d₂ I* (V_{sin θ}(I)(ξ) + V_{cos θ}(I)(ξ))` along a wave profile `(S, I)`. -/
noncomputable def lyapunovL (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  lyapunovW P c S I ξ +
    P.d₁ * P.sStar *
      (lyapunovV S P.sStar (Real.sin θ) ξ + lyapunovV S P.sStar (Real.cos θ) ξ) +
    P.d₂ * P.iStar *
      (lyapunovV I P.iStar (Real.sin θ) ξ + lyapunovV I P.iStar (Real.cos θ) ξ)

lemma lyapunovL_def (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) :
    lyapunovL P θ c S I = fun ξ ↦
      lyapunovW P c S I ξ +
        P.d₁ * P.sStar *
          (lyapunovV S P.sStar (Real.sin θ) ξ + lyapunovV S P.sStar (Real.cos θ) ξ) +
        P.d₂ * P.iStar *
          (lyapunovV I P.iStar (Real.sin θ) ξ + lyapunovV I P.iStar (Real.cos θ) ξ) := rfl

@[simp, grind =]
lemma lyapunovL_apply (P : SIRWaveParams) (θ c : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) :
    lyapunovL P θ c S I ξ =
      lyapunovW P c S I ξ +
        P.d₁ * P.sStar *
          (lyapunovV S P.sStar (Real.sin θ) ξ + lyapunovV S P.sStar (Real.cos θ) ξ) +
        P.d₂ * P.iStar *
          (lyapunovV I P.iStar (Real.sin θ) ξ + lyapunovV I P.iStar (Real.cos θ) ξ) := rfl

/-- Nonnegative Lyapunov dissipation rate `-dL/dξ` along a positive wave profile `(S, I)` in the
supercritical regime `1 < ℜ₀`. -/
noncomputable def lyapunovDissipation (P : SIRWaveParams) (θ : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ +
    sirIncidence P P.sStar P.iStar *
      (volterraG (P.sStar / S ξ) +
        volterraG (S ξ * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * I ξ))) +
        volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) +
    P.α * P.β * P.sStar * (I ξ - P.iStar) ^ 2 /
      ((1 + P.α * I ξ) * (1 + P.α * P.iStar) ^ 2) +
    P.d₁ * P.sStar *
      (volterraG (S (ξ - Real.sin θ) / S ξ) + volterraG (S (ξ + Real.sin θ) / S ξ) +
        volterraG (S (ξ - Real.cos θ) / S ξ) + volterraG (S (ξ + Real.cos θ) / S ξ)) +
    P.d₂ * P.iStar *
      (volterraG (I (ξ - Real.sin θ) / I ξ) + volterraG (I (ξ + Real.sin θ) / I ξ) +
        volterraG (I (ξ - Real.cos θ) / I ξ) + volterraG (I (ξ + Real.cos θ) / I ξ))

lemma lyapunovDissipation_def (P : SIRWaveParams) (θ : ℝ) (S I : ℝ → ℝ) :
    lyapunovDissipation P θ S I = fun ξ ↦
      P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ +
        sirIncidence P P.sStar P.iStar *
          (volterraG (P.sStar / S ξ) +
            volterraG (S ξ * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * I ξ))) +
            volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) +
        P.α * P.β * P.sStar * (I ξ - P.iStar) ^ 2 /
          ((1 + P.α * I ξ) * (1 + P.α * P.iStar) ^ 2) +
        P.d₁ * P.sStar *
          (volterraG (S (ξ - Real.sin θ) / S ξ) + volterraG (S (ξ + Real.sin θ) / S ξ) +
            volterraG (S (ξ - Real.cos θ) / S ξ) + volterraG (S (ξ + Real.cos θ) / S ξ)) +
        P.d₂ * P.iStar *
          (volterraG (I (ξ - Real.sin θ) / I ξ) + volterraG (I (ξ + Real.sin θ) / I ξ) +
            volterraG (I (ξ - Real.cos θ) / I ξ) + volterraG (I (ξ + Real.cos θ) / I ξ)) := rfl

@[simp, grind =]
lemma lyapunovDissipation_apply (P : SIRWaveParams) (θ : ℝ) (S I : ℝ → ℝ) (ξ : ℝ) :
    lyapunovDissipation P θ S I ξ =
      P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ +
        sirIncidence P P.sStar P.iStar *
          (volterraG (P.sStar / S ξ) +
            volterraG (S ξ * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * I ξ))) +
            volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) +
        P.α * P.β * P.sStar * (I ξ - P.iStar) ^ 2 /
          ((1 + P.α * I ξ) * (1 + P.α * P.iStar) ^ 2) +
        P.d₁ * P.sStar *
          (volterraG (S (ξ - Real.sin θ) / S ξ) + volterraG (S (ξ + Real.sin θ) / S ξ) +
            volterraG (S (ξ - Real.cos θ) / S ξ) + volterraG (S (ξ + Real.cos θ) / S ξ)) +
        P.d₂ * P.iStar *
          (volterraG (I (ξ - Real.sin θ) / I ξ) + volterraG (I (ξ + Real.sin θ) / I ξ) +
            volterraG (I (ξ - Real.cos θ) / I ξ) + volterraG (I (ξ + Real.cos θ) / I ξ)) := rfl

private lemma lyapunovDissipation_ge_reaction_volterra {P : SIRWaveParams}
    (hR : 1 < P.basicReprodNum) (θ : ℝ) {S I : ℝ → ℝ}
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (ξ : ℝ) :
    sirIncidence P P.sStar P.iStar *
        (volterraG (P.sStar / S ξ) +
          volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) ≤
      lyapunovDissipation P θ S I ξ := by
  have hsStar := P.sStar_pos hR
  have hiStar := P.iStar_pos hR
  have hinc := sirIncidence_pos P hsStar hiStar
  rw [lyapunovDissipation_apply]
  have ht1 : 0 ≤ P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ :=
    div_nonneg (mul_nonneg P.hμ₁.le (sq_nonneg _)) (hS_pos ξ).le
  have ht2 := volterraG_nonneg (div_pos (mul_pos (hS_pos ξ) (P.one_add_α_mul_pos hiStar.le))
    (mul_pos hsStar (P.one_add_α_mul_pos (hI_pos ξ).le)))
  have ht3 : 0 ≤ P.α * P.β * P.sStar * (I ξ - P.iStar) ^ 2 /
      ((1 + P.α * I ξ) * (1 + P.α * P.iStar) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg P.hα.le P.hβ.le) hsStar.le) (sq_nonneg _))
      (mul_nonneg (P.one_add_α_mul_pos (hI_pos ξ).le).le (sq_nonneg _))
  have ht4 : 0 ≤ P.d₁ * P.sStar *
      (volterraG (S (ξ - Real.sin θ) / S ξ) + volterraG (S (ξ + Real.sin θ) / S ξ) +
        volterraG (S (ξ - Real.cos θ) / S ξ) + volterraG (S (ξ + Real.cos θ) / S ξ)) := by
    refine mul_nonneg (mul_nonneg P.hd₁.le hsStar.le)
      (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
    all_goals exact volterraG_nonneg (div_pos (hS_pos _) (hS_pos ξ))
  have ht5 : 0 ≤ P.d₂ * P.iStar *
      (volterraG (I (ξ - Real.sin θ) / I ξ) + volterraG (I (ξ + Real.sin θ) / I ξ) +
        volterraG (I (ξ - Real.cos θ) / I ξ) + volterraG (I (ξ + Real.cos θ) / I ξ)) := by
    refine mul_nonneg (mul_nonneg P.hd₂.le hiStar.le)
      (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
    all_goals exact volterraG_nonneg (div_pos (hI_pos _) (hI_pos ξ))
  nlinarith

/-- Nonnegativity of `lyapunovDissipation` for any positive profile `(S, I)` when `1 < ℜ₀`. -/
theorem lyapunovDissipation_nonneg {P : SIRWaveParams} (hR : 1 < P.basicReprodNum)
    (θ : ℝ) {S I : ℝ → ℝ} (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ)
    (ξ : ℝ) :
    0 ≤ lyapunovDissipation P θ S I ξ := by
  have hsStar := P.sStar_pos hR
  have hiStar := P.iStar_pos hR
  have hinc := sirIncidence_pos P hsStar hiStar
  have hv1 := volterraG_nonneg (div_pos hsStar (hS_pos ξ))
  have hv2 := volterraG_nonneg
    (div_pos (P.one_add_α_mul_pos (hI_pos ξ).le) (P.one_add_α_mul_pos hiStar.le))
  have hge := lyapunovDissipation_ge_reaction_volterra hR θ hS_pos hI_pos ξ
  nlinarith

private lemma lyapunovV_eq_sub_integrals (f : ℝ → ℝ) (sStar h ξ : ℝ) :
    lyapunovV f sStar h ξ =
      (∫ u in (ξ - h)..ξ, volterraG (f u / sStar)) -
        (∫ u in ξ..(ξ + h), volterraG (f u / sStar)) := by
  rw [lyapunovV_apply]
  have h1 : (∫ τ in (0 : ℝ)..h, volterraG (f (ξ - τ) / sStar)) =
      ∫ u in (ξ - h)..ξ, volterraG (f u / sStar) := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := h) (fun u ↦ volterraG (f u / sStar)) ξ
  have h2 : (∫ τ in (-h)..(0 : ℝ), volterraG (f (ξ - τ) / sStar)) =
      ∫ u in ξ..(ξ + h), volterraG (f u / sStar) := by
    simpa only [sub_zero, sub_neg_eq_add] using intervalIntegral.integral_comp_sub_left
      (a := -h) (b := (0 : ℝ)) (fun u ↦ volterraG (f u / sStar)) ξ
  rw [h1, h2]

private lemma integral_sub_integral_eq {g : ℝ → ℝ} (hg : Continuous g) (a b c : ℝ) :
    (∫ u in b..c, g u) = (∫ u in a..c, g u) - (∫ u in a..b, g u) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) a b) (hg.intervalIntegrable (μ := volume) b c)
  linarith

private lemma hasDerivAt_lyapunovV {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ ξ : ℝ, 0 < f ξ) {sStar : ℝ} (hs_pos : 0 < sStar) (h ξ : ℝ) :
    HasDerivAt (lyapunovV f sStar h)
      (2 * volterraG (f ξ / sStar) - volterraG (f (ξ - h) / sStar) -
        volterraG (f (ξ + h) / sStar)) ξ := by
  let φ : ℝ → ℝ := fun u ↦ volterraG (f u / sStar)
  have hφ_cont : Continuous φ :=
    continuousOn_volterraG_Ioi.comp_continuous (hf_cont.div_const sStar)
      fun u ↦ div_pos (hf_pos u) hs_pos
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, φ u
  have hF : ∀ x : ℝ, HasDerivAt F (φ x) x := fun x ↦
    (hφ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have heq : lyapunovV f sStar h = fun x ↦ 2 * F x - F (x - h) - F (x + h) := by
    ext x
    rw [lyapunovV_eq_sub_integrals,
      integral_sub_integral_eq hφ_cont 0 (x - h) x, integral_sub_integral_eq hφ_cont 0 x (x + h)]
    dsimp only [F]; ring
  rw [heq]
  have hd1 : HasDerivAt (fun x ↦ 2 * F x) (2 * φ ξ) ξ := (hF ξ).const_mul 2
  have hd2 : HasDerivAt (fun x ↦ F (x - h)) (φ (ξ - h)) ξ := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hF (ξ - h)).comp ξ ((hasDerivAt_id ξ).sub_const h)
  have hd3 : HasDerivAt (fun x ↦ F (x + h)) (φ (ξ + h)) ξ := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hF (ξ + h)).comp ξ ((hasDerivAt_id ξ).add_const h)
  exact (hd1.sub hd2).sub hd3

private lemma volterraG_shift_identity {x y sStar : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : 0 < sStar) :
    (1 - sStar / x) * (y - x) + sStar * (volterraG (x / sStar) - volterraG (y / sStar)) =
      -sStar * volterraG (y / x) := by
  simp only [volterraG_apply]
  rw [Real.log_div hx.ne' hs.ne', Real.log_div hy.ne' hs.ne', Real.log_div hy.ne' hx.ne']
  field_simp [hx.ne', hs.ne']
  ring

private lemma reaction_lyapunov_identity {P : SIRWaveParams} (hR : 1 < P.basicReprodNum)
    {s i : ℝ} (hs : 0 < s) (hi : 0 < i) :
    (1 - P.sStar / s) * (P.Λ - sirIncidence P s i - P.μ₁ * s) +
      (1 - P.iStar / i) * (sirIncidence P s i - P.μ₂ * i) =
      -(P.μ₁ * (s - P.sStar) ^ 2 / s +
        sirIncidence P P.sStar P.iStar *
          (volterraG (P.sStar / s) +
            volterraG (s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i))) +
            volterraG ((1 + P.α * i) / (1 + P.α * P.iStar))) +
        P.α * P.β * P.sStar * (i - P.iStar) ^ 2 /
          ((1 + P.α * i) * (1 + P.α * P.iStar) ^ 2)) := by
  have hsStar := P.sStar_pos hR
  have hiStar := P.iStar_pos hR
  have hden := P.one_add_α_mul_pos hi.le
  have hdenStar := P.one_add_α_mul_pos hiStar.le
  have hlog_sum :
      Real.log (P.sStar / s) +
        Real.log (s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i))) +
        Real.log ((1 + P.α * i) / (1 + P.α * P.iStar)) = 0 := by
    have hprod : (P.sStar / s) *
        (s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i))) *
        ((1 + P.α * i) / (1 + P.α * P.iStar)) = 1 := by
      field_simp [hs.ne', hsStar.ne', hden.ne', hdenStar.ne']
    rw [← Real.log_mul (div_pos hsStar hs).ne'
          (div_pos (mul_pos hs hdenStar) (mul_pos hsStar hden)).ne',
        ← Real.log_mul (mul_pos (div_pos hsStar hs)
          (div_pos (mul_pos hs hdenStar) (mul_pos hsStar hden))).ne'
          (div_pos hden hdenStar).ne',
        hprod, Real.log_one]
  have hv_sum :
      volterraG (P.sStar / s) +
        volterraG (s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i))) +
        volterraG ((1 + P.α * i) / (1 + P.α * P.iStar)) =
      P.sStar / s + s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i)) +
        (1 + P.α * i) / (1 + P.α * P.iStar) - 3 := by
    simp only [volterraG_apply]
    linarith [hlog_sum]
  rw [hv_sum, P.Λ_eq_sirIncidence_add_μ₁_mul_sStar hR]
  have hinc_eq := P.sirIncidence_sStar_iStar hR
  simp only [sirIncidence_apply] at hinc_eq ⊢
  have hμ₂_eq : P.μ₂ = P.β * P.sStar / (1 + P.α * P.iStar) := by
    apply mul_right_cancel₀ hiStar.ne'
    linarith [show P.β * P.sStar / (1 + P.α * P.iStar) * P.iStar =
      P.β * P.sStar * P.iStar / (1 + P.α * P.iStar) by ring]
  rw [hμ₂_eq]
  let D := s * i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar) ^ 2
  have hD_pos : 0 < D := by positivity
  apply mul_right_cancel₀ hD_pos.ne'
  dsimp only [D]
  have ha_s : (1 - P.sStar / s) * s = s - P.sStar := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']
  have ha_i : (1 - P.iStar / i) * i = i - P.iStar := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hi.ne']
  have hb1 : (P.β * P.sStar * P.iStar / (1 + P.α * P.iStar)) * (1 + P.α * P.iStar) =
      P.β * P.sStar * P.iStar := div_mul_cancel₀ _ hdenStar.ne'
  have hb2 : (P.β * s * i / (1 + P.α * i)) * (1 + P.α * i) = P.β * s * i :=
    div_mul_cancel₀ _ hden.ne'
  have hb3 : (P.β * P.sStar / (1 + P.α * P.iStar)) * (1 + P.α * P.iStar) = P.β * P.sStar :=
    div_mul_cancel₀ _ hdenStar.ne'
  have hc1 : (P.μ₁ * (s - P.sStar) ^ 2 / s) * s = P.μ₁ * (s - P.sStar) ^ 2 :=
    div_mul_cancel₀ _ hs.ne'
  have hc2 : (P.sStar / s) * s = P.sStar := div_mul_cancel₀ _ hs.ne'
  have hc3 : (s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i))) * (P.sStar * (1 + P.α * i)) =
      s * (1 + P.α * P.iStar) := div_mul_cancel₀ _ (mul_pos hsStar hden).ne'
  have hc4 : ((1 + P.α * i) / (1 + P.α * P.iStar)) * (1 + P.α * P.iStar) = 1 + P.α * i :=
    div_mul_cancel₀ _ hdenStar.ne'
  have hc5 : (P.α * P.β * P.sStar * (i - P.iStar) ^ 2 /
      ((1 + P.α * i) * (1 + P.α * P.iStar) ^ 2)) *
      ((1 + P.α * i) * (1 + P.α * P.iStar) ^ 2) = P.α * P.β * P.sStar * (i - P.iStar) ^ 2 :=
    div_mul_cancel₀ _ (mul_pos hden (sq_pos_of_pos hdenStar)).ne'
  linear_combination
    ((P.β * P.sStar * P.iStar / (1 + P.α * P.iStar) + P.μ₁ * P.sStar -
      P.β * s * i / (1 + P.α * i) - P.μ₁ * s) *
      (i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar) ^ 2)) * ha_s +
    ((s - P.sStar) * i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar)) * hb1 -
    ((s - P.sStar) * i * P.sStar * P.iStar * (1 + P.α * P.iStar) ^ 2) * hb2 +
    ((P.β * s * i / (1 + P.α * i) - (P.β * P.sStar / (1 + P.α * P.iStar)) * i) *
      (s * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar) ^ 2)) * ha_i +
    ((i - P.iStar) * s * P.sStar * P.iStar * (1 + P.α * P.iStar) ^ 2) * hb2 -
    ((i - P.iStar) * s * i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar)) * hb3 +
    (i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar) ^ 2) * hc1 +
    ((P.sStar / s + s * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * i)) +
      (1 + P.α * i) / (1 + P.α * P.iStar) - 3) *
      (s * i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar))) * hb1 +
    (P.β * P.sStar * P.iStar *
      (i * P.sStar * P.iStar * (1 + P.α * i) * (1 + P.α * P.iStar))) * hc2 +
    (P.β * P.sStar * P.iStar * (s * i * P.iStar * (1 + P.α * P.iStar))) * hc3 +
    (P.β * P.sStar * P.iStar * (s * i * P.sStar * P.iStar * (1 + P.α * i))) * hc4 +
    (s * i * P.sStar * P.iStar) * hc5

/-- **Section 3.2 Step 4 (`ll. 873–945`)**: Exact derivative identity
`dL(ξ)/dξ = -lyapunovDissipation(ξ)` along a positive wave profile solution `(S, I)` when
`1 < ℜ₀`. -/
theorem hasDerivAt_lyapunovL {P : SIRWaveParams} (hR : 1 < P.basicReprodNum)
    {θ c : ℝ} {S I : ℝ → ℝ} (hsol : IsWaveProfileSolution P θ c S I)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (ξ : ℝ) :
    HasDerivAt (lyapunovL P θ c S I) (-lyapunovDissipation P θ S I ξ) ξ := by
  have hsStar := P.sStar_pos hR
  have hiStar := P.iStar_pos hR
  have hdS : HasDerivAt (fun η ↦ c * P.sStar * volterraG (S η / P.sStar))
      ((1 - P.sStar / S ξ) *
        (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ)) ξ := by
    have h1 := ((hasDerivAt_volterraG (div_pos (hS_pos ξ) hsStar)).comp ξ
      ((hsol.1 ξ).hasDerivAt.div_const P.sStar)).const_mul (c * P.sStar)
    have heq_d : c * P.sStar * ((1 - 1 / (S ξ / P.sStar)) * (deriv S ξ / P.sStar)) =
        (1 - P.sStar / S ξ) *
          (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) := by
      rw [← hsol.2.2.1 ξ]
      field_simp [(hS_pos ξ).ne', hsStar.ne']
    exact heq_d ▸ h1
  have hdI : HasDerivAt (fun η ↦ c * P.iStar * volterraG (I η / P.iStar))
      ((1 - P.iStar / I ξ) *
        (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ)) ξ := by
    have h1 := ((hasDerivAt_volterraG (div_pos (hI_pos ξ) hiStar)).comp ξ
      ((hsol.2.1 ξ).hasDerivAt.div_const P.iStar)).const_mul (c * P.iStar)
    have heq_d : c * P.iStar * ((1 - 1 / (I ξ / P.iStar)) * (deriv I ξ / P.iStar)) =
        (1 - P.iStar / I ξ) *
          (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ) := by
      rw [← hsol.2.2.2 ξ]
      field_simp [(hI_pos ξ).ne', hiStar.ne']
    exact heq_d ▸ h1
  have hdVS := ((hasDerivAt_lyapunovV hsol.continuous_S hS_pos hsStar (Real.sin θ) ξ).add
    (hasDerivAt_lyapunovV hsol.continuous_S hS_pos hsStar (Real.cos θ) ξ)).const_mul
      (P.d₁ * P.sStar)
  have hdVI := ((hasDerivAt_lyapunovV hsol.continuous_I hI_pos hiStar (Real.sin θ) ξ).add
    (hasDerivAt_lyapunovV hsol.continuous_I hI_pos hiStar (Real.cos θ) ξ)).const_mul
      (P.d₂ * P.iStar)
  rw [lyapunovL_def, lyapunovW_def]
  have hshiftS :
      (1 - P.sStar / S ξ) * (P.d₁ * waveShiftOp θ S ξ) +
        P.d₁ * P.sStar *
          ((2 * volterraG (S ξ / P.sStar) - volterraG (S (ξ - Real.sin θ) / P.sStar) -
            volterraG (S (ξ + Real.sin θ) / P.sStar)) +
           (2 * volterraG (S ξ / P.sStar) - volterraG (S (ξ - Real.cos θ) / P.sStar) -
            volterraG (S (ξ + Real.cos θ) / P.sStar))) =
      -(P.d₁ * P.sStar *
        (volterraG (S (ξ - Real.sin θ) / S ξ) + volterraG (S (ξ + Real.sin θ) / S ξ) +
          volterraG (S (ξ - Real.cos θ) / S ξ) + volterraG (S (ξ + Real.cos θ) / S ξ))) := by
    have h1 := volterraG_shift_identity (hS_pos ξ) (hS_pos (ξ - Real.sin θ)) hsStar
    have h2 := volterraG_shift_identity (hS_pos ξ) (hS_pos (ξ + Real.sin θ)) hsStar
    have h3 := volterraG_shift_identity (hS_pos ξ) (hS_pos (ξ - Real.cos θ)) hsStar
    have h4 := volterraG_shift_identity (hS_pos ξ) (hS_pos (ξ + Real.cos θ)) hsStar
    rw [waveShiftOp_apply]
    linear_combination P.d₁ * (h1 + h2 + h3 + h4)
  have hshiftI :
      (1 - P.iStar / I ξ) * (P.d₂ * waveShiftOp θ I ξ) +
        P.d₂ * P.iStar *
          ((2 * volterraG (I ξ / P.iStar) - volterraG (I (ξ - Real.sin θ) / P.iStar) -
            volterraG (I (ξ + Real.sin θ) / P.iStar)) +
           (2 * volterraG (I ξ / P.iStar) - volterraG (I (ξ - Real.cos θ) / P.iStar) -
            volterraG (I (ξ + Real.cos θ) / P.iStar))) =
      -(P.d₂ * P.iStar *
        (volterraG (I (ξ - Real.sin θ) / I ξ) + volterraG (I (ξ + Real.sin θ) / I ξ) +
          volterraG (I (ξ - Real.cos θ) / I ξ) + volterraG (I (ξ + Real.cos θ) / I ξ))) := by
    have h1 := volterraG_shift_identity (hI_pos ξ) (hI_pos (ξ - Real.sin θ)) hiStar
    have h2 := volterraG_shift_identity (hI_pos ξ) (hI_pos (ξ + Real.sin θ)) hiStar
    have h3 := volterraG_shift_identity (hI_pos ξ) (hI_pos (ξ - Real.cos θ)) hiStar
    have h4 := volterraG_shift_identity (hI_pos ξ) (hI_pos (ξ + Real.cos θ)) hiStar
    rw [waveShiftOp_apply]
    linear_combination P.d₂ * (h1 + h2 + h3 + h4)
  have hreact := reaction_lyapunov_identity hR (hS_pos ξ) (hI_pos ξ)
  have heq_tot :
      ((1 - P.sStar / S ξ) *
        (P.d₁ * waveShiftOp θ S ξ + P.Λ - sirIncidence P (S ξ) (I ξ) - P.μ₁ * S ξ) +
       (1 - P.iStar / I ξ) *
        (P.d₂ * waveShiftOp θ I ξ + sirIncidence P (S ξ) (I ξ) - P.μ₂ * I ξ)) +
      P.d₁ * P.sStar *
        ((2 * volterraG (S ξ / P.sStar) - volterraG (S (ξ - Real.sin θ) / P.sStar) -
          volterraG (S (ξ + Real.sin θ) / P.sStar)) +
         (2 * volterraG (S ξ / P.sStar) - volterraG (S (ξ - Real.cos θ) / P.sStar) -
          volterraG (S (ξ + Real.cos θ) / P.sStar))) +
      P.d₂ * P.iStar *
        ((2 * volterraG (I ξ / P.iStar) - volterraG (I (ξ - Real.sin θ) / P.iStar) -
          volterraG (I (ξ + Real.sin θ) / P.iStar)) +
         (2 * volterraG (I ξ / P.iStar) - volterraG (I (ξ - Real.cos θ) / P.iStar) -
          volterraG (I (ξ + Real.cos θ) / P.iStar))) =
      -lyapunovDissipation P θ S I ξ := by
    rw [lyapunovDissipation_apply]
    linear_combination hreact + hshiftS + hshiftI
  exact heq_tot ▸ ((hdS.add hdI).add hdVS).add hdVI

/-! ### 3. Global positive floor on `S`, boundedness of `lyapunovL`, and Barbalat convergence -/

private lemma sirIncidence_le_div_mul_S {P : SIRWaveParams} {s i : ℝ}
    (hs : 0 ≤ s) (hi : 0 ≤ i) :
    sirIncidence P s i ≤ (P.β / P.α) * s := by
  rw [sirIncidence_apply]
  have hden : 0 < 1 + P.α * i := P.one_add_α_mul_pos hi
  have hαi : P.α * i ≤ 1 + P.α * i := by linarith
  have hmul : P.β * s * i * P.α ≤ P.β * s * (1 + P.α * i) := by
    have h1 := mul_le_mul_of_nonneg_left hαi (mul_nonneg P.hβ.le hs)
    linarith
  rw [div_le_iff₀ hden]
  calc P.β * s * i
    _ = (P.β * s * i * P.α) / P.α := by field_simp [P.hα.ne']
    _ ≤ (P.β * s * (1 + P.α * i)) / P.α := div_le_div_of_nonneg_right hmul P.hα.le
    _ = (P.β / P.α) * s * (1 + P.α * i) := by ring

private lemma waveProfile_deriv_S_ge_neg_mul {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (η : ℝ) :
    -((4 * P.d₁ + P.β / P.α + P.μ₁) / c) * S η ≤ deriv S η := by
  have heq := hsol.2.2.1 η
  have hshift : -4 * S η ≤ waveShiftOp θ S η := by
    rw [waveShiftOp_apply]
    linarith [hS_pos (η + Real.sin θ), hS_pos (η - Real.sin θ),
      hS_pos (η + Real.cos θ), hS_pos (η - Real.cos θ)]
  have hinc := sirIncidence_le_div_mul_S (P := P) (hS_pos η).le (hI_pos η).le
  have hd₁ := P.hd₁; have hΛ := P.hΛ
  have h1 : -(4 * P.d₁ + P.β / P.α + P.μ₁) * S η ≤ c * deriv S η := by nlinarith
  have h2 : -((4 * P.d₁ + P.β / P.α + P.μ₁) / c) * S η =
      (-(4 * P.d₁ + P.β / P.α + P.μ₁) * S η) / c := by ring
  rw [h2, div_le_iff₀ hc]
  linarith

private lemma waveProfile_S_harnack_unit {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hI_pos : ∀ ξ : ℝ, 0 < I ξ)
    {ξ u : ℝ} (hξu : ξ ≤ u) (huξ : u ≤ ξ + 1) :
    Real.exp (-((4 * P.d₁ + P.β / P.α + P.μ₁) / c)) * S ξ ≤ S u := by
  let K : ℝ := (4 * P.d₁ + P.β / P.α + P.μ₁) / c
  have hK_pos : 0 < K := by
    have hd₁ := P.hd₁; have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁; positivity
  let G : ℝ → ℝ := fun η ↦ Real.exp (K * η) * S η
  have hG_diff : Differentiable ℝ G :=
    ((differentiable_id.const_mul K).exp).mul hsol.1
  have hG_mono : Monotone G := by
    refine monotone_of_deriv_nonneg hG_diff fun η ↦ ?_
    have hd : HasDerivAt G (Real.exp (K * η) * (K * S η + deriv S η)) η := by
      have h1 := ((hasDerivAt_id η).const_mul K).exp.mul (hsol.1 η).hasDerivAt
      have heq_d : Real.exp (K * id η) * (K * 1) * S η + Real.exp (K * id η) * deriv S η =
          Real.exp (K * η) * (K * S η + deriv S η) := by simp only [id_eq]; ring
      exact heq_d ▸ h1
    rw [hd.deriv]
    exact mul_nonneg (Real.exp_pos _).le
      (by linarith [waveProfile_deriv_S_ge_neg_mul hsol hc hS_pos hI_pos η])
  have hle := hG_mono hξu
  dsimp only [G] at hle
  have hexp_le : Real.exp (K * u) ≤ Real.exp (K * ξ + K) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hmul : Real.exp (K * ξ) * S ξ ≤ Real.exp (K * ξ) * Real.exp K * S u := by
    calc Real.exp (K * ξ) * S ξ
      _ ≤ Real.exp (K * u) * S u := hle
      _ ≤ Real.exp (K * ξ + K) * S u :=
          mul_le_mul_of_nonneg_right hexp_le (hS_pos u).le
      _ = Real.exp (K * ξ) * Real.exp K * S u := by rw [Real.exp_add]
  have hstep : S ξ ≤ Real.exp K * S u := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (K * ξ))
    linarith
  calc Real.exp (-K) * S ξ
    _ ≤ Real.exp (-K) * (Real.exp K * S u) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-K)).le
    _ = (Real.exp (-K) * Real.exp K) * S u := by ring
    _ = S u := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma waveProfile_S_frequently_gt_crit {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hS_lt : ∀ ξ : ℝ, S ξ < P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (B : ℝ) :
    ∃ ξ ≥ B, min (P.s0 / 2) (P.Λ / (2 * (P.β / P.α + P.μ₁))) < S ξ := by
  let sCrit := min (P.s0 / 2) (P.Λ / (2 * (P.β / P.α + P.μ₁)))
  by_contra hnone
  push Not at hnone
  have hdenom_pos : 0 < P.β / P.α + P.μ₁ := by
    have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁; positivity
  have hderiv_lb : ∀ ξ ≥ B + 1,
      P.d₁ * waveShiftOp θ S ξ + P.Λ / 2 ≤ c * deriv S ξ := by
    intro ξ hξ
    have hSξ : S ξ ≤ P.Λ / (2 * (P.β / P.α + P.μ₁)) :=
      (hnone ξ (by linarith)).trans (min_le_right _ _)
    have hinc := sirIncidence_le_div_mul_S (P := P) (hS_pos ξ).le (hI_pos ξ).le
    have hprod : (P.β / P.α + P.μ₁) * S ξ ≤ P.Λ / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P.β / P.α + P.μ₁))] at hSξ
      linarith
    have heq := hsol.2.2.1 ξ
    linarith
  have hS_den : ∀ ξ, 1 + P.α * I ξ ≠ 0 := fun ξ ↦ (P.one_add_α_mul_pos (hI_pos ξ).le).ne'
  have hdS_cont : Continuous (deriv S) := hsol.continuous_deriv_S hc.ne' hS_den
  let a := B + 1
  have hshift_int : ∀ T ≥ a, ∀ h ∈ Set.Icc (-1 : ℝ) 1,
      -2 * P.s0 ≤ ∫ ξ in a..T, (S (ξ + h) - S ξ) := by
    intro T hT h hh
    have hcont_h : Continuous (fun ξ ↦ S (ξ + h)) :=
      hsol.continuous_S.comp (continuous_id.add continuous_const)
    have hsub_eq : (∫ ξ in a..T, (S (ξ + h) - S ξ)) =
        (∫ u in T..(T + h), S u) - (∫ u in a..(a + h), S u) := by
      rw [intervalIntegral.integral_sub (hcont_h.intervalIntegrable a T)
            (hsol.continuous_S.intervalIntegrable a T),
          intervalIntegral.integral_comp_add_right]
      have hA1 := integral_sub_integral_eq hsol.continuous_S a (a + h) (T + h)
      have hA2 := integral_sub_integral_eq hsol.continuous_S a T (T + h)
      linarith
    rw [hsub_eq]
    have hbdd_int : ∀ x : ℝ, |∫ u in x..(x + h), S u| ≤ P.s0 := fun x ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := P.s0) (a := x) (b := x + h)
        fun u _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (hS_pos u)]; exact (hS_lt u).le
      rw [Real.norm_eq_abs, add_sub_cancel_left] at h1
      exact h1.trans (mul_le_of_le_one_right P.s0_pos.le (abs_le.mpr ⟨hh.1, hh.2⟩))
    have h1 := (abs_le.mp (hbdd_int T)).1
    have h2 := (abs_le.mp (hbdd_int a)).2
    linarith
  have hmain_int : ∀ T ≥ a, (P.Λ / 2) * (T - a) - 8 * P.d₁ * P.s0 ≤ c * P.s0 := by
    intro T hT
    have h1 : ∫ ξ in a..T, (P.d₁ * waveShiftOp θ S ξ + P.Λ / 2) ≤
        ∫ ξ in a..T, c * deriv S ξ :=
      intervalIntegral.integral_mono_on hT
        (((continuous_const.mul (continuous_waveShiftOp θ hsol.continuous_S)).add
          continuous_const).intervalIntegrable a T)
        ((continuous_const.mul hdS_cont).intervalIntegrable a T) fun ξ hξ ↦ hderiv_lb ξ hξ.1
    have h2 : ∫ ξ in a..T, c * deriv S ξ = c * (S T - S a) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun ξ _ ↦ (hsol.1 ξ).hasDerivAt) (hdS_cont.intervalIntegrable a T)]
    have h3 : ∫ ξ in a..T, (P.d₁ * waveShiftOp θ S ξ + P.Λ / 2) =
        P.d₁ * (∫ ξ in a..T, waveShiftOp θ S ξ) + (P.Λ / 2) * (T - a) := by
      have hci_sh : IntervalIntegrable (fun ξ ↦ P.d₁ * waveShiftOp θ S ξ) volume a T :=
        (continuous_const.mul (continuous_waveShiftOp θ hsol.continuous_S)).intervalIntegrable a T
      rw [intervalIntegral.integral_add hci_sh (continuous_const.intervalIntegrable a T),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
          mul_comm (T - a)]
    have h4 : -8 * P.s0 ≤ ∫ ξ in a..T, waveShiftOp θ S ξ := by
      have hdecomp : waveShiftOp θ S = fun ξ ↦
          (S (ξ + Real.sin θ) - S ξ) + (S (ξ - Real.sin θ) - S ξ) +
          (S (ξ + Real.cos θ) - S ξ) + (S (ξ - Real.cos θ) - S ξ) := by
        ext ξ; rw [waveShiftOp_apply]; ring
      rw [hdecomp]
      have hci : ∀ h : ℝ, IntervalIntegrable (fun ξ ↦ S (ξ + h) - S ξ) volume a T := fun h ↦
        ((hsol.continuous_S.comp (continuous_id.add continuous_const)).sub
          hsol.continuous_S).intervalIntegrable a T
      have hci_sub : ∀ h : ℝ, IntervalIntegrable (fun ξ ↦ S (ξ - h) - S ξ) volume a T := fun h ↦ by
        simpa only [sub_eq_add_neg] using hci (-h)
      rw [intervalIntegral.integral_add ((hci _).add (hci_sub _) |>.add (hci _)) (hci_sub _),
          intervalIntegral.integral_add ((hci _).add (hci_sub _)) (hci _),
          intervalIntegral.integral_add (hci _) (hci_sub _)]
      have hs_sub : ∀ h ∈ Set.Icc (-1 : ℝ) 1, -2 * P.s0 ≤ ∫ ξ in a..T, (S (ξ - h) - S ξ) :=
        fun h hh ↦ by
          simpa only [sub_eq_add_neg] using
            hshift_int T hT (-h) ⟨neg_le_neg hh.2, by linarith [hh.1]⟩
      have hs1 := hshift_int T hT (Real.sin θ) ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
      have hs2 := hs_sub (Real.sin θ) ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
      have hc1 := hshift_int T hT (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hc2 := hs_sub (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      linarith
    have h5 : c * (S T - S a) ≤ c * P.s0 :=
      mul_le_mul_of_nonneg_left (by linarith [hS_lt T, hS_pos a]) hc.le
    have h6 : P.d₁ * (-8 * P.s0) ≤ P.d₁ * (∫ ξ in a..T, waveShiftOp θ S ξ) :=
      mul_le_mul_of_nonneg_left h4 P.hd₁.le
    linarith
  let T := a + 2 * (c * P.s0 + 8 * P.d₁ * P.s0 + 1) / P.Λ
  have hT_ge : a ≤ T := by
    dsimp only [T]
    have hnum : 0 ≤ 2 * (c * P.s0 + 8 * P.d₁ * P.s0 + 1) / P.Λ :=
      div_nonneg (by nlinarith [P.hd₁, P.s0_pos]) P.hΛ.le
    linarith
  have hcontra := hmain_int T hT_ge
  have hcalc : (P.Λ / 2) * (T - a) = c * P.s0 + 8 * P.d₁ * P.s0 + 1 := by
    dsimp only [T]; field_simp [P.hΛ.ne']; ring
  linarith

/-- Global positive lower bound `∃ s_floor > 0, ∀ ξ : ℝ, s_floor ≤ S ξ` for any positive
wave profile solution `(S, I)` with `c > 0`, `S < S₀`, and `S(-∞) = S₀`. -/
theorem waveProfile_S_pos_floor {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hS_lt : ∀ ξ : ℝ, S ξ < P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ)
    (hbot : Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0))) :
    ∃ s_floor > 0, ∀ ξ : ℝ, s_floor ≤ S ξ := by
  let K : ℝ := (4 * P.d₁ + P.β / P.α + P.μ₁) / c
  let sCrit := min (P.s0 / 2) (P.Λ / (2 * (P.β / P.α + P.μ₁)))
  have hsCrit_pos : 0 < sCrit := by
    have hs₀ := P.s0_pos; have hΛ := P.hΛ; have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁
    positivity
  let s_floor := Real.exp (-K) * sCrit
  have hs_floor_pos : 0 < s_floor := mul_pos (Real.exp_pos _) hsCrit_pos
  have hs_floor_le_crit : s_floor ≤ sCrit := by
    have hK_pos : 0 < K := by
      have hd₁ := P.hd₁; have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁; positivity
    exact mul_le_of_le_one_left hsCrit_pos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hS_bot : Tendsto S atBot (𝓝 P.s0) := (continuous_fst.tendsto _).comp hbot
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hS_bot.eventually (Ici_mem_nhds (half_lt_self P.s0_pos)))
  refine ⟨s_floor, hs_floor_pos, fun ξ₀ ↦ ?_⟩
  by_cases hξ₀ : ξ₀ ≤ A
  · exact hs_floor_le_crit.trans ((min_le_left _ _).trans (hA ξ₀ hξ₀))
  · push Not at hξ₀
    obtain ⟨T, hT_ge, hST⟩ :=
      waveProfile_S_frequently_gt_crit hsol hc hS_pos hS_lt hI_pos (ξ₀ + 1)
    have hright_floor : ∀ u ∈ Set.Icc T (T + 1), s_floor ≤ S u := fun u hu ↦
      (mul_le_mul_of_nonneg_left hST.le (Real.exp_pos _).le).trans
        (waveProfile_S_harnack_unit hsol hc hS_pos hI_pos hu.1 hu.2)
    obtain ⟨ξ_star, hξ_star_mem, hξ_star_min⟩ :=
      (isCompact_Icc (a := A) (b := T + 1)).exists_isMinOn
        (Set.nonempty_Icc.mpr (by linarith)) hsol.continuous_S.continuousOn
    have hle_ξ₀ : S ξ_star ≤ S ξ₀ := hξ_star_min ⟨hξ₀.le, by linarith⟩
    suffices hs_floor_star : s_floor ≤ S ξ_star from hs_floor_star.trans hle_ξ₀
    by_cases hA_eq : ξ_star = A
    · rw [hA_eq]; exact hs_floor_le_crit.trans ((min_le_left _ _).trans (hA A le_rfl))
    by_cases hT_mem : T ≤ ξ_star
    · exact hright_floor ξ_star ⟨hT_mem, hξ_star_mem.2⟩
    push Not at hT_mem
    have hA_lt : A < ξ_star := lt_of_le_of_ne hξ_star_mem.1 (Ne.symm hA_eq)
    by_cases hcrit_lt : sCrit < S ξ_star
    · exact hs_floor_le_crit.trans hcrit_lt.le
    push Not at hcrit_lt; exfalso
    have hloc : IsLocalMin S ξ_star :=
      Filter.eventually_of_mem (Ioo_mem_nhds hA_lt (hT_mem.trans (by linarith)))
        fun y hy ↦ hξ_star_min ⟨hy.1.le, hy.2.le⟩
    have hderiv0 : deriv S ξ_star = 0 := hloc.deriv_eq_zero
    have hge_all : ∀ y ∈ Set.Icc (A - 1) (T + 1), S ξ_star ≤ S y := fun y hy ↦ by
      by_cases hyA : y ≤ A
      · exact hcrit_lt.trans ((min_le_left _ _).trans (hA y hyA))
      · push Not at hyA; exact hξ_star_min ⟨hyA.le, hy.2⟩
    have hshift : 0 ≤ waveShiftOp θ S ξ_star := by
      rw [waveShiftOp_apply]
      have h1 := hge_all (ξ_star + Real.sin θ)
        ⟨by linarith [Real.neg_one_le_sin θ], by linarith [Real.sin_le_one θ]⟩
      have h2 := hge_all (ξ_star - Real.sin θ)
        ⟨by linarith [Real.sin_le_one θ], by linarith [Real.neg_one_le_sin θ]⟩
      have h3 := hge_all (ξ_star + Real.cos θ)
        ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
      have h4 := hge_all (ξ_star - Real.cos θ)
        ⟨by linarith [Real.cos_le_one θ], by linarith [Real.neg_one_le_cos θ]⟩
      linarith
    have hinc := sirIncidence_le_div_mul_S (P := P) (hS_pos ξ_star).le (hI_pos ξ_star).le
    have hdenom_pos : 0 < P.β / P.α + P.μ₁ := by
      have hβ := P.hβ; have hα := P.hα; have hμ₁ := P.hμ₁; positivity
    have hprod : (P.β / P.α + P.μ₁) * S ξ_star ≤ P.Λ / 2 := by
      have hle := hcrit_lt.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P.β / P.α + P.μ₁))] at hle; linarith
    have heq := hsol.2.2.1 ξ_star; rw [hderiv0, mul_zero] at heq
    have hd₁ := P.hd₁; have hΛ := P.hΛ; linarith [mul_nonneg hd₁.le hshift]

private lemma lyapunovV_S_bdd {P : SIRWaveParams} (hR : 1 < P.basicReprodNum)
    {S : ℝ → ℝ} {s_floor : ℝ} (hs_floor : 0 < s_floor)
    (hS_lo : ∀ ξ : ℝ, s_floor ≤ S ξ) (hS_hi : ∀ ξ : ℝ, S ξ ≤ P.s0) :
    ∃ M_VS > 0, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ ξ : ℝ, |lyapunovV S P.sStar h ξ| ≤ M_VS := by
  have hsStar := P.sStar_pos hR
  have ha_pos : 0 < s_floor / P.sStar := div_pos hs_floor hsStar
  have hab : s_floor / P.sStar ≤ P.s0 / P.sStar :=
    div_le_div_of_nonneg_right ((hS_lo 0).trans (hS_hi 0)) hsStar.le
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := s_floor / P.sStar) (b := P.s0 / P.sStar)).exists_bound_of_continuousOn
      (continuousOn_volterraG_Ioi.mono (Set.Icc_subset_Ioi_iff hab |>.mpr ha_pos))
  refine ⟨2 * max M₀ 1, by positivity, fun h hh ξ ↦ ?_⟩
  have hpt : ∀ τ : ℝ, ‖volterraG (S (ξ - τ) / P.sStar)‖ ≤ max M₀ 1 := fun τ ↦
    (hM₀ (S (ξ - τ) / P.sStar)
      ⟨div_le_div_of_nonneg_right (hS_lo _) hsStar.le,
       div_le_div_of_nonneg_right (hS_hi _) hsStar.le⟩).trans (le_max_left _ _)
  have hint : ∀ a b : ℝ, |∫ τ in a..b, volterraG (S (ξ - τ) / P.sStar)| ≤ max M₀ 1 * |b - a| :=
    fun a b ↦ by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₀ 1) (a := a) (b := b)
          fun τ _ ↦ hpt τ
  have hm1 : max M₀ 1 * |h| ≤ max M₀ 1 :=
    mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨hh.1, hh.2⟩)
  have h1 : |∫ τ in (0 : ℝ)..h, volterraG (S (ξ - τ) / P.sStar)| ≤ max M₀ 1 := by
    have h0 := hint 0 h; rw [sub_zero] at h0; exact h0.trans hm1
  have h2 : |∫ τ in (-h)..(0 : ℝ), volterraG (S (ξ - τ) / P.sStar)| ≤ max M₀ 1 := by
    have h0 := hint (-h) 0; rw [zero_sub, neg_neg] at h0; exact h0.trans hm1
  rw [lyapunovV_apply]; exact (abs_sub _ _).trans (by linarith)

private lemma lyapunovV_I_bdd {P : SIRWaveParams} (hR : 1 < P.basicReprodNum)
    {θ c : ℝ} {S I : ℝ → ℝ} (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hS_lt : ∀ ξ : ℝ, S ξ < P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (hI_lt : ∀ ξ : ℝ, I ξ < (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)) :
    ∃ M_VI > 0, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ ξ : ℝ, |lyapunovV I P.iStar h ξ| ≤ M_VI := by
  have hiStar := P.iStar_pos hR
  let I₀ := (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)
  have hI₀_pos : 0 < I₀ := (hI_pos 0).trans (hI_lt 0)
  obtain ⟨M_deriv, hM_deriv, hderiv⟩ :=
    waveProfile_deriv_I_div_bdd hsol hc (fun ξ ↦ (hS_pos ξ).le) (fun ξ ↦ (hS_lt ξ).le) hI_pos
  let gLog : ℝ → ℝ := fun t ↦ Real.log (I t)
  have hgLog_deriv : ∀ t : ℝ, HasDerivAt gLog (deriv I t / I t) t := fun t ↦ by
    have h1 : HasDerivAt gLog ((I t)⁻¹ * deriv I t) t :=
      (Real.hasDerivAt_log (hI_pos t).ne').comp t (hsol.2.1 t).hasDerivAt
    rwa [inv_mul_eq_div] at h1
  have hgLog_lip : ∀ x y : ℝ, |Real.log (I x) - Real.log (I y)| ≤ M_deriv * |x - y| := by
    intro x y
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hgLog_deriv t).hasDerivWithinAt)
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hderiv t)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  let M_pt := I₀ / P.iStar + M_deriv
  refine ⟨2 * M_pt, by positivity, fun h hh ξ ↦ ?_⟩
  have hcomp : Continuous (fun τ ↦ volterraG (I (ξ - τ) / P.iStar)) :=
    continuousOn_volterraG_Ioi.comp_continuous
      ((hsol.continuous_I.comp (continuous_const.sub continuous_id)).div_const P.iStar)
      fun τ ↦ div_pos (hI_pos _) hiStar
  have habs_h : |h| ≤ 1 := abs_le.mpr ⟨hh.1, hh.2⟩
  have hdiff_pt : ∀ τ : ℝ, |τ| ≤ 1 →
      |volterraG (I (ξ - τ) / P.iStar) - volterraG (I ξ / P.iStar)| ≤ M_pt := fun τ hτ ↦ by
    simp only [volterraG_apply]
    rw [Real.log_div (hI_pos _).ne' hiStar.ne', Real.log_div (hI_pos ξ).ne' hiStar.ne']
    have h1 : |(I (ξ - τ) - I ξ) / P.iStar| ≤ I₀ / P.iStar := by
      rw [abs_div, abs_of_pos hiStar]; refine div_le_div_of_nonneg_right ?_ hiStar.le
      rw [abs_le]
      exact ⟨by linarith [hI_pos (ξ - τ), hI_lt ξ], by linarith [hI_lt (ξ - τ), hI_pos ξ]⟩
    have h2 : |Real.log (I (ξ - τ)) - Real.log (I ξ)| ≤ M_deriv := by
      have hlip := hgLog_lip (ξ - τ) ξ; rw [sub_sub_cancel_left, abs_neg] at hlip
      exact hlip.trans (mul_le_of_le_one_right hM_deriv.le hτ)
    have hring : (I (ξ - τ) / P.iStar - 1 - (Real.log (I (ξ - τ)) - Real.log P.iStar)) -
        (I ξ / P.iStar - 1 - (Real.log (I ξ) - Real.log P.iStar)) =
        (I (ξ - τ) - I ξ) / P.iStar - (Real.log (I (ξ - τ)) - Real.log (I ξ)) := by ring
    rw [hring]; exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hint : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |∫ τ in a..b, (volterraG (I (ξ - τ) / P.iStar) - volterraG (I ξ / P.iStar))| ≤
        M_pt * |b - a| := fun a b ha hb ↦ by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := M_pt) (a := a) (b := b)
      fun τ hτ ↦ ?_
    rw [Real.norm_eq_abs]; refine hdiff_pt τ ?_
    rcases Set.mem_uIoc.mp hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
      rw [abs_le] at ha hb ⊢ <;> constructor <;> linarith
  have hm1 : M_pt * |h| ≤ M_pt := mul_le_of_le_one_right (by positivity) habs_h
  have h1 : |∫ τ in (0 : ℝ)..h,
      (volterraG (I (ξ - τ) / P.iStar) - volterraG (I ξ / P.iStar))| ≤ M_pt := by
    have h0 := hint 0 h (by simp) habs_h; rw [sub_zero] at h0; exact h0.trans hm1
  have h2 : |∫ τ in (-h)..(0 : ℝ),
      (volterraG (I (ξ - τ) / P.iStar) - volterraG (I ξ / P.iStar))| ≤ M_pt := by
    have h0 := hint (-h) 0 (by rwa [abs_neg]) (by simp)
    rw [zero_sub, neg_neg] at h0; exact h0.trans hm1
  have hc1 : (∫ τ in (0 : ℝ)..h, volterraG (I (ξ - τ) / P.iStar)) -
      h * volterraG (I ξ / P.iStar) =
      ∫ τ in (0 : ℝ)..h, (volterraG (I (ξ - τ) / P.iStar) - volterraG (I ξ / P.iStar)) := by
    rw [intervalIntegral.integral_sub (hcomp.intervalIntegrable 0 h)
      (continuous_const.intervalIntegrable 0 h), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  have hc2 : (∫ τ in (-h)..(0 : ℝ), volterraG (I (ξ - τ) / P.iStar)) -
      h * volterraG (I ξ / P.iStar) =
      ∫ τ in (-h)..(0 : ℝ), (volterraG (I (ξ - τ) / P.iStar) - volterraG (I ξ / P.iStar)) := by
    rw [intervalIntegral.integral_sub (hcomp.intervalIntegrable (-h) 0)
      (continuous_const.intervalIntegrable (-h) 0), intervalIntegral.integral_const,
      smul_eq_mul, zero_sub, neg_neg, mul_comm]
  rw [lyapunovV_apply]
  have hsplit : (∫ τ in (0 : ℝ)..h, volterraG (I (ξ - τ) / P.iStar)) -
      (∫ τ in (-h)..(0 : ℝ), volterraG (I (ξ - τ) / P.iStar)) =
      ((∫ τ in (0 : ℝ)..h, volterraG (I (ξ - τ) / P.iStar)) -
        h * volterraG (I ξ / P.iStar)) -
      ((∫ τ in (-h)..(0 : ℝ), volterraG (I (ξ - τ) / P.iStar)) -
        h * volterraG (I ξ / P.iStar)) := by ring
  rw [hsplit, hc1, hc2]; exact (abs_sub _ _).trans (by linarith)

private lemma uniformContinuousOn_inv_of_pos_floor {g : ℝ → ℝ} {s : Set ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hg_uc : UniformContinuousOn g s) (hg_floor : ∀ x ∈ s, δ ≤ g x) :
    UniformContinuousOn (fun x ↦ (g x)⁻¹) s := by
  rw [Metric.uniformContinuousOn_iff] at hg_uc ⊢; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := hg_uc (ε * δ ^ 2) (mul_pos hε (sq_pos_of_pos hδ))
  refine ⟨η, hη_pos, fun x hx y hy hxy ↦ ?_⟩
  have hgx : 0 < g x := hδ.trans_le (hg_floor x hx)
  have hgy : 0 < g y := hδ.trans_le (hg_floor y hy)
  rw [Real.dist_eq, inv_sub_inv hgx.ne' hgy.ne', abs_div,
    abs_of_pos (mul_pos hgx hgy), div_lt_iff₀ (mul_pos hgx hgy)]
  have hd := hη x hx y hy hxy; rw [Real.dist_eq, abs_sub_comm] at hd
  have hsq : δ ^ 2 ≤ g x * g y := by
    rw [sq]; exact mul_le_mul (hg_floor x hx) (hg_floor y hy) hδ.le hgx.le
  exact hd.trans_le (mul_le_mul_of_nonneg_left hsq hε.le)

private lemma uniformContinuousOn_mul_of_bdd {f g : ℝ → ℝ} {s : Set ℝ} (Mf Mg : ℝ)
    (hf_uc : UniformContinuousOn f s) (hg_uc : UniformContinuousOn g s)
    (hf_bdd : ∀ x ∈ s, |f x| ≤ Mf) (hg_bdd : ∀ x ∈ s, |g x| ≤ Mg) :
    UniformContinuousOn (fun x ↦ f x * g x) s := by
  rw [Metric.uniformContinuousOn_iff] at hf_uc hg_uc ⊢; intro ε hε
  let M := max (max Mf Mg) 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  obtain ⟨η₁, hη₁, h1⟩ := hf_uc (ε / (2 * M)) (div_pos hε (by positivity))
  obtain ⟨η₂, hη₂, h2⟩ := hg_uc (ε / (2 * M)) (div_pos hε (by positivity))
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun x hx y hy hxy ↦ ?_⟩
  have hd1 := h1 x hx y hy (hxy.trans_le (min_le_left _ _))
  have hd2 := h2 x hx y hy (hxy.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hring : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  rw [hring]
  have hgx : |g x| ≤ M := (hg_bdd x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hfy : |f y| ≤ M := (hf_bdd y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
  have ht1 : |(f x - f y) * g x| < ε / 2 := by
    rw [abs_mul]
    calc |f x - f y| * |g x| ≤ |f x - f y| * M := mul_le_mul_of_nonneg_left hgx (abs_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hd1 hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have ht2 : |f y * (g x - g y)| < ε / 2 := by
    rw [abs_mul]
    calc |f y| * |g x - g y| ≤ M * |g x - g y| := mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hd2 hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  linarith [abs_add_le ((f x - f y) * g x) (f y * (g x - g y))]

private lemma uniformContinuousOn_div_of_bdd {f g : ℝ → ℝ} {s : Set ℝ} {Mf δ : ℝ}
    (hδ : 0 < δ) (hf_uc : UniformContinuousOn f s) (hg_uc : UniformContinuousOn g s)
    (hf_bdd : ∀ x ∈ s, |f x| ≤ Mf) (hg_floor : ∀ x ∈ s, δ ≤ g x) :
    UniformContinuousOn (fun x ↦ f x / g x) s := by
  simpa only [div_eq_mul_inv] using
    uniformContinuousOn_mul_of_bdd Mf δ⁻¹ hf_uc
      (uniformContinuousOn_inv_of_pos_floor hδ hg_uc hg_floor) hf_bdd
      fun x hx ↦ by
        rw [abs_inv, abs_of_pos (hδ.trans_le (hg_floor x hx))]
        exact inv_anti₀ hδ (hg_floor x hx)

private lemma uniformContinuousOn_volterraG_comp {r : ℝ → ℝ} {s : Set ℝ} {δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) (hr_uc : UniformContinuousOn r s)
    (hr_mem : ∀ x ∈ s, δ ≤ r x ∧ r x ≤ R) :
    UniformContinuousOn (fun x ↦ volterraG (r x)) s :=
  ((isCompact_Icc (a := δ) (b := R)).uniformContinuousOn_of_continuous
    (continuousOn_volterraG_Ioi.mono (Set.Icc_subset_Ioi_iff hδR |>.mpr hδ))).comp
    hr_uc fun x hx ↦ hr_mem x hx

private lemma tendsto_zero_of_uniformContinuousOn_Ici_of_integral_bdd {D : ℝ → ℝ}
    (hD_nonneg : ∀ ξ : ℝ, 0 ≤ D ξ) (hD_cont : Continuous D)
    (hD_uc : UniformContinuousOn D (Set.Ici (0 : ℝ)))
    {C : ℝ} (hD_int : ∀ T ≥ (0 : ℝ), ∫ ξ in (0 : ℝ)..T, D ξ ≤ C) :
    Tendsto D atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hD_uc (ε / 2) (half_pos hε)
  let δ' := min (δ / 2) 1
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) zero_lt_one
  have hstep : ∀ ξ ≥ (0 : ℝ), ε ≤ D ξ → (ε / 2) * δ' ≤ ∫ u in ξ..(ξ + δ'), D u := by
    intro ξ hξ hDξ
    have hlow : ∀ u ∈ Set.Icc ξ (ξ + δ'), ε / 2 ≤ D u := fun u hu ↦ by
      have hdist : dist u ξ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2, min_le_left (δ / 2) 1]
      have hd := hδ u (hξ.trans hu.1) ξ hξ hdist; rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const (y := ε / 2)).intervalIntegrable (μ := volume) ξ (ξ + δ'))
      (hD_cont.intervalIntegrable (μ := volume) ξ (ξ + δ')) hlow
    rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] at h1
  by_contra hnot; push Not at hnot
  have hfreq : ∀ N : ℝ, ∃ ξ ≥ max N 0, ε ≤ D ξ := fun N ↦ by
    obtain ⟨ξ, hξ, hd⟩ := hnot (max N 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nonneg ξ)] at hd; exact ⟨ξ, hξ, hd⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ((ε / 2) * δ'))
  have hK_mul : C < (K : ℝ) * ((ε / 2) * δ') := (div_lt_iff₀ (by positivity)).mp hK
  have hex_seq : ∀ k : ℕ, ∃ ξ : ℝ, 0 ≤ ξ ∧
      ((k + 1 : ℕ) : ℝ) * ((ε / 2) * δ') ≤ ∫ u in (0 : ℝ)..(ξ + δ'), D u := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨ξ₀, hξ₀, hDξ₀⟩ := hfreq 0; have h0 : 0 ≤ ξ₀ := (le_max_right 0 0).trans hξ₀
      refine ⟨ξ₀, h0, ?_⟩
      have hadj := integral_sub_integral_eq hD_cont 0 ξ₀ (ξ₀ + δ')
      have hnonneg_init : 0 ≤ ∫ u in (0 : ℝ)..ξ₀, D u :=
        intervalIntegral.integral_nonneg h0 fun u _ ↦ hD_nonneg u
      have hs := hstep ξ₀ h0 hDξ₀; push_cast; linarith
    | succ k ih =>
      obtain ⟨ξk, hξk_nonneg, hξk_int⟩ := ih
      obtain ⟨ξnext, hξnext_ge, hDξnext⟩ := hfreq (ξk + δ')
      have hTk_le : ξk + δ' ≤ ξnext := (le_max_left _ _).trans hξnext_ge
      have hξnext_nonneg : 0 ≤ ξnext := by linarith
      refine ⟨ξnext, hξnext_nonneg, ?_⟩
      have hadj1 := integral_sub_integral_eq hD_cont 0 (ξk + δ') ξnext
      have hadj2 := integral_sub_integral_eq hD_cont 0 ξnext (ξnext + δ')
      have hnonneg_mid : 0 ≤ ∫ u in (ξk + δ')..ξnext, D u :=
        intervalIntegral.integral_nonneg hTk_le fun u _ ↦ hD_nonneg u
      have hs := hstep ξnext hξnext_nonneg hDξnext
      have hcast : (((k + 1 + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
  obtain ⟨ξK, hξK_nonneg, hξK_int⟩ := hex_seq K
  have hTK_nonneg : 0 ≤ ξK + δ' := by linarith
  have hle_C := hD_int (ξK + δ') hTK_nonneg
  have hK_le : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
  have hmul_le : (K : ℝ) * ((ε / 2) * δ') ≤ ((K + 1 : ℕ) : ℝ) * ((ε / 2) * δ') :=
    mul_le_mul_of_nonneg_right hK_le (by positivity)
  linarith

private lemma abs_waveShiftOp_le {f : ℝ → ℝ} {M : ℝ} (hf_pos : ∀ ξ : ℝ, 0 ≤ f ξ)
    (hf_le : ∀ ξ : ℝ, f ξ ≤ M) (θ t : ℝ) :
    |waveShiftOp θ f t| ≤ 8 * M := by
  rw [waveShiftOp_apply, abs_le]
  constructor <;> linarith [hf_pos (t + Real.sin θ), hf_le (t + Real.sin θ),
    hf_pos (t - Real.sin θ), hf_le (t - Real.sin θ),
    hf_pos (t + Real.cos θ), hf_le (t + Real.cos θ),
    hf_pos (t - Real.cos θ), hf_le (t - Real.cos θ), hf_pos t, hf_le t]

private lemma waveProfile_lipschitz {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hS_lt : ∀ ξ : ℝ, S ξ < P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (hI_lt : ∀ ξ : ℝ, I ξ < (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)) :
    (∃ L_S > 0, ∀ x y : ℝ, |S x - S y| ≤ L_S * |x - y|) ∧
      (∃ L_I > 0, ∀ x y : ℝ, |I x - I y| ≤ L_I * |x - y|) := by
  let I₀ := (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)
  have hI₀_pos : 0 < I₀ := (hI_pos 0).trans (hI_lt 0)
  have hinc_bdd : ∀ t : ℝ, 0 ≤ sirIncidence P (S t) (I t) ∧
      sirIncidence P (S t) (I t) ≤ P.β * P.s0 * I₀ := by
    intro t
    refine ⟨sirIncidence_nonneg P (hS_pos t).le (hI_pos t).le, ?_⟩
    rw [sirIncidence_apply]
    have hden_ge : 1 ≤ 1 + P.α * I t := by linarith [mul_nonneg P.hα.le (hI_pos t).le]
    have hβ := P.hβ; have hs₀ := P.s0_pos; have hs := hS_pos t; have hi := hI_pos t
    exact (div_le_self (by positivity) hden_ge).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hS_lt t).le hβ.le) (hI_lt t).le hi.le (by positivity))
  refine ⟨⟨(8 * P.d₁ * P.s0 + P.Λ + P.β * P.s0 * I₀ + P.μ₁ * P.s0 + 1) / c,
      by have hd₁ := P.hd₁; have hs₀ := P.s0_pos; have hΛ := P.hΛ;
         have hβ := P.hβ; have hμ₁ := P.hμ₁; positivity, fun x y ↦ ?_⟩,
    ⟨(8 * P.d₂ * I₀ + P.β * P.s0 * I₀ + P.μ₂ * I₀ + 1) / c,
      by have hd₂ := P.hd₂; have hβ := P.hβ; have hs₀ := P.s0_pos;
         have hμ₂ := P.hμ₂; positivity, fun x y ↦ ?_⟩⟩
  · simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hsol.1 t).differentiableWithinAt.hasDerivWithinAt)
      (fun t _ ↦ by
        rw [derivWithin_univ, Real.norm_eq_abs]
        have hderiv_eq : deriv S t =
            (P.d₁ * waveShiftOp θ S t + P.Λ - sirIncidence P (S t) (I t) - P.μ₁ * S t) / c := by
          apply (eq_div_iff hc.ne').mpr; linarith [hsol.2.2.1 t]
        rw [hderiv_eq, abs_div, abs_of_pos hc]
        refine div_le_div_of_nonneg_right ?_ hc.le
        have hsh_abs := abs_le.mp
          (abs_waveShiftOp_le (fun ξ ↦ (hS_pos ξ).le) (fun ξ ↦ (hS_lt ξ).le) θ t)
        obtain ⟨_, hinc_le⟩ := hinc_bdd t
        rw [abs_le]; have hd₁ := P.hd₁; have hΛ := P.hΛ; have hμ₁ := P.hμ₁
        constructor <;> nlinarith [hS_pos t, hS_lt t])
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hsol.2.1 t).differentiableWithinAt.hasDerivWithinAt)
      (fun t _ ↦ by
        rw [derivWithin_univ, Real.norm_eq_abs]
        have hderiv_eq : deriv I t =
            (P.d₂ * waveShiftOp θ I t + sirIncidence P (S t) (I t) - P.μ₂ * I t) / c := by
          apply (eq_div_iff hc.ne').mpr; linarith [hsol.2.2.2 t]
        rw [hderiv_eq, abs_div, abs_of_pos hc]
        refine div_le_div_of_nonneg_right ?_ hc.le
        have hsh_abs := abs_le.mp
          (abs_waveShiftOp_le (fun ξ ↦ (hI_pos ξ).le) (fun ξ ↦ (hI_lt ξ).le) θ t)
        obtain ⟨hinc_nn, hinc_le⟩ := hinc_bdd t
        rw [abs_le]; have hd₂ := P.hd₂; have hμ₂ := P.hμ₂
        constructor <;> nlinarith [hI_pos t, hI_lt t])
      convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma shift_uniformContinuousOn_of_lip {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) (h : ℝ) :
    UniformContinuousOn (fun ξ ↦ f (ξ + h)) (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  refine ⟨ε / L, div_pos hε hL, fun x _ y _ hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |f (x + h) - f (y + h)|
    _ ≤ L * |(x + h) - (y + h)| := hlip (x + h) (y + h)
    _ = L * |x - y| := by ring_nf
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hxy hL
    _ = ε := mul_div_cancel₀ _ hL.ne'

private lemma uniformContinuousOn_const' {c : ℝ} {s : Set ℝ} :
    UniformContinuousOn (fun _ : ℝ ↦ c) s :=
  uniformContinuous_const.uniformContinuousOn

private lemma uniformContinuousOn_add' {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) (hg : UniformContinuousOn g s) :
    UniformContinuousOn (fun x ↦ f x + g x) s := by
  rw [Metric.uniformContinuousOn_iff] at hf hg ⊢; intro ε hε
  obtain ⟨η₁, hη₁, h1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨η₂, hη₂, h2⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun x hx y hy hxy ↦ ?_⟩
  have hd1 := h1 x hx y hy (hxy.trans_le (min_le_left _ _))
  have hd2 := h2 x hx y hy (hxy.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hring : (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) := by ring
  rw [hring]; linarith [abs_add_le (f x - f y) (g x - g y)]

private lemma uniformContinuousOn_sub_const' {f : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) (c : ℝ) :
    UniformContinuousOn (fun x ↦ f x - c) s := by
  simpa only [sub_eq_add_neg] using uniformContinuousOn_add' hf uniformContinuousOn_const'

private lemma uniformContinuousOn_const_mul' (c : ℝ) {f : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) :
    UniformContinuousOn (fun x ↦ c * f x) s := by
  rw [Metric.uniformContinuousOn_iff] at hf ⊢; intro ε hε
  obtain ⟨η, hη, h1⟩ := hf (ε / (|c| + 1)) (div_pos hε (by positivity))
  refine ⟨η, hη, fun x hx y hy hxy ↦ ?_⟩
  have hd := h1 x hx y hy hxy
  rw [Real.dist_eq] at hd ⊢; rw [← mul_sub, abs_mul]
  calc |c| * |f x - f y|
    _ ≤ (|c| + 1) * |f x - f y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma uniformContinuousOn_mul_const' {f : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) (c : ℝ) :
    UniformContinuousOn (fun x ↦ f x * c) s := by
  simpa only [mul_comm] using uniformContinuousOn_const_mul' c hf

private lemma uniformContinuousOn_div_const' {f : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) (c : ℝ) :
    UniformContinuousOn (fun x ↦ f x / c) s := by
  simpa only [div_eq_mul_inv, mul_comm] using uniformContinuousOn_const_mul' c⁻¹ hf

private lemma uniformContinuousOn_sq_sub_div {f g : ℝ → ℝ} {s : Set ℝ} (c a M δ : ℝ)
    (hc : 0 ≤ c) (hδ : 0 < δ) (hf_uc : UniformContinuousOn f s)
    (hf_bdd : ∀ x ∈ s, |f x - a| ≤ M) (hg_uc : UniformContinuousOn g s)
    (hg_floor : ∀ x ∈ s, δ ≤ g x) :
    UniformContinuousOn (fun x ↦ c * (f x - a) ^ 2 / g x) s := by
  have hsub := uniformContinuousOn_sub_const' hf_uc a
  have hnum := uniformContinuousOn_const_mul' c
    (uniformContinuousOn_mul_of_bdd M M hsub hsub hf_bdd hf_bdd)
  have hring : (fun x ↦ c * (f x - a) ^ 2 / g x) =
      (fun x ↦ (c * ((f x - a) * (f x - a))) / g x) := by ext x; ring
  rw [hring]
  exact uniformContinuousOn_div_of_bdd hδ hnum hg_uc
    (fun x hx ↦ by
      rw [abs_mul, abs_of_nonneg hc, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (abs_nonneg _) (hf_bdd x hx)) hc)
    hg_floor

private lemma uniformContinuousOn_volterraG_shift_sum {f : ℝ → ℝ} {s : Set ℝ} (κ θ : ℝ)
    (hshift : ∀ h ∈ Set.Icc (-1 : ℝ) 1,
      UniformContinuousOn (fun ξ ↦ volterraG (f (ξ + h) / f ξ)) s) :
    UniformContinuousOn (fun ξ ↦ κ *
      (volterraG (f (ξ - Real.sin θ) / f ξ) + volterraG (f (ξ + Real.sin θ) / f ξ) +
        volterraG (f (ξ - Real.cos θ) / f ξ) + volterraG (f (ξ + Real.cos θ) / f ξ))) s := by
  have hs1 : UniformContinuousOn (fun ξ ↦ volterraG (f (ξ - Real.sin θ) / f ξ)) s := by
    simpa only [sub_eq_add_neg] using
      hshift (-Real.sin θ) ⟨neg_le_neg (Real.sin_le_one θ), by linarith [Real.neg_one_le_sin θ]⟩
  have hs2 : UniformContinuousOn (fun ξ ↦ volterraG (f (ξ - Real.cos θ) / f ξ)) s := by
    simpa only [sub_eq_add_neg] using
      hshift (-Real.cos θ) ⟨neg_le_neg (Real.cos_le_one θ), by linarith [Real.neg_one_le_cos θ]⟩
  exact uniformContinuousOn_const_mul' κ (uniformContinuousOn_add' (uniformContinuousOn_add'
    (uniformContinuousOn_add' hs1
      (hshift (Real.sin θ) ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩)) hs2)
    (hshift (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))

private lemma continuous_volterraG_div {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    Continuous (fun x ↦ volterraG (f x / g x)) :=
  continuousOn_volterraG_Ioi.comp_continuous
    (hf.div hg fun x ↦ (hg_pos x).ne') fun x ↦ div_pos (hf_pos x) (hg_pos x)

private lemma continuous_volterraG_shift_sum {f : ℝ → ℝ} (hf : Continuous f)
    (hf_pos : ∀ ξ, 0 < f ξ) (κ θ : ℝ) :
    Continuous (fun ξ ↦ κ *
      (volterraG (f (ξ - Real.sin θ) / f ξ) + volterraG (f (ξ + Real.sin θ) / f ξ) +
        volterraG (f (ξ - Real.cos θ) / f ξ) + volterraG (f (ξ + Real.cos θ) / f ξ))) := by
  have hvg : ∀ a : ℝ, Continuous (fun ξ ↦ volterraG (f (ξ + a) / f ξ)) := fun a ↦
    continuous_volterraG_div (hf.comp (continuous_id.add continuous_const)) hf
      (fun _ ↦ hf_pos _) hf_pos
  have hs1 : Continuous (fun ξ ↦ volterraG (f (ξ - Real.sin θ) / f ξ)) := by
    simpa only [sub_eq_add_neg] using hvg (-Real.sin θ)
  have hs2 : Continuous (fun ξ ↦ volterraG (f (ξ - Real.cos θ) / f ξ)) := by
    simpa only [sub_eq_add_neg] using hvg (-Real.cos θ)
  exact continuous_const.mul (((hs1.add (hvg (Real.sin θ))).add hs2).add (hvg (Real.cos θ)))

/-- **Section 3.2 Step 4 Barbalat convergence**: any bounded positive wave profile solution
`(S, I)` with `c > 0` and `(S(-∞), I(-∞)) = (S₀, 0)` converges to the endemic equilibrium
`(S*, I*)` as `ξ → +∞` whenever `1 < ℜ₀`. -/
theorem tendsto_atTop_endemic_of_lyapunov {P : SIRWaveParams} (hR : 1 < P.basicReprodNum)
    {θ c : ℝ} {S I : ℝ → ℝ} (hsol : IsWaveProfileSolution P θ c S I) (hc : 0 < c)
    (hS_pos : ∀ ξ : ℝ, 0 < S ξ) (hS_lt : ∀ ξ : ℝ, S ξ < P.s0)
    (hI_pos : ∀ ξ : ℝ, 0 < I ξ) (hI_lt : ∀ ξ : ℝ, I ξ < (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂))
    (hbot : Tendsto (fun ξ ↦ (S ξ, I ξ)) atBot (𝓝 (P.s0, 0))) :
    Tendsto (fun ξ ↦ (S ξ, I ξ)) atTop (𝓝 (P.sStar, P.iStar)) := by
  have hsStar := P.sStar_pos hR
  have hiStar := P.iStar_pos hR
  let I₀ := (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)
  have hI_lt' : ∀ ξ : ℝ, I ξ < I₀ := hI_lt
  have hI₀_pos : 0 < I₀ := (hI_pos 0).trans (hI_lt' 0)
  obtain ⟨s_floor, hs_floor, hS_floor⟩ :=
    waveProfile_S_pos_floor hsol hc hS_pos hS_lt hI_pos hbot
  obtain ⟨M_VS, _, hVS_bdd⟩ := lyapunovV_S_bdd hR hs_floor hS_floor (fun ξ ↦ (hS_lt ξ).le)
  obtain ⟨M_VI, _, hVI_bdd⟩ := lyapunovV_I_bdd hR hsol hc hS_pos hS_lt hI_pos hI_lt'
  let M_L := P.d₁ * P.sStar * (2 * M_VS) + P.d₂ * P.iStar * (2 * M_VI)
  have hL_ge : ∀ ξ : ℝ, lyapunovW P c S I ξ - M_L ≤ lyapunovL P θ c S I ξ := by
    intro ξ; rw [lyapunovL_apply]
    have h1 := abs_le.mp (hVS_bdd (Real.sin θ) ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩ ξ)
    have h2 := abs_le.mp (hVS_bdd (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ ξ)
    have h3 := abs_le.mp (hVI_bdd (Real.sin θ) ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩ ξ)
    have h4 := abs_le.mp (hVI_bdd (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ ξ)
    have hd₁ := P.hd₁; have hd₂ := P.hd₂
    have hS_part : -(P.d₁ * P.sStar * (2 * M_VS)) ≤ P.d₁ * P.sStar *
        (lyapunovV S P.sStar (Real.sin θ) ξ + lyapunovV S P.sStar (Real.cos θ) ξ) := by
      nlinarith [mul_nonneg hd₁.le hsStar.le]
    have hI_part : -(P.d₂ * P.iStar * (2 * M_VI)) ≤ P.d₂ * P.iStar *
        (lyapunovV I P.iStar (Real.sin θ) ξ + lyapunovV I P.iStar (Real.cos θ) ξ) := by
      nlinarith [mul_nonneg hd₂.le hiStar.le]
    dsimp only [M_L]; linarith
  have hW_nonneg : ∀ ξ : ℝ, 0 ≤ lyapunovW P c S I ξ := fun ξ ↦ add_nonneg
    (mul_nonneg (mul_nonneg hc.le hsStar.le) (volterraG_nonneg (div_pos (hS_pos ξ) hsStar)))
    (mul_nonneg (mul_nonneg hc.le hiStar.le) (volterraG_nonneg (div_pos (hI_pos ξ) hiStar)))
  have hL_anti : Antitone (lyapunovL P θ c S I) := antitone_of_deriv_nonpos
    (fun ξ ↦ (hasDerivAt_lyapunovL hR hsol hS_pos hI_pos ξ).differentiableAt) fun ξ ↦ by
      rw [(hasDerivAt_lyapunovL hR hsol hS_pos hI_pos ξ).deriv]
      linarith [lyapunovDissipation_nonneg hR θ hS_pos hI_pos ξ]
  have hL_le0 : ∀ ξ ≥ (0 : ℝ), lyapunovL P θ c S I ξ ≤ lyapunovL P θ c S I 0 :=
    fun _ hξ ↦ hL_anti hξ
  let B_I := max ((lyapunovL P θ c S I 0 + M_L) / (c * P.iStar)) 1
  have hI_Ici0_floor : ∀ ξ ≥ (0 : ℝ), P.iStar * Real.exp (-(B_I + 2)) ≤ I ξ := by
    intro ξ hξ
    have hv_le : volterraG (I ξ / P.iStar) ≤ B_I := by
      have h1 : c * P.iStar * volterraG (I ξ / P.iStar) ≤ lyapunovW P c S I ξ := by
        rw [lyapunovW_apply]
        linarith [mul_nonneg (mul_nonneg hc.le hsStar.le)
          (volterraG_nonneg (div_pos (hS_pos ξ) hsStar))]
      have h2 : volterraG (I ξ / P.iStar) * (c * P.iStar) ≤ lyapunovL P θ c S I 0 + M_L := by
        linarith [h1, hL_ge ξ, hL_le0 ξ hξ]
      exact ((le_div_iff₀ (mul_pos hc hiStar)).mpr h2).trans (le_max_left _ _)
    by_contra hlt; push Not at hlt
    have hdiv_lt : I ξ / P.iStar < Real.exp (-(B_I + 2)) := (div_lt_iff₀ hiStar).mpr (by linarith)
    have hlog_lt := (Real.log_lt_iff_lt_exp (div_pos (hI_pos ξ) hiStar)).mpr hdiv_lt
    rw [volterraG_apply] at hv_le; linarith [(div_pos (hI_pos ξ) hiStar).le]
  obtain ⟨i_neg_min, _, hi_neg_min⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num)) hsol.continuous_I.continuousOn
  let i_floor := min (P.iStar * Real.exp (-(B_I + 2))) (I i_neg_min)
  have hi_floor_pos : 0 < i_floor := lt_min (mul_pos hiStar (Real.exp_pos _)) (hI_pos i_neg_min)
  have hI_Ici_neg1_floor : ∀ η ≥ (-1 : ℝ), i_floor ≤ I η := fun η hη ↦ by
    by_cases hη0 : η ≤ 0
    · exact (min_le_right _ _).trans (hi_neg_min ⟨hη, hη0⟩)
    · push Not at hη0; exact (min_le_left _ _).trans (hI_Ici0_floor η hη0.le)
  obtain ⟨⟨L_S, hL_S, hS_lip⟩, ⟨L_I, hL_I, hI_lip⟩⟩ :=
    waveProfile_lipschitz hsol hc hS_pos hS_lt hI_pos hI_lt'
  have hS_shift_uc := shift_uniformContinuousOn_of_lip hL_S hS_lip
  have hI_shift_uc := shift_uniformContinuousOn_of_lip hL_I hI_lip
  have hS_uc : UniformContinuousOn S (Set.Ici 0) := by simpa using hS_shift_uc 0
  have hI_uc : UniformContinuousOn I (Set.Ici 0) := by simpa using hI_shift_uc 0
  have hD_uc : UniformContinuousOn (lyapunovDissipation P θ S I) (Set.Ici 0) := by
    rw [lyapunovDissipation_def]
    have hdenStar := P.one_add_α_mul_pos hiStar.le
    have hden_uc : UniformContinuousOn (fun ξ ↦ 1 + P.α * I ξ) (Set.Ici 0) :=
      uniformContinuousOn_add' uniformContinuousOn_const' (uniformContinuousOn_const_mul' P.α hI_uc)
    have hden_floor : ∀ ξ ∈ Set.Ici (0 : ℝ), 1 ≤ 1 + P.α * I ξ :=
      fun ξ _ ↦ by linarith [mul_nonneg P.hα.le (hI_pos ξ).le]
    have hden_top : ∀ ξ ∈ Set.Ici (0 : ℝ), 1 + P.α * I ξ ≤ 1 + P.α * I₀ :=
      fun ξ _ ↦ by linarith [mul_le_mul_of_nonneg_left (hI_lt' ξ).le P.hα.le]
    have hdenI₀_pos : 0 < 1 + P.α * I₀ := P.one_add_α_mul_pos hI₀_pos.le
    have huc_sqS := uniformContinuousOn_sq_sub_div P.μ₁ P.sStar (P.s0 + P.sStar) s_floor
      P.hμ₁.le hs_floor hS_uc
      (fun ξ _ ↦ by rw [abs_le]; constructor <;> linarith [hS_pos ξ, hS_lt ξ, hsStar])
      hS_uc (fun ξ _ ↦ hS_floor ξ)
    have huc_r1 : UniformContinuousOn (fun ξ ↦ volterraG (P.sStar / S ξ)) (Set.Ici 0) :=
      uniformContinuousOn_volterraG_comp (div_pos hsStar P.s0_pos)
        (div_le_div_of_nonneg_left hsStar.le hs_floor (hS_floor 0 |>.trans (hS_lt 0).le))
        (uniformContinuousOn_div_of_bdd hs_floor uniformContinuousOn_const' hS_uc
          (fun _ _ ↦ by rw [abs_of_pos hsStar]) (fun ξ _ ↦ hS_floor ξ))
        (fun ξ _ ↦ ⟨div_le_div_of_nonneg_left hsStar.le (hS_pos ξ) (hS_lt ξ).le,
          div_le_div_of_nonneg_left hsStar.le hs_floor (hS_floor ξ)⟩)
    have huc_r2 : UniformContinuousOn
        (fun ξ ↦ volterraG (S ξ * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * I ξ))))
        (Set.Ici 0) := by
      let δ₂ := s_floor * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * I₀))
      let R₂ := P.s0 * (1 + P.α * P.iStar) / P.sStar
      have hδ₂ : 0 < δ₂ := div_pos (mul_pos hs_floor hdenStar) (mul_pos hsStar hdenI₀_pos)
      have hδ₂R₂ : δ₂ ≤ R₂ :=
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((hS_floor 0).trans (hS_lt 0).le) hdenStar.le)
          (mul_pos hsStar hdenI₀_pos).le).trans
          (div_le_div_of_nonneg_left (mul_pos P.s0_pos hdenStar).le hsStar
            ((mul_one P.sStar).symm.trans_le
              (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg P.hα.le hI₀_pos.le]) hsStar.le)))
      refine uniformContinuousOn_volterraG_comp hδ₂ hδ₂R₂
        (uniformContinuousOn_div_of_bdd hsStar
          (uniformContinuousOn_mul_const' hS_uc (1 + P.α * P.iStar))
          (uniformContinuousOn_const_mul' P.sStar hden_uc)
          (fun ξ _ ↦ by
            rw [abs_mul, abs_of_pos (hS_pos ξ), abs_of_pos hdenStar]
            exact mul_le_mul_of_nonneg_right (hS_lt ξ).le hdenStar.le)
          (fun ξ hξ ↦ by simpa using mul_le_mul_of_nonneg_left (hden_floor ξ hξ) hsStar.le))
        (fun ξ hξ ↦ ⟨(div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hS_floor ξ) hdenStar.le)
            (mul_pos hsStar hdenI₀_pos).le).trans
          (div_le_div_of_nonneg_left (mul_pos (hS_pos ξ) hdenStar).le
            (mul_pos hsStar (P.one_add_α_mul_pos (hI_pos ξ).le))
            (mul_le_mul_of_nonneg_left (hden_top ξ hξ) hsStar.le)),
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hS_lt ξ).le hdenStar.le)
            (mul_pos hsStar (P.one_add_α_mul_pos (hI_pos ξ).le)).le).trans
          (div_le_div_of_nonneg_left (mul_pos P.s0_pos hdenStar).le hsStar
            (by simpa using mul_le_mul_of_nonneg_left (hden_floor ξ hξ) hsStar.le))⟩)
    have huc_r3 : UniformContinuousOn
        (fun ξ ↦ volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) (Set.Ici 0) :=
      uniformContinuousOn_volterraG_comp (div_pos zero_lt_one hdenStar)
        (div_le_div_of_nonneg_right (by linarith [mul_nonneg P.hα.le hI₀_pos.le]) hdenStar.le)
        (uniformContinuousOn_div_const' hden_uc _)
        (fun ξ hξ ↦ ⟨div_le_div_of_nonneg_right (hden_floor ξ hξ) hdenStar.le,
          div_le_div_of_nonneg_right (hden_top ξ hξ) hdenStar.le⟩)
    have huc_sqI := uniformContinuousOn_sq_sub_div (P.α * P.β * P.sStar) P.iStar
      (I₀ + P.iStar) ((1 + P.α * P.iStar) ^ 2)
      (by have hα := P.hα; have hβ := P.hβ; positivity) (sq_pos_of_pos hdenStar) hI_uc
      (fun ξ _ ↦ by rw [abs_le]; constructor <;> linarith [hI_pos ξ, hI_lt' ξ, hiStar])
      (uniformContinuousOn_mul_const' hden_uc ((1 + P.α * P.iStar) ^ 2))
      (fun ξ hξ ↦ (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right (hden_floor ξ hξ) (sq_nonneg _)))
    have huc_S_shift : ∀ h ∈ Set.Icc (-1 : ℝ) 1,
        UniformContinuousOn (fun ξ ↦ volterraG (S (ξ + h) / S ξ)) (Set.Ici 0) :=
      fun h _ ↦ uniformContinuousOn_volterraG_comp (div_pos hs_floor P.s0_pos)
        ((div_le_div_of_nonneg_right ((hS_floor 0).trans (hS_lt 0).le) P.s0_pos.le).trans
          (div_le_div_of_nonneg_left (a := P.s0) P.s0_pos.le hs_floor
            ((hS_floor 0).trans (hS_lt 0).le)))
        (uniformContinuousOn_div_of_bdd hs_floor (hS_shift_uc h) hS_uc
          (fun ξ _ ↦ by rw [abs_of_pos (hS_pos _)]; exact (hS_lt _).le)
          (fun ξ _ ↦ hS_floor ξ))
        (fun ξ _ ↦
          ⟨(div_le_div_of_nonneg_right (hS_floor _) P.s0_pos.le).trans
             (div_le_div_of_nonneg_left (a := S (ξ + h)) (hS_pos _).le (hS_pos ξ) (hS_lt ξ).le),
           (div_le_div_of_nonneg_right (hS_lt _).le (hS_pos ξ).le).trans
             (div_le_div_of_nonneg_left (a := P.s0) P.s0_pos.le hs_floor (hS_floor ξ))⟩)
    have huc_I_shift : ∀ h ∈ Set.Icc (-1 : ℝ) 1,
        UniformContinuousOn (fun ξ ↦ volterraG (I (ξ + h) / I ξ)) (Set.Ici 0) := by
      intro h hh
      have hi_floor_le_I₀ : i_floor ≤ I₀ :=
        ((min_le_left _ _).trans (hI_Ici0_floor 0 le_rfl)).trans (hI_lt' 0).le
      refine uniformContinuousOn_volterraG_comp (div_pos hi_floor_pos hI₀_pos)
        ((div_le_div_of_nonneg_right hi_floor_le_I₀ hI₀_pos.le).trans
          (div_le_div_of_nonneg_left (a := I₀) hI₀_pos.le hi_floor_pos hi_floor_le_I₀))
        (uniformContinuousOn_div_of_bdd hi_floor_pos (hI_shift_uc h) hI_uc
          (fun ξ _ ↦ by rw [abs_of_pos (hI_pos _)]; exact (hI_lt' _).le)
          (fun ξ hξ ↦ (min_le_left _ _).trans (hI_Ici0_floor ξ hξ)))
        (fun ξ hξ ↦ ⟨(div_le_div_of_nonneg_right
            (hI_Ici_neg1_floor (ξ + h) (by linarith [Set.mem_Ici.mp hξ, hh.1])) hI₀_pos.le).trans
          (div_le_div_of_nonneg_left (a := I (ξ + h)) (hI_pos _).le (hI_pos ξ) (hI_lt' ξ).le),
          (div_le_div_of_nonneg_right (hI_lt' _).le (hI_pos ξ).le).trans
          (div_le_div_of_nonneg_left (a := I₀) hI₀_pos.le hi_floor_pos
            ((min_le_left _ _).trans (hI_Ici0_floor ξ hξ)))⟩)
    exact uniformContinuousOn_add' (uniformContinuousOn_add' (uniformContinuousOn_add'
      (uniformContinuousOn_add' huc_sqS (uniformContinuousOn_const_mul' _
        (uniformContinuousOn_add' (uniformContinuousOn_add' huc_r1 huc_r2) huc_r3)))
      huc_sqI) (uniformContinuousOn_volterraG_shift_sum (P.d₁ * P.sStar) θ huc_S_shift))
      (uniformContinuousOn_volterraG_shift_sum (P.d₂ * P.iStar) θ huc_I_shift)
  have hD_cont : Continuous (lyapunovDissipation P θ S I) := by
    rw [lyapunovDissipation_def]
    have hden_cont : Continuous (fun ξ ↦ 1 + P.α * I ξ) :=
      continuous_const.add (continuous_const.mul hsol.continuous_I)
    have hden_pos : ∀ ξ, 0 < 1 + P.α * I ξ := fun ξ ↦ P.one_add_α_mul_pos (hI_pos ξ).le
    have hc1 : Continuous (fun ξ ↦ P.μ₁ * (S ξ - P.sStar) ^ 2 / S ξ) :=
      (continuous_const.mul ((hsol.continuous_S.sub continuous_const).pow 2)).div
        hsol.continuous_S fun ξ ↦ (hS_pos ξ).ne'
    have hc2 : Continuous (fun ξ ↦ sirIncidence P P.sStar P.iStar *
        (volterraG (P.sStar / S ξ) +
          volterraG (S ξ * (1 + P.α * P.iStar) / (P.sStar * (1 + P.α * I ξ))) +
          volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar)))) :=
      continuous_const.mul
        (((continuous_volterraG_div continuous_const hsol.continuous_S (fun _ ↦ hsStar) hS_pos).add
          (continuous_volterraG_div (hsol.continuous_S.mul continuous_const)
            (continuous_const.mul hden_cont)
            (fun ξ ↦ mul_pos (hS_pos ξ) (P.one_add_α_mul_pos hiStar.le))
            (fun ξ ↦ mul_pos hsStar (hden_pos ξ)))).add
          (continuous_volterraG_div hden_cont continuous_const
            hden_pos (fun _ ↦ P.one_add_α_mul_pos hiStar.le)))
    have hc3 : Continuous (fun ξ ↦ P.α * P.β * P.sStar * (I ξ - P.iStar) ^ 2 /
        ((1 + P.α * I ξ) * (1 + P.α * P.iStar) ^ 2)) :=
      (continuous_const.mul ((hsol.continuous_I.sub continuous_const).pow 2)).div
        (hden_cont.mul continuous_const) fun ξ ↦
          mul_ne_zero (hden_pos ξ).ne' (pow_ne_zero 2 (P.one_add_α_mul_pos hiStar.le).ne')
    exact (((hc1.add hc2).add hc3).add
      (continuous_volterraG_shift_sum hsol.continuous_S hS_pos (P.d₁ * P.sStar) θ)).add
      (continuous_volterraG_shift_sum hsol.continuous_I hI_pos (P.d₂ * P.iStar) θ)
  have hD_int : ∀ T ≥ (0 : ℝ),
      ∫ ξ in (0 : ℝ)..T, lyapunovDissipation P θ S I ξ ≤ lyapunovL P θ c S I 0 + M_L := by
    intro T _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ _ ↦ hasDerivAt_lyapunovL hR hsol hS_pos hI_pos ξ)
      (hD_cont.neg.intervalIntegrable 0 T)
    rw [intervalIntegral.integral_neg] at hftc
    have hL_lb : -M_L ≤ lyapunovL P θ c S I T := by linarith [hL_ge T, hW_nonneg T]
    linarith
  have hD_zero : Tendsto (lyapunovDissipation P θ S I) atTop (𝓝 0) :=
    tendsto_zero_of_uniformContinuousOn_Ici_of_integral_bdd
      (lyapunovDissipation_nonneg hR θ hS_pos hI_pos) hD_cont hD_uc hD_int
  have hinc_pos : 0 < sirIncidence P P.sStar P.iStar := sirIncidence_pos P hsStar hiStar
  have hdenStar := P.one_add_α_mul_pos hiStar.le
  have hvgS_nn : ∀ ξ, 0 ≤ volterraG (P.sStar / S ξ) :=
    fun ξ ↦ volterraG_nonneg (div_pos hsStar (hS_pos ξ))
  have hvgI_nn : ∀ ξ, 0 ≤ volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar)) :=
    fun ξ ↦ volterraG_nonneg (div_pos (P.one_add_α_mul_pos (hI_pos ξ).le) hdenStar)
  have hreact_zero : Tendsto (fun ξ ↦ volterraG (P.sStar / S ξ) +
      volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using hD_zero.div_const (sirIncidence P P.sStar P.iStar))
      (fun ξ ↦ add_nonneg (hvgS_nn ξ) (hvgI_nn ξ)) fun ξ ↦ ?_
    rw [le_div_iff₀' hinc_pos]
    exact lyapunovDissipation_ge_reaction_volterra hR θ hS_pos hI_pos ξ
  have hvg_S_zero : Tendsto (fun ξ ↦ volterraG (P.sStar / S ξ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreact_zero hvgS_nn
      fun ξ ↦ by linarith [hvgI_nn ξ]
  have hvg_I_zero :
      Tendsto (fun ξ ↦ volterraG ((1 + P.α * I ξ) / (1 + P.α * P.iStar))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreact_zero hvgI_nn
      fun ξ ↦ by linarith [hvgS_nn ξ]
  have hS_ratio_one : Tendsto (fun ξ ↦ P.sStar / S ξ) atTop (𝓝 1) :=
    tendsto_one_of_tendsto_volterraG
      (Eventually.of_forall fun ξ ↦ div_pos hsStar (hS_pos ξ)) hvg_S_zero
  have hS_top : Tendsto S atTop (𝓝 P.sStar) := by
    have hinv := (tendsto_const_nhds (x := P.sStar)).div hS_ratio_one one_ne_zero
    rw [div_one] at hinv
    exact hinv.congr fun ξ ↦ by simp only [Pi.div_apply]; field_simp [(hS_pos ξ).ne', hsStar.ne']
  have hI_ratio_one :
      Tendsto (fun ξ ↦ (1 + P.α * I ξ) / (1 + P.α * P.iStar)) atTop (𝓝 1) :=
    tendsto_one_of_tendsto_volterraG
      (Eventually.of_forall fun ξ ↦ div_pos (P.one_add_α_mul_pos (hI_pos ξ).le) hdenStar)
      hvg_I_zero
  have hI_top : Tendsto I atTop (𝓝 P.iStar) := by
    have h1 := ((hI_ratio_one.mul_const (1 + P.α * P.iStar)).sub_const 1).div_const P.α
    have hlim_eq : ((1 : ℝ) * (1 + P.α * P.iStar) - 1) / P.α = P.iStar := by
      field_simp [P.hα.ne']; ring
    rw [hlim_eq] at h1
    exact h1.congr fun ξ ↦ by field_simp [hdenStar.ne', P.hα.ne']; ring
  exact hS_top.prodMk_nhds hI_top

/-! ### 4. Theorem 3.1: Existence of traveling wave solutions for `c > c*(θ)` -/

/-- **Theorem 3.1 (`ll. 723–732`)**: When `1 < ℜ₀`, for every direction `θ ∈ ℝ` and every wave
speed `c > critWaveSpeed P θ`, there exists a strictly positive traveling wave solution `(S, I)`
connecting `(S₀, 0)` at `-∞` to `(S*, I*)` at `+∞` and satisfying `0 < S(ξ) < S₀` and
`0 < I(ξ) < (β S₀ - μ₂) / (α μ₂)` everywhere on `ℝ`. -/
theorem exists_travelingWave_of_critWaveSpeed_lt {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) :
    ∃ S I : ℝ → ℝ,
      IsTravelingWave P θ c S I ∧
      (∀ ξ : ℝ, 0 < S ξ) ∧
      (∀ ξ : ℝ, S ξ < P.s0) ∧
      (∀ ξ : ℝ, 0 < I ξ) ∧
      (∀ ξ : ℝ, I ξ < (P.β * P.s0 - P.μ₂) / (P.α * P.μ₂)) := by
  obtain ⟨S, I, hsol, hS_pos, hS_lt, hI_pos, hI_lt, hbot⟩ :=
    exists_waveProfileSolution_strict_bounds hR hc
  have htop := tendsto_atTop_endemic_of_lyapunov hR hsol
    ((critWaveSpeed_pos θ hR).trans hc) hS_pos hS_lt hI_pos hI_lt hbot
  exact ⟨S, I, ⟨hsol, fun ξ ↦ (hS_pos ξ).le, fun ξ ↦ (hI_pos ξ).le, hbot, htop⟩,
    hS_pos, hS_lt, hI_pos, hI_lt⟩

end Papers.arxiv_2602_16172
