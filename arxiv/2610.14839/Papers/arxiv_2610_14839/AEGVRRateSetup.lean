module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14839.AEGVRConvergence

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Topology.Bases

/-!
# Expected-Rate Parameters, Infimum Lyapunov Process, and Tail Conditional Descent for AEG-VR

Helper definitions and conditional descent estimates supporting Theorem 4.3 of
Chu–Liu–Huang, *"Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
Inequalities"* (`arXiv:2610.14839v1`; see `AEGVRRates.lean` for Theorem 4.3 and its distance-rate
corollaries):

1. **Rate constants (`aegvrRho`, `aegvrR0Sq`, `aegvrAp`)**: linear contraction rate `ρ ∈ (0, 1)`
   (`aegvrRho_mem_Ioo`), squared prediction-error radius `R₀²` (`aegvrR0Sq_pos`), and sublinear
   descent constant `a_p > 0` (`aegvrAp_pos`).
2. **Infimum Lyapunov process (`aegvrLyapunovInf`)**: nonnegativity, pointwise domination by
   `aegvrPhi`, `ℱ_k`-measurability via a countable dense subset of `U^*`
   (`aegvrLyapunovInf_measurable`), and `P`-integrability (`aegvrLyapunovInf_integrable`).
3. **Tail conditional descent and power bounds**: tail uniform bounds
   (`aegvr_tail_uniform_events_at`), one-step conditional expectation descent for `aegvrLyapunovInf`
   (`aegvr_one_step_tail_lyapunovInf_cond`), and the `(p / 2)`-power upper bound
   (`aegvrLyapunovInf_rpow_half_le`).

## Main declarations

- `Papers.arxiv_2610_14839.aegvrRho`, `Papers.arxiv_2610_14839.aegvrRho_def`,
  `Papers.arxiv_2610_14839.aegvrRho_mem_Ioo`.
- `Papers.arxiv_2610_14839.aegvrLyapunovInf`, `Papers.arxiv_2610_14839.aegvrLyapunovInf_def`,
  `Papers.arxiv_2610_14839.aegvrLyapunovInf_nonneg`,
  `Papers.arxiv_2610_14839.aegvrLyapunovInf_le`,
  `Papers.arxiv_2610_14839.aegvrLyapunovInf_measurable`,
  `Papers.arxiv_2610_14839.aegvrLyapunovInf_integrable`.
- `Papers.arxiv_2610_14839.aegvrR0Sq`, `Papers.arxiv_2610_14839.aegvrR0Sq_pos`,
  `Papers.arxiv_2610_14839.aegvrAp`, `Papers.arxiv_2610_14839.aegvrAp_pos`.
- `Papers.arxiv_2610_14839.aegvr_one_step_tail_lyapunovInf_cond`,
  `Papers.arxiv_2610_14839.aegvr_tail_uniform_events_at`,
  `Papers.arxiv_2610_14839.aegvrLyapunovInf_rpow_half_le`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`),
Section 4.2, Theorem 4.3, `\eqref{eq:vr-rho}`, `\eqref{eq:vr-ap}`, and the
intermediate conditional-descent and power-comparison estimates in the proof of Theorem 4.3.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_14839

section RateSetup

variable {m N : ℕ} {Ω : Type*}

/-- Linear contraction factor `\rho` for AEG-VR when `0 < p ≤ 2`. -/
noncomputable def aegvrRho (μ lam_min B p β P₁ : ℝ) : ℝ :=
  1 - min (1 / 2 : ℝ)
    (min ((1 - 2 * β) * P₁ / (4 * (1 - β)))
      (μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p))))

/-- Definitional unfolding of `aegvrRho`. -/
theorem aegvrRho_def (μ lam_min B p β P₁ : ℝ) :
    aegvrRho μ lam_min B p β P₁ =
      1 - min (1 / 2 : ℝ)
        (min ((1 - 2 * β) * P₁ / (4 * (1 - β)))
          (μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p)))) :=
  rfl

/-- Strict membership `aegvrRho μ lam_min B p β P₁ ∈ (0, 1)` under the AEG-VR parameter
conditions. -/
theorem aegvrRho_mem_Ioo {μ lam_min B p β P₁ : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam_min) (hB : 0 < B)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hP₁0 : 0 < P₁) :
    aegvrRho μ lam_min B p β P₁ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [aegvrRho_def, Set.mem_Ioo]
  have h1m2β : 0 < 1 - 2 * β := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have hBpow : 0 < B ^ (2 - p) := Real.rpow_pos_of_pos hB (2 - p)
  have hcoeff : 0 < β + (1 - β) / P₁ := by positivity
  have ht2 : 0 < (1 - 2 * β) * P₁ / (4 * (1 - β)) := by positivity
  have ht3 : 0 < μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p)) := by positivity
  have hmin_pos : 0 < min (1 / 2 : ℝ)
      (min ((1 - 2 * β) * P₁ / (4 * (1 - β)))
        (μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p)))) :=
    lt_min (by norm_num) (lt_min ht2 ht3)
  have hmin_lt : min (1 / 2 : ℝ)
      (min ((1 - 2 * β) * P₁ / (4 * (1 - β)))
        (μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p)))) < 1 :=
    (min_le_left _ _).trans_lt (by norm_num)
  exact ⟨sub_pos.mpr hmin_lt, sub_lt_self 1 hmin_pos⟩

/-- Infimum of the stochastic Lyapunov functional `\inf_{u^* \in U^*} \Phi_k(u^*)`. -/
noncomputable def aegvrLyapunovInf
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β P₁ w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) : ℝ :=
  sInf ((fun u_star ↦
    aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω) ''
    viSolSet U (finiteSumOperator F_comp))

/-- Definitional unfolding of `aegvrLyapunovInf`. -/
theorem aegvrLyapunovInf_def
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β P₁ w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k ω =
      sInf ((fun u_star ↦
        aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω) ''
        viSolSet U (finiteSumOperator F_comp)) :=
  rfl

private lemma aegvrPhi_nonneg
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) {β P₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (u_star : EuclideanSpace ℝ (Fin m)) (k : ℕ) (ω : Ω) :
    0 ≤ aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω := by
  have h1mβ : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  rw [aegvrPhi_def]
  positivity

/-- Nonnegativity `0 ≤ aegvrLyapunovInf ... k ω`. -/
theorem aegvrLyapunovInf_nonneg
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) {β P₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    0 ≤ aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k ω := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u_star, _, rfl⟩
  exact aegvrPhi_nonneg U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w ξ ζ u_star k ω

/-- Pointwise upper bound `aegvrLyapunovInf ... k ω ≤ aegvrPhi ... u_star k ω` for any
`u_star ∈ viSolSet U (finiteSumOperator F_comp)`. -/
theorem aegvrLyapunovInf_le
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) {β P₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hu_star : u_star ∈ viSolSet U (finiteSumOperator F_comp)) (k : ℕ) (ω : Ω) :
    aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k ω ≤
      aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω := by
  refine csInf_le ⟨0, ?_⟩ ⟨u_star, hu_star, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact aegvrPhi_nonneg U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w ξ ζ v k ω

private lemma continuous_aegvrPhi_arg
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β P₁ w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    Continuous (fun u_star : EuclideanSpace ℝ (Fin m) ↦
      aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω) := by
  simp_rw [aegvrPhi_def]
  exact (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).add
    (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))

private lemma exists_countable_dense_viSol
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty) :
    ∃ D : Set (EuclideanSpace ℝ (Fin m)),
      D.Countable ∧ D ⊆ viSolSet U (finiteSumOperator F_comp) ∧
        D.Nonempty ∧
        (∀ u ∈ viSolSet U (finiteSumOperator F_comp),
          ∀ ε > 0, ∃ x ∈ D, dist x u < ε) := by
  set U_star := viSolSet U (finiteSumOperator F_comp)
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset U_star
  obtain ⟨u₀, hu₀⟩ := hsol
  obtain ⟨d₀, hd₀, _⟩ := Metric.mem_closure_iff.mp (hD_dense hu₀) 1 zero_lt_one
  refine ⟨D, hD_count, hD_sub, ⟨d₀, hd₀⟩, fun u hu ε hε ↦ ?_⟩
  obtain ⟨x, hx, hdx⟩ := Metric.mem_closure_iff.mp (hD_dense hu) ε hε
  exact ⟨x, hx, by simpa only [dist_comm] using hdx⟩

private lemma aegvrLyapunovInf_eq_iInf_dense
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ) {β P₁ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD_sub : D ⊆ viSolSet U (finiteSumOperator F_comp))
    (hD_ne : D.Nonempty)
    (hD_dense : ∀ u ∈ viSolSet U (finiteSumOperator F_comp),
      ∀ ε > 0, ∃ x ∈ D, dist x u < ε)
    (k : ℕ) (ω : Ω) :
    aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k ω =
      ⨅ d : D, aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ d.1 k ω := by
  have : Nonempty D := hD_ne.to_subtype
  have hbdd : BddBelow (Set.range fun d : D ↦
      aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ d.1 k ω) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact aegvrPhi_nonneg U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w ξ ζ d.1 k ω
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun d ↦
      aegvrLyapunovInf_le U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w ξ ζ
        (hD_sub d.2) k ω
  · obtain ⟨d₀, hd₀⟩ := hD_ne
    refine le_csInf ⟨_, ⟨d₀, hD_sub hd₀, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont := (continuous_aegvrPhi_arg U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ
      k ω).continuousAt (x := u)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨x, hxD, hdx⟩ := hD_dense u hu δ hδ_pos
    have h1 : (⨅ d : D, aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ d.1 k ω) ≤
        aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ x k ω :=
      ciInf_le hbdd ⟨x, hxD⟩
    have h2 : aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ x k ω ≤
        aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u k ω + ε := by
      have habs := Real.dist_eq _ _ ▸ hδ hdx
      linarith [(le_abs_self _).trans_lt habs]
    exact h1.trans h2

private lemma measurable_aegvrPhi_aux {m N : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ β P₁ w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (u_star : EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (ht : Measurable[m₀] (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k))
    (hs : Measurable[m₀] (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k)) :
    Measurable[m₀] (aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u_star k) :=
  (((ht.sub measurable_const).norm.pow_const 2).const_mul β).add
    (((hs.sub measurable_const).norm.pow_const 2).const_mul ((1 - β) / P₁))

/-- `ℱ_k`-measurability of `aegvrLyapunovInf ... k` whenever `viSolSet U (finiteSumOperator F_comp)`
is nonempty. -/
theorem aegvrLyapunovInf_measurable {mΩ : MeasurableSpace Ω}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U) (lam₀ : ℝ)
    {β P₁ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j)) (k : ℕ) :
    Measurable[aegvrFiltration ξ ζ hξ hζ k]
      (aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k) := by
  obtain ⟨D, hD_count, hD_sub, hD_ne, hD_dense⟩ := exists_countable_dense_viSol hsol
  have : Countable D := hD_count.to_subtype
  have heq : aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k =
      fun ω ↦ ⨅ d : D,
        aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ d.1 k ω :=
    funext (aegvrLyapunovInf_eq_iInf_dense U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w
      ξ ζ hD_sub hD_ne hD_dense k)
  rw [heq]
  have ht := aegvrT_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k
  have hs := aegvrS_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k
  exact Measurable.iInf (mδ := aegvrFiltration ξ ζ hξ hζ k) fun d ↦
    measurable_aegvrPhi_aux (aegvrFiltration ξ ζ hξ hζ k) U hU_ne hU_closed hU_conv F_comp t₀
      lam₀ β P₁ w ξ ζ d.1 k ht hs

/-- Integrability of `aegvrLyapunovInf ... k` on a probability space. -/
theorem aegvrLyapunovInf_integrable {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U) (lam₀ : ℝ)
    {β P₁ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j)) (k : ℕ) :
    Integrable (aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k) P := by
  obtain ⟨u₀, hu₀⟩ := hsol
  obtain ⟨Ct, hCt⟩ :=
    (exists_bound_aegvr_all U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k).1
  obtain ⟨Cs, hCs⟩ :=
    (exists_bound_aegvr_all U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k).2.1
  have h1mβ : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  set C_phi : ℝ := β * (Ct + ‖u₀‖) ^ 2 + ((1 - β) / P₁) * (Cs + ‖u₀‖) ^ 2
  have hmeas : Measurable
      (aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k) :=
    (aegvrLyapunovInf_measurable U hU_ne hU_closed hU_conv F_comp hF ⟨u₀, hu₀⟩ ht₀ lam₀ hβ0 hβ1
      hP₁0 w ξ ζ hξ hζ k).mono ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable C_phi (ae_of_all P fun ω ↦ ?_)
  have h0 := aegvrLyapunovInf_nonneg U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w
    ξ ζ k ω
  have hle := aegvrLyapunovInf_le U hU_ne hU_closed hU_conv F_comp t₀ lam₀ hβ0 hβ1 hP₁0 w
    ξ ζ hu₀ k ω
  have ht_norm : ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u₀‖ ≤
      Ct + ‖u₀‖ :=
    (norm_sub_le _ _).trans (add_le_add (hCt ω) le_rfl)
  have hs_norm : ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u₀‖ ≤
      Cs + ‖u₀‖ :=
    (norm_sub_le _ _).trans (add_le_add (hCs ω) le_rfl)
  have hphi_le : aegvrPhi U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ u₀ k ω ≤ C_phi := by
    rw [aegvrPhi_def]
    dsimp only [C_phi]
    gcongr
  rw [Real.norm_of_nonneg h0]
  exact hle.trans hphi_le

/-- Auxiliary radius squared `R₀²` for the sublinear convergence rate of AEG-VR. -/
noncomputable def aegvrR0Sq (lam₀ β P₁ w : ℝ) : ℝ :=
  β * ((1 - β) * w + Real.sqrt (aegvrLambdaBar lam₀)) ^ 2 +
    ((1 - β) / P₁) * aegvrR lam₀ β w ^ 2

/-- Positivity of `aegvrR0Sq` when `0 < lam₀`, `0 < β < 1 / 2`, `0 < P₁`, and `0 ≤ w`. -/
theorem aegvrR0Sq_pos {lam₀ β P₁ w : ℝ}
    (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hP₁0 : 0 < P₁) (hw : 0 ≤ w) :
    0 < aegvrR0Sq lam₀ β P₁ w := by
  have h1mβ : 0 < 1 - β := by linarith
  have hsqrt : 0 < Real.sqrt (aegvrLambdaBar lam₀) :=
    Real.sqrt_pos.mpr (aegvrLambdaBar_pos hlam₀)
  have hR0 : 0 ≤ aegvrR lam₀ β w := aegvrR_nonneg hβ0.le hw
  dsimp only [aegvrR0Sq]
  positivity

/-- Sublinear rate constant `a_p` for AEG-VR when `p > 2`. -/
noncomputable def aegvrAp (μ lam_min lam₀ β P₁ w p : ℝ) : ℝ :=
  min
    ((2 : ℝ) ^ (1 - p) * (Real.sqrt (aegvrR0Sq lam₀ β P₁ w)) ^ (2 - p) *
      min (1 : ℝ) ((1 - 2 * β) * P₁ / (2 * (1 - β))))
    ((2 : ℝ) ^ (2 - p) * μ * lam_min / (β + (1 - β) / P₁) ^ (p / 2))

/-- Positivity of `aegvrAp` under the AEG-VR parameter conditions. -/
theorem aegvrAp_pos {μ lam_min lam₀ β P₁ w : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam_min) (hlam₀ : 0 < lam₀)
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hP₁0 : 0 < P₁) (hw : 0 ≤ w) (p : ℝ) :
    0 < aegvrAp μ lam_min lam₀ β P₁ w p := by
  have h1m2β : 0 < 1 - 2 * β := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have hR0 : 0 < Real.sqrt (aegvrR0Sq lam₀ β P₁ w) :=
    Real.sqrt_pos.mpr (aegvrR0Sq_pos hlam₀ hβ0 hβ1 hP₁0 hw)
  have hcoeff : 0 < β + (1 - β) / P₁ := by positivity
  dsimp only [aegvrAp]
  refine lt_min ?_ ?_
  · refine mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hR0 _)) ?_
    exact lt_min zero_lt_one (by positivity)
  · positivity

end RateSetup

section ConditionalDescent

variable {m N : ℕ}

private lemma measurable_norm_sub_sq_aux {m : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {X Y : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : Measurable[m₀] X) (hY : Measurable[m₀] Y) :
    Measurable[m₀] (fun ω ↦ ‖X ω - Y ω‖ ^ 2) :=
  Measurable.pow_const (Measurable.norm (Measurable.sub hX hY)) 2

private lemma measurable_neg_two_smul_sub_aux {m : ℕ} {Ω : Type*} (m₀ : MeasurableSpace Ω)
    {lam : Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)} (u : EuclideanSpace ℝ (Fin m))
    (hlam : Measurable[m₀] lam) (hX : Measurable[m₀] X) :
    Measurable[m₀] (fun ω ↦ (-2 * lam ω) • (X ω - u)) :=
  (measurable_const.mul hlam).smul (hX.sub measurable_const)

private lemma one_step_tail_descent_of_point {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hFc : ∀ i, ContinuousOn (F_comp i) U)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    {k : ℕ} {lam_min : ℝ} (hlam_min : 0 < lam_min)
    (hlam_ae : ∀ᵐ ω ∂P,
      lam_min ≤ aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
    (hstab_ae : ∀ᵐ ω ∂P,
      ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w ∧
        (1 - 2 * β) / 2 ≤ 1 - β - β *
          (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
            aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
              (k + 1) ω ^ 2))
    {u_star : EuclideanSpace ℝ (Fin m)}
    (hu_star : u_star ∈ viSolSet U (finiteSumOperator F_comp)) :
    P[fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ u_star (k + 1) ω |
      aegvrFiltration ξ ζ hξ hζ k] ≤ᵐ[P]
      fun ω ↦
        aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω -
          2 * μ * lam_min * Metric.infDist
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
            (viSolSet U (finiteSumOperator F_comp)) ^ p -
          ((1 - 2 * β) / 2) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex
            F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
          β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 := by
  have : NeZero N := by
    have huniv : (Set.univ : Set Ω).Nonempty :=
      nonempty_of_measure_ne_zero (by rw [@measure_univ Ω mΩ P _]; exact one_ne_zero)
    obtain ⟨ω₀, _⟩ := huniv
    exact ⟨Nat.ne_of_gt (Fin.pos (ξ 0 ω₀))⟩
  have hβ_lt1 : β < 1 := by linarith
  let t := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let s := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let lam := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let tH := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  let fH := aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
  have hℱ_le := (aegvrFiltration ξ ζ hξ hζ).le k
  have h𝒢_le := aegvrSigmaG_le ξ ζ hξ hζ k
  have hℱ𝒢 := aegvrFiltration_le_sigmaG ξ ζ hξ hζ k
  have hmem := aegvr_mem_U U hU.nonempty hU.isClosed hU.convex F_comp ht₀ lam₀ β w ξ ζ
  have ht_meas := aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
    hξ hζ k
  have hs_meas := aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
    hξ hζ k
  have hlam_meas := aegvrStep_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w
    ξ ζ hξ hζ k
  have htHalf_meas := aegvrTHalf_measurable U hU.nonempty hU.isClosed hU.convex
    F_comp hFc ht₀ lam₀ β w ξ ζ hξ hζ k
  have ht1_meas := aegvrT_succ_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀
    β w ξ ζ hξ hζ k
  have hfHat_meas := (aegvrFHat_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀
    β w ξ ζ hξ hζ k).mono h𝒢_le le_rfl
  obtain ⟨hb_t, hb_s, _, hb_h, hb_f⟩ :=
    exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
  have hb_t1 :=
    (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)).1
  have hb_s1 :=
    (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)).2.1
  let nt1 : Ω → ℝ := fun ω ↦ ‖t (k + 1) ω - u_star‖ ^ 2
  let ntk : Ω → ℝ := fun ω ↦ ‖t k ω - u_star‖ ^ 2
  let nsk : Ω → ℝ := fun ω ↦ ‖s k ω - u_star‖ ^ 2
  let ns1 : Ω → ℝ := fun ω ↦ ‖s (k + 1) ω - u_star‖ ^ 2
  let nsh : Ω → ℝ := fun ω ↦ ‖s k ω - tH k ω‖ ^ 2
  let nth : Ω → ℝ := fun ω ↦ ‖t k ω - tH k ω‖ ^ 2
  let Y : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ (-2 * lam k ω) • (tH k ω - u_star)
  let f_inn : Ω → ℝ := fun ω ↦ inner ℝ (Y ω) (fH k ω)
  have hnt1_meas_G : StronglyMeasurable[aegvrSigmaG ξ ζ hξ hζ k] nt1 :=
    (measurable_norm_sub_sq_aux (aegvrSigmaG ξ ζ hξ hζ k) ht1_meas
      measurable_const).stronglyMeasurable
  have hntk_meas_F : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] ntk :=
    (measurable_norm_sub_sq_aux (aegvrFiltration ξ ζ hξ hζ k) ht_meas
      measurable_const).stronglyMeasurable
  have hnsk_meas_F : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] nsk :=
    (measurable_norm_sub_sq_aux (aegvrFiltration ξ ζ hξ hζ k) hs_meas
      measurable_const).stronglyMeasurable
  have hnsh_meas_F : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] nsh :=
    (measurable_norm_sub_sq_aux (aegvrFiltration ξ ζ hξ hζ k) hs_meas
      htHalf_meas).stronglyMeasurable
  have hnth_meas_F : StronglyMeasurable[aegvrFiltration ξ ζ hξ hζ k] nth :=
    (measurable_norm_sub_sq_aux (aegvrFiltration ξ ζ hξ hζ k) ht_meas
      htHalf_meas).stronglyMeasurable
  have hnt1_int : Integrable nt1 P :=
    integrable_norm_sub_sq (ht1_meas.mono h𝒢_le le_rfl) measurable_const hb_t1 ⟨_, fun _ ↦ le_rfl⟩
  have hntk_int : Integrable ntk P :=
    integrable_norm_sub_sq (ht_meas.mono hℱ_le le_rfl) measurable_const hb_t ⟨_, fun _ ↦ le_rfl⟩
  have hnsk_int : Integrable nsk P :=
    integrable_norm_sub_sq (hs_meas.mono hℱ_le le_rfl) measurable_const hb_s ⟨_, fun _ ↦ le_rfl⟩
  have hns1_int : Integrable ns1 P := by
    have hs1 := (aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
      hξ hζ (k + 1)).mono ((aegvrFiltration ξ ζ hξ hζ).le (k + 1)) le_rfl
    exact integrable_norm_sub_sq hs1 measurable_const hb_s1 ⟨_, fun _ ↦ le_rfl⟩
  have hnsh_int : Integrable nsh P :=
    integrable_norm_sub_sq (hs_meas.mono hℱ_le le_rfl) (htHalf_meas.mono hℱ_le le_rfl) hb_s hb_h
  have hnth_int : Integrable nth P :=
    integrable_norm_sub_sq (ht_meas.mono hℱ_le le_rfl) (htHalf_meas.mono hℱ_le le_rfl) hb_t hb_h
  have hY_meas : Measurable[aegvrFiltration ξ ζ hξ hζ k] Y :=
    measurable_neg_two_smul_sub_aux (aegvrFiltration ξ ζ hξ hζ k) u_star hlam_meas htHalf_meas
  have hY_bdd : ∃ C, ∀ ω, ‖Y ω‖ ≤ C := by
    obtain ⟨Ch, hCh⟩ := hb_h
    refine ⟨2 * aegvrLambdaBar lam₀ * (max Ch 0 + ‖u_star‖), fun ω ↦ ?_⟩
    have hlam_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω).1
    have hlam_bar := aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω
    have hnorm : ‖-2 * lam k ω‖ = 2 * lam k ω := by
      rw [Real.norm_of_nonpos (by linarith : -2 * lam k ω ≤ 0)]
      ring
    rw [norm_smul, hnorm]
    exact mul_le_mul (by linarith) ((norm_sub_le _ _).trans
      (add_le_add ((hCh ω).trans (le_max_left _ _)) le_rfl)) (norm_nonneg _)
      (mul_nonneg two_pos.le (aegvrLambdaBar_pos hlam₀).le)
  have hf_inn_int : Integrable f_inn P := by
    obtain ⟨CY, hCY⟩ := hY_bdd
    obtain ⟨Cf, hCf⟩ := hb_f
    have hinner_meas : Measurable (fun ω ↦ inner ℝ (Y ω) (fH k ω)) :=
      (continuous_inner : Continuous
        fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
          inner ℝ p.1 p.2).measurable.comp ((hY_meas.mono hℱ_le le_rfl).prodMk hfHat_meas)
    refine Integrable.of_bound hinner_meas.aestronglyMeasurable
      (max CY 0 * max Cf 0) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hCY ω).trans (le_max_left _ _)) ((hCf ω).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  have hsnap := condExp_snapshot_sq_diff U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀
    β P₁ w hP₁0.le ξ ζ hξ hζ hζ_indep hζ_bern u_star k
  have hphi_eq : (fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star (k + 1) ω) =
      β • nt1 + ((1 - β) / P₁) • ns1 := by ext ω; rfl
  have hcond_phi_G : P[fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star (k + 1) ω | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
      β • nt1 + ((1 - β) / P₁) • P[ns1 | aegvrSigmaG ξ ζ hξ hζ k] := by
    rw [hphi_eq]
    have ha := condExp_add (hnt1_int.smul β) (hns1_int.smul ((1 - β) / P₁))
      (aegvrSigmaG ξ ζ hξ hζ k)
    have hs1 : P[β • nt1 | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
        β • P[nt1 | aegvrSigmaG ξ ζ hξ hζ k] := condExp_smul _ _ _
    have hs2 : P[((1 - β) / P₁) • ns1 | aegvrSigmaG ξ ζ hξ hζ k] =ᵐ[P]
        ((1 - β) / P₁) • P[ns1 | aegvrSigmaG ξ ζ hξ hζ k] := condExp_smul _ _ _
    have hsm : P[nt1 | aegvrSigmaG ξ ζ hξ hζ k] = nt1 :=
      condExp_of_stronglyMeasurable h𝒢_le hnt1_meas_G hnt1_int
    filter_upwards [ha, hs1, hs2] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3, hsm]
  let g_G : Ω → ℝ :=
    (β • ntk + ((1 - β) / P₁) • nsk + f_inn) - ((1 - 2 * β) / 2) • nsh - β • nth
  have hg_G_int : Integrable g_G P :=
    ((((hntk_int.smul β).add (hnsk_int.smul ((1 - β) / P₁))).add hf_inn_int).sub
      (hnsh_int.smul ((1 - 2 * β) / 2))).sub (hnth_int.smul β)
  have hphi_G_le : P[fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star (k + 1) ω | aegvrSigmaG ξ ζ hξ hζ k] ≤ᵐ[P] g_G := by
    filter_upwards [hcond_phi_G, hsnap, hstab_ae] with ω h1 h2 ⟨hw_le, hratio_ge⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    set A_k := aegvrEventA U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k
    have hnotA : ω ∉ A_k := not_lt_of_ge hw_le
    have hind1 : A_k.indicator (fun _ ↦ (1 : ℝ)) ω = 0 := indicator_of_notMem hnotA _
    have hind2 : A_kᶜ.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := indicator_of_mem hnotA _
    rw [hind1, hind2, zero_mul, zero_add, one_mul]
    have hsnap_comb : β * nt1 ω + ((1 - β) / P₁) * (P₁ * nt1 ω + (1 - P₁) * nsk ω) =
        nt1 ω + (1 - β) * (1 / P₁ - 1) * nsk ω := by
      field_simp [hP₁0.ne']
      ring
    have hloc := aegvr_local_component_control U hU.nonempty hU.isClosed hU.convex F_comp t₀
      lam₀ hβ0 w ξ ζ k ω
    have hlamk := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ k ω).1
    have hlam1 := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
      w ξ ζ (k + 1) ω).1
    have hquad : (lam k ω ^ 2 / β) *
        ‖F_comp (ξ k ω) (tH k ω) - F_comp (ξ k ω) (s k ω)‖ ^ 2 ≤
        β * (lam k ω ^ 2 / lam (k + 1) ω ^ 2) * nsh ω := by
      have hsq : lam (k + 1) ω ^ 2 *
          ‖F_comp (ξ k ω) (tH k ω) - F_comp (ξ k ω) (s k ω)‖ ^ 2 ≤
          β ^ 2 * nsh ω := by
        change lam (k + 1) ω * ‖F_comp (ξ k ω) (tH k ω) - F_comp (ξ k ω) (s k ω)‖ ≤
          β * ‖tH k ω - s k ω‖ at hloc
        have hsq' := pow_le_pow_left₀ (mul_nonneg hlam1.le (norm_nonneg _)) hloc 2
        simpa only [mul_pow, nsh, norm_sub_rev (tH k ω) (s k ω)] using hsq'
      have hdiv : ‖F_comp (ξ k ω) (tH k ω) - F_comp (ξ k ω) (s k ω)‖ ^ 2 ≤
          (β ^ 2 / lam (k + 1) ω ^ 2) * nsh ω := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlam1)]
        linarith
      calc (lam k ω ^ 2 / β) * ‖F_comp (ξ k ω) (tH k ω) - F_comp (ξ k ω) (s k ω)‖ ^ 2
          ≤ (lam k ω ^ 2 / β) * ((β ^ 2 / lam (k + 1) ω ^ 2) * nsh ω) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = β * (lam k ω ^ 2 / lam (k + 1) ω ^ 2) * nsh ω := by
            field_simp [hβ0.ne', hlam1.ne']
    have hpre := lem42_pathwise hU F_comp t₀ hlam₀ hβ0 hβ_lt1 w ξ ζ hu_star.1 k ω
    have hinn_eq : f_inn ω = -2 * lam k ω * inner ℝ (tH k ω - u_star) (fH k ω) := by
      simp only [f_inn, Y, inner_smul_left, RCLike.conj_to_real]
    have ht1h_nn : 0 ≤ (1 - β) * ‖t (k + 1) ω - tH k ω‖ ^ 2 := by positivity
    have hsh_comb : ((1 - 2 * β) / 2) * nsh ω ≤
        (1 - β) * nsh ω - β * (lam k ω ^ 2 / lam (k + 1) ω ^ 2) * nsh ω := by
      have heq : (1 - β) * nsh ω - β * (lam k ω ^ 2 / lam (k + 1) ω ^ 2) * nsh ω =
          (1 - β - β * (lam k ω ^ 2 / lam (k + 1) ω ^ 2)) * nsh ω := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hratio_ge (sq_nonneg _)
    have hsk_comb : (1 - β) * nsk ω + (1 - β) * (1 / P₁ - 1) * nsk ω =
        ((1 - β) / P₁) * nsk ω := by
      field_simp [hP₁0.ne']
      ring
    change nt1 ω ≤ β * ntk ω + (1 - β) * nsk ω -
      2 * lam k ω * inner ℝ (tH k ω - u_star) (fH k ω) -
      (1 - β) * ‖t (k + 1) ω - tH k ω‖ ^ 2 - (1 - β) * nsh ω - β * nth ω +
      (lam k ω ^ 2 / β) * ‖F_comp (ξ k ω) (tH k ω) - F_comp (ξ k ω) (s k ω)‖ ^ 2 at hpre
    dsimp only [g_G, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have htower : P[P[fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star (k + 1) ω | aegvrSigmaG ξ ζ hξ hζ k] |
      aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      P[fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ u_star (k + 1) ω | aegvrFiltration ξ ζ hξ hζ k] :=
    condExp_condExp_of_le hℱ𝒢 h𝒢_le
  have hmono_F := condExp_mono integrable_condExp hg_G_int hphi_G_le
    (m := aegvrFiltration ξ ζ hξ hζ k)
  have hlin1 := condExp_sub
    ((((hntk_int.smul β).add (hnsk_int.smul ((1 - β) / P₁))).add hf_inn_int).sub
      (hnsh_int.smul ((1 - 2 * β) / 2)))
    (hnth_int.smul β) (aegvrFiltration ξ ζ hξ hζ k)
  have hlin2 := condExp_sub
    (((hntk_int.smul β).add (hnsk_int.smul ((1 - β) / P₁))).add hf_inn_int)
    (hnsh_int.smul ((1 - 2 * β) / 2)) (aegvrFiltration ξ ζ hξ hζ k)
  have hlin3 := condExp_add
    ((hntk_int.smul β).add (hnsk_int.smul ((1 - β) / P₁))) hf_inn_int
    (aegvrFiltration ξ ζ hξ hζ k)
  have hlin4 := condExp_add (hntk_int.smul β) (hnsk_int.smul ((1 - β) / P₁))
    (aegvrFiltration ξ ζ hξ hζ k)
  have hs1 : P[β • ntk | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      β • P[ntk | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs2 : P[((1 - β) / P₁) • nsk | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      ((1 - β) / P₁) • P[nsk | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs3 : P[((1 - 2 * β) / 2) • nsh | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      ((1 - 2 * β) / 2) • P[nsh | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hs4 : P[β • nth | aegvrFiltration ξ ζ hξ hζ k] =ᵐ[P]
      β • P[nth | aegvrFiltration ξ ζ hξ hζ k] := condExp_smul _ _ _
  have hsm1 : P[ntk | aegvrFiltration ξ ζ hξ hζ k] = ntk :=
    condExp_of_stronglyMeasurable hℱ_le hntk_meas_F hntk_int
  have hsm2 : P[nsk | aegvrFiltration ξ ζ hξ hζ k] = nsk :=
    condExp_of_stronglyMeasurable hℱ_le hnsk_meas_F hnsk_int
  have hsm3 : P[nsh | aegvrFiltration ξ ζ hξ hζ k] = nsh :=
    condExp_of_stronglyMeasurable hℱ_le hnsh_meas_F hnsh_int
  have hsm4 : P[nth | aegvrFiltration ξ ζ hξ hζ k] = nth :=
    condExp_of_stronglyMeasurable hℱ_le hnth_meas_F hnth_int
  have hinn_cond := condExp_inner_aegvrFHat U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀
    lam₀ β w ξ ζ hξ hζ hξ_indep hξ_unif k hY_meas hY_bdd
  filter_upwards [htower, hmono_F, hlin1, hlin2, hlin3, hlin4,
    hs1, hs2, hs3, hs4, hinn_cond, hlam_ae] with ω
    htw hm ha1 ha2 ha3 ha4 h_s1 h_s2 h_s3 h_s4 hi hlam_ge
  have hqs := hsol.quasiSharp.mul_infDist_rpow_le_inner (hmem k ω).2.2 hu_star
  have hlam_pos := (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
    w ξ ζ k ω).1
  have hinn_bound : inner ℝ (Y ω) (finiteSumOperator F_comp (tH k ω)) ≤
      -2 * μ * lam_min * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p := by
    have heq1 : inner ℝ (Y ω) (finiteSumOperator F_comp (tH k ω)) =
        (-2 * lam k ω) * inner ℝ (finiteSumOperator F_comp (tH k ω)) (tH k ω - u_star) := by
      simp only [Y, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm]
    have hqs_le : (-2 * lam k ω) *
        inner ℝ (finiteSumOperator F_comp (tH k ω)) (tH k ω - u_star) ≤
        (-2 * lam k ω) *
        (μ * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p) :=
      mul_le_mul_of_nonpos_left hqs (by linarith)
    have hlam_scale : 2 * μ * lam_min *
        Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p ≤
        2 * μ * lam k ω *
        Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_ge (by positivity))
        (Real.rpow_nonneg Metric.infDist_nonneg p)
    linarith
  have hi' : P[f_inn | aegvrFiltration ξ ζ hξ hζ k] ω ≤
      -2 * μ * lam_min * Metric.infDist (tH k ω) (viSolSet U (finiteSumOperator F_comp)) ^ p :=
    hi.trans_le hinn_bound
  simp only [g_G, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    at hm ha1 ha2 ha3 ha4 h_s1 h_s2 h_s3 h_s4
  rw [← htw]
  rw [ha1, ha2, ha3, ha4, h_s1, h_s2, h_s3, h_s4, hsm1, hsm2, hsm3, hsm4] at hm
  have hphi_eq_k : aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ u_star
      k ω = β * ntk ω + (1 - β) / P₁ * nsk ω :=
    rfl
  linarith

/-- One-step conditional descent of `aegvrLyapunovInf` along the tail `k ≥ k_r` given almost-sure
lower bound `lam_min ≤ λ_k` and stability event at step `k`. -/
theorem aegvr_one_step_tail_lyapunovInf_cond {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hFc : ∀ i, ContinuousOn (F_comp i) U)
    {p μ : ℝ} (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    {k : ℕ} {lam_min : ℝ} (hlam_min : 0 < lam_min)
    (hlam_ae : ∀ᵐ ω ∂P,
      lam_min ≤ aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
    (hstab_ae : ∀ᵐ ω ∂P,
      ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w ∧
        (1 - 2 * β) / 2 ≤ 1 - β - β *
          (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
            aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
              (k + 1) ω ^ 2)) :
    P[fun ω ↦ aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ (k + 1) ω |
      aegvrFiltration ξ ζ hξ hζ k] ≤ᵐ[P]
      fun ω ↦
        aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ k ω -
          2 * μ * lam_min * Metric.infDist
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
            (viSolSet U (finiteSumOperator F_comp)) ^ p -
          ((1 - 2 * β) / 2) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex
            F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
          β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 := by
  have : NeZero N := by
    have huniv : (Set.univ : Set Ω).Nonempty :=
      nonempty_of_measure_ne_zero (by rw [@measure_univ Ω mΩ P _]; exact one_ne_zero)
    obtain ⟨ω₀, _⟩ := huniv
    exact ⟨Nat.ne_of_gt (Fin.pos (ξ 0 ω₀))⟩
  have hβ_le1 : β ≤ 1 := by linarith
  obtain ⟨D, hD_count, hD_sub, hD_ne, hD_dense⟩ := exists_countable_dense_viSol hsol.sol_nonempty
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := hD_ne.to_subtype
  have hinf_int := aegvrLyapunovInf_integrable U hU.nonempty hU.isClosed hU.convex F_comp hFc
    hsol.sol_nonempty ht₀ lam₀ hβ0.le hβ_le1 hP₁0.le w ξ ζ hξ hζ (k + 1) (P := P)
  have hpoint_all : ∀ᵐ ω ∂P, ∀ d : D,
      P[fun ω' ↦ aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
          F_comp t₀ lam₀ β P₁ w ξ ζ (k + 1) ω' |
        aegvrFiltration ξ ζ hξ hζ k] ω ≤
        aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ d.1 k ω -
          2 * μ * lam_min * Metric.infDist
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
            (viSolSet U (finiteSumOperator F_comp)) ^ p -
          ((1 - 2 * β) / 2) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex
            F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 -
          β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 := by
    rw [ae_all_iff]
    intro d
    have hphi_int : Integrable (fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ d.1 (k + 1) ω) P := by
      obtain ⟨hb_t, hb_s, _, _, _⟩ :=
        exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1)
      have ht := (aegvrT_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
        hξ hζ (k + 1)).mono ((aegvrFiltration ξ ζ hξ hζ).le (k + 1)) le_rfl
      have hs := (aegvrS_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc ht₀ lam₀ β w ξ ζ
        hξ hζ (k + 1)).mono ((aegvrFiltration ξ ζ hξ hζ).le (k + 1)) le_rfl
      exact ((integrable_norm_sub_sq ht measurable_const hb_t ⟨_, fun _ ↦ le_rfl⟩).smul β).add
        ((integrable_norm_sub_sq hs measurable_const hb_s
          ⟨_, fun _ ↦ le_rfl⟩).smul ((1 - β) / P₁))
    have hle_pt : (fun ω ↦ aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ (k + 1) ω) ≤ᵐ[P]
        fun ω ↦ aegvrPhi U hU.nonempty hU.isClosed hU.convex
          F_comp t₀ lam₀ β P₁ w ξ ζ d.1 (k + 1) ω :=
      ae_of_all P fun ω ↦ aegvrLyapunovInf_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀
        hβ0.le hβ_le1 hP₁0.le w ξ ζ (hD_sub d.2) (k + 1) ω
    have hmono := condExp_mono hinf_int hphi_int hle_pt (m := aegvrFiltration ξ ζ hξ hζ k)
    have hstep := one_step_tail_descent_of_point hU hFc hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 ξ ζ
      hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern hlam_min hlam_ae hstab_ae (hD_sub d.2)
    filter_upwards [hmono, hstep] with ω h1 h2
    exact h1.trans h2
  filter_upwards [hpoint_all] with ω hω
  set drop : ℝ :=
    2 * μ * lam_min * Metric.infDist
      (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
      (viSolSet U (finiteSumOperator F_comp)) ^ p +
    ((1 - 2 * β) / 2) * ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
      aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2 +
    β * ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
      aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ^ 2
  have hadd : P[fun ω' ↦ aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ (k + 1) ω' | aegvrFiltration ξ ζ hξ hζ k] ω + drop ≤
      ⨅ d : D, aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ d.1 k ω := by
    refine le_ciInf fun d ↦ ?_
    have hd := hω d
    dsimp only [drop]
    linarith
  rw [← aegvrLyapunovInf_eq_iInf_dense U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀
    hβ0.le hβ_le1 hP₁0.le w ξ ζ hD_sub hD_ne hD_dense k ω] at hadd
  dsimp only [drop] at hadd
  linarith

/-- Almost-sure tail stepsize lower bound and stability inequalities at step `k ≥ k_r` under
uniform tail bounds on `aegvrStabilityIndex` and `aegvrLambdaUnder`. -/
theorem aegvr_tail_uniform_events_at [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    {k_r : ℕ} {lam_min : ℝ}
    (hK_le : ∀ᵐ ω ∂P, aegvrStabilityIndex U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β w ξ ζ ω ≤ k_r)
    (hlam_ge : ∀ᵐ ω ∂P, lam_min ≤ aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex
      F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω)
    {k : ℕ} (hk : k_r ≤ k) :
    (∀ᵐ ω ∂P,
      lam_min ≤ aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω) ∧
    (∀ᵐ ω ∂P,
      ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ (k + 1) ω -
          aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤ w ∧
        (1 - 2 * β) / 2 ≤ 1 - β - β *
          (aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω ^ 2 /
            aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
              (k + 1) ω ^ 2)) := by
  have hlow := th41_ii_lower_bound hU hL₀ hL₁ hα0 hα1 hF hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1
    hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
  have hstab := lem_vr_eventual_stability hU hL₀ hL₁ hα0 hα1 hF hp hμ hsol ht₀ hlam₀ hβ0 hβ1
    hP₁0 hP₁1 hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
  refine ⟨?_, ?_⟩
  · filter_upwards [hlam_ge, hlow] with ω hmin ⟨_, hlu⟩
    exact hmin.trans (hlu k)
  · filter_upwards [hK_le, hstab] with ω hKr ⟨hpred, _⟩
    exact hpred k (hKr.trans hk)

private lemma aegvr_t_sub_tHalf_le [NeZero N] {Ω : Type*}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hw : 0 ≤ w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤
      (1 - β) * w + Real.sqrt (aegvrLambdaBar lam₀) := by
  set tk := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  set sk := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  set lamk := aegvrStep U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω
  have hmem := aegvr_mem_U U hU.nonempty hU.isClosed hU.convex F_comp ht₀ lam₀ β w ξ ζ k ω
  have hlamk_pos :=
    (aegvrStep_pos_and_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ k ω).1
  have hlamk_bar :=
    aegvrStep_le_lambdaBar U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0 w ξ ζ k ω
  have hproj_t : projU U hU.nonempty hU.isClosed hU.convex tk = tk :=
    projU_eq_self U hU.nonempty hU.isClosed hU.convex hmem.1
  have hstep1 : ‖tk - aegvrTHalf U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β w ξ ζ k ω‖ ≤
      ‖(1 - β) • (tk - sk) + lamk • finiteSumOperator F_comp sk‖ := by
    rw [aegvrTHalf_def, aegvrTBar_def]
    conv_lhs => rw [← hproj_t]
    refine (lem21_norm_sub_le hU _ _).trans_eq ?_
    congr 1
    dsimp only [tk, sk, lamk]
    ext j
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hF_le : lamk * ‖finiteSumOperator F_comp sk‖ ≤ Real.sqrt (aegvrLambdaBar lam₀) := by
    have hsup := norm_finiteSumOperator_le_sup' F_comp sk
    have hsup_le :
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ ‖F_comp i sk‖) ≤
          Real.sqrt (aegvrLambdaBar lam₀) / lamk := by
      rw [Finset.sup'_le_iff]
      intro i _
      rw [le_div_iff₀' hlamk_pos]
      exact (aegvrStep_mul_norm_comp_le_sqrt U hU.nonempty hU.isClosed hU.convex F_comp t₀ hlam₀ hβ0
        w ξ ζ hk ω i).trans (Real.sqrt_le_sqrt hlamk_bar)
    exact (mul_le_mul_of_nonneg_left hsup hlamk_pos.le).trans
      ((mul_le_mul_of_nonneg_left hsup_le hlamk_pos.le).trans_eq
        (mul_div_cancel₀ _ hlamk_pos.ne'))
  calc ‖tk - aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖
      ≤ ‖(1 - β) • (tk - sk) + lamk • finiteSumOperator F_comp sk‖ := hstep1
    _ ≤ ‖(1 - β) • (tk - sk)‖ + ‖lamk • finiteSumOperator F_comp sk‖ := norm_add_le _ _
    _ = (1 - β) * ‖tk - sk‖ + lamk * ‖finiteSumOperator F_comp sk‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ1),
          Real.norm_of_nonneg hlamk_pos.le]
    _ ≤ (1 - β) * w + Real.sqrt (aegvrLambdaBar lam₀) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (aegvr_snapshot_gap U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β hw ξ ζ k ω)
          (sub_nonneg.mpr hβ1)) hF_le

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have hhalf : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [hhalf, Real.div_rpow (add_nonneg ha hb) (by norm_num)] at hconv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul : (a + b) ^ p ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) := by
    rw [div_le_iff₀ h2p] at hconv
    linarith
  have hpow : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add two_pos, sub_eq_add_neg]
  calc (a + b) ^ p
      ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) := hmul
    _ = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (a ^ p + b ^ p) := by ring
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by rw [hpow]

/-- Power comparison `aegvrLyapunovInf ... k ω ^ (p / 2)` for `p > 2` and `k ≥ 1`. -/
theorem aegvrLyapunovInf_rpow_half_le [NeZero N] {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hFc : ∀ i, ContinuousOn (F_comp i) U)
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w p : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hw : 0 ≤ w) (hp : 2 < p)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    let t := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
    let s := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
    let tH := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
    let U_star := viSolSet U (finiteSumOperator F_comp)
    let R₀ := Real.sqrt (aegvrR0Sq lam₀ β P₁ w)
    aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
        F_comp t₀ lam₀ β P₁ w ξ ζ k ω ^ (p / 2) ≤
      (2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) *
        (β * ‖t k ω - tH k ω‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - tH k ω‖ ^ 2) +
      (2 : ℝ) ^ (p - 1) * (β + (1 - β) / P₁) ^ (p / 2) *
        Metric.infDist (tH k ω) U_star ^ p := by
  intro t s tH U_star R₀
  have hβ_le1 : β ≤ 1 := by linarith
  have h1mβ_pos : 0 < (1 - β) / P₁ := div_pos (by linarith) hP₁0
  obtain ⟨u_star, hu_star, hnear⟩ :=
    exists_nearest_viSol hU (continuousOn_finiteSumOperator hFc) hsol (tH k ω)
  have hinf0 := aegvrLyapunovInf_nonneg U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀
    hβ0.le hβ_le1 hP₁0.le w ξ ζ k ω
  have hinf_le := aegvrLyapunovInf_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀
    hβ0.le hβ_le1 hP₁0.le w ξ ζ hu_star k ω
  have hrpow1 : aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ k ω ^ (p / 2) ≤
      aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω ^ (p / 2) :=
    Real.rpow_le_rpow hinf0 hinf_le (by positivity)
  set dt : ℝ := Metric.infDist (tH k ω) U_star
  set S₁ : ℝ := β * ‖t k ω - tH k ω‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - tH k ω‖ ^ 2
  set S₂ : ℝ := (β + (1 - β) / P₁) * dt ^ 2
  have hS₁0 : 0 ≤ S₁ := by positivity
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hphi_quad : aegvrPhi U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω ≤
      (Real.sqrt S₁ + Real.sqrt S₂) ^ 2 := by
    set a₁ : ℝ := Real.sqrt β * ‖t k ω - tH k ω‖
    set a₂ : ℝ := Real.sqrt ((1 - β) / P₁) * ‖s k ω - tH k ω‖
    set b₁ : ℝ := Real.sqrt β * dt
    set b₂ : ℝ := Real.sqrt ((1 - β) / P₁) * dt
    have ha₁_sq : a₁ ^ 2 + a₂ ^ 2 = S₁ := by
      dsimp only [a₁, a₂, S₁]
      rw [mul_pow, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt h1mβ_pos.le]
    have hb₁_sq : b₁ ^ 2 + b₂ ^ 2 = S₂ := by
      dsimp only [b₁, b₂, S₂]
      rw [mul_pow, mul_pow, Real.sq_sqrt hβ0.le, Real.sq_sqrt h1mβ_pos.le]
      ring
    have hcs2 : a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt S₁ * Real.sqrt S₂ := by
      rw [← Real.sqrt_mul hS₁0]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← ha₁_sq, ← hb₁_sq]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    have ht_tri : ‖t k ω - u_star‖ ≤ ‖t k ω - tH k ω‖ + dt := by
      have hs : t k ω - u_star = (t k ω - tH k ω) + (tH k ω - u_star) := by abel
      rw [hs, ← hnear]
      exact norm_add_le _ _
    have hs_tri : ‖s k ω - u_star‖ ≤ ‖s k ω - tH k ω‖ + dt := by
      have hs : s k ω - u_star = (s k ω - tH k ω) + (tH k ω - u_star) := by abel
      rw [hs, ← hnear]
      exact norm_add_le _ _
    have h1 : β * ‖t k ω - u_star‖ ^ 2 ≤ (a₁ + b₁) ^ 2 := by
      have ha1_eq : Real.sqrt β * ‖t k ω - u_star‖ ≤ a₁ + b₁ := by
        dsimp only [a₁, b₁]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left ht_tri (Real.sqrt_nonneg _)
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha1_eq 2
      rwa [mul_pow, Real.sq_sqrt hβ0.le] at hsq
    have h2 : ((1 - β) / P₁) * ‖s k ω - u_star‖ ^ 2 ≤ (a₂ + b₂) ^ 2 := by
      have ha2_eq : Real.sqrt ((1 - β) / P₁) * ‖s k ω - u_star‖ ≤ a₂ + b₂ := by
        dsimp only [a₂, b₂]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hs_tri (Real.sqrt_nonneg _)
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha2_eq 2
      rwa [mul_pow, Real.sq_sqrt h1mβ_pos.le] at hsq
    have h3 : (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 ≤ (Real.sqrt S₁ + Real.sqrt S₂) ^ 2 := by
      rw [add_sq, add_sq, add_sq, Real.sq_sqrt hS₁0, Real.sq_sqrt hS₂0]
      linarith
    change β * ‖t k ω - u_star‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - u_star‖ ^ 2 ≤ _
    exact (add_le_add h1 h2).trans h3
  have hsum_rpow : ((Real.sqrt S₁ + Real.sqrt S₂) ^ 2) ^ (p / 2) ≤
      (2 : ℝ) ^ (p - 1) * (S₁ ^ (p / 2) + S₂ ^ (p / 2)) := by
    have hp2_mul : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
    have hsq_eq : ((Real.sqrt S₁ + Real.sqrt S₂) ^ 2) ^ (p / 2) =
        (Real.sqrt S₁ + Real.sqrt S₂) ^ p := by
      rw [← Real.rpow_natCast (Real.sqrt S₁ + Real.sqrt S₂) 2,
        ← Real.rpow_mul (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hp2_mul]
    have hS1_eq : Real.sqrt S₁ ^ p = S₁ ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS₁0]
      congr 1; ring
    have hS2_eq : Real.sqrt S₂ ^ p = S₂ ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS₂0]
      congr 1; ring
    rw [hsq_eq, ← hS1_eq, ← hS2_eq]
    exact add_rpow_le_two_rpow_mul (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith)
  have hS₁_le_R₀ : S₁ ≤ aegvrR0Sq lam₀ β P₁ w := by
    have ht1 := aegvr_t_sub_tHalf_le hU F_comp ht₀ hlam₀ hβ0 hβ_le1 hw ξ ζ hk ω
    have ht2 := aegvr_prediction_gap U hU.nonempty hU.isClosed hU.convex F_comp ht₀ hlam₀ hβ0
      hw ξ ζ hk ω
    dsimp only [S₁, aegvrR0Sq]
    rw [norm_sub_rev (s k ω) (tH k ω)]
    gcongr
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (aegvrR0Sq_pos hlam₀ hβ0 hβ1 hP₁0 hw)
  have hS₁_pow : S₁ ^ (p / 2) ≤ R₀ ^ (p - 2) * S₁ := by
    rcases eq_or_lt_of_le hS₁0 with hS0 | hSpos
    · rw [← hS0, Real.zero_rpow (by positivity), mul_zero]
    · have hs_le : Real.sqrt S₁ ≤ R₀ := Real.sqrt_le_sqrt hS₁_le_R₀
      have hrp : Real.sqrt S₁ ^ (p - 2) ≤ R₀ ^ (p - 2) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hs_le (by linarith)
      have hsqrt_pos : 0 < Real.sqrt S₁ := Real.sqrt_pos.mpr hSpos
      calc S₁ ^ (p / 2)
          = (Real.sqrt S₁ ^ (2 : ℝ)) ^ (p / 2) := by rw [Real.rpow_two, Real.sq_sqrt hSpos.le]
        _ = Real.sqrt S₁ ^ p := by
            rw [← Real.rpow_mul hsqrt_pos.le]
            congr 1; ring
        _ = Real.sqrt S₁ ^ ((p - 2) + 2) := by congr 1; ring
        _ = Real.sqrt S₁ ^ (p - 2) * Real.sqrt S₁ ^ (2 : ℝ) := Real.rpow_add hsqrt_pos (p - 2) 2
        _ = Real.sqrt S₁ ^ (p - 2) * S₁ := by rw [Real.rpow_two, Real.sq_sqrt hSpos.le]
        _ ≤ R₀ ^ (p - 2) * S₁ := mul_le_mul_of_nonneg_right hrp hSpos.le
  have hS₂_pow : S₂ ^ (p / 2) = (β + (1 - β) / P₁) ^ (p / 2) * dt ^ p := by
    have hp2_mul : ((2 : ℕ) : ℝ) * (p / 2) = p := by norm_num; ring
    dsimp only [S₂]
    rw [Real.mul_rpow (by positivity) (sq_nonneg dt), ← Real.rpow_natCast dt 2,
      ← Real.rpow_mul Metric.infDist_nonneg, hp2_mul]
  have hphi0 := aegvrPhi_nonneg U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ hβ0.le hβ_le1
    hP₁0.le w ξ ζ u_star k ω
  have hrpow2 : aegvrPhi U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω ^ (p / 2) ≤
      ((Real.sqrt S₁ + Real.sqrt S₂) ^ 2) ^ (p / 2) :=
    Real.rpow_le_rpow hphi0 hphi_quad (by positivity)
  refine hrpow1.trans (hrpow2.trans (hsum_rpow.trans ?_))
  calc (2 : ℝ) ^ (p - 1) * (S₁ ^ (p / 2) + S₂ ^ (p / 2))
      ≤ (2 : ℝ) ^ (p - 1) * (R₀ ^ (p - 2) * S₁ + (β + (1 - β) / P₁) ^ (p / 2) * dt ^ p) :=
        mul_le_mul_of_nonneg_left (add_le_add hS₁_pow hS₂_pow.le) (by positivity)
    _ = (2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * S₁ +
          (2 : ℝ) ^ (p - 1) * (β + (1 - β) / P₁) ^ (p / 2) * dt ^ p := by ring

end ConditionalDescent

end Papers.arxiv_2610_14839
