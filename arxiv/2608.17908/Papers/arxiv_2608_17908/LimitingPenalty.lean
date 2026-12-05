module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Papers.arxiv_2608_17908.MarginalizedKernel
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ClusterPt
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Limiting Variational Penalty $Q_\infty$, Lower Semicontinuity, and Fenchel Conjugates

Formalization of Section 2.4 (part 1) and the variational sum-space norm link (Section 2.2,
Eq. (2.5)) of `arXiv:2608.17908v3` under standard Lean axioms:

1. **Extended-real penalties on $L^2(\Omega, \mu)$**: `rkhsNormSqExt` ($\phi$),
   `fixedEffectsIndicator` ($\chi$), `limitingSeminormPenalty`
   ($q_\infty = \phi \mathbin{\square} \chi$, finite on the linear sum
   $\mathcal{H}_K + \mathrm{span}\{x_1, \dots, x_p\}$), `limitingTotalPenalty` ($Q_\infty$),
   `marginalizedSeminormPenalty` ($q_\tau$), and `marginalizedTotalPenalty` ($Q_\tau$).
2. **Pointwise diffuse-prior convergence**: `tendsto_marginalizedSeminormPenalty_atTop` and
   `tendsto_marginalizedTotalPenalty_atTop`.
3. **Convexity, lower semicontinuity, and Fenchel conjugates**:
   `convex_epigraph_limitingTotalPenalty`, `lowerSemicontinuous_limitingTotalPenalty`,
   `inGamma0_limitingTotalPenalty`, `fenchelConjugate_rkhsNormSqExt`,
   `fenchelConjugate_fixedEffectsIndicator`, and `fenchelConjugate_limitingSeminormPenalty`.

## Main declarations

* `Papers.arxiv_2608_17908.rkhsNormSqExt`,
  `Papers.arxiv_2608_17908.fixedEffectsIndicator`,
  `Papers.arxiv_2608_17908.limitingSeminormPenalty`,
  `Papers.arxiv_2608_17908.limitingTotalPenalty`,
  `Papers.arxiv_2608_17908.marginalizedSeminormPenalty`,
  `Papers.arxiv_2608_17908.marginalizedTotalPenalty`,
  `Papers.arxiv_2608_17908.marginalizedSeminormPenalty_rkhsToLpCLM`.
* `Papers.arxiv_2608_17908.tendsto_marginalizedSeminormPenalty_atTop`,
  `Papers.arxiv_2608_17908.tendsto_marginalizedTotalPenalty_atTop`.
* `Papers.arxiv_2608_17908.convex_epigraph_limitingSeminormPenalty`,
  `Papers.arxiv_2608_17908.lowerSemicontinuous_limitingSeminormPenalty`,
  `Papers.arxiv_2608_17908.convex_epigraph_limitingTotalPenalty`,
  `Papers.arxiv_2608_17908.lowerSemicontinuous_limitingTotalPenalty`,
  `Papers.arxiv_2608_17908.inGamma0_limitingTotalPenalty`.
* `Papers.arxiv_2608_17908.fenchelConjugate_rkhsNormSqExt`,
  `Papers.arxiv_2608_17908.fenchelConjugate_fixedEffectsIndicator`,
  `Papers.arxiv_2608_17908.fenchelConjugate_limitingSeminormPenalty`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Section 2.2 (Eq. (2.5)): `marginalizedSeminormPenalty_rkhsToLpCLM`.
  - Section 2.4 (Eq. (2.11)–(2.13)):
    `marginalizedTotalPenalty`, `limitingTotalPenalty`, `limitingTotalPenalty_ne_top_iff`,
    `tendsto_marginalizedSeminormPenalty_atTop`, `tendsto_marginalizedTotalPenalty_atTop`.
  - Lemma 2.2:
    `convex_epigraph_limitingTotalPenalty`, `lowerSemicontinuous_limitingSeminormPenalty`,
    `lowerSemicontinuous_limitingTotalPenalty`, `inGamma0_limitingTotalPenalty`.
  - Proposition 2.2 proof (Eq. (2.14)–(2.18)):
    `fenchelConjugate_rkhsNormSqExt`, `fenchelConjugate_fixedEffectsIndicator`,
    `fenchelConjugate_limitingSeminormPenalty`.
-/

namespace Papers.arxiv_2608_17908

public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Topology
open scoped InnerProductSpace

noncomputable section
private lemma exists_coe_eq {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) : ∃ r : ℝ, (r : EReal) = u :=
  ⟨u.toReal, EReal.coe_toReal ht hb⟩
private lemma le_coe_of_forall_pos_le_add {u : EReal} (hb : u ≠ ⊥) {r : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → u ≤ ((r + ε : ℝ) : EReal)) : u ≤ (r : EReal) := by
  obtain ⟨t, ht⟩ := exists_coe_eq hb
    (ne_top_of_le_ne_top (EReal.coe_ne_top (r + 1)) (h 1 zero_lt_one))
  rw [← ht, EReal.coe_le_coe_iff]; by_contra! hgt
  have hmid := h ((t - r) / 2) (by linarith); rw [← ht, EReal.coe_le_coe_iff] at hmid; linarith

section ExtendedRKHSPenalty

variable {H_K E : Type*} [NormedAddCommGroup H_K] [NormedSpace ℝ H_K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real RKHS squared-norm penalty pulled back along `ι_K : H_K →L[ℝ] E`. -/
def rkhsNormSqExt (ι_K : H_K →L[ℝ] E) (g : E) : EReal :=
  ⨅ (g₀ : H_K) (_ : ι_K g₀ = g), ((‖g₀‖ ^ 2 : ℝ) : EReal)
theorem rkhsNormSqExt_def (ι_K : H_K →L[ℝ] E) :
    rkhsNormSqExt ι_K = fun g ↦ ⨅ (g₀ : H_K) (_ : ι_K g₀ = g), ((‖g₀‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp, grind =]
theorem rkhsNormSqExt_apply (ι_K : H_K →L[ℝ] E) (g : E) :
    rkhsNormSqExt ι_K g = ⨅ (g₀ : H_K) (_ : ι_K g₀ = g), ((‖g₀‖ ^ 2 : ℝ) : EReal) := by rfl

/-- `rkhsNormSqExt ι_K` is everywhere nonnegative. -/
theorem rkhsNormSqExt_nonneg (ι_K : H_K →L[ℝ] E) (g : E) : 0 ≤ rkhsNormSqExt ι_K g :=
  le_iInf₂ fun g₀ _ ↦ EReal.coe_nonneg.2 (sq_nonneg ‖g₀‖)

/-- `rkhsNormSqExt ι_K` never takes the value `⊥`. -/
theorem rkhsNormSqExt_ne_bot (ι_K : H_K →L[ℝ] E) (g : E) : rkhsNormSqExt ι_K g ≠ ⊥ := fun hb ↦
  EReal.coe_ne_bot 0 (le_bot_iff.1 ((rkhsNormSqExt_nonneg ι_K g).trans_eq hb))

/-- Any preimage `g₀` with `ι_K g₀ = g` bounds `rkhsNormSqExt ι_K g` above by `‖g₀‖ ^ 2`. -/
theorem rkhsNormSqExt_le_of_eq {ι_K : H_K →L[ℝ] E} {g : E} {g₀ : H_K} (hg : ι_K g₀ = g) :
    rkhsNormSqExt ι_K g ≤ ((‖g₀‖ ^ 2 : ℝ) : EReal) := iInf₂_le g₀ hg

/-- When `ι_K` is injective, `rkhsNormSqExt ι_K (ι_K g₀) = ‖g₀‖ ^ 2`. -/
theorem rkhsNormSqExt_apply_of_injective {ι_K : H_K →L[ℝ] E} (hι : Function.Injective ι_K)
    (g₀ : H_K) : rkhsNormSqExt ι_K (ι_K g₀) = ((‖g₀‖ ^ 2 : ℝ) : EReal) :=
  le_antisymm (rkhsNormSqExt_le_of_eq rfl) (le_iInf₂ fun _ hu ↦ by rw [hι hu])

/-- Outside `Set.range ι_K`, `rkhsNormSqExt ι_K g = ⊤`. -/
theorem rkhsNormSqExt_eq_top_of_notMem {ι_K : H_K →L[ℝ] E} {g : E} (hg : g ∉ Set.range ι_K) :
    rkhsNormSqExt ι_K g = ⊤ := eq_top_iff.2 (le_iInf₂ fun g₀ hg₀ ↦ absurd ⟨g₀, hg₀⟩ hg)

/-- `rkhsNormSqExt ι_K g` is finite if and only if `g ∈ Set.range ι_K`. -/
theorem rkhsNormSqExt_ne_top_iff (ι_K : H_K →L[ℝ] E) (g : E) :
    rkhsNormSqExt ι_K g ≠ ⊤ ↔ g ∈ Set.range ι_K :=
  ⟨fun hnt ↦ by_contra fun hg ↦ hnt (rkhsNormSqExt_eq_top_of_notMem hg),
    fun ⟨_, hg₀⟩ ↦ ne_top_of_le_ne_top (EReal.coe_ne_top _) (rkhsNormSqExt_le_of_eq hg₀)⟩

/-- `rkhsNormSqExt ι_K` vanishes at `0`. -/
theorem rkhsNormSqExt_zero (ι_K : H_K →L[ℝ] E) : rkhsNormSqExt ι_K 0 = 0 :=
  le_antisymm (by simpa using rkhsNormSqExt_le_of_eq (map_zero ι_K)) (rkhsNormSqExt_nonneg ι_K 0)

/-- The real epigraph of `rkhsNormSqExt ι_K` is convex in `E × ℝ`. -/
theorem convex_epigraph_rkhsNormSqExt (ι_K : H_K →L[ℝ] E) :
    Convex ℝ {q : E × ℝ | rkhsNormSqExt ι_K q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨g₁, r₁⟩ h₁ ⟨g₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using h₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simpa using h₁
  refine le_coe_of_forall_pos_le_add (rkhsNormSqExt_ne_bot ι_K _) fun ε hε ↦ ?_
  have hlt₁ := h₁.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₁ hε))
  have hlt₂ := h₂.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r₂ hε))
  rw [rkhsNormSqExt_apply, iInf_lt_iff] at hlt₁ hlt₂
  obtain ⟨u₁, hu₁⟩ := hlt₁; obtain ⟨u₂, hu₂⟩ := hlt₂; rw [iInf_lt_iff] at hu₁ hu₂
  obtain ⟨hu₁_eq, hu₁_lt⟩ := hu₁; obtain ⟨hu₂_eq, hu₂_lt⟩ := hu₂
  rw [EReal.coe_lt_coe_iff] at hu₁_lt hu₂_lt
  refine (rkhsNormSqExt_le_of_eq (g₀ := a • u₁ + b • u₂)
    (by rw [map_add, map_smul, map_smul, hu₁_eq, hu₂_eq])).trans (EReal.coe_le_coe_iff.2 ?_)
  have htri : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hid : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
      a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by linear_combination (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) * hab.symm
  have hcomb : a * (r₁ + ε) + b * (r₂ + ε) = a * r₁ + b * r₂ + ε := by linear_combination ε * hab
  nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), mul_nonneg ha hb, mul_lt_mul_of_pos_left hu₁_lt ha_pos,
    mul_lt_mul_of_pos_left hu₂_lt hb_pos]

end ExtendedRKHSPenalty

section PenaltyDefinitions
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K Ω ℝ] {p : ℕ}

section FixedEffects
variable (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Characteristic indicator of `Set.range (fixedEffectsLpCLM X μ)` in `Lp ℝ 2 μ`. -/
def fixedEffectsIndicator (f : Lp ℝ 2 μ) : EReal :=
  VariationalAnalysis.charIndicator (Set.range (fixedEffectsLpCLM X μ)) f
theorem fixedEffectsIndicator_def : fixedEffectsIndicator X μ =
    VariationalAnalysis.charIndicator (Set.range (fixedEffectsLpCLM X μ)) := by rfl
@[simp, grind =]
theorem fixedEffectsIndicator_apply (f : Lp ℝ 2 μ) : fixedEffectsIndicator X μ f =
    VariationalAnalysis.charIndicator (Set.range (fixedEffectsLpCLM X μ)) f := by rfl

/-- `fixedEffectsIndicator` never takes the value `⊥`. -/
theorem fixedEffectsIndicator_ne_bot (f : Lp ℝ 2 μ) : fixedEffectsIndicator X μ f ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot _ f

/-- `fixedEffectsIndicator` is everywhere nonnegative. -/
theorem fixedEffectsIndicator_nonneg (f : Lp ℝ 2 μ) : 0 ≤ fixedEffectsIndicator X μ f :=
  VariationalAnalysis.charIndicator_nonneg _ f

/-- `fixedEffectsIndicator` vanishes at `0`. -/
theorem fixedEffectsIndicator_zero : fixedEffectsIndicator X μ 0 = 0 :=
  VariationalAnalysis.charIndicator_of_mem ⟨0, map_zero _⟩

/-- The real epigraph of `fixedEffectsIndicator X μ` is convex in `Lp ℝ 2 μ × ℝ`. -/
theorem convex_epigraph_fixedEffectsIndicator :
    Convex ℝ {q : Lp ℝ 2 μ × ℝ | fixedEffectsIndicator X μ q.1 ≤ (q.2 : EReal)} := by
  rw [fixedEffectsIndicator_def, VariationalAnalysis.convex_epigraph_charIndicator_iff]
  exact (LinearMap.range (fixedEffectsLpCLM X μ).toLinearMap).convex

/-- Orthogonality to `Set.range (fixedEffectsLpCLM X μ)` iff `(X_Lp).adjoint v = 0`. -/
theorem adjoint_fixedEffectsLpCLM_eq_zero_iff (v : Lp ℝ 2 μ) :
    (fixedEffectsLpCLM X μ).adjoint v = 0 ↔
      ∀ β : EuclideanSpace ℝ (Fin p), ⟪v, fixedEffectsLpCLM X μ β⟫_ℝ = 0 :=
  ⟨fun hv β ↦ by rw [real_inner_comm, ← adjoint_inner_right, hv, inner_zero_right],
    fun hv ↦ ext_inner_right ℝ fun β ↦ by rw [adjoint_inner_left, hv β, inner_zero_left]⟩

/-- Fenchel conjugate of `fixedEffectsIndicator X μ` equals the characteristic indicator of
`ker (fixedEffectsLpCLM X μ).adjoint`. -/
theorem fenchelConjugate_fixedEffectsIndicator (h : Lp ℝ 2 μ) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ)) (fixedEffectsIndicator X μ) h =
      VariationalAnalysis.charIndicator {v | (fixedEffectsLpCLM X μ).adjoint v = 0} h := by
  rw [fixedEffectsIndicator_def, VariationalAnalysis.fenchelConjugate_charIndicator,
    VariationalAnalysis.supportFun_apply]
  set w := (fixedEffectsLpCLM X μ).adjoint h
  have h0 : (0 : Lp ℝ 2 μ) ∈ Set.range (fixedEffectsLpCLM X μ) := ⟨0, map_zero _⟩
  by_cases hw : w = 0
  · rw [VariationalAnalysis.charIndicator_of_mem hw]
    refine le_antisymm (iSup₂_le fun z ⟨β, hβ⟩ ↦ ?_)
      (by simpa using le_biSup (fun z ↦ (innerₗ (Lp ℝ 2 μ) z h : EReal)) h0)
    rw [← hβ, innerₗ_apply_apply, ← adjoint_inner_right]
    change (⟪β, w⟫_ℝ : EReal) ≤ 0; rw [hw, inner_zero_right, EReal.coe_zero]
  · rw [VariationalAnalysis.charIndicator_of_notMem hw, eq_top_iff]; by_contra hnot
    have hle0 : (0 : EReal) ≤ ⨆ z ∈ Set.range (fixedEffectsLpCLM X μ),
        (innerₗ (Lp ℝ 2 μ) z h : EReal) := by
      simpa using le_biSup (fun z ↦ (innerₗ (Lp ℝ 2 μ) z h : EReal)) h0
    obtain ⟨M, hM⟩ := exists_coe_eq
      (fun hb ↦ EReal.coe_ne_bot 0 (le_bot_iff.1 (hle0.trans_eq hb)))
      (fun htop ↦ hnot (top_le_iff.mpr htop))
    let β : EuclideanSpace ℝ (Fin p) := ((M + 1) / ‖w‖ ^ 2) • w
    have hval : innerₗ (Lp ℝ 2 μ) (fixedEffectsLpCLM X μ β) h = M + 1 := by
      rw [innerₗ_apply_apply, ← adjoint_inner_right]; change ⟪β, w⟫_ℝ = M + 1
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne']
    have hle := le_biSup (fun z ↦ (innerₗ (Lp ℝ 2 μ) z h : EReal))
      (Set.mem_range_self (f := fixedEffectsLpCLM X μ) β)
    rw [hval, ← hM, EReal.coe_le_coe_iff] at hle; linarith

end FixedEffects

section SeminormOps

variable (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
  (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))

/-- Limiting seminorm penalty as the infimal convolution of `rkhsNormSqExt` and
`fixedEffectsIndicator`. -/
def limitingSeminormPenalty (f : Lp ℝ 2 μ) : EReal :=
  VariationalAnalysis.infConv (rkhsNormSqExt (rkhsToLpCLM (H_K := H_K) μ hk_eq))
    (fixedEffectsIndicator X μ) f
theorem limitingSeminormPenalty_def : limitingSeminormPenalty (H_K := H_K) μ hk_eq X =
    VariationalAnalysis.infConv (rkhsNormSqExt (rkhsToLpCLM (H_K := H_K) μ hk_eq))
      (fixedEffectsIndicator X μ) := by rfl
@[simp, grind =]
theorem limitingSeminormPenalty_apply (f : Lp ℝ 2 μ) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f = VariationalAnalysis.infConv
      (rkhsNormSqExt (rkhsToLpCLM (H_K := H_K) μ hk_eq)) (fixedEffectsIndicator X μ) f := by rfl

/-- Explicit infimum formula for `limitingSeminormPenalty` over `ι_K g₀ + X_Lp β = f`. -/
theorem limitingSeminormPenalty_eq_iInf (f : Lp ℝ 2 μ) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f = ⨅ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p))
      (_ : rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f),
      ((‖g₀‖ ^ 2 : ℝ) : EReal) := by
  set ι_K := rkhsToLpCLM (H_K := H_K) μ hk_eq
  refine le_antisymm (le_iInf₂ fun g₀ β ↦ le_iInf fun hdec ↦ ?_) ?_
  · refine (VariationalAnalysis.infConv_le_add (rkhsNormSqExt ι_K) (fixedEffectsIndicator X μ)
      f (ι_K g₀)).trans ?_
    have hmem : f - ι_K g₀ ∈ Set.range (fixedEffectsLpCLM X μ) := ⟨β, by rw [← hdec]; abel⟩
    rw [fixedEffectsIndicator_apply, VariationalAnalysis.charIndicator_of_mem hmem, add_zero]
    exact rkhsNormSqExt_le_of_eq rfl
  · rw [limitingSeminormPenalty_apply, VariationalAnalysis.le_infConv_iff]; intro z
    by_cases hmem : f - z ∈ Set.range (fixedEffectsLpCLM X μ)
    · obtain ⟨β, hβ⟩ := hmem
      have hmem' : f - z ∈ Set.range (fixedEffectsLpCLM X μ) := ⟨β, hβ⟩
      rw [fixedEffectsIndicator_apply, VariationalAnalysis.charIndicator_of_mem hmem',
        add_zero, rkhsNormSqExt_apply]
      exact le_iInf₂ fun g₀ hg₀ ↦ iInf₂_le_of_le g₀ β (iInf_le _ (by rw [hg₀, hβ]; abel))
    · rw [fixedEffectsIndicator_apply, VariationalAnalysis.charIndicator_of_notMem hmem,
        EReal.add_top_of_ne_bot (rkhsNormSqExt_ne_bot ι_K z)]
      exact le_top

/-- `limitingSeminormPenalty` is everywhere nonnegative. -/
theorem limitingSeminormPenalty_nonneg (f : Lp ℝ 2 μ) :
    0 ≤ limitingSeminormPenalty (H_K := H_K) μ hk_eq X f := by
  rw [limitingSeminormPenalty_eq_iInf]
  exact le_iInf₂ fun g₀ _ ↦ le_iInf fun _ ↦ EReal.coe_nonneg.2 (sq_nonneg ‖g₀‖)

/-- `limitingSeminormPenalty` never takes the value `⊥`. -/
theorem limitingSeminormPenalty_ne_bot (f : Lp ℝ 2 μ) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f ≠ ⊥ := fun hb ↦
  EReal.coe_ne_bot 0 (le_bot_iff.1 ((limitingSeminormPenalty_nonneg μ hk_eq X f).trans_eq hb))

/-- Any decomposition `ι_K g₀ + X_Lp β = f` bounds `limitingSeminormPenalty` by `‖g₀‖ ^ 2`. -/
theorem limitingSeminormPenalty_le_of_eq {f : Lp ℝ 2 μ} {g₀ : H_K} {β : EuclideanSpace ℝ (Fin p)}
    (hdec : rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f ≤ ((‖g₀‖ ^ 2 : ℝ) : EReal) := by
  rw [limitingSeminormPenalty_eq_iInf]; exact iInf₂_le_of_le g₀ β (iInf_le _ hdec)

/-- `limitingSeminormPenalty` vanishes at `0`. -/
theorem limitingSeminormPenalty_zero : limitingSeminormPenalty (H_K := H_K) μ hk_eq X 0 = 0 :=
  le_antisymm
    (by simpa using limitingSeminormPenalty_le_of_eq μ hk_eq X (g₀ := 0) (β := 0) (by simp))
    (limitingSeminormPenalty_nonneg μ hk_eq X 0)

/-- Effective domain of `limitingSeminormPenalty`: finite iff `f = ι_K g₀ + X_Lp β`. -/
theorem limitingSeminormPenalty_ne_top_iff (f : Lp ℝ 2 μ) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f ≠ ⊤ ↔ ∃ (g₀ : H_K)
      (β : EuclideanSpace ℝ (Fin p)), rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ +
        fixedEffectsLpCLM X μ β = f := by
  refine ⟨fun hnt ↦ by_contra fun hno ↦ hnt ?_, fun ⟨_, _, hdec⟩ ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (limitingSeminormPenalty_le_of_eq μ hk_eq X hdec)⟩
  rw [limitingSeminormPenalty_eq_iInf, eq_top_iff]
  exact le_iInf₂ fun g₀ β ↦ le_iInf fun hdec ↦ absurd ⟨g₀, β, hdec⟩ hno

/-- Finite-parameter marginalized seminorm penalty minimizing `‖g₀‖ ^ 2 + τ⁻² * ‖β‖ ^ 2`. -/
def marginalizedSeminormPenalty (τ : ℝ) (f : Lp ℝ 2 μ) : EReal :=
  ⨅ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p))
    (_ : rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f),
    ((‖g₀‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2 : ℝ) : EReal)
theorem marginalizedSeminormPenalty_def (τ : ℝ) :
    marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ = fun f ↦
      ⨅ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p))
        (_ : rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f),
        ((‖g₀‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp, grind =]
theorem marginalizedSeminormPenalty_apply (τ : ℝ) (f : Lp ℝ 2 μ) :
    marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f =
      ⨅ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p))
        (_ : rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f),
        ((‖g₀‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2 : ℝ) : EReal) := by rfl

/-- `marginalizedSeminormPenalty` is everywhere nonnegative. -/
theorem marginalizedSeminormPenalty_nonneg (τ : ℝ) (f : Lp ℝ 2 μ) :
    0 ≤ marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f :=
  le_iInf₂ fun _ _ ↦ le_iInf fun _ ↦ EReal.coe_nonneg.2 (by positivity)

/-- `marginalizedSeminormPenalty` never takes the value `⊥`. -/
theorem marginalizedSeminormPenalty_ne_bot (τ : ℝ) (f : Lp ℝ 2 μ) :
    marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot 0
  (le_bot_iff.1 ((marginalizedSeminormPenalty_nonneg μ hk_eq X τ f).trans_eq hb))

/-- Monotonicity lower bound comparing the limiting and marginalized seminorm penalties. -/
theorem limitingSeminormPenalty_le_marginalizedSeminormPenalty (τ : ℝ) (f : Lp ℝ 2 μ) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f ≤
      marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f := by
  rw [limitingSeminormPenalty_eq_iInf, marginalizedSeminormPenalty_apply]
  refine iInf₂_mono fun g₀ β ↦ iInf_mono fun _ ↦ EReal.coe_le_coe_iff.2 ?_
  linarith [show (0 : ℝ) ≤ (1 / τ ^ 2) * ‖β‖ ^ 2 by positivity]

/-- Any decomposition bounds `marginalizedSeminormPenalty` above by `‖g₀‖ ^ 2 + τ⁻² * ‖β‖ ^ 2`. -/
theorem marginalizedSeminormPenalty_le_of_eq (τ : ℝ) {f : Lp ℝ 2 μ} {g₀ : H_K}
    {β : EuclideanSpace ℝ (Fin p)}
    (hdec : rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f) :
    marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f ≤
      ((‖g₀‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2 : ℝ) : EReal) := iInf₂_le_of_le g₀ β (iInf_le _ hdec)

/-- Epigraphical convexity of `limitingSeminormPenalty`. -/
theorem convex_epigraph_limitingSeminormPenalty : Convex ℝ
    {q : Lp ℝ 2 μ × ℝ | limitingSeminormPenalty (H_K := H_K) μ hk_eq X q.1 ≤ (q.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_infConv (rkhsNormSqExt_ne_bot _)
    (fixedEffectsIndicator_ne_bot X μ) (convex_epigraph_rkhsNormSqExt _)
    (convex_epigraph_fixedEffectsIndicator X μ)

end SeminormOps

section TotalOps

variable (c γ : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
  (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))

/-- Limiting total penalty `(c / 2) * ‖f‖ ^ 2 + (γ / 2) * limitingSeminormPenalty μ hk_eq X f`. -/
def limitingTotalPenalty (f : Lp ℝ 2 μ) : EReal := (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal) +
  ((γ / 2 : ℝ) : EReal) * limitingSeminormPenalty (H_K := H_K) μ hk_eq X f
theorem limitingTotalPenalty_def : limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X = fun f ↦
    (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal) +
      ((γ / 2 : ℝ) : EReal) * limitingSeminormPenalty (H_K := H_K) μ hk_eq X f := by rfl
@[simp, grind =]
theorem limitingTotalPenalty_apply (f : Lp ℝ 2 μ) :
    limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f = (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal) +
      ((γ / 2 : ℝ) : EReal) * limitingSeminormPenalty (H_K := H_K) μ hk_eq X f := by rfl

/-- Rewriting `limitingTotalPenalty` in terms of `VariationalAnalysis.halfNormSq`. -/
theorem limitingTotalPenalty_eq_add_halfNormSq (f : Lp ℝ 2 μ) :
    limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f =
      (c : EReal) * VariationalAnalysis.halfNormSq f +
        ((γ / 2 : ℝ) : EReal) * limitingSeminormPenalty (H_K := H_K) μ hk_eq X f := by
  rw [limitingTotalPenalty_apply, VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]
  congr 2; ring

/-- `limitingTotalPenalty` vanishes at `0`. -/
theorem limitingTotalPenalty_zero : limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X 0 = 0 := by
  rw [limitingTotalPenalty_apply, limitingSeminormPenalty_zero]; simp

/-- Finite-parameter marginalized total penalty `(c / 2) * ‖f‖ ^ 2 + (γ / 2) * q_τ(f)`. -/
def marginalizedTotalPenalty (τ : ℝ) (f : Lp ℝ 2 μ) : EReal := (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal) +
  ((γ / 2 : ℝ) : EReal) * marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f
theorem marginalizedTotalPenalty_def (τ : ℝ) :
    marginalizedTotalPenalty (H_K := H_K) c γ μ hk_eq X τ = fun f ↦
      (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal) +
        ((γ / 2 : ℝ) : EReal) * marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f := by rfl
@[simp, grind =]
theorem marginalizedTotalPenalty_apply (τ : ℝ) (f : Lp ℝ 2 μ) :
    marginalizedTotalPenalty (H_K := H_K) c γ μ hk_eq X τ f =
      (((c / 2) * ‖f‖ ^ 2 : ℝ) : EReal) +
        ((γ / 2 : ℝ) : EReal) * marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f := by rfl

end TotalOps

/-- For `0 ≤ c` and `0 ≤ γ`, `limitingTotalPenalty` is everywhere nonnegative. -/
theorem limitingTotalPenalty_nonneg {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (f : Lp ℝ 2 μ) :
    0 ≤ limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f :=
  add_nonneg (EReal.coe_nonneg.2 (by positivity))
    (mul_nonneg (EReal.coe_nonneg.2 (by positivity)) (limitingSeminormPenalty_nonneg μ hk_eq X f))

/-- For `0 ≤ γ`, `limitingTotalPenalty` never takes the value `⊥`. -/
theorem limitingTotalPenalty_ne_bot (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (f : Lp ℝ 2 μ) :
    limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f ≠ ⊥ := by
  refine EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, fun hb ↦ ?_⟩
  have hnn := mul_nonneg (EReal.coe_nonneg.2 (by positivity : 0 ≤ γ / 2))
    (limitingSeminormPenalty_nonneg (H_K := H_K) μ hk_eq X f)
  exact EReal.coe_ne_bot 0 (le_bot_iff.1 (hnn.trans_eq hb))

/-- For `0 < γ`, `limitingTotalPenalty` is finite iff `f = ι_K g₀ + X_Lp β`. -/
theorem limitingTotalPenalty_ne_top_iff (c : ℝ) {γ : ℝ} (hγ : 0 < γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (f : Lp ℝ 2 μ) :
    limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f ≠ ⊤ ↔ ∃ (g₀ : H_K)
      (β : EuclideanSpace ℝ (Fin p)), rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ +
        fixedEffectsLpCLM X μ β = f := by
  rw [limitingTotalPenalty_apply, ← limitingSeminormPenalty_ne_top_iff μ hk_eq X f]
  refine ⟨fun hnt htop ↦ hnt (by rw [htop, EReal.coe_mul_top_of_pos (half_pos hγ),
    EReal.coe_add_top]), fun hnt ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_coe_eq (limitingSeminormPenalty_ne_bot (H_K := H_K) μ hk_eq X f) hnt
  rw [← hr, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _

/-- Identification of `marginalizedSeminormPenalty` on the RKHS of `marginalizedKernel` with
`‖f_τ‖ ^ 2` under `[μ.IsOpenPosMeasure]` and injective `X`. -/
theorem marginalizedSeminormPenalty_rkhsToLpCLM {H_Kτ : Type*} [NormedAddCommGroup H_Kτ]
    [InnerProductSpace ℝ H_Kτ] [CompleteSpace H_Kτ] [RKHS ℝ H_Kτ Ω ℝ]
    (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) {τ : ℝ} (hτ : 0 < τ) (hX : Function.Injective X)
    (hkτ_eq : ∀ s t, RKHS.kernel H_Kτ s t 1 = marginalizedKernel k X τ (s, t)) (f_τ : H_Kτ) :
    marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ
        (rkhsToLpCLM (H_K := H_Kτ) μ hkτ_eq f_τ) = ((‖f_τ‖ ^ 2 : ℝ) : EReal) := by
  let S : Set ℝ := {r : ℝ | ∃ (g : H_K) (β : EuclideanSpace ℝ (Fin p)),
    (∀ s, f_τ s = g s + X β s) ∧ r = ‖g‖ ^ 2 + (1 / τ ^ 2) * ‖β‖ ^ 2}
  have hS_ne : S.Nonempty := let ⟨g, β, hdec⟩ :=
    (exists_coe_eq_marginalizedKernel_iff k X hτ hX hk_eq hkτ_eq (⇑f_τ)).1 ⟨f_τ, rfl⟩
    ⟨_, g, β, hdec, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨_, _, _, rfl⟩; positivity⟩
  have hnorm_eq := norm_sq_marginalizedKernel_eq_sInf k X hτ hX hk_eq hkτ_eq f_τ
  have hdec_iff (g : H_K) (β : EuclideanSpace ℝ (Fin p)) :
      rkhsToLpCLM (H_K := H_K) μ hk_eq g + fixedEffectsLpCLM X μ β =
          rkhsToLpCLM (H_K := H_Kτ) μ hkτ_eq f_τ ↔ ∀ s, f_τ s = g s + X β s := by
    rw [rkhsToLpCLM_apply, fixedEffectsLpCLM_apply, rkhsToLpCLM_apply, ← map_add,
      (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) μ).eq_iff, ContinuousMap.ext_iff]
    simp only [ContinuousMap.add_apply, rkhsToContCLM_apply]
    exact ⟨fun h s ↦ (h s).symm, fun h s ↦ (h s).symm⟩
  refine le_antisymm
      (le_coe_of_forall_pos_le_add (marginalizedSeminormPenalty_ne_bot μ hk_eq X τ _)
        fun ε hε ↦ ?_) <| by
    rw [marginalizedSeminormPenalty_apply]
    exact le_iInf₂ fun g β ↦ le_iInf fun hdec ↦ EReal.coe_le_coe_iff.2 <| by
      rw [hnorm_eq]; exact csInf_le hS_bdd ⟨g, β, (hdec_iff g β).1 hdec, rfl⟩
  obtain ⟨r, ⟨g, β, hdec, rfl⟩, hr_lt⟩ :=
    (csInf_lt_iff hS_bdd hS_ne).1 (by rw [← hnorm_eq]; exact lt_add_of_pos_right _ hε)
  exact (marginalizedSeminormPenalty_le_of_eq μ hk_eq X τ ((hdec_iff g β).2 hdec)).trans
    (EReal.coe_le_coe_iff.2 hr_lt.le)

/-- Exact evaluation of `marginalizedTotalPenalty` on `rkhsToLpCLM (H_K := H_Kτ) μ hkτ_eq f_τ`. -/
theorem marginalizedTotalPenalty_rkhsToLpCLM {H_Kτ : Type*} [NormedAddCommGroup H_Kτ]
    [InnerProductSpace ℝ H_Kτ] [CompleteSpace H_Kτ] [RKHS ℝ H_Kτ Ω ℝ]
    (c γ : ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) {τ : ℝ} (hτ : 0 < τ) (hX : Function.Injective X)
    (hkτ_eq : ∀ s t, RKHS.kernel H_Kτ s t 1 = marginalizedKernel k X τ (s, t)) (f_τ : H_Kτ) :
    marginalizedTotalPenalty (H_K := H_K) c γ μ hk_eq X τ
        (rkhsToLpCLM (H_K := H_Kτ) μ hkτ_eq f_τ) =
      (((c / 2) * ‖rkhsToLpCLM (H_K := H_Kτ) μ hkτ_eq f_τ‖ ^ 2 +
        (γ / 2) * ‖f_τ‖ ^ 2 : ℝ) : EReal) := by
  rw [marginalizedTotalPenalty_apply,
    marginalizedSeminormPenalty_rkhsToLpCLM μ hk_eq X hτ hX hkτ_eq f_τ,
    ← EReal.coe_mul, ← EReal.coe_add]

section Convergence
variable (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
  (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
  (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
private lemma marginalizedSeminormPenalty_toReal_coe {f : Lp ℝ 2 μ}
    (hdom : ∃ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p)),
      rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f) (τ : ℝ) :
    ((marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f).toReal : EReal) =
      marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f := let ⟨_, _, hdec⟩ := hdom
  EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (marginalizedSeminormPenalty_le_of_eq μ hk_eq X τ hdec))
    (marginalizedSeminormPenalty_ne_bot μ hk_eq X τ f)
private lemma limitingSeminormPenalty_eq_top_of_not {f : Lp ℝ 2 μ}
    (hno : ¬ ∃ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p)),
      rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f) :
    limitingSeminormPenalty (H_K := H_K) μ hk_eq X f = ⊤ :=
  by_contra fun hnt ↦ hno ((limitingSeminormPenalty_ne_top_iff μ hk_eq X f).1 hnt)
private lemma marginalizedSeminormPenalty_eq_top_of_not {f : Lp ℝ 2 μ}
    (hno : ¬ ∃ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p)),
      rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f) (τ : ℝ) :
    marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f = ⊤ :=
  eq_top_iff.2 (le_iInf₂ fun g₀ β ↦ le_iInf fun hdec ↦ absurd ⟨g₀, β, hdec⟩ hno)
private lemma tendsto_toReal_marginalizedSeminormPenalty_atTop {f : Lp ℝ 2 μ}
    (hdom : ∃ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p)),
      rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f) :
    Tendsto (fun τ ↦ (marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f).toReal)
      atTop (𝓝 (limitingSeminormPenalty (H_K := H_K) μ hk_eq X f).toReal) := by
  set r_inf : ℝ := (limitingSeminormPenalty (H_K := H_K) μ hk_eq X f).toReal
  have hr_inf := EReal.coe_toReal ((limitingSeminormPenalty_ne_top_iff μ hk_eq X f).2 hdom)
    (limitingSeminormPenalty_ne_bot μ hk_eq X f)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlt : limitingSeminormPenalty (H_K := H_K) μ hk_eq X f <
      ((r_inf + ε / 2 : ℝ) : EReal) := by rw [← hr_inf, EReal.coe_lt_coe_iff]; linarith
  rw [limitingSeminormPenalty_eq_iInf, iInf_lt_iff] at hlt
  obtain ⟨g₀, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨β, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt; obtain ⟨hdec, hgn⟩ := hlt; rw [EReal.coe_lt_coe_iff] at hgn
  have htau : Tendsto (fun τ : ℝ ↦ (1 / τ ^ 2) * ‖β‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_pow_atTop (n := 2) (by decide))).mul (tendsto_const_nhds (x := ‖β‖ ^ 2))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htau (ε / 2) (half_pos hε)
  refine ⟨N, fun τ hτ ↦ ?_⟩
  have hfin := marginalizedSeminormPenalty_toReal_coe μ hk_eq X hdom τ
  have hlo : r_inf ≤ (marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f).toReal := by
    rw [← EReal.coe_le_coe_iff, hr_inf, hfin]
    exact limitingSeminormPenalty_le_marginalizedSeminormPenalty μ hk_eq X τ f
  have htail := hN τ hτ; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail
  have hhi := marginalizedSeminormPenalty_le_of_eq μ hk_eq X τ hdec
  rw [← hfin, EReal.coe_le_coe_iff] at hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Pointwise convergence of `marginalizedSeminormPenalty` to `limitingSeminormPenalty` at `∞`. -/
theorem tendsto_marginalizedSeminormPenalty_atTop (f : Lp ℝ 2 μ) :
    Tendsto (fun τ ↦ marginalizedSeminormPenalty (H_K := H_K) μ hk_eq X τ f)
      atTop (𝓝 (limitingSeminormPenalty (H_K := H_K) μ hk_eq X f)) := by
  by_cases hdom : ∃ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p)),
      rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f
  · rw [← EReal.coe_toReal ((limitingSeminormPenalty_ne_top_iff μ hk_eq X f).2 hdom)
      (limitingSeminormPenalty_ne_bot μ hk_eq X f)]
    exact ((continuous_coe_real_ereal.tendsto _).comp
      (tendsto_toReal_marginalizedSeminormPenalty_atTop μ hk_eq X hdom)).congr
      (marginalizedSeminormPenalty_toReal_coe μ hk_eq X hdom)
  · simp_rw [limitingSeminormPenalty_eq_top_of_not μ hk_eq X hdom,
      marginalizedSeminormPenalty_eq_top_of_not μ hk_eq X hdom]; exact tendsto_const_nhds
end Convergence

/-- Pointwise convergence of `marginalizedTotalPenalty` to `limitingTotalPenalty` for `0 ≤ γ`. -/
theorem tendsto_marginalizedTotalPenalty_atTop (c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) (f : Lp ℝ 2 μ) :
    Tendsto (fun τ ↦ marginalizedTotalPenalty (H_K := H_K) c γ μ hk_eq X τ f)
      atTop (𝓝 (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f)) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp [marginalizedTotalPenalty_apply, limitingTotalPenalty_apply]
  by_cases hdom : ∃ (g₀ : H_K) (β : EuclideanSpace ℝ (Fin p)),
      rkhsToLpCLM (H_K := H_K) μ hk_eq g₀ + fixedEffectsLpCLM X μ β = f
  · have hr_inf := EReal.coe_toReal ((limitingSeminormPenalty_ne_top_iff μ hk_eq X f).2 hdom)
      (limitingSeminormPenalty_ne_bot μ hk_eq X f)
    have htot_coe := (continuous_coe_real_ereal.tendsto _).comp <|
      (tendsto_const_nhds (x := (c / 2) * ‖f‖ ^ 2)).add ((tendsto_const_nhds (x := γ / 2)).mul
        (tendsto_toReal_marginalizedSeminormPenalty_atTop μ hk_eq X hdom))
    have hlim : (((c / 2) * ‖f‖ ^ 2 + (γ / 2) *
        (limitingSeminormPenalty (H_K := H_K) μ hk_eq X f).toReal : ℝ) : EReal) =
        limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X f := by
      rw [limitingTotalPenalty_apply]; simp only [EReal.coe_add, EReal.coe_mul, hr_inf]
    rw [← hlim]; refine htot_coe.congr fun τ ↦ ?_; dsimp only [Function.comp_def]
    rw [marginalizedTotalPenalty_apply]
    simp only [EReal.coe_add, EReal.coe_mul,
      marginalizedSeminormPenalty_toReal_coe μ hk_eq X hdom τ]
  · simp_rw [marginalizedTotalPenalty_apply, limitingTotalPenalty_apply,
      limitingSeminormPenalty_eq_top_of_not μ hk_eq X hdom,
      marginalizedSeminormPenalty_eq_top_of_not μ hk_eq X hdom,
      EReal.coe_mul_top_of_pos (half_pos hγ_pos), EReal.coe_add_top]; exact tendsto_const_nhds

/-- Under `[μ.IsOpenPosMeasure]` and injective `X`, `limitingSeminormPenalty` is lower
semicontinuous on `Lp ℝ 2 μ`. -/
theorem lowerSemicontinuous_limitingSeminormPenalty (μ : Measure Ω) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)} (hX : Function.Injective X) :
    LowerSemicontinuous (limitingSeminormPenalty (H_K := H_K) μ hk_eq X) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top; · convert isClosed_univ using 1; ext f; simp
  rcases lt_or_ge a 0 with ha_neg | ha_nonneg
  · convert isClosed_empty using 1; ext f
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact ha_neg.trans_le (limitingSeminormPenalty_nonneg μ hk_eq X f)
  set r : ℝ := a.toReal
  have ha_coe : (r : EReal) = a :=
    EReal.coe_toReal ha_top fun hb ↦ EReal.coe_ne_bot 0 (le_bot_iff.1 (ha_nonneg.trans_eq hb))
  have hr_nn : 0 ≤ r := by rw [← EReal.coe_nonneg, ha_coe]; exact ha_nonneg
  rw [← ha_coe]
  let S : Set (Lp ℝ 2 μ) := {f | limitingSeminormPenalty (H_K := H_K) μ hk_eq X f ≤ (r : EReal)}
  change IsClosed S; rw [isClosed_iff_forall_filter]; intro f F hF_ne hF_sub hF_nhds
  change limitingSeminormPenalty (H_K := H_K) μ hk_eq X f ≤ (r : EReal)
  refine le_coe_of_forall_pos_le_add (limitingSeminormPenalty_ne_bot μ hk_eq X f) fun ε hε ↦ ?_
  let ι_K := rkhsToLpCLM (H_K := H_K) μ hk_eq; let X_Lp := fixedEffectsLpCLM X μ
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_pos_mul_norm_le_fixedEffectsLpCLM (μ := μ) hX
  let R_g : ℝ := Real.sqrt (r + ε); let R_β : ℝ := ((‖f‖ + 1) + ‖ι_K‖ * R_g) / m
  have hRg_nn : 0 ≤ R_g := Real.sqrt_nonneg _; have hRβ_nn : 0 ≤ R_β := by positivity
  have hchoice {y : Lp ℝ 2 μ} (hy : y ∈ S ∧ ‖y‖ ≤ ‖f‖ + 1) :
      ∃ q : H_K × EuclideanSpace ℝ (Fin p),
        ι_K q.1 + X_Lp q.2 = y ∧ ‖q.1‖ ≤ R_g ∧ ‖q.2‖ ≤ R_β := by
    have hlt := hy.1.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r hε))
    rw [limitingSeminormPenalty_eq_iInf, iInf_lt_iff] at hlt
    obtain ⟨g, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨β, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hdec, hgn⟩ := hlt; rw [EReal.coe_lt_coe_iff] at hgn
    refine ⟨(g, β), hdec, Real.le_sqrt_of_sq_le hgn.le, (le_div_iff₀ hm_pos).2 ?_⟩
    rw [mul_comm]
    calc m * ‖β‖ ≤ ‖X_Lp β‖ := hm_bd β
      _ = ‖y - ι_K g‖ := by rw [← hdec]; congr 1; abel
      _ ≤ ‖y‖ + ‖ι_K g‖ := norm_sub_le _ _
      _ ≤ (‖f‖ + 1) + ‖ι_K‖ * R_g := add_le_add hy.2 ((ι_K.le_opNorm g).trans
          (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hgn.le) (norm_nonneg _)))
  let q_fn (y : Lp ℝ 2 μ) : H_K × EuclideanSpace ℝ (Fin p) :=
    if hy : y ∈ S ∧ ‖y‖ ≤ ‖f‖ + 1 then (hchoice hy).choose else (0, 0)
  let z (y : Lp ℝ 2 μ) : WeakSpace ℝ H_K × EuclideanSpace ℝ (Fin p) :=
    (toWeakSpace ℝ H_K (q_fn y).1, (q_fn y).2)
  have hz_mem (y : Lp ℝ 2 μ) : z y ∈ (toWeakSpace ℝ H_K '' Metric.closedBall 0 R_g) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R_β := by
    dsimp only [z, q_fn]; split_ifs with hy
    · have hs := (hchoice hy).choose_spec
      exact ⟨⟨_, by simpa [Metric.mem_closedBall, dist_zero_right] using hs.2.1, rfl⟩,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hs.2.2⟩
    · exact ⟨⟨0, Metric.mem_closedBall_self hRg_nn, rfl⟩, Metric.mem_closedBall_self hRβ_nn⟩
  obtain ⟨p₀, ⟨⟨g_lim, hg_lim_ball, hg_lim_eq⟩, _⟩, hp₀_cl⟩ :=
    ((InnerProductSpace.isCompact_toWeakSpace_closedBall (0 : H_K) R_g).prod
      (isCompact_closedBall _ R_β)).exists_mapClusterPt (f := F)
        (Filter.le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall hz_mem)))
  let l₀ : Filter (Lp ℝ 2 μ) := F ⊓ Filter.comap z (𝓝 p₀)
  have hl₀_ne : l₀.NeBot := Filter.inf_neBot_iff.2 fun U hU V hV ↦ by
    rcases Filter.mem_comap.mp hV with ⟨W, hW, hWV⟩
    obtain ⟨_, hwW, y, hyU, rfl⟩ :=
      (clusterPt_iff_nonempty.mp hp₀_cl) hW (Filter.image_mem_map hU)
    exact ⟨y, hyU, hWV hwW⟩
  have hl₀_F : l₀ ≤ F := inf_le_left
  have hl₀_id : Tendsto id l₀ (𝓝 f) := hl₀_F.trans hF_nhds
  have hl₀_z : Tendsto z l₀ (𝓝 p₀) := tendsto_comap.mono_left inf_le_right
  have hl₀_ev : ∀ᶠ y in l₀, y ∈ S ∧ ‖y‖ ≤ ‖f‖ + 1 := hl₀_F <| by
    filter_upwards [Filter.le_principal_iff.1 hF_sub,
      hF_nhds (Metric.closedBall_mem_nhds f zero_lt_one)] with y hyS hyb
    rw [Metric.mem_closedBall, dist_eq_norm] at hyb
    exact ⟨hyS, (by simpa using norm_add_le f (y - f) : ‖y‖ ≤ ‖f‖ + ‖y - f‖).trans (by linarith)⟩
  have hdec_lim : ι_K g_lim + X_Lp p₀.2 = f := by
    have hsub_eq : ι_K g_lim = f - X_Lp p₀.2 := ext_inner_left ℝ fun h ↦ by
      let ℓ : H_K →L[ℝ] ℝ := (innerSL ℝ h).comp ι_K
      have hℓ_t := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hg_lim_eq ▸ continuous_fst.continuousAt.tendsto.comp hl₀_z)) ℓ
      have hrhs_t := (innerSL ℝ h).continuous.continuousAt.tendsto.comp
        (hl₀_id.sub (X_Lp.continuous.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hl₀_z)))
      have heq_ev : (fun y ↦ ℓ (q_fn y).1) =ᶠ[l₀]
          fun y ↦ (innerSL ℝ h) (y - X_Lp (q_fn y).2) := by
        filter_upwards [hl₀_ev] with y hy
        have hsub : ι_K (q_fn y).1 = y - X_Lp (q_fn y).2 :=
          eq_sub_of_add_eq (by dsimp only [q_fn]; split_ifs; exact (hchoice hy).choose_spec.1)
        simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hsub]
      simpa [ℓ, innerSL_apply_apply] using tendsto_nhds_unique_of_eventuallyEq hℓ_t hrhs_t heq_ev
    rw [hsub_eq]; abel
  rw [Metric.mem_closedBall, dist_zero_right] at hg_lim_ball
  exact (limitingSeminormPenalty_le_of_eq μ hk_eq X hdec_lim).trans (EReal.coe_le_coe_iff.2
    ((pow_le_pow_left₀ (norm_nonneg _) hg_lim_ball 2).trans_eq (Real.sq_sqrt (by linarith))))

/-- `limitingSeminormPenalty` is in `VariationalAnalysis.InGamma0` under `[μ.IsOpenPosMeasure]`
and injective `X`. -/
theorem inGamma0_limitingSeminormPenalty (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)} (hX : Function.Injective X) :
    VariationalAnalysis.InGamma0 (limitingSeminormPenalty (H_K := H_K) μ hk_eq X) :=
  ⟨⟨limitingSeminormPenalty_ne_bot μ hk_eq X, 0,
      by rw [limitingSeminormPenalty_zero]; exact EReal.coe_ne_top 0⟩,
    lowerSemicontinuous_limitingSeminormPenalty μ hk_eq hX,
    convex_epigraph_limitingSeminormPenalty μ hk_eq X⟩

/-- For `0 ≤ c` and `0 ≤ γ`, `limitingTotalPenalty` belongs to `VariationalAnalysis.InGamma0`
under `[μ.IsOpenPosMeasure]` and injective `X`. -/
theorem inGamma0_limitingTotalPenalty {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)} (hX : Function.Injective X) :
    VariationalAnalysis.InGamma0 (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) := by
  have heq : limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X = fun f ↦
      ((γ / 2 : ℝ) : EReal) * limitingSeminormPenalty (H_K := H_K) μ hk_eq X f +
        (c : EReal) * VariationalAnalysis.halfNormSq f := by
    ext f; rw [limitingTotalPenalty_eq_add_halfNormSq, add_comm]
  rw [heq]; rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have h0 : VariationalAnalysis.InGamma0 (0 : Lp ℝ 2 μ → EReal) :=
      VariationalAnalysis.charIndicator_univ ▸ VariationalAnalysis.inGamma0_charIndicator_iff.2
        ⟨Set.univ_nonempty, isClosed_univ, convex_univ⟩
    simpa [Pi.zero_def] using h0.add_coe_mul_halfNormSq hc
  · exact ((inGamma0_limitingSeminormPenalty μ hk_eq hX).smul_pos
      (half_pos hγ_pos)).add_coe_mul_halfNormSq hc
private lemma convex_epigraph_coe_mul_of_nonneg {V : Type*} [AddCommMonoid V] [SMul ℝ V]
    {a : ℝ} (ha : 0 ≤ a) {f : V → EReal} (hf : Convex ℝ {q : V × ℝ | f q.1 ≤ (q.2 : EReal)}) :
    Convex ℝ {q : V × ℝ | (a : EReal) * f q.1 ≤ (q.2 : EReal)} := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ s t hs ht hst
    have hmul0 (z : V) : ((0 : ℝ) : EReal) * f z = 0 := by simp
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hmul0] at h₁ h₂ ⊢
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h₁ h₂ ⊢; nlinarith
  · exact (TauCeti.convex_epigraph_coe_mul_iff ha_pos f).2 hf

/-- Epigraphical convexity of `limitingTotalPenalty` for `0 ≤ c` and `0 ≤ γ`. -/
theorem convex_epigraph_limitingTotalPenalty {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ) (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) : Convex ℝ {q : Lp ℝ 2 μ × ℝ |
      limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    limitingTotalPenalty_eq_add_halfNormSq] at h₁ h₂ ⊢
  set φ : Lp ℝ 2 μ → EReal := fun z ↦ (c : EReal) * VariationalAnalysis.halfNormSq z
  set ψ : Lp ℝ 2 μ → EReal := fun z ↦
    ((γ / 2 : ℝ) : EReal) * limitingSeminormPenalty (H_K := H_K) μ hk_eq X z
  have hφ_nb (z : Lp ℝ 2 μ) : φ z ≠ ⊥ := by
    dsimp only [φ]; rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  have hφ_nt (z : Lp ℝ 2 μ) : φ z ≠ ⊤ := by
    dsimp only [φ]; rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hψ_nb (z : Lp ℝ 2 μ) : ψ z ≠ ⊥ := fun hb' ↦ EReal.coe_ne_bot 0 (le_bot_iff.1 <|
    (mul_nonneg (EReal.coe_nonneg.2 (by positivity : 0 ≤ γ / 2))
      (limitingSeminormPenalty_nonneg (H_K := H_K) μ hk_eq X z)).trans_eq hb')
  have hfin {z : Lp ℝ 2 μ} {t : ℝ} (hz : φ z + ψ z ≤ (t : EReal)) :
      ψ z ≠ ⊤ ∧ (φ z).toReal + (ψ z).toReal ≤ t := by
    have hnt : ψ z ≠ ⊤ := fun ht ↦ EReal.coe_ne_top t
      (top_le_iff.1 (by rwa [ht, EReal.add_top_of_ne_bot (hφ_nb z)] at hz))
    exact ⟨hnt, by rwa [← EReal.coe_toReal (hφ_nt z) (hφ_nb z),
      ← EReal.coe_toReal hnt (hψ_nb z), ← EReal.coe_add, EReal.coe_le_coe_iff] at hz⟩
  obtain ⟨h1, hr₁⟩ := hfin (z := x₁) h₁; obtain ⟨h2, hr₂⟩ := hfin (z := x₂) h₂
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph (convex_epigraph_coe_mul_of_nonneg hc
      (VariationalAnalysis.inGamma0_halfNormSq (E := Lp ℝ 2 μ)).convex_epigraph)
      (hφ_nt x₁) (hφ_nt x₂) ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph (convex_epigraph_coe_mul_of_nonneg
      (show 0 ≤ γ / 2 by positivity) (convex_epigraph_limitingSeminormPenalty μ hk_eq X))
      h1 h2 ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- `limitingTotalPenalty` is lower semicontinuous when `[μ.IsOpenPosMeasure]` and `X` injects. -/
theorem lowerSemicontinuous_limitingTotalPenalty {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    {X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)} (hX : Function.Injective X) :
    LowerSemicontinuous (limitingTotalPenalty (H_K := H_K) c γ μ hk_eq X) :=
  (inGamma0_limitingTotalPenalty hc hγ μ hk_eq hX).lowerSemicontinuous
end PenaltyDefinitions

section FenchelConjugates
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {H_K : Type*} [NormedAddCommGroup H_K]
  [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ] {p : ℕ}
  (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
  (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))

/-- Fenchel conjugate of `rkhsNormSqExt (rkhsToLpCLM μ hk_eq)` on `Lp ℝ 2 μ`. -/
theorem fenchelConjugate_rkhsNormSqExt (h : Lp ℝ 2 μ) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (rkhsNormSqExt (rkhsToLpCLM (H_K := H_K) μ hk_eq)) h =
      (((1 / 4 : ℝ) * ⟪h, kernelLpCLM k μ h⟫_ℝ : ℝ) : EReal) := by
  set ι_K := rkhsToLpCLM (H_K := H_K) μ hk_eq; set u : H_K := ι_K.adjoint h
  rw [← norm_sq_adjoint_rkhsToLpCLM μ hk_eq h]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ (Lp ℝ 2 μ)) fun g ↦ ?_) ?_
  · rw [innerₗ_apply_apply, EReal.coe_sub_le_comm, rkhsNormSqExt_apply]
    refine le_iInf₂ fun g₀ hg₀ ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, ← hg₀, real_inner_comm,
      inner_rkhsToLpCLM_eq μ hk_eq h g₀, real_inner_comm]
    have hsq : 0 ≤ ‖g₀ - (1 / 2 : ℝ) • u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      real_inner_smul_right] at hsq
    change ⟪g₀, u⟫_ℝ - 1 / 4 * ‖u‖ ^ 2 ≤ ‖g₀‖ ^ 2; linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (Lp ℝ 2 μ)) (rkhsNormSqExt ι_K)
      (ι_K ((1 / 2 : ℝ) • u)) h
    have hrhs : (((1 / 4 : ℝ) * ‖u‖ ^ 2 : ℝ) : EReal) =
        ((innerₗ (Lp ℝ 2 μ) (ι_K ((1 / 2 : ℝ) • u)) h : ℝ) : EReal) -
          (((‖(1 / 2 : ℝ) • u‖ ^ 2 : ℝ) : EReal)) := by
      rw [innerₗ_apply_apply, real_inner_comm, inner_rkhsToLpCLM_eq μ hk_eq h,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      ring
    rw [hrhs]; exact hsub.trans' (EReal.sub_le_sub le_rfl (rkhsNormSqExt_le_of_eq rfl))

/-- Fenchel conjugate of `limitingSeminormPenalty`. -/
theorem fenchelConjugate_limitingSeminormPenalty (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ))
    (h : Lp ℝ 2 μ) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (limitingSeminormPenalty (H_K := H_K) μ hk_eq X) h =
      (((1 / 4 : ℝ) * ⟪h, kernelLpCLM k μ h⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator {v | (fixedEffectsLpCLM X μ).adjoint v = 0} h := by
  rw [limitingSeminormPenalty_def, VariationalAnalysis.fenchelConjugate_infConv_apply
      (innerₗ (Lp ℝ 2 μ)) (rkhsNormSqExt_ne_bot _) (fixedEffectsIndicator_ne_bot X μ) h,
    fenchelConjugate_rkhsNormSqExt μ hk_eq h, fenchelConjugate_fixedEffectsIndicator X μ h]

/-- Evaluation of the Fenchel conjugate of `limitingSeminormPenalty` on `ker X_Lp.adjoint`. -/
theorem fenchelConjugate_limitingSeminormPenalty_of_adjoint_eq_zero
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) {h : Lp ℝ 2 μ}
    (hh : (fixedEffectsLpCLM X μ).adjoint h = 0) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (limitingSeminormPenalty (H_K := H_K) μ hk_eq X) h =
      (((1 / 4 : ℝ) * ⟪h, kernelLpCLM k μ h⟫_ℝ : ℝ) : EReal) := by
  rw [fenchelConjugate_limitingSeminormPenalty μ hk_eq X h,
    VariationalAnalysis.charIndicator_of_mem hh, add_zero]

/-- Outside `ker X_Lp.adjoint`, the Fenchel conjugate of `limitingSeminormPenalty` equals `⊤`. -/
theorem fenchelConjugate_limitingSeminormPenalty_of_adjoint_ne_zero
    (X : EuclideanSpace ℝ (Fin p) →L[ℝ] C(Ω, ℝ)) {h : Lp ℝ 2 μ}
    (hh : (fixedEffectsLpCLM X μ).adjoint h ≠ 0) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 μ))
        (limitingSeminormPenalty (H_K := H_K) μ hk_eq X) h = ⊤ := by
  rw [fenchelConjugate_limitingSeminormPenalty μ hk_eq X h,
    VariationalAnalysis.charIndicator_of_notMem hh, EReal.coe_add_top]
end FenchelConjugates
end
end
end Papers.arxiv_2608_17908
