module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.ComplexityModels
public import Papers.arxiv_2601_20039.DualWorstCase
public import Papers.arxiv_2601_20039.WorstCase

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2601_20039.DisperserBounds

/-!
# Section 1.3 Showcase Bounds and Intended-Domain Joint Non-Vacuity Witnesses

Formalization of the Section 1.3 showcase theorems and intended-domain witnesses from Vedat Levi
Alev and Uriya A. First, *Hypergraph Samplers: Typical and Worst Case Behavior*
(`arXiv:2601.20039`), completing the paper formalization under standard Lean axioms:

- **Hitting & `ε`-view showcase**:
  `hittingBoundThresh`, `epsViewDenom`, `isConfiner_hitting_bound_show`,
  `isSampler_hitting_bound_show`, `isConfiner_edges_ge_show`, `isSampler_edges_ge_show`,
  `isConfiner_edges_ge_show_large`.
- **One-sided error reduction** (`\label{CR:random_algs}`(ii)): `randomAlgsConst1`,
  `randomAlgsConst2`, `random_algs_complexity_lower_bound`.
- **Gap phenomenon & infinite-family `f_{k, r}` bounds**: `gapPhenomenonN`,
  `gap_phenomenon_showcase`,
  `family_isConfiner_error_ge_f_kr`, `family_isConfiner_error_ge_f_kr_three`,
  `family_isConfiner_error_ge_dual`.
- **Functional dispersers & vertex expanders** (`\label{TH:disp-lower-bound-show}`(ii),
  Vertex Expander Corollary (ii)): `dispThreshold`, `dispConst`, `funcDisperser_seed_ge`,
  `vertexExpander_edge_touch_le_part2`.
- **Intended-domain witnesses**: `bipartiteThreeReg3Unif`, `completeTwoGraph`,
  `exists_regular_uniform_worst_case_witness`, `exists_complete_uniform_hypergraph_witness`.

Repairs (see `Papers/arxiv_2601_20039/README.md`): `\label{cor:gap_phenomenon_show}` uses
`|V| ^ (-β * (1 - α) / 2)`; `\label{TH:disp-lower-bound-show}`(ii) assumes `1 ≤ u ≤ n` and
`m < n + d`; Vertex Expander Corollary (ii) assumes `1 < avgUniformity H`.
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset

noncomputable section

/-! ### Section 1: Hitting Bounds and Epsilon-View Showcase (`TH:hitting_bound_show`,
`CR:eps_view_show`) -/

section HittingAndEpsView

/-- Vertex-count polynomial threshold in `TH:hitting_bound_show` for `k ≥ 2`. -/
def hittingBoundThresh (k r p : ℝ) : ℝ :=
  lowerBoundConstC * k ^ lowerBoundExpA * r ^ lowerBoundExpB *
    p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV)

lemma hittingBoundThresh_def (k r p : ℝ) :
    hittingBoundThresh k r p =
      lowerBoundConstC * k ^ lowerBoundExpA * r ^ lowerBoundExpB *
        p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV) := by rfl

/-- Positivity of `hittingBoundThresh` for `0 < k`, `0 < r`, and `p ∈ (0, 1)`. -/
lemma hittingBoundThresh_pos {k r p : ℝ} (hk : 0 < k) (hr : 0 < r) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < hittingBoundThresh k r p := by
  have := lowerBoundConstC_pos; have := hp.1; have := sub_pos.mpr hp.2
  rw [hittingBoundThresh_def]; positivity

/-- Denominator `C * k^a * p^(-u) * (1 - p)^(-v)` in `CR:eps_view_show`. -/
def epsViewDenom (k p : ℝ) : ℝ :=
  lowerBoundConstC * k ^ lowerBoundExpA * p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV)

lemma epsViewDenom_def (k p : ℝ) :
    epsViewDenom k p =
      lowerBoundConstC * k ^ lowerBoundExpA * p ^ (-lowerBoundExpU) *
        (1 - p) ^ (-lowerBoundExpV) := by rfl

/-- Positivity of `epsViewDenom` for `0 < k` and `p ∈ (0, 1)`. -/
lemma epsViewDenom_pos {k p : ℝ} (hk : 0 < k) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < epsViewDenom k p := by
  have := lowerBoundConstC_pos; have := hp.1; have := sub_pos.mpr hp.2
  rw [epsViewDenom_def]; positivity

private lemma lowerBoundC_kδ_eq_of_two_le {k p : ℝ} (hk2 : 2 ≤ k) :
    lowerBoundC_kδ k p = p * (1 - p) ^ 2 / (30 * k) := by
  have hk0 : 0 < k := by linarith
  have hmin : min (1 / k) ((k - 1) / 2) = 1 / k := by
    refine min_eq_left ?_; rw [div_le_div_iff₀ hk0 two_pos]; nlinarith
  rw [lowerBoundC_kδ_def, hmin]; ring

private lemma exists_subset_card_confinementProb_ge_two {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {p : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk2 : 2 ≤ avgUniformity H) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hn : hittingBoundThresh (avgUniformity H) (sparsity H) p ≤ (#H.verts : ℝ)) :
    ∃ A ⊆ H.verts, #A = Nat.floor (p * (#H.verts : ℝ)) ∧
      min (p ^ avgUniformity H + p * (1 - p) ^ 2 / (30 * sparsity H * avgUniformity H)) 1 ≤
        confinementProb H A := by
  set k : ℝ := avgUniformity H
  have hmin1 : min 1 (k - 1) = 1 := min_eq_left (by linarith)
  have hhn : lowerBoundConstC * k ^ lowerBoundExpA * sparsity H ^ lowerBoundExpB *
      p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV) *
      (min 1 (k - 1)) ^ (-lowerBoundExpW) ≤ (#H.verts : ℝ) := by
    rw [hmin1, Real.one_rpow, mul_one]; exact (hittingBoundThresh_def k (sparsity H) p).symm ▸ hn
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
    exists_subset_card_confinementProb_ge_lower_bound hV hE (by linarith) hp hhn
  rw [lowerBoundC_kδ_eq_of_two_le hk2] at hA_conf
  refine ⟨A, hA_sub, hA_card, ?_⟩
  simpa only [show p * (1 - p) ^ 2 / (30 * k) / sparsity H =
    p * (1 - p) ^ 2 / (30 * sparsity H * k) by ring] using hA_conf

variable {V E : Type*}

/-- **Theorem `TH:hitting_bound_show`** (confiner form, §1.3): if `H` has average uniformity
`k ≥ 2`, `p ∈ (0, 1)`, `hittingBoundThresh k r p ≤ |V|`, and `IsConfiner H ε p`, then
`min (p^k + p (1 - p)^2 / (30 r k)) 1 ≤ ε`. -/
theorem isConfiner_hitting_bound_show [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk2 : 2 ≤ avgUniformity H)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hn : hittingBoundThresh (avgUniformity H) (sparsity H) p ≤ (#H.verts : ℝ))
    (hconf : IsConfiner H ε p) :
    min (p ^ avgUniformity H + p * (1 - p) ^ 2 / (30 * sparsity H * avgUniformity H)) 1 ≤ ε := by
  obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
    exists_subset_card_confinementProb_ge_two hV hE hk2 hp hn
  exact hA_conf.trans (hconf A hA_sub hA_card)

/-- **Theorem `TH:hitting_bound_show`** (sampler corollary, §1.3): if `H` is a `k`-uniform
`(ε, p)`-sampler with `k ≥ 2`, `(p : ℝ) ∈ (0, 1)`, `ε < 1 - p^k`, and
`hittingBoundThresh k r p ≤ |V|`, then `p (1 - p)^2 / (30 r k) ≤ ε`. -/
theorem isSampler_hitting_bound_show [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    {ε : ℝ} {p : unitInterval} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hunif : H.IsUniform k) (hk2 : 2 ≤ k) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε < 1 - (p : ℝ) ^ k)
    (hn : hittingBoundThresh (k : ℝ) (sparsity H) (p : ℝ) ≤ (#H.verts : ℝ))
    (hsamp : IsSampler H k ε p) :
    (p : ℝ) * (1 - (p : ℝ)) ^ 2 / (30 * sparsity H * (k : ℝ)) ≤ ε := by
  have hk_eq : avgUniformity H = (k : ℝ) := avgUniformity_of_isUniform hE hunif
  have hmin := isConfiner_hitting_bound_show hV hE (hk_eq ▸ by exact_mod_cast hk2) hp
    (by rwa [hk_eq]) (hsamp.isConfiner hE hunif)
  rw [hk_eq, Real.rpow_natCast] at hmin
  rcases min_cases ((p : ℝ) ^ k + (p : ℝ) * (1 - (p : ℝ)) ^ 2 / (30 * sparsity H * (k : ℝ))) 1
    with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-- **Corollary `CR:eps_view_show`** (confiner form, §1.3, `c = 1 / 13`): if `H` is a
`(p^k + ε, p)`-confiner (`k = avgUniformity H ≥ 2`, `p ∈ (0, 1)`, `ε ∈ (0, 1 - p^k)`) and
`epsViewDenom k p ≤ |V|`, then
`|V| * min ((p (1 - p)^2 / (30 k)) * ε⁻¹) (|V|^(1/13) / epsViewDenom k p ^ (1/13)) ≤ |E|`. -/
theorem isConfiner_edges_ge_show [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk2 : 2 ≤ avgUniformity H)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - p ^ avgUniformity H))
    (hn : epsViewDenom (avgUniformity H) p ≤ (#H.verts : ℝ))
    (hconf : IsConfiner H (p ^ avgUniformity H + ε) p) :
    (#H.verts : ℝ) *
        min ((p * (1 - p) ^ 2 / (30 * avgUniformity H)) * ε⁻¹)
          ((#H.verts : ℝ) ^ (1 / 13 : ℝ) / epsViewDenom (avgUniformity H) p ^ (1 / 13 : ℝ)) ≤
      (#H.edges : ℝ) := by
  set k : ℝ := avgUniformity H
  set n : ℝ := (#H.verts : ℝ)
  set D : ℝ := epsViewDenom k p
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hD_pos : 0 < D := epsViewDenom_pos (by linarith) hp
  have hsp := isConfiner_sparsity_ge_min_ge_two hV hE hk2 hp hε hconf
  rw [← epsViewDenom_def k p] at hsp
  have hb_pos : 0 < lowerBoundExpB := lowerBoundExpB_def.symm ▸ lowerBoundT_pos
  have hb_le13 : lowerBoundExpB ≤ 13 := by
    rw [lowerBoundExpB_def]; exact lowerBoundT_le.trans (by norm_num)
  have hrpow_le : n ^ (1 / 13 : ℝ) / D ^ (1 / 13 : ℝ) ≤ (n / D) ^ (1 / lowerBoundExpB) := by
    rw [← Real.div_rpow hn_pos.le hD_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hD_pos).mpr hn)
      (one_div_le_one_div_of_le hb_pos hb_le13)
  have hmul := mul_le_mul_of_nonneg_left ((min_le_min le_rfl hrpow_le).trans hsp) hn_pos.le
  rwa [sparsity_def, mul_div_cancel₀ _ hn_pos.ne'] at hmul

/-- **Corollary `CR:eps_view_show`** (sampler form, §1.3, `c = 1 / 13`): for a `k`-uniform
`(ε, p)`-sampler with `k ≥ 2`, `(p : ℝ) ∈ (0, 1)`, `ε ∈ (0, 1 - p^k)`, and
`epsViewDenom k p ≤ |V|`,
`|V| * min ((p (1 - p)^2 / (30 k)) * ε⁻¹) (|V|^(1/13) / epsViewDenom k p ^ (1/13)) ≤ |E|`. -/
theorem isSampler_edges_ge_show [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    {ε : ℝ} {p : unitInterval} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hunif : H.IsUniform k) (hk2 : 2 ≤ k) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - (p : ℝ) ^ k))
    (hn : epsViewDenom (k : ℝ) (p : ℝ) ≤ (#H.verts : ℝ)) (hsamp : IsSampler H k ε p) :
    (#H.verts : ℝ) *
        min (((p : ℝ) * (1 - (p : ℝ)) ^ 2 / (30 * (k : ℝ))) * ε⁻¹)
          ((#H.verts : ℝ) ^ (1 / 13 : ℝ) /
            epsViewDenom (k : ℝ) (p : ℝ) ^ (1 / 13 : ℝ)) ≤
      (#H.edges : ℝ) := by
  have hk_eq : avgUniformity H = (k : ℝ) := avgUniformity_of_isUniform hE hunif
  have hconf : IsConfiner H ((p : ℝ) ^ avgUniformity H + ε) (p : ℝ) := by
    rw [hk_eq, Real.rpow_natCast]; exact hsamp.isConfiner hE hunif
  simpa [hk_eq] using isConfiner_edges_ge_show hV hE (hk_eq ▸ by exact_mod_cast hk2) hp
    (by simpa [hk_eq, Real.rpow_natCast] using hε) (by rwa [hk_eq]) hconf

/-- **Corollary `CR:eps_view_show`** (large-`|V|` regime, §1.3): when additionally
`epsViewDenom k p * ((p (1 - p)^2 / (30 k)) * ε⁻¹)^lowerBoundExpB ≤ |V|`,
`|V| * (p (1 - p)^2 / (30 k ε)) ≤ |E|`. -/
theorem isConfiner_edges_ge_show_large [DecidableEq V] {H : MultiHypergraph V E} {ε p : ℝ}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk2 : 2 ≤ avgUniformity H)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - p ^ avgUniformity H))
    (hn : epsViewDenom (avgUniformity H) p *
        ((p * (1 - p) ^ 2 / (30 * avgUniformity H)) * ε⁻¹) ^ lowerBoundExpB ≤ (#H.verts : ℝ))
    (hconf : IsConfiner H (p ^ avgUniformity H + ε) p) :
    (#H.verts : ℝ) * (p * (1 - p) ^ 2 / (30 * avgUniformity H * ε)) ≤ (#H.edges : ℝ) := by
  set k : ℝ := avgUniformity H; set n : ℝ := (#H.verts : ℝ)
  set D : ℝ := epsViewDenom k p; set X : ℝ := (p * (1 - p) ^ 2 / (30 * k)) * ε⁻¹
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hk0 : 0 < k := by linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hD_pos : 0 < D := epsViewDenom_pos hk0 hp
  have hX_pos : 0 < X := by have := hp.1; have := hε.1; positivity
  have hb_pos : 0 < lowerBoundExpB := lowerBoundExpB_def.symm ▸ lowerBoundT_pos
  have hsp := isConfiner_sparsity_ge_min_ge_two hV hE hk2 hp hε hconf
  rw [← epsViewDenom_def k p] at hsp
  have hX_le : X ≤ (n / D) ^ (1 / lowerBoundExpB) := by
    have hp1 := Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) ((le_div_iff₀' hD_pos).mpr hn)
      (one_div_pos.mpr hb_pos).le
    rwa [← Real.rpow_mul hX_pos.le, mul_one_div_cancel hb_pos.ne', Real.rpow_one] at hp1
  have hmul := mul_le_mul_of_nonneg_left ((min_eq_left hX_le).symm ▸ hsp) hn_pos.le
  rw [sparsity_def, mul_div_cancel₀ _ hn_pos.ne'] at hmul
  exact (le_of_eq (by dsimp only [X]; ring)).trans hmul

end HittingAndEpsView

/-! ### Section 2: One-Sided Error-Reduction Randomness Lower Bound (`CR:random_algs` (ii)) -/

section RandomAlgsComplexity

/-- First constant `O_p(1) = log₂(30 / (p (1 - p)²))` in `\label{CR:random_algs}`(ii). -/
def randomAlgsConst1 (p : ℝ) : ℝ :=
  Real.log (30 / (p * (1 - p) ^ 2)) / Real.log 2

lemma randomAlgsConst1_def (p : ℝ) :
    randomAlgsConst1 p = Real.log (30 / (p * (1 - p) ^ 2)) / Real.log 2 := by rfl

/-- Second `O_p(log₂ k)` term `(1 / 13) * log₂(epsViewDenom k p)` in
`\label{CR:random_algs}`(ii). -/
def randomAlgsConst2 (p k : ℝ) : ℝ :=
  (1 / 13 : ℝ) * (Real.log (epsViewDenom k p) / Real.log 2)

lemma randomAlgsConst2_def (p k : ℝ) :
    randomAlgsConst2 p k = (1 / 13 : ℝ) * (Real.log (epsViewDenom k p) / Real.log 2) := by rfl

/-- Explicit `O_p(log₂ k)` decomposition of `randomAlgsConst2`. -/
theorem randomAlgsConst2_eq {p k : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hk : 0 < k) :
    randomAlgsConst2 p k =
      (lowerBoundExpA / 13) * (Real.log k / Real.log 2) +
        (1 / 13 : ℝ) *
          (Real.log (lowerBoundConstC * p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV)) /
            Real.log 2) := by
  have hC := lowerBoundConstC_pos; have hp0 := hp.1; have h1p := sub_pos.mpr hp.2
  have hfac : 0 < lowerBoundConstC * p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV) := by
    positivity
  have hka : 0 < k ^ lowerBoundExpA := Real.rpow_pos_of_pos hk _
  have hrew : epsViewDenom k p =
      (lowerBoundConstC * p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV)) *
        k ^ lowerBoundExpA := by rw [epsViewDenom_def]; ring
  rw [randomAlgsConst2_def, hrew, Real.log_mul hfac.ne' hka.ne', Real.log_rpow hk, add_div]; ring

/-- **Corollary `CR:random_algs` (ii)**: if `𝒜` (`𝒜.avgSeeds ≥ 2`) amplifies every `p`-bounded
one-sided algorithm `𝒜'` on a nonempty domain `X` to error at most `p ^ 𝒜.avgSeeds + ε`
(`p ∈ (0, 1)`, `ε ∈ (0, 1 - p ^ 𝒜.avgSeeds)`) and `epsViewDenom 𝒜.avgSeeds p ≤ |V|`, then
`log₂ |V| + min (log₂(ε⁻¹) - log₂(𝒜.avgSeeds) - randomAlgsConst1 p)`
`(1 / 13 * log₂ |V| - randomAlgsConst2 p 𝒜.avgSeeds) ≤ 𝒜.randomComplexity`. -/
theorem random_algs_complexity_lower_bound (X : Type*) [Nonempty X] {V Ω : Type*}
    [Fintype V] [Nonempty V] [Fintype Ω] [Nonempty Ω]
    (𝒜 : SeedSampler V Ω) {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hk2 : 2 ≤ 𝒜.avgSeeds)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - p ^ 𝒜.avgSeeds))
    (hn : epsViewDenom 𝒜.avgSeeds p ≤ (Fintype.card V : ℝ))
    (hamp : ∀ 𝒜' : OneSidedAlg X V, 𝒜'.HasErrorBound p →
      ∀ x ∈ 𝒜'.lang, (𝒜'.amplify 𝒜).errorProb x ≤ p ^ 𝒜.avgSeeds + ε) :
    Real.log (Fintype.card V : ℝ) / Real.log 2 +
        min (Real.log (ε⁻¹) / Real.log 2 - Real.log 𝒜.avgSeeds / Real.log 2 -
            randomAlgsConst1 p)
          ((1 / 13 : ℝ) * (Real.log (Fintype.card V : ℝ) / Real.log 2) -
            randomAlgsConst2 p 𝒜.avgSeeds) ≤
      𝒜.randomComplexity := by
  classical
  set H := 𝒜.toHypergraph; set k : ℝ := 𝒜.avgSeeds; set n : ℝ := (Fintype.card V : ℝ)
  have hV : H.verts.Nonempty := by rw [SeedSampler.toHypergraph_verts]; exact Finset.univ_nonempty
  have hE : H.edges.Nonempty := by rw [SeedSampler.toHypergraph_edges]; exact Finset.univ_nonempty
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_eq : avgUniformity H = k := (SeedSampler.avgSeeds_def 𝒜).symm
  have hk0 : 0 < k := by linarith
  have hp0 : 0 < p := hp.1; have h1p : 0 < 1 - p := sub_pos.mpr hp.2; have hε0 : 0 < ε := hε.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hamp' : ∀ 𝒜' : OneSidedAlg X V, 𝒜'.HasErrorBound p →
      ∀ x ∈ 𝒜'.lang, (𝒜'.amplify 𝒜).errorProb x ≤ p ^ avgUniformity H + ε := by rwa [hk_eq]
  have hconf := isConfiner_toHypergraph_of_amplify_error_le X 𝒜 hp0.le hamp'
  have hn_H : epsViewDenom (avgUniformity H) p ≤ (#H.verts : ℝ) := by
    rw [SeedSampler.card_toHypergraph_verts 𝒜, hk_eq]; exact hn
  have hE_ge := isConfiner_edges_ge_show hV hE (hk_eq ▸ hk2) hp (hk_eq ▸ hε) hn_H hconf
  rw [SeedSampler.card_toHypergraph_verts, SeedSampler.card_toHypergraph_edges, hk_eq] at hE_ge
  set A : ℝ := (p * (1 - p) ^ 2 / (30 * k)) * ε⁻¹
  set B : ℝ := n ^ (1 / 13 : ℝ) / epsViewDenom k p ^ (1 / 13 : ℝ)
  have hD_pos : 0 < epsViewDenom k p := epsViewDenom_pos hk0 hp
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hmin_le_sp : min A B ≤ sparsity H := by
    rw [SeedSampler.sparsity_toHypergraph, le_div_iff₀ hn_pos]; linarith [hE_ge]
  have hlogA_eq : Real.log A / Real.log 2 =
      Real.log (ε⁻¹) / Real.log 2 - Real.log k / Real.log 2 - randomAlgsConst1 p := by
    have hfac_pos : 0 < 30 / (p * (1 - p) ^ 2) := by positivity
    have hA_rew : A = ε⁻¹ / ((30 / (p * (1 - p) ^ 2)) * k) := by
      dsimp only [A]; field_simp [hk0.ne', hp0.ne', h1p.ne', hε0.ne']
    rw [hA_rew, Real.log_div (inv_pos.mpr hε0).ne' (by positivity),
      Real.log_mul hfac_pos.ne' hk0.ne', randomAlgsConst1_def]; ring
  have hlogB_eq : Real.log B / Real.log 2 =
      (1 / 13 : ℝ) * (Real.log n / Real.log 2) - randomAlgsConst2 p k := by
    rw [show B = n ^ (1 / 13 : ℝ) / epsViewDenom k p ^ (1 / 13 : ℝ) from rfl,
      Real.log_div (Real.rpow_pos_of_pos hn_pos _).ne' (Real.rpow_pos_of_pos hD_pos _).ne',
      Real.log_rpow hn_pos, Real.log_rpow hD_pos, randomAlgsConst2_def]; ring
  have h1 : Real.log (min A B) / Real.log 2 ≤ Real.log (sparsity H) / Real.log 2 :=
    div_le_div_of_nonneg_right (Real.log_le_log (lt_min hA_pos hB_pos) hmin_le_sp) hlog2_pos.le
  have hmin_div : min (Real.log A / Real.log 2) (Real.log B / Real.log 2) ≤
      Real.log (sparsity H) / Real.log 2 := by
    rcases le_total A B with hAB | hBA
    · exact (min_le_left _ _).trans (min_eq_left hAB ▸ h1)
    · exact (min_le_right _ _).trans (min_eq_right hBA ▸ h1)
  rw [𝒜.randomComplexity_eq_add_sparsity, ← hlogA_eq, ← hlogB_eq]
  exact add_le_add le_rfl hmin_div

end RandomAlgsComplexity

/-! ### Section 3: Gap Phenomenon (`cor:gap_phenomenon_show`) & Family `f_{k, r}` Bounds -/

section GapAndFamily

variable {V E : Type*}

/-- Vertex-count polynomial threshold `max(4 k² / (p (1 - p)), hittingBoundThresh k r p)` in
`\label{cor:gap_phenomenon_show}`. -/
def gapPhenomenonN (k r p : ℝ) : ℝ :=
  max (4 * k ^ 2 / (p * (1 - p))) (hittingBoundThresh k r p)

lemma gapPhenomenonN_def (k r p : ℝ) :
    gapPhenomenonN k r p = max (4 * k ^ 2 / (p * (1 - p))) (hittingBoundThresh k r p) := by rfl

/-- **Corollary `cor:gap_phenomenon_show`** (repaired threshold `|V| ^ (-β * (1 - α) / 2)`): for
any `k`-uniform multi-hypergraph `H` (`k ≥ 2`, `H.edges.Nonempty`), `p ∈ (0, 1)`, integral
`m = p |V|`, degree bound `deg_H(v) ≤ |V| ^ (-β) |E|`, and `gapPhenomenonN k (sparsity H) p ≤ |V|`,
both the typical-case `"99.99%"` concentration regime and the worst-case `"100.0%"` gap
`p^k + p (1 - p)^2 / (30 (sparsity H + 1) k)` hold simultaneously. -/
theorem gap_phenomenon_showcase [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k m : ℕ} {p β : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hk2 : 2 ≤ k)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hdeg : ∀ v ∈ H.verts, (H.degree v : ℝ) ≤ (#H.verts : ℝ) ^ (-β) * (#H.edges : ℝ))
    (hn : gapPhenomenonN (k : ℝ) (sparsity H) p ≤ (#H.verts : ℝ)) :
    (∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      (ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))).real
          {A | p ^ k + (#H.verts : ℝ) ^ (-β * (1 - α) / 2) < confinementProb H A} ≤
        (corThm0Const * (k : ℝ) ^ 2 * p ^ k / (1 - p)) * (#H.verts : ℝ) ^ (-α * β)) ∧
    (∃ A ∈ H.verts.powersetCard m,
      p ^ k + p * (1 - p) ^ 2 / (30 * (sparsity H + 1) * (k : ℝ)) ≤ confinementProb H A) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hunif e₀ he₀]; omega : 0 < #(H.inc e₀))
  have hV : H.verts.Nonempty := ⟨v₀, H.inc_subset_verts he₀ hv₀⟩
  have hE_ne : H.edges.Nonempty := ⟨e₀, he₀⟩
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE_ne)
  have hk_eq : avgUniformity H = (k : ℝ) := avgUniformity_of_isUniform hE_ne hunif
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_typ : 4 * (k : ℝ) ^ 2 / (p * (1 - p)) ≤ (#H.verts : ℝ) :=
    (le_max_left _ _).trans (gapPhenomenonN_def (k : ℝ) (sparsity H) p ▸ hn)
  have hn_hit : hittingBoundThresh (avgUniformity H) (sparsity H) p ≤ (#H.verts : ℝ) := by
    rw [hk_eq]; exact (le_max_right _ _).trans (gapPhenomenonN_def (k : ℝ) (sparsity H) p ▸ hn)
  obtain ⟨_, _, htyp⟩ := typical_behavior_showcase hE_ne hunif (by omega) hp.1 hp.2 hm hn_typ
    (fun v hv ↦ (div_le_iff₀ hE_pos).mpr (hdeg v hv))
  constructor
  · intro α hα
    set μ := ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))
    have hsub : {A : Finset V | p ^ k + (#H.verts : ℝ) ^ (-β * (1 - α) / 2) <
          confinementProb H A} ⊆
        {A : Finset V | ¬ (|confinementProb H A - p ^ k| ≤
          (#H.verts : ℝ) ^ (-β * (1 - α) / 2))} := by
      intro A hA hle
      rw [Set.mem_ofPred_eq] at hA
      linarith [(le_abs_self (confinementProb H A - p ^ k)).trans hle]
    have hm_le : m ≤ #H.verts := by
      exact_mod_cast (show (m : ℝ) ≤ (#H.verts : ℝ) by rw [hm]; nlinarith [hp.2])
    have : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_uniformOn
      (H.verts.powersetCard m).finite_toSet (Finset.powersetCard_nonempty.mpr hm_le)
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((htyp ⟨hα.1.le, hα.2.le⟩).trans_eq (by ring))
  · obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
      exists_subset_card_confinementProb_ge_two hV hE_ne (hk_eq ▸ hk2_r) hp hn_hit
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, by rw [hA_card, ← hm, Nat.floor_natCast]⟩,
      le_trans ?_ hA_conf⟩
    rw [hk_eq, Real.rpow_natCast]
    set r : ℝ := sparsity H
    have hr_pos : 0 < r := sparsity_pos hV hE_ne
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have h_rk_le : p * (1 - p) ^ 2 / (30 * (r + 1) * (k : ℝ)) ≤
        p * (1 - p) ^ 2 / (30 * r * (k : ℝ)) :=
      div_le_div_of_nonneg_left (mul_nonneg hp.1.le (sq_nonneg _)) (by positivity) (by nlinarith)
    have h_le1 : p ^ k + p * (1 - p) ^ 2 / (30 * (r + 1) * (k : ℝ)) ≤ 1 := by
      have hp_pow : p ^ k ≤ p ^ 2 := pow_le_pow_of_le_one hp.1.le hp.2.le hk2
      have hterm_le : p * (1 - p) ^ 2 / (30 * (r + 1) * (k : ℝ)) ≤ p * (1 - p) ^ 2 :=
        div_le_self (mul_nonneg hp.1.le (sq_nonneg _)) (by nlinarith)
      have hgap : (p ^ 2 + p * (1 - p) ^ 2) + (1 - p) * (1 + p ^ 2) = 1 := by ring
      have hrem_nn : 0 ≤ (1 - p) * (1 + p ^ 2) := mul_nonneg h1p.le (by positivity)
      linarith
    exact le_min (by linarith) h_le1

universe u v

private lemma avgDegree_ge_one_of_min_or_reg {V E : Type*}
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hk_pos : 0 < avgUniformity H)
    (hmin_or_reg : (∀ v ∈ H.verts, 1 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg)) :
    1 ≤ avgDegree H := by
  classical
  have hn_pos : (0 : ℝ) < (#H.verts : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  rcases hmin_or_reg with hmin1 | ⟨d_reg, hreg⟩
  · rw [avgDegree_def, le_div_iff₀ hn_pos, one_mul]
    calc (#H.verts : ℝ) = ∑ _v ∈ H.verts, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ H.verts, (H.degree v : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ Nat.one_le_cast.mpr (hmin1 v hv)
  · have hd_eq := avgDegree_of_isRegular hV hreg
    rw [hd_eq]
    rcases Nat.eq_zero_or_pos d_reg with rfl | hd_pos
    · exfalso; have hd0 : avgDegree H = 0 := by simpa using hd_eq
      rw [avgDegree_eq_sparsity_mul_avgUniformity hV hE] at hd0
      exact (mul_pos (sparsity_pos hV hE) hk_pos).ne' hd0
    · exact_mod_cast hd_pos

private lemma exists_nat_threshold_and_err {A B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ A ≤ (N₀ : ℝ) ∧
      ∀ n : ℕ, N₀ ≤ n → B * (n : ℝ) ^ (-(39 / 500 : ℝ)) < δ := by
  set M : ℝ := max 1 (max A ((B / δ + 1) ^ 13))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge M
  have hN1 : (1 : ℝ) ≤ (N₀ : ℝ) := (le_max_left _ _).trans hN₀
  have hA : A ≤ (N₀ : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀
  have hBpow : (B / δ + 1) ^ 13 ≤ (N₀ : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN₀
  have hB1_pos : 0 < B / δ + 1 := by positivity
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have hinv13 : (N₀ : ℝ) ^ (-(1 / 13 : ℝ)) ≤ (B / δ + 1)⁻¹ := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hB1_pos.le 13) hBpow (by norm_num : (0 : ℝ) ≤ 1 / 13)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB1_pos.le,
      show ((13 : ℕ) : ℝ) * (1 / 13 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    rw [Real.rpow_neg hN0_pos.le]; exact inv_anti₀ hB1_pos h1
  have hlt : B * (N₀ : ℝ) ^ (-(39 / 500 : ℝ)) < δ := by
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · simpa using hδ
    · have hfrac_lt : (B / δ + 1)⁻¹ < δ / B := by
        rw [← one_div, div_lt_div_iff₀ hB1_pos hB_pos, one_mul, mul_add, mul_one,
          mul_div_cancel₀ _ hδ.ne']; linarith
      have hpow_lt := ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num :
        (-(39 / 500 : ℝ)) ≤ -(1 / 13 : ℝ))).trans hinv13).trans_lt hfrac_lt
      have := mul_lt_mul_of_pos_left hpow_lt hB_pos
      rwa [mul_div_cancel₀ _ hB_pos.ne'] at this
  refine ⟨N₀, by exact_mod_cast hN1, hA, fun n hn ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hN0_pos (Nat.cast_le.mpr hn)
    (by norm_num)) hB).trans_lt hlt

private lemma family_thresh_mono {c k r p r_H thresh : ℝ} (hc : 0 ≤ c) (hk : 0 < k)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hrH_pos : 0 < r_H) (hrH : r_H ≤ r)
    (hth : thresh = c * k ^ lowerBoundT * r ^ lowerBoundT *
      p ^ (-lowerBoundT) * (1 - p) ^ (-(lowerBoundT / 2))) :
    c * k ^ lowerBoundT * r_H ^ lowerBoundT * p ^ (-lowerBoundT) *
      (1 - p) ^ (-(lowerBoundT / 2)) ≤ thresh := by
  have hp0 := hp.1; have h1p := sub_pos.mpr hp.2
  have hrpow := Real.rpow_le_rpow hrH_pos.le hrH lowerBoundT_pos.le
  rw [hth]; gcongr

/-- **Theorem `TH:lower_bound_strong_show`** (infinite-family bound, §1.3): if for every `N₀ : ℕ`
there exists an `(ε, p)`-confiner `H` on `|V| ≥ N₀` vertices with `avgUniformity H = k > 1`,
`sparsity H ≤ r`, and either minimum vertex degree `≥ 3` or regularity, then `f_{k, r}(p) ≤ ε`
(positivity `0 < r` follows automatically from `0 < sparsity H ≤ r`). -/
theorem family_isConfiner_error_ge_f_kr {r k p ε : ℝ} (hk : 1 < k)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfam : ∀ N₀ : ℕ, ∃ (V : Type u) (E : Type v) (_ : DecidableEq V) (_ : DecidableEq E)
      (H : MultiHypergraph V E), N₀ ≤ #H.verts ∧ H.edges.Nonempty ∧ avgUniformity H = k ∧
        sparsity H ≤ r ∧ ((∀ v ∈ H.verts, 3 ≤ H.degree v) ∨ (∃ d_reg : ℕ, H.IsRegular d_reg)) ∧
        IsConfiner H ε p) :
    f_kr k r p ≤ ε := by
  by_contra hlt; push Not at hlt
  have hk0 : 0 < k := by linarith
  set thresh : ℝ := (7.6 * 10 ^ 6 : ℝ) * k ^ lowerBoundT * r ^ lowerBoundT *
    p ^ (-lowerBoundT) * (1 - p) ^ (-(lowerBoundT / 2))
  obtain ⟨N₀, hN0_pos, hN0_thresh, hN0_err⟩ := exists_nat_threshold_and_err (A := thresh)
    (B := 63200 * k ^ 4 * p ^ (-3 : ℤ)) (by have := hp.1; positivity) (sub_pos.mpr hlt)
  obtain ⟨V, E, _, _, H, hNV, hE, hkH, hrH, hmin_or_reg, hconf⟩ := hfam N₀
  have hV : H.verts.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le hN0_pos hNV)
  have hdeg1 := avgDegree_ge_one_of_min_or_reg hV hE (hkH ▸ hk0)
    (hmin_or_reg.imp (fun h v hv ↦ le_trans (by omega) (h v hv)) id)
  have hrH_ge : 1 / k ≤ sparsity H := by
    rw [avgDegree_eq_sparsity_mul_avgUniformity hV hE, hkH] at hdeg1
    exact (div_le_iff₀ hk0).mpr hdeg1
  have hn_iv := (family_thresh_mono (by norm_num) hk0 hp (sparsity_pos hV hE) hrH rfl).trans
    (hN0_thresh.trans (Nat.cast_le.mpr hNV))
  rw [← hkH] at hn_iv
  have hlb := isConfiner_lower_bound_iv hV hE (hkH ▸ hk.le) hmin_or_reg hp hn_iv hconf
  rw [hkH] at hlb
  have := f_kr_antitone_in_r hk.le hrH_ge hrH ⟨hp.1.le, hp.2.le⟩
  linarith [hN0_err (#H.verts) hNV]

/-- **Remark after `TH:lower_bound_strong_show`** (minimum degree `≥ 1` form): under the weaker
hypothesis `∀ v ∈ H.verts, 1 ≤ H.degree v` in place of `3 ≤ deg ∨ IsRegular`, any such
infinite family satisfies `f_{k, 3 r}(p) ≤ ε`. -/
theorem family_isConfiner_error_ge_f_kr_three {r k p ε : ℝ} (hk : 1 < k)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfam : ∀ N₀ : ℕ, ∃ (V : Type u) (E : Type v) (_ : DecidableEq V) (_ : DecidableEq E)
      (H : MultiHypergraph V E), N₀ ≤ #H.verts ∧ H.edges.Nonempty ∧ avgUniformity H = k ∧
        sparsity H ≤ r ∧ (∀ v ∈ H.verts, 1 ≤ H.degree v) ∧ IsConfiner H ε p) :
    f_kr k (3 * r) p ≤ ε := by
  by_contra hlt; push Not at hlt
  have hk0 : 0 < k := by linarith
  set thresh : ℝ := ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)) * k ^ lowerBoundT *
    r ^ lowerBoundT * p ^ (-lowerBoundT) * (1 - p) ^ (-(lowerBoundT / 2))
  obtain ⟨N₀, hN0_pos, hN0_thresh, hN0_err⟩ := exists_nat_threshold_and_err (A := thresh)
    (B := 63200 * k ^ 4 * p ^ (-3 : ℤ)) (by have := hp.1; positivity) (sub_pos.mpr hlt)
  obtain ⟨V, E, _, _, H, hNV, hE, hkH, hrH, hdeg1, hconf⟩ := hfam N₀
  have hV : H.verts.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le hN0_pos hNV)
  have havg_deg1 := avgDegree_ge_one_of_min_or_reg hV hE (hkH ▸ hk0) (Or.inl hdeg1)
  have hrH_ge : 1 / k ≤ sparsity H := by
    rw [avgDegree_eq_sparsity_mul_avgUniformity hV hE, hkH] at havg_deg1
    exact (div_le_iff₀ hk0).mpr havg_deg1
  have hn_iii := (family_thresh_mono (by positivity) hk0 hp (sparsity_pos hV hE) hrH rfl).trans
    (hN0_thresh.trans (Nat.cast_le.mpr hNV))
  rw [← hkH] at hn_iii
  have hlb := isConfiner_lower_bound_iii hV hE (hkH ▸ hk.le) hdeg1 hp hn_iii hconf
  rw [hkH] at hlb
  have hanti : f_kr k (3 * r) p ≤ f_kr k (3 * sparsity H) p :=
    f_kr_antitone_in_r hk.le (by linarith [sparsity_pos hV hE]) (by linarith) ⟨hp.1.le, hp.2.le⟩
  have herr := hN0_err (#H.verts) hNV
  linarith

/-- **Remark after `TH:lower_bound_strong_show`** (dual `f_kr_inv` bound): any infinite family of
`(ε, p)`-confiners with exact sparsity `r` (`1 ≤ k r`), average uniformity `k`, and minimum
hyperedge cardinality at least `3` satisfies `1 - f_kr_inv (k * r) (1 / r) (1 - p) ≤ ε`. -/
theorem family_isConfiner_error_ge_dual {r k p ε : ℝ} (hrk : 1 ≤ k * r)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hfam : ∀ N₀ : ℕ, ∃ (V : Type u) (E : Type v) (_ : DecidableEq V) (_ : DecidableEq E)
      (H : MultiHypergraph V E), N₀ ≤ #H.verts ∧ H.edges.Nonempty ∧ avgUniformity H = k ∧
        sparsity H = r ∧ (∀ e ∈ H.edges, 3 ≤ #(H.inc e)) ∧ IsConfiner H ε p) :
    1 - f_kr_inv (k * r) (1 / r) (1 - p) ≤ ε := by
  obtain ⟨_, _, _, _, H₀, _, hE₀, hk₀, _, hmin3₀, _⟩ := hfam 1
  have hk3 : 3 ≤ k := by
    rw [← hk₀, avgUniformity_def, le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hE₀))]
    calc (3 : ℝ) * (#H₀.edges : ℝ) = ∑ _e ∈ H₀.edges, (3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ H₀.edges, (#(H₀.inc e) : ℝ) := Finset.sum_le_sum fun e he ↦ by
          exact_mod_cast hmin3₀ e he
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hrk0 : 0 < k * r := zero_lt_one.trans_le hrk
  have hr0 : 0 < r := pos_of_mul_pos_right hrk0 hk0.le
  have hreff : 1 / (k * r) ≤ 1 / r :=
    div_le_div_of_nonneg_left zero_le_one hr0 (le_mul_of_one_le_left hr0.le hk1)
  have hε_pos : 0 < ε := by
    have hpk_pos : 0 < p ^ k := Real.rpow_pos_of_pos hp.1 k
    set M₀ : ℝ := max (1 / (p * (1 - p))) (4 * k / p ^ k)
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge M₀
    have hN1_pos : 1 ≤ N₁ := by
      have : (1 : ℝ) < 1 / (p * (1 - p)) := by
        rw [one_lt_div (mul_pos hp.1 (sub_pos.mpr hp.2))]; nlinarith [sq_nonneg (p - 1 / 2)]
      exact_mod_cast (this.le.trans ((le_max_left _ _).trans hN₁))
    obtain ⟨V, E, _, _, H, hNV, hE, hkH, _, _, hconf⟩ := hfam N₁
    have hN_real : M₀ ≤ (#H.verts : ℝ) := hN₁.trans (Nat.cast_le.mpr hNV)
    have hlb := isConfiner_lower_bound_general hE hp.1 hp.2
      ((le_max_left _ _).trans hN_real) hconf
    rw [hkH] at hlb
    have h2kn : 2 * k / (#H.verts : ℝ) < p ^ k := by
      have hV_pos : (0 : ℝ) < (#H.verts : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hN1_pos hNV
      rw [div_lt_iff₀ hV_pos]
      have := (div_le_iff₀ hpk_pos).mp ((le_max_right _ _).trans hN_real); linarith
    linarith
  rcases le_or_gt 1 ε with hε1 | hε_lt1
  · linarith [(f_kr_inv_mem_Icc hrk0 hreff ⟨(sub_pos.mpr hp.2).le, by linarith [hp.1]⟩).1]
  · by_contra hlt; push Not at hlt
    obtain ⟨N₀, hN0_pos, hN0_thresh, hN0_err⟩ := exists_nat_threshold_and_err
      (A := dualStrongestN r k p) (dualStrongestC_pos hr0 hk1 hp).le (sub_pos.mpr hlt)
    obtain ⟨V, E, _, _, H, hNV, hE, hkH, hrH, hmin3, hconf⟩ := hfam N₀
    have hV : H.verts.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le hN0_pos hNV)
    have hn_dual : dualStrongestN (sparsity H) (avgUniformity H) p ≤ (#H.verts : ℝ) := by
      rw [hrH, hkH]; exact hN0_thresh.trans (Nat.cast_le.mpr hNV)
    have hlb := isConfiner_dual_lower_bound_iii hV hE (by rw [hrH, hkH]; linarith)
      hmin3 ⟨hε_pos, hε_lt1⟩ hp hconf hn_dual
    rw [hrH, hkH, mul_comm r k] at hlb
    linarith [hN0_err (#H.verts) hNV]

end GapAndFamily

/-! ### Section 4: Functional Dispersers (`TH:disp-lower-bound-show` (ii)) and Vertex
Expanders (ii) -/

section DisperserAndExpander

private lemma log_div_log_two_lt_self {x : ℝ} (hx : 0 < x) :
    Real.log x / Real.log 2 < x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_lt_log two_pos (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
    rwa [Real.log_exp] at h
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdiv := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' two_ne_zero] at hdiv
  exact (div_lt_iff₀ hlog2_pos).mpr (by nlinarith)

private lemma self_lt_two_rpow (x : ℝ) : x < (2 : ℝ) ^ x := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans_lt (Real.rpow_pos_of_pos two_pos x)
  · have h := (div_lt_iff₀ (Real.log_pos one_lt_two)).mp (log_div_log_two_lt_self hx)
    have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log x < Real.log 2 * x)
    rwa [Real.exp_log hx, ← Real.rpow_def_of_pos two_pos] at hexp

private lemma one_sub_inv_rpow_le_exp {U LU : ℝ} (hU : 1 < U) (hLU : 0 ≤ LU) :
    (1 - 1 / U) ^ LU ≤ Real.exp (-LU / U) := by
  have h1 : 0 < 1 - 1 / U := sub_pos.mpr ((div_lt_one (by linarith)).mpr hU)
  have h2 : 1 - 1 / U ≤ Real.exp (-1 / U) := by
    linarith [Real.add_one_le_exp (-1 / U), show (-1 : ℝ) / U + 1 = 1 - 1 / U by ring]
  calc (1 - 1 / U) ^ LU ≤ (Real.exp (-1 / U)) ^ LU := Real.rpow_le_rpow h1.le h2 hLU
    _ = Real.exp (-LU / U) := by rw [← Real.exp_mul]; congr 1; ring

private lemma rpow_seven_quarters_sub_sq_ge {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    (1 - p) / 16 ≤ p ^ (7 / 4 : ℝ) - p ^ (2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hq_pos : 0 < p ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hq_lt1 : p ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one hp0.le hp1 (by norm_num)
  have hq2_lt1 : p ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hp0.le hp1 (by norm_num)
  have hq_sq : (p ^ (1 / 4 : ℝ)) ^ 2 = p ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hs_sq : (p ^ (1 / 2 : ℝ)) ^ 2 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hpow_fac : p ^ (7 / 4 : ℝ) - p ^ (2 : ℝ) = p ^ (7 / 4 : ℝ) * (1 - p ^ (1 / 4 : ℝ)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hp0]; norm_num
  have h1p_fac :
      (1 - p ^ (1 / 4 : ℝ)) * (1 + p ^ (1 / 4 : ℝ)) * (1 + p ^ (1 / 2 : ℝ)) = 1 - p := by
    have h1 : (1 - p ^ (1 / 4 : ℝ)) * (1 + p ^ (1 / 4 : ℝ)) = 1 - p ^ (1 / 2 : ℝ) := by
      nlinarith [hq_sq]
    nlinarith [hs_sq]
  have hprod_lt : (1 + p ^ (1 / 4 : ℝ)) * (1 + p ^ (1 / 2 : ℝ)) ≤ 4 := by
    have : 0 ≤ 1 + p ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have h1p_ge : (1 - p) / 4 ≤ 1 - p ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hprod_lt (sub_nonneg.mpr hq_lt1.le)]
  have hp74_ge : (1 / 4 : ℝ) ≤ p ^ (7 / 4 : ℝ) := by
    have hpow4 : (1 / 4 : ℝ) ^ 4 ≤ (p ^ (7 / 4 : ℝ)) ^ 4 := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      rw [show (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp 7)
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hp0.le _) hpow4
  rw [hpow_fac]
  calc (1 - p) / 16 = (1 / 4 : ℝ) * ((1 - p) / 4) := by ring
    _ ≤ p ^ (7 / 4 : ℝ) * (1 - p ^ (1 / 4 : ℝ)) :=
        mul_le_mul hp74_ge h1p_ge (by linarith [hp1]) (Real.rpow_nonneg hp0.le _)

private lemma lowerBoundConstC_le_two_pow : lowerBoundConstC ≤ (2 : ℝ) ^ (306 : ℕ) := by
  have ht_le : lowerBoundT ≤ 51 / 4 := lowerBoundT_le.trans (by norm_num)
  have h2_le : (2 : ℝ) ^ (lowerBoundT / 2) ≤ (2 : ℝ) ^ (7 : ℕ) :=
    (Real.rpow_natCast (2 : ℝ) 7).symm ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h3_le : (3 : ℝ) ^ lowerBoundT ≤ (3 : ℝ) ^ (13 : ℕ) :=
    (Real.rpow_natCast (3 : ℝ) 13).symm ▸
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (ht_le.trans (by norm_num))
  have hleft : (2 : ℝ) ^ (lowerBoundT / 2) * ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)) ≤
      (2 : ℝ) ^ (306 : ℕ) := by
    have hnum : (2 : ℝ) ^ (7 : ℕ) * ((3 : ℝ) ^ (13 : ℕ) * (7.6 * 10 ^ 6)) ≤
        (2 : ℝ) ^ (51 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (lowerBoundT / 2) * ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6))
        ≤ (2 : ℝ) ^ (7 : ℕ) * ((3 : ℝ) ^ (13 : ℕ) * (7.6 * 10 ^ 6)) := by gcongr
      _ ≤ (2 : ℝ) ^ (51 : ℕ) := hnum
      _ ≤ (2 : ℝ) ^ (306 : ℕ) := pow_le_pow_right₀ one_le_two (by norm_num)
  have hright : (2 * 120 * 63200 : ℝ) ^ lowerBoundT ≤ (2 : ℝ) ^ (306 : ℕ) := by
    calc (2 * 120 * 63200 : ℝ) ^ lowerBoundT
        ≤ ((2 : ℝ) ^ (24 : ℕ)) ^ lowerBoundT :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) lowerBoundT_pos.le
      _ ≤ ((2 : ℝ) ^ (24 : ℕ)) ^ (51 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
      _ = (2 : ℝ) ^ (306 : ℕ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 24, ← Real.rpow_mul zero_le_two,
            show ((24 : ℕ) : ℝ) * (51 / 4 : ℝ) = ((306 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [lowerBoundConstC_def]; exact max_le hleft hright

private lemma two_pow_neg_two_u_seven_le {u : ℕ} (hu1 : 1 ≤ u) :
    (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) ≤ 1 / 512 := by
  have hu_r : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu1
  have hexp : -(2 * (u : ℝ) + 7 : ℝ) ≤ -((9 : ℕ) : ℝ) := by push_cast; linarith
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
    (by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num)

/-- Threshold multiplier `400 + 91 u` in `\label{TH:disp-lower-bound-show}`(ii). -/
def dispThreshold (u : ℕ) : ℝ := 400 + 91 * (u : ℝ)

lemma dispThreshold_def (u : ℕ) : dispThreshold u = 400 + 91 * (u : ℝ) := by rfl

/-- Additive constant `2 u + 7` in `\label{TH:disp-lower-bound-show}`(ii). -/
def dispConst (u : ℕ) : ℝ := 2 * (u : ℝ) + 7

lemma dispConst_def (u : ℕ) : dispConst u = 2 * (u : ℝ) + 7 := by rfl

private lemma disp_goal_of_two_pow_le {u d : ℕ} {ε_tilde : ℝ} (hεt : 0 < ε_tilde)
    (h2d : (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) * ε_tilde⁻¹ ≤ (2 : ℝ) ^ d) :
    -Real.log ε_tilde / Real.log 2 - dispConst u ≤ (d : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog := Real.log_le_log (by positivity) h2d
  rw [Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (inv_pos.mpr hεt).ne',
    Real.log_rpow two_pos, Real.log_inv, Real.log_pow] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
  rw [add_div, mul_div_cancel_right₀ _ hlog2.ne', mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
  rw [dispConst_def]; linarith

private lemma disp_six_rearrange (a b c d e f g h : ℝ) :
    a * (b * c * d) * e * f * g * h = (a * b * f * h) * (c * g) * (d * e) := by ring

private lemma disp_thresh_le_two_pow {u n : ℕ} {U ε_tilde k_H R p : ℝ}
    (hu1 : 1 ≤ u) (hU_eq : U = (2 : ℝ) ^ u) (hp_half : 1 / 2 ≤ p) (h1p_eq : 1 - p = 1 / U)
    (hεt_pos : 0 < ε_tilde) (hεt_inv : 1 < ε_tilde⁻¹)
    (hkH_gt : 7 / 4 < k_H) (hkH_ub : k_H ≤ 3 * U * ε_tilde⁻¹)
    (hR_nn : 0 ≤ R) (hR_lt : R < ε_tilde⁻¹)
    (hn_exp : ((486 + 90 * u : ℕ) : ℝ) + 77 * ε_tilde⁻¹ ≤ (n : ℝ)) :
    lowerBoundConstC * k_H ^ lowerBoundExpA * R ^ lowerBoundExpB *
      p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV) *
      (min 1 (k_H - 1)) ^ (-lowerBoundExpW) ≤ (2 : ℝ) ^ n := by
  have hU_ge2 : (2 : ℝ) ≤ U := by rw [hU_eq]; exact_mod_cast Nat.pow_le_pow_right two_pos hu1
  have hU_pos : 0 < U := by linarith
  have hp0 : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by rw [h1p_eq]; positivity
  have hkH_pos : 0 < k_H := by linarith
  have hm_pos : 0 < min 1 (k_H - 1) := lt_min one_pos (by linarith)
  have ht_pos : 0 < lowerBoundT := lowerBoundT_pos
  have ht_le : lowerBoundT ≤ 51 / 4 := lowerBoundT_le.trans (by norm_num)
  have ha_le64 : lowerBoundExpA ≤ ((64 : ℕ) : ℝ) := by
    push_cast; exact lowerBoundExpA_le.trans (by norm_num)
  have hkH_pow : k_H ^ lowerBoundExpA ≤
      (2 : ℝ) ^ (103 : ℕ) * U ^ (64 : ℕ) * (ε_tilde⁻¹) ^ (64 : ℕ) := by
    have hbase1 : 1 ≤ 3 * U * ε_tilde⁻¹ := by nlinarith
    have h3_64 : (3 : ℝ) ^ (64 : ℕ) ≤ (2 : ℝ) ^ (103 : ℕ) := by norm_num
    calc k_H ^ lowerBoundExpA ≤ (3 * U * ε_tilde⁻¹) ^ lowerBoundExpA :=
          Real.rpow_le_rpow hkH_pos.le hkH_ub (by rw [lowerBoundExpA_def]; positivity)
      _ ≤ (3 * U * ε_tilde⁻¹) ^ ((64 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase1 ha_le64
      _ = (3 : ℝ) ^ (64 : ℕ) * U ^ (64 : ℕ) * (ε_tilde⁻¹) ^ (64 : ℕ) := by
          rw [Real.rpow_natCast, mul_pow, mul_pow]
      _ ≤ (2 : ℝ) ^ (103 : ℕ) * U ^ (64 : ℕ) * (ε_tilde⁻¹) ^ (64 : ℕ) := by gcongr
  have hR_pow : R ^ lowerBoundExpB ≤ (ε_tilde⁻¹) ^ (13 : ℕ) := by
    rw [lowerBoundExpB_def]
    calc R ^ lowerBoundT ≤ (ε_tilde⁻¹) ^ lowerBoundT :=
          Real.rpow_le_rpow hR_nn hR_lt.le ht_pos.le
      _ ≤ (ε_tilde⁻¹) ^ ((13 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hεt_inv.le
            (by push_cast; exact ht_le.trans (by norm_num))
      _ = (ε_tilde⁻¹) ^ (13 : ℕ) := Real.rpow_natCast _ _
  have hp_pow : p ^ (-lowerBoundExpU) ≤ (2 : ℝ) ^ (64 : ℕ) := by
    rw [Real.rpow_neg hp0.le, ← Real.inv_rpow hp0.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hp0.le) ((inv_le_comm₀ hp0 two_pos).mpr (by linarith))
      (by rw [lowerBoundExpU_def]; positivity)).trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (by rw [lowerBoundExpU_def, ← lowerBoundExpA_def]; exact ha_le64)).trans_eq
        (Real.rpow_natCast _ _))
  have h1p_pow : (1 - p) ^ (-lowerBoundExpV) ≤ U ^ (26 : ℕ) := by
    rw [h1p_eq, one_div, Real.rpow_neg (inv_nonneg.mpr hU_pos.le), Real.inv_rpow hU_pos.le,
      inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by push_cast; exact lowerBoundExpV_le.trans (by norm_num))).trans_eq (Real.rpow_natCast _ _)
  have hm_pow : (min 1 (k_H - 1)) ^ (-lowerBoundExpW) ≤ (2 : ℝ) ^ (13 : ℕ) := by
    rw [Real.rpow_neg hm_pos.le, ← Real.inv_rpow hm_pos.le]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hm_pos.le) ((inv_le_comm₀ hm_pos two_pos).mpr
      (le_min (by norm_num) (by linarith))) (by rw [lowerBoundExpW_def]; positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le one_le_two (by
        rw [lowerBoundExpW_def]; push_cast; exact ht_le.trans (by norm_num))).trans_eq
        (Real.rpow_natCast _ _))
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
    lowerBoundConstC_le_two_pow hkH_pow (Real.rpow_nonneg hkH_pos.le _) (by positivity))
    hR_pow (Real.rpow_nonneg hR_nn _) (by positivity))
    hp_pow (Real.rpow_nonneg hp0.le _) (by positivity))
    h1p_pow (Real.rpow_nonneg h1p_pos.le _) (by positivity))
    hm_pow (Real.rpow_nonneg hm_pos.le _) (by positivity)
  rw [disp_six_rearrange, show (2 : ℝ) ^ (306 : ℕ) * (2 : ℝ) ^ (103 : ℕ) * (2 : ℝ) ^ (64 : ℕ) *
      (2 : ℝ) ^ (13 : ℕ) = (2 : ℝ) ^ (486 : ℕ) by rw [← pow_add, ← pow_add, ← pow_add],
    show U ^ (64 : ℕ) * U ^ (26 : ℕ) = (2 : ℝ) ^ (90 * u : ℕ) by
      rw [hU_eq, ← pow_add, ← pow_mul]; congr 1; ring,
    ← pow_add, ← pow_add] at hprod
  have hE_77 : (ε_tilde⁻¹) ^ (77 : ℕ) ≤ (2 : ℝ) ^ (77 * ε_tilde⁻¹) := by
    calc (ε_tilde⁻¹) ^ (77 : ℕ) ≤ ((2 : ℝ) ^ ε_tilde⁻¹) ^ (77 : ℕ) :=
          pow_le_pow_left₀ (inv_pos.mpr hεt_pos).le (self_lt_two_rpow _).le 77
      _ = (2 : ℝ) ^ (77 * ε_tilde⁻¹) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
            mul_comm _ ((77 : ℕ) : ℝ), Nat.cast_ofNat]
  refine hprod.trans ?_
  calc (2 : ℝ) ^ (486 + 90 * u : ℕ) * (ε_tilde⁻¹) ^ (77 : ℕ)
      ≤ (2 : ℝ) ^ ((486 + 90 * u : ℕ) : ℝ) * (2 : ℝ) ^ (77 * ε_tilde⁻¹) := by
        rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_left hE_77 (by positivity)
    _ = (2 : ℝ) ^ (((486 + 90 * u : ℕ) : ℝ) + 77 * ε_tilde⁻¹) := (Real.rpow_add two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hn_exp
    _ = (2 : ℝ) ^ n := Real.rpow_natCast _ _

private lemma two_pow_le_lowerBoundC_kδ_mul {u : ℕ} {U p k_H : ℝ}
    (hU_pos : 0 < U) (hU_eq : U = (2 : ℝ) ^ u) (hp_half : 1 / 2 ≤ p) (h1p_eq : 1 - p = 1 / U)
    (hkH_gt : 7 / 4 < k_H) :
    (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) ≤ lowerBoundC_kδ k_H p * k_H := by
  have hU2 : (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) = 1 / (128 * U ^ 2) := by
    rw [Real.rpow_neg zero_le_two, show (2 * (u : ℝ) + 7 : ℝ) = ((2 * u + 7 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast, pow_add, mul_comm 2 u, pow_mul, ← hU_eq, one_div]
    norm_num; ring
  rw [hU2]
  have hp_fac : 1 / (2 * U ^ 2) ≤ p * (1 - p) ^ 2 := by
    rw [h1p_eq, one_div_pow]
    exact (mul_le_mul_of_nonneg_right hp_half (by positivity)).trans_eq' (by ring)
  rcases lt_or_ge k_H 2 with hkH_lt2 | hkH_ge2
  · have hmin_ge : (3 / 8 : ℝ) ≤ min (1 / k_H) ((k_H - 1) / 2) :=
      le_min (by rw [le_div_iff₀ (by linarith)]; linarith) (by linarith)
    have hC_ge : 1 / (160 * U ^ 2) ≤ lowerBoundC_kδ k_H p := by
      rw [lowerBoundC_kδ_def]
      calc 1 / (160 * U ^ 2) = (1 / 30 : ℝ) * (1 / (2 * U ^ 2)) * (3 / 8 : ℝ) := by ring
        _ ≤ (1 / 30 : ℝ) * (p * (1 - p) ^ 2) * min (1 / k_H) ((k_H - 1) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp_fac (by norm_num)) hmin_ge
              (by norm_num) (by positivity)
        _ = (1 / 30 : ℝ) * p * (1 - p) ^ 2 * min (1 / k_H) ((k_H - 1) / 2) := by ring
    calc 1 / (128 * U ^ 2) ≤ (7 / 4 : ℝ) * (1 / (160 * U ^ 2)) := by
          rw [show (7 / 4 : ℝ) * (1 / (160 * U ^ 2)) = (7 / 640 : ℝ) / U ^ 2 by ring,
            show 1 / (128 * U ^ 2) = (1 / 128 : ℝ) / U ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg U)
      _ ≤ k_H * lowerBoundC_kδ k_H p := mul_le_mul hkH_gt.le hC_ge (by positivity) (by positivity)
      _ = lowerBoundC_kδ k_H p * k_H := mul_comm _ _
  · rw [lowerBoundC_kδ_eq_of_two_le hkH_ge2,
      show p * (1 - p) ^ 2 / (30 * k_H) * k_H = p * (1 - p) ^ 2 / 30 by
        field_simp [(by linarith : k_H ≠ 0)]]
    calc 1 / (128 * U ^ 2) ≤ 1 / (60 * U ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith [sq_pos_of_pos hU_pos])
      _ = (1 / (2 * U ^ 2)) / 30 := by ring
      _ ≤ p * (1 - p) ^ 2 / 30 := div_le_div_of_nonneg_right hp_fac (by norm_num)

private lemma funcDisperser_seed_ge_of_hypergraph {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} {n d m u : ℕ} {ε L U ε_tilde p : ℝ} {ℓ : ℤ}
    (hu1 : 1 ≤ u) (hmnd : m < n + d) (hV : H.verts.Nonempty) (hE : H.edges.Nonempty)
    (hN_eq : (#H.verts : ℝ) = (2 : ℝ) ^ n) (hM_eq : (#H.edges : ℝ) = (2 : ℝ) ^ m)
    (hℓ_eq : ℓ = (n : ℤ) - (u : ℤ) + (d : ℤ) - (m : ℤ))
    (hL_eq : L = (2 : ℝ) ^ ℓ) (hU_eq : U = (2 : ℝ) ^ u)
    (hp_eq : p = 1 - 1 / U) (hεt_eq : ε_tilde = ε - p ^ (L * U))
    (hεt_pos : 0 < ε_tilde)
    (hn : dispThreshold u * (ε_tilde⁻¹ + max (ℓ : ℝ) 0 + 1) ≤ (n : ℝ))
    (hdeg_le : sparsity H * avgUniformity H ≤ (2 : ℝ) ^ d)
    (hkH_le : avgUniformity H ≤ L * U) (hconf : IsConfiner H ε p) :
    -Real.log ε_tilde / Real.log 2 - dispConst u ≤ (d : ℝ) := by
  have hU_ge2 : (2 : ℝ) ≤ U := by rw [hU_eq]; exact_mod_cast Nat.pow_le_pow_right two_pos hu1
  have hU_pos : 0 < U := by linarith
  have hp_ge_half : (1 / 2 : ℝ) ≤ p := by
    have := one_div_le_one_div_of_le two_pos hU_ge2; rw [hp_eq]; linarith
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by rw [hp_eq]; linarith [div_pos one_pos hU_pos]
  have h1p_eq : 1 - p = 1 / U := by rw [hp_eq]; ring
  have hLU_eq : L * U = (2 : ℝ) ^ ((n : ℤ) + (d : ℤ) - (m : ℤ)) := by
    rw [hL_eq, hU_eq, hℓ_eq, ← zpow_natCast (2 : ℝ) u, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hLU_ge2 : (2 : ℝ) ≤ L * U := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := (zpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℤ) + (d : ℤ) - (m : ℤ)) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ = L * U := hLU_eq.symm
  have hLU_pos : 0 < L * U := by linarith
  have hpow_le_sq : p ^ (L * U) ≤ p ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hLU_ge2
  rcases le_or_gt ((2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ))) ε_tilde with hbig | hεt_small
  · refine disp_goal_of_two_pow_le hεt_pos ?_
    exact ((div_le_one hεt_pos).mpr hbig).trans' (le_of_eq (div_eq_mul_inv _ _)) |>.trans
      (one_le_pow₀ one_le_two)
  refine disp_goal_of_two_pow_le hεt_pos ?_
  have hM_pos : 0 < (#H.edges : ℝ) := by rw [hM_eq]; positivity
  have hRLU : sparsity H * (L * U) = (2 : ℝ) ^ d := by
    rw [sparsity_def, hN_eq, hM_eq, hLU_eq, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero,
      zpow_natCast, zpow_natCast, zpow_natCast]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2n, h2m]
  have hn_base : (400 + 91 * (u : ℝ)) * (ε_tilde⁻¹ + max (ℓ : ℝ) 0 + 1) ≤ (n : ℝ) :=
    dispThreshold_def u ▸ hn
  have hεt_inv_gt : (1 : ℝ) < ε_tilde⁻¹ :=
    (one_lt_inv₀ hεt_pos).mpr (hεt_small.trans_le ((two_pow_neg_two_u_seven_le hu1).trans
      (by norm_num)))
  have hℓ_nn : 0 ≤ max (ℓ : ℝ) 0 := le_max_right _ _
  have hu_r : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu1
  have hn_ge_u7 : u + 7 ≤ n := by
    exact_mod_cast (show ((u + 7 : ℕ) : ℝ) ≤ (n : ℝ) by
      push_cast; nlinarith only [hn_base, hεt_inv_gt, hℓ_nn, hu_r])
  have hN_ge_128U : 128 * U ≤ (#H.verts : ℝ) := by
    rw [show 128 * U = (2 : ℝ) ^ (u + 7) by rw [hU_eq, pow_add]; norm_num; ring, hN_eq]
    exact pow_le_pow_right₀ one_le_two hn_ge_u7
  have hN_inv : 1 / (p * (1 - p)) ≤ (#H.verts : ℝ) := by
    have hpq : 1 / (2 * U) ≤ p * (1 - p) := by
      rw [h1p_eq]
      exact (by field_simp [hU_pos.ne'] : 1 / (2 * U) = (1 / 2) * (1 / U)).le.trans
        (mul_le_mul_of_nonneg_right hp_ge_half (div_nonneg zero_le_one hU_pos.le))
    have h1 : 1 / (p * (1 - p)) ≤ 2 * U :=
      (one_div_le_one_div (mul_pos hp0 (sub_pos.mpr hp1)) (by positivity)).mpr hpq |>.trans_eq
        (one_div_one_div _)
    linarith
  rcases le_or_gt (avgUniformity H) (7 / 4 : ℝ) with hkH_small | hkH_big
  · exfalso
    have hlb := isConfiner_lower_bound_general hE hp0 hp1 hN_inv hconf
    have hpk_ge : p ^ (7 / 4 : ℝ) ≤ p ^ avgUniformity H :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hkH_small
    have hdiff_ge := rpow_seven_quarters_sub_sq_ge hp_ge_half hp1
    have h72_le : 2 * avgUniformity H / (#H.verts : ℝ) ≤ (1 - p) / 32 := by
      have h1 : 2 * avgUniformity H / (#H.verts : ℝ) ≤ (7 / 2 : ℝ) / (128 * U) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hN_ge_128U
      have h2 : (7 / 2 : ℝ) / (128 * U) ≤ (1 / U) / 32 := by
        rw [show (7 / 2 : ℝ) / (128 * U) = (7 / 256 : ℝ) * (1 / U) by ring,
          show (1 / U) / 32 = (8 / 256 : ℝ) * (1 / U) by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [h1p_eq]; exact h1.trans h2
    have hpow_ge : (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) ≤ (1 / U) / 32 := by
      rw [hU_eq, show (1 / (2 : ℝ) ^ u) / 32 = (2 : ℝ) ^ (-((u + 5 : ℕ) : ℝ)) by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_add]; norm_num; ring]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    linarith [hεt_eq, h1p_eq]
  have hkH_gt1 : 1 < avgUniformity H := by linarith
  rcases le_or_gt (p ^ (L * U)) (ε_tilde / 3) with hsmall_tail | hbig_tail
  · have hε0 : 0 < ε := by linarith [Real.rpow_pos_of_pos hp0 (L * U)]
    have hε_le : ε ≤ (4 / 3 : ℝ) * ε_tilde := by linarith
    have hε1 : ε < 1 / 2 := by linarith [two_pow_neg_two_u_seven_le hu1]
    have hL_le_rpow : L ≤ (2 : ℝ) ^ (max (ℓ : ℝ) 0) := by
      rw [hL_eq, ← Real.rpow_intCast (2 : ℝ) ℓ]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left _ _)
    have hN_ge_max : max (4 * avgUniformity H) (2 / (1 - p)) ≤ (#H.verts : ℝ) := by
      refine max_le ?_ (by
        have h2U : 2 / (1 - p) = 2 * U := by rw [h1p_eq]; field_simp [hU_pos.ne']
        linarith)
      have hkH_ub : avgUniformity H ≤ (2 : ℝ) ^ max (ℓ : ℝ) 0 * (2 : ℝ) ^ (u : ℝ) := by
        refine hkH_le.trans ((mul_le_mul_of_nonneg_right hL_le_rpow hU_pos.le).trans_eq ?_)
        rw [hU_eq, Real.rpow_natCast]
      calc 4 * avgUniformity H
          ≤ (2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) ^ max (ℓ : ℝ) 0 * (2 : ℝ) ^ (u : ℝ)) := by
            rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; gcongr
        _ = (2 : ℝ) ^ (max (ℓ : ℝ) 0 + (u : ℝ) + 2) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by nlinarith only [hn_base, hεt_inv_gt, hℓ_nn, hu_r])
        _ = (#H.verts : ℝ) := by rw [hN_eq, Real.rpow_natCast]
    have hεM_ge1 : 1 ≤ ε * (#H.edges : ℝ) := by
      have hM_ge : (#H.verts : ℝ) / (L * U) ≤ (#H.edges : ℝ) := by
        rw [div_le_iff₀ hLU_pos, hN_eq, hM_eq, hLU_eq, zpow_sub₀ two_ne_zero,
          zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_natCast]
        have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ d := le_mul_of_one_le_right (by positivity) h2d
          _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ n * (2 : ℝ) ^ d / (2 : ℝ) ^ m) := by field_simp [h2m]
      have hN_ge_prod : ε_tilde⁻¹ * (L * U) ≤ (#H.verts : ℝ) := by
        have h1 : ε_tilde⁻¹ ≤ (2 : ℝ) ^ ε_tilde⁻¹ := (self_lt_two_rpow _).le
        have h2 : L * U ≤ (2 : ℝ) ^ (max (ℓ : ℝ) 0 + (u : ℝ)) := by
          rw [Real.rpow_add two_pos, Real.rpow_natCast, ← hU_eq]
          exact mul_le_mul_of_nonneg_right hL_le_rpow hU_pos.le
        calc ε_tilde⁻¹ * (L * U) ≤ (2 : ℝ) ^ ε_tilde⁻¹ * (2 : ℝ) ^ (max (ℓ : ℝ) 0 + (u : ℝ)) :=
              mul_le_mul h1 h2 hLU_pos.le (by positivity)
          _ = (2 : ℝ) ^ (ε_tilde⁻¹ + (max (ℓ : ℝ) 0 + (u : ℝ))) := (Real.rpow_add two_pos _ _).symm
          _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two
              (by nlinarith only [hn_base, hεt_inv_gt, hℓ_nn, hu_r])
          _ = (#H.verts : ℝ) := by rw [hN_eq, Real.rpow_natCast]
      have h2 : 1 ≤ ε_tilde * ((#H.verts : ℝ) / (L * U)) := by
        rw [← mul_div_assoc, one_le_div hLU_pos]
        calc L * U = ε_tilde * (ε_tilde⁻¹ * (L * U)) := by field_simp [hεt_pos.ne']
          _ ≤ ε_tilde * (#H.verts : ℝ) := mul_le_mul_of_nonneg_left hN_ge_prod hεt_pos.le
      have hεt_le : ε_tilde ≤ ε := by linarith [Real.rpow_pos_of_pos hp0 (L * U)]
      exact (h2.trans (mul_le_mul_of_nonneg_left hM_ge hεt_pos.le)).trans
        (mul_le_mul_of_nonneg_right hεt_le hM_pos.le)
    have hsp := isConfiner_sparsity_ge_log hp0 hp1 hkH_gt1 hε0 hε1 hN_ge_max hεM_ge1 hconf
    have hkH_pos : 0 < avgUniformity H := zero_lt_one.trans hkH_gt1
    have hRk_ge : (1 / 216 : ℝ) * ε⁻¹ * Real.log ((1 - p)⁻¹) ≤ sparsity H * avgUniformity H := by
      rw [mul_comm (sparsity H)]
      exact (mul_le_mul_of_nonneg_left hsp hkH_pos.le).trans_eq' (by field_simp [hkH_pos.ne'])
    have hlogU_ge : Real.log 2 ≤ Real.log ((1 - p)⁻¹) := by
      rw [h1p_eq, one_div, inv_inv]; exact Real.log_le_log two_pos hU_ge2
    have hconst_ge : (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) ≤ Real.log 2 / 288 := by
      linarith [two_pow_neg_two_u_seven_le hu1, Real.log_two_gt_d9]
    have hε_inv_ge : (3 / 4 : ℝ) * ε_tilde⁻¹ ≤ ε⁻¹ := by
      rw [show (3 / 4 : ℝ) * ε_tilde⁻¹ = ((4 / 3 : ℝ) * ε_tilde)⁻¹ by ring]
      exact inv_anti₀ hε0 hε_le
    calc (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) * ε_tilde⁻¹ ≤ (Real.log 2 / 288) * ε_tilde⁻¹ :=
          mul_le_mul_of_nonneg_right hconst_ge (inv_pos.mpr hεt_pos).le
      _ = (1 / 216 : ℝ) * ((3 / 4 : ℝ) * ε_tilde⁻¹) * Real.log 2 := by ring
      _ ≤ (1 / 216 : ℝ) * ε⁻¹ * Real.log ((1 - p)⁻¹) := by gcongr
      _ ≤ sparsity H * avgUniformity H := hRk_ge
      _ ≤ (2 : ℝ) ^ d := hdeg_le
  · rcases le_or_gt ε_tilde⁻¹ (sparsity H) with hR_big | hR_small
    · rw [← hRLU]
      have h2_le1 : (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      calc (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) * ε_tilde⁻¹ ≤ 1 * sparsity H :=
            mul_le_mul h2_le1 hR_big (inv_pos.mpr hεt_pos).le zero_le_one
        _ ≤ sparsity H * (L * U) := by
            rw [one_mul]; exact le_mul_of_one_le_right (sparsity_nonneg H) (by linarith)
    · have hexp_negL : ε_tilde / 3 < Real.exp (-L) := by
        have h1 : p ^ (L * U) ≤ Real.exp (-(L * U) / U) := by
          rw [hp_eq]; exact one_sub_inv_rpow_le_exp (by linarith) hLU_pos.le
        rw [show -(L * U) / U = -L by field_simp [hU_pos.ne']] at h1
        exact hbig_tail.trans_le h1
      have hL_lt : L < 3 * ε_tilde⁻¹ := by
        have h1 : Real.exp L < 3 * ε_tilde⁻¹ := by
          rw [Real.exp_neg] at hexp_negL
          have hinv := inv_strictAnti₀ (by positivity) hexp_negL
          rw [inv_inv, inv_div] at hinv
          linarith [show (3 / ε_tilde : ℝ) = 3 * ε_tilde⁻¹ from div_eq_mul_inv 3 ε_tilde]
        have hlog := Real.log_lt_log (Real.exp_pos L) h1; rw [Real.log_exp] at hlog
        exact hlog.trans_le ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
      have hkH_bound : avgUniformity H ≤ 3 * U * ε_tilde⁻¹ :=
        hkH_le.trans ((mul_le_mul_of_nonneg_right hL_lt.le hU_pos.le).trans_eq (by ring))
      have hn_exp : ((486 + 90 * u : ℕ) : ℝ) + 77 * ε_tilde⁻¹ ≤ (n : ℝ) := by
        push_cast; nlinarith only [hn_base, hεt_inv_gt, hℓ_nn, hu_r]
      have hN_thresh : lowerBoundConstC * avgUniformity H ^ lowerBoundExpA *
          sparsity H ^ lowerBoundExpB * p ^ (-lowerBoundExpU) * (1 - p) ^ (-lowerBoundExpV) *
          (min 1 (avgUniformity H - 1)) ^ (-lowerBoundExpW) ≤ (#H.verts : ℝ) :=
        (disp_thresh_le_two_pow hu1 hU_eq hp_ge_half h1p_eq hεt_pos hεt_inv_gt hkH_big hkH_bound
          (sparsity_nonneg H) hR_small hn_exp).trans_eq hN_eq.symm
      obtain ⟨A, hA_sub, hA_card, hA_conf⟩ :=
        exists_subset_card_confinementProb_ge_lower_bound hV hE hkH_gt1 ⟨hp0, hp1⟩ hN_thresh
      have hconfA := hconf A hA_sub hA_card
      rcases min_cases (p ^ avgUniformity H + lowerBoundC_kδ (avgUniformity H) p / sparsity H) 1
        with ⟨hmin_eq, _⟩ | ⟨hmin_eq, hge1⟩
      · rw [hmin_eq] at hA_conf
        have hpk_ge : p ^ (L * U) ≤ p ^ avgUniformity H :=
          Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le hkH_le
        have hεt_ge_div : lowerBoundC_kδ (avgUniformity H) p / sparsity H ≤ ε_tilde := by linarith
        have hRk_ge : lowerBoundC_kδ (avgUniformity H) p * avgUniformity H * ε_tilde⁻¹ ≤
            sparsity H * avgUniformity H := by
          have h1 : lowerBoundC_kδ (avgUniformity H) p * ε_tilde⁻¹ ≤ sparsity H := by
            rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hεt_pos]
            exact (div_le_iff₀ (sparsity_pos hV hE)).mp hεt_ge_div |>.trans_eq (mul_comm _ _)
          exact (le_of_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hkH_gt1.le))
        have hconst_prod :=
          two_pow_le_lowerBoundC_kδ_mul hU_pos hU_eq hp_ge_half h1p_eq hkH_big
        calc (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) * ε_tilde⁻¹ ≤
              (lowerBoundC_kδ (avgUniformity H) p * avgUniformity H) * ε_tilde⁻¹ :=
            mul_le_mul_of_nonneg_right hconst_prod (inv_pos.mpr hεt_pos).le
          _ ≤ sparsity H * avgUniformity H := hRk_ge
          _ ≤ (2 : ℝ) ^ d := hdeg_le
      · exfalso
        rw [hmin_eq] at hA_conf
        have hε_ge1 : 1 ≤ ε := hA_conf.trans hconfA
        have hεt_ge_U : 1 / U ≤ ε_tilde := by
          have h1p2 : p ^ (2 : ℝ) = (1 - 1 / U) ^ 2 := by
            rw [hp_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have h2U : 1 - (1 - 1 / U) ^ 2 = 2 / U - (1 / U) ^ 2 := by ring
          have h1 : (1 / U) ^ 2 ≤ (1 / 2 : ℝ) * (1 / U) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le two_pos hU_ge2)
              (div_nonneg zero_le_one hU_pos.le)
          linarith [hpow_le_sq, h1p2, h2U, hεt_eq, show 0 ≤ 1 / U by positivity]
        have hpow_le_U : (2 : ℝ) ^ (-(2 * (u : ℝ) + 7 : ℝ)) ≤ 1 / U := by
          rw [hU_eq, one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        linarith

/-- **Theorem `TH:disp-lower-bound-show` (part (ii))** (repaired with `1 ≤ u ≤ n` and `m < n + d`):
for an `(n - u, ε)`-functional disperser `F : {0, 1}^n × {0, 1}^d → {0, 1}^m` with entropy loss
`ℓ = n - u + d - m`, `L = 2^ℓ`, `U = 2^u`, and `ε̃ = ε - (1 - 1 / U)^(L U) > 0`, if
`dispThreshold u * (ε̃⁻¹ + max ℓ 0 + 1) ≤ n`, then `d ≥ -log₂ ε̃ - dispConst u`. -/
theorem funcDisperser_seed_ge {n d m u : ℕ}
    {F : (Fin n → Bool) × (Fin d → Bool) → (Fin m → Bool)} {ε : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n) (hmnd : m < n + d) (hdisp : IsFuncDisperser F (n - u) ε) :
    let ℓ : ℤ := (n : ℤ) - (u : ℤ) + (d : ℤ) - (m : ℤ)
    let L : ℝ := (2 : ℝ) ^ ℓ
    let U : ℝ := (2 : ℝ) ^ u
    let ε_tilde : ℝ := ε - (1 - 1 / U) ^ (L * U)
    0 < ε_tilde →
    dispThreshold u * (ε_tilde⁻¹ + max (ℓ : ℝ) 0 + 1) ≤ (n : ℝ) →
    -Real.log ε_tilde / Real.log 2 - dispConst u ≤ (d : ℝ) := by
  intro ℓ L U ε_tilde hεt_pos hn
  set H := funcDisperserHypergraph F
  have hV : H.verts.Nonempty := by rw [verts_funcDisperserHypergraph]; exact Finset.univ_nonempty
  have hE : H.edges.Nonempty := by rw [edges_funcDisperserHypergraph]; exact Finset.univ_nonempty
  have hN_eq : (#H.verts : ℝ) = (2 : ℝ) ^ n := by
    rw [card_verts_funcDisperserHypergraph]; push_cast; rfl
  have hM_eq : (#H.edges : ℝ) = (2 : ℝ) ^ m := by
    rw [card_edges_funcDisperserHypergraph]; push_cast; rfl
  have hdeg_le : sparsity H * avgUniformity H ≤ (2 : ℝ) ^ d := by
    rw [← avgDegree_eq_sparsity_mul_avgUniformity hV hE]
    exact avgDegree_funcDisperserHypergraph_le F
  have hkH_le : avgUniformity H ≤ L * U := by
    refine (avgUniformity_funcDisperserHypergraph_le F).trans_eq ?_
    dsimp only [L, U, ℓ]; rw [← zpow_natCast (2 : ℝ) u, ← zpow_add₀ two_ne_zero]; congr 1; ring
  exact funcDisperser_seed_ge_of_hypergraph hu1 hmnd hV hE hN_eq hM_eq rfl rfl rfl rfl rfl
    hεt_pos hn hdeg_le hkH_le (hdisp.isConfiner hun)

/-- **Vertex Expander Corollary (part (ii))** (§1.3.3, repaired with `1 < avgUniformity H`):
if `H` has `1 < avgUniformity H`, `δ, ε_touch ∈ (0, 1)`, `|V|` exceeds the `TH:lower-bound`
polynomial threshold at `1 - δ`, and every `⌈δ |V|⌉`-element vertex subset meets at least
`⌈ε_touch |E|⌉` hyperedges, then `ε_touch ≤ 1 - (1 - δ)^k - c(k, 1 - δ) / r`. -/
theorem vertexExpander_edge_touch_le_part2 {V E : Type*} [DecidableEq V] {H : MultiHypergraph V E}
    {δ ε_touch : ℝ} (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) (hk1 : 1 < avgUniformity H)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε_touch ∈ Set.Ioo (0 : ℝ) 1)
    (hn : lowerBoundConstC * avgUniformity H ^ lowerBoundExpA * sparsity H ^ lowerBoundExpB *
        (1 - δ) ^ (-lowerBoundExpU) * δ ^ (-lowerBoundExpV) *
        (min 1 (avgUniformity H - 1)) ^ (-lowerBoundExpW) ≤ (#H.verts : ℝ))
    (hexp : IsExactVertexExpander H ⌈δ * (#H.verts : ℝ)⌉₊ (⌈ε_touch * (#H.edges : ℝ)⌉₊ : ℝ)) :
    ε_touch ≤ 1 - (1 - δ) ^ avgUniformity H -
      lowerBoundC_kδ (avgUniformity H) (1 - δ) / sparsity H := by
  have hconf : IsConfiner H (1 - ε_touch) (1 - δ) := hexp.isConfiner hE hδ
  have hε' : 1 - ε_touch ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hδ' : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hδ.2, sub_lt_self 1 hδ.1⟩
  have hn' : lowerBoundConstC * avgUniformity H ^ lowerBoundExpA * sparsity H ^ lowerBoundExpB *
      (1 - δ) ^ (-lowerBoundExpU) * (1 - (1 - δ)) ^ (-lowerBoundExpV) *
      (min 1 (avgUniformity H - 1)) ^ (-lowerBoundExpW) ≤ (#H.verts : ℝ) := by
    simpa [sub_sub_cancel] using hn
  have hlb := isConfiner_lower_bound_ii hV hE hk1 hε' hδ' hn' hconf
  linarith

end DisperserAndExpander

/-! ### Section 5: Intended-Domain Joint Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

private lemma add_mod_eq_iff {m a j t : ℕ} (hm : 0 < m) (ha : a < m) (hj : j < m) :
    (a + t) % m = j ↔ a = (j + (m - t % m)) % m := by
  have hmod : t % m < m := Nat.mod_lt t hm
  set q := m * (t / m)
  have hdiv : q + t % m = t := Nat.div_add_mod t m
  have hmul : (t / m + 1) * m = q + m := by dsimp [q]; ring
  constructor <;> intro h
  · calc a = (a + (t / m + 1) * m) % m := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      _ = (a + t + (m - t % m)) % m := by congr 1; rw [hmul]; omega
      _ = ((a + t) % m + (m - t % m)) % m := (Nat.mod_add_mod _ _ _).symm
      _ = (j + (m - t % m)) % m := by rw [h]
  · subst h
    calc ((j + (m - t % m)) % m + t) % m = (j + (m - t % m) + t) % m := Nat.mod_add_mod _ _ _
      _ = (j + (t / m + 1) * m) % m := by congr 1; rw [hmul]; omega
      _ = j := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- A `3`-regular, `3`-uniform bipartite-shift multi-hypergraph on `Fin m × Fin 3` vertices and
`Fin m × Fin 3` hyperedges (`sparsity = 1`), where edge `(i, s)` consists of
`{(i, 0), (i + s mod m, 1), (i + 2 s mod m, 2)}`. -/
def bipartiteThreeReg3Unif (m : ℕ) : MultiHypergraph (Fin m × Fin 3) (Fin m × Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc e :=
    {(e.1, 0),
     (⟨(e.1.1 + e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, 1),
     (⟨(e.1.1 + 2 * e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, 2)}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

lemma bipartiteThreeReg3Unif_def (m : ℕ) :
    bipartiteThreeReg3Unif m =
      ⟨Finset.univ, Finset.univ,
        fun e ↦
          {(e.1, 0),
           (⟨(e.1.1 + e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, 1),
           (⟨(e.1.1 + 2 * e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, 2)},
        fun _ _ ↦ Finset.subset_univ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩ := by rfl

@[simp]
lemma bipartiteThreeReg3Unif_verts (m : ℕ) :
    (bipartiteThreeReg3Unif m).verts = Finset.univ := by rfl

@[simp]
lemma bipartiteThreeReg3Unif_edges (m : ℕ) :
    (bipartiteThreeReg3Unif m).edges = Finset.univ := by rfl

lemma bipartiteThreeReg3Unif_card_verts (m : ℕ) :
    #(bipartiteThreeReg3Unif m).verts = 3 * m := by
  simp [Finset.card_univ, Fintype.card_prod, mul_comm]

lemma bipartiteThreeReg3Unif_card_edges (m : ℕ) :
    #(bipartiteThreeReg3Unif m).edges = 3 * m := by
  simp [Finset.card_univ, Fintype.card_prod, mul_comm]

lemma bipartiteThreeReg3Unif_sparsity {m : ℕ} (hm : 1 ≤ m) :
    sparsity (bipartiteThreeReg3Unif m) = 1 := by
  rw [sparsity_def, bipartiteThreeReg3Unif_card_edges, bipartiteThreeReg3Unif_card_verts]
  exact div_self (by positivity)

private lemma bipartiteThreeReg3Unif_inc (m : ℕ) (e : Fin m × Fin 3) :
    (bipartiteThreeReg3Unif m).inc e =
      {(e.1, (0 : Fin 3)),
       (⟨(e.1.1 + e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, 1),
       (⟨(e.1.1 + 2 * e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, 2)} := by rfl

lemma bipartiteThreeReg3Unif_isUniform (m : ℕ) :
    (bipartiteThreeReg3Unif m).IsUniform 3 := by
  intro e _
  rw [bipartiteThreeReg3Unif_inc]
  have h12 : (⟨(e.1.1 + e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, (1 : Fin 3)) ∉
      ({(⟨(e.1.1 + 2 * e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, (2 : Fin 3))} :
        Finset (Fin m × Fin 3)) := by
    simp [Prod.ext_iff]
  have h012 : (e.1, (0 : Fin 3)) ∉
      ({(⟨(e.1.1 + e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, (1 : Fin 3)),
        (⟨(e.1.1 + 2 * e.2.1) % m, Nat.mod_lt _ (Fin.pos e.1)⟩, (2 : Fin 3))} :
        Finset (Fin m × Fin 3)) := by
    simp [Prod.ext_iff]
  rw [Finset.card_insert_of_notMem h012, Finset.card_insert_of_notMem h12, Finset.card_singleton]

lemma bipartiteThreeReg3Unif_isRegular {m : ℕ} (hm : 1 ≤ m) :
    (bipartiteThreeReg3Unif m).IsRegular 3 := by
  intro ⟨j, c⟩ _
  rw [MultiHypergraph.degree_def]
  have hmem : ∀ e : Fin m × Fin 3, e ∈ (bipartiteThreeReg3Unif m).incEdges (j, c) ↔
      (e.1.1 + c.1 * e.2.1) % m = j.1 := by
    intro e
    rw [MultiHypergraph.mem_incEdges_iff, bipartiteThreeReg3Unif_edges,
      and_iff_right (Finset.mem_univ _), bipartiteThreeReg3Unif_inc]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    fin_cases c <;> simp [Nat.mod_eq_of_lt e.1.2, eq_comm]
  trans #(Finset.univ : Finset (Fin 3))
  · refine Finset.card_nbij (fun e ↦ e.2) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun e₁ he₁ e₂ he₂ hs ↦ ?_) (fun s _ ↦ ?_)
    · rw [Finset.mem_coe, hmem] at he₁ he₂
      dsimp only at hs
      have h1 := (add_mod_eq_iff hm e₁.1.2 j.2).mp he₁
      have h2 := (add_mod_eq_iff hm e₂.1.2 j.2).mp he₂
      rw [hs] at h1
      exact Prod.ext (Fin.ext (h1.trans h2.symm)) hs
    · let i : Fin m := ⟨(j.1 + (m - (c.1 * s.1) % m)) % m, Nat.mod_lt _ hm⟩
      refine ⟨(i, s), Finset.mem_coe.mpr ((hmem _).mpr ?_), rfl⟩
      exact (add_mod_eq_iff hm i.2 j.2).mpr rfl
  · exact Finset.card_fin 3

lemma bipartiteThreeReg3Unif_isConfiner {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp1 : p < 1) :
    IsConfiner (bipartiteThreeReg3Unif m) (1 - 1 / (m : ℝ)) p := by
  set H := bipartiteThreeReg3Unif m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hE_card : #H.edges = 3 * m := bipartiteThreeReg3Unif_card_edges m
  have hV_card : #H.verts = 3 * m := bipartiteThreeReg3Unif_card_verts m
  intro A _ hA_card
  have hA_lt : #A < #H.verts := by
    by_cases hp0 : 0 ≤ p
    · have hV_pos : (0 : ℝ) < (#H.verts : ℝ) := by rw [hV_card]; positivity
      have hfl : (Nat.floor (p * (#H.verts : ℝ)) : ℝ) < (#H.verts : ℝ) :=
        (Nat.floor_le (mul_nonneg hp0 hV_pos.le)).trans_lt (mul_lt_of_lt_one_left hV_pos hp1)
      have hnat : Nat.floor (p * (#H.verts : ℝ)) < #H.verts := by exact_mod_cast hfl
      omega
    · rw [hA_card, Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hp0).le
        (Nat.cast_nonneg _)), hV_card]; omega
  obtain ⟨v₀, hv₀⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦ hA_lt.not_ge (Finset.card_le_card hsub)
  rw [Finset.mem_sdiff] at hv₀
  have hdisj : Disjoint (confinedEdges H A) (H.incEdges v₀) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hv₀.2 ((mem_confinedEdges.mp h1).2 (MultiHypergraph.mem_incEdges_iff.mp h2).2)
  have hsum : #(confinedEdges H A) + #(H.incEdges v₀) ≤ #H.edges := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (confinedEdges_subset_edges H A)
      (H.incEdges_subset_edges v₀))
  have hdeg : #(H.incEdges v₀) = 3 := by
    rw [← MultiHypergraph.degree_def]; exact bipartiteThreeReg3Unif_isRegular hm v₀ hv₀.1
  have hconf_le : #(confinedEdges H A) ≤ 3 * m - 3 := by omega
  have hconf_r : (#(confinedEdges H A) : ℝ) ≤ 3 * (m : ℝ) - 3 := by
    have : 3 ≤ 3 * m := by omega
    exact_mod_cast hconf_le
  rw [confinementProb_def, hE_card, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  calc (#(confinedEdges H A) : ℝ) ≤ 3 * (m : ℝ) - 3 := hconf_r
    _ = (1 - 1 / (m : ℝ)) * (3 * (m : ℝ)) := by field_simp [hm_pos.ne']

/-- The complete `2`-uniform graph on `Fin n`, with edge set `(Finset.univ).powersetCard 2`. -/
def completeTwoGraph (n : ℕ) : MultiHypergraph (Fin n) (Finset (Fin n)) where
  verts := Finset.univ
  edges := (Finset.univ : Finset (Fin n)).powersetCard 2
  inc e := if e ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 then e else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := ite_eq_right h

lemma completeTwoGraph_def (n : ℕ) :
    completeTwoGraph n =
      ⟨Finset.univ, (Finset.univ : Finset (Fin n)).powersetCard 2,
        fun e ↦ if e ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 then e else ∅,
        fun _ _ ↦ Finset.subset_univ _, fun _ h ↦ ite_eq_right h⟩ := by rfl

@[simp]
lemma completeTwoGraph_verts (n : ℕ) : (completeTwoGraph n).verts = Finset.univ := by rfl

@[simp]
lemma completeTwoGraph_edges (n : ℕ) :
    (completeTwoGraph n).edges = (Finset.univ : Finset (Fin n)).powersetCard 2 := by rfl

private lemma completeTwoGraph_inc {n : ℕ} {e : Finset (Fin n)} (he : #e = 2) :
    (completeTwoGraph n).inc e = e :=
  ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩)).elim

lemma completeTwoGraph_card_verts (n : ℕ) : #(completeTwoGraph n).verts = n := by simp

lemma completeTwoGraph_card_edges (n : ℕ) : #(completeTwoGraph n).edges = n.choose 2 := by simp

lemma completeTwoGraph_isUniform (n : ℕ) : (completeTwoGraph n).IsUniform 2 := by
  intro e he
  rw [completeTwoGraph_edges, Finset.mem_powersetCard] at he
  rw [completeTwoGraph_inc he.2, he.2]

lemma completeTwoGraph_isRegular (n : ℕ) : (completeTwoGraph n).IsRegular (n - 1) := by
  intro v _
  rw [MultiHypergraph.degree_def]
  have hmem : ∀ e : Finset (Fin n), e ∈ (completeTwoGraph n).incEdges v ↔ #e = 2 ∧ v ∈ e := by
    intro e
    rw [MultiHypergraph.mem_incEdges_iff, completeTwoGraph_edges, Finset.mem_powersetCard]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.2, by rwa [completeTwoGraph_inc h1.2] at h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨Finset.subset_univ _, h1⟩, by rwa [completeTwoGraph_inc h1]⟩⟩
  trans #((Finset.univ.erase v : Finset (Fin n)).powersetCard 1)
  · refine Finset.card_nbij (fun e ↦ e.erase v) ?_ ?_ ?_
    · intro e he; rw [Finset.mem_coe, hmem] at he
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
        by rw [Finset.card_erase_of_mem he.2, he.1]⟩
    · intro e₁ he₁ e₂ he₂ heq; rw [Finset.mem_coe, hmem] at he₁ he₂
      dsimp only at heq; rw [← Finset.insert_erase he₁.2, ← Finset.insert_erase he₂.2, heq]
    · intro s hs; rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
      have hv_n : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (hs.1 hv)).1 rfl
      exact ⟨insert v s, Finset.mem_coe.mpr ((hmem _).mpr
        ⟨by rw [Finset.card_insert_of_notMem hv_n, hs.2], Finset.mem_insert_self v s⟩),
        Finset.erase_insert hv_n⟩
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin,
      Nat.choose_one_right]

lemma completeTwoGraph_isConfiner {t : ℕ} (ht : 2 ≤ t) :
    IsConfiner (completeTwoGraph (2 * t)) (3 / 8 : ℝ) (1 / 2 : ℝ) := by
  set H := completeTwoGraph (2 * t)
  have hE_card : #H.edges = (2 * t).choose 2 := completeTwoGraph_card_edges (2 * t)
  have hE_pos : (0 : ℝ) < (#H.edges : ℝ) := by
    rw [hE_card]; exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2 * t)
  have hfl : Nat.floor ((1 / 2 : ℝ) * (#H.verts : ℝ)) = t := by
    rw [completeTwoGraph_card_verts,
      show (1 / 2 : ℝ) * ((2 * t : ℕ) : ℝ) = (t : ℝ) by push_cast; ring, Nat.floor_natCast]
  intro A _ hA_card
  rw [hfl] at hA_card
  have hconf_eq : confinedEdges H A = A.powersetCard 2 := by
    ext e
    rw [mem_confinedEdges, completeTwoGraph_edges, Finset.mem_powersetCard, Finset.mem_powersetCard]
    exact ⟨fun ⟨he, hsub⟩ ↦ ⟨by rwa [completeTwoGraph_inc he.2] at hsub, he.2⟩,
      fun ⟨hsub, he2⟩ ↦ ⟨⟨Finset.subset_univ _, he2⟩, by rwa [completeTwoGraph_inc he2]⟩⟩
  rw [confinementProb_def, hconf_eq, Finset.card_powersetCard, hA_card, hE_card]
  have hnat : 8 * t.choose 2 ≤ 3 * (2 * t).choose 2 := by
    rw [Nat.choose_two_right t, Nat.choose_two_right (2 * t),
      show 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) by
        rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]]
    have hle1 : 8 * (t * (t - 1) / 2) ≤ 4 * (t * (t - 1)) := by
      have := Nat.mul_div_le (t * (t - 1)) 2; omega
    have hle2 : 4 * (t * (t - 1)) ≤ 3 * (t * (2 * t - 1)) := by
      zify [show 1 ≤ t by omega, show 1 ≤ 2 * t by omega]; nlinarith
    exact hle1.trans hle2
  have hreal : 8 * (t.choose 2 : ℝ) ≤ 3 * ((2 * t).choose 2 : ℝ) := by exact_mod_cast hnat
  rw [div_le_iff₀ (by simpa [hE_card] using hE_pos)]; linarith

/-- **Intended-Domain Joint Non-Vacuity Witness (Worst-Case & Regular Uniform)**: for every
`N₀ : ℕ`, there exists `m : ℕ` such that `H = bipartiteThreeReg3Unif m` satisfies `#H.verts ≥ N₀`
and simultaneously inhabits all hypotheses of `typical_behavior_showcase` (`p = 1/3`, `β = 1/2`),
`gap_phenomenon_showcase`, `exists_subset_confinementProb_ge_reg_unif`,
`isConfiner_hitting_bound_show`, `isConfiner_edges_ge_show`, `isConfiner_lower_bound_i`–`iv`, and
`isConfiner_dual_lower_bound_i`–`iii`. -/
theorem exists_regular_uniform_worst_case_witness (N₀ : ℕ) :
    ∃ m : ℕ,
      let H := bipartiteThreeReg3Unif m
      let ε := 1 - 1 / (m : ℝ)
      let p : ℝ := 1 / 3
      N₀ ≤ #H.verts ∧ 2 ≤ m ∧ H.verts.Nonempty ∧ H.edges.Nonempty ∧
      H.IsUniform 3 ∧ H.IsRegular 3 ∧ sparsity H = 1 ∧ avgUniformity H = 3 ∧
      avgDegree H = 3 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (ε - p ^ (3 : ℕ)) ∈ Set.Ioo (0 : ℝ) (1 - p ^ avgUniformity H) ∧
      IsConfiner H ε p ∧ (m : ℝ) = p * (#H.verts : ℝ) ∧
      (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ (#H.verts : ℝ) ^ (-(1 / 2 : ℝ)) * (#H.edges : ℝ)) ∧
      regUnifLowerBoundN (sparsity H) 3 p (1 / 4) ≤ (#H.verts : ℝ) ∧
      gapPhenomenonN 3 (sparsity H) p ≤ (#H.verts : ℝ) ∧
      hittingBoundThresh (avgUniformity H) (sparsity H) p ≤ (#H.verts : ℝ) ∧
      epsViewDenom (avgUniformity H) p ≤ (#H.verts : ℝ) ∧
      ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)) * avgUniformity H ^ lowerBoundT *
        sparsity H ^ lowerBoundT * p ^ (-lowerBoundT) *
        (1 - p) ^ (-(lowerBoundT / 2)) ≤ (#H.verts : ℝ) ∧
      dualStrongerN (sparsity H) (avgUniformity H) p ≤ (#H.verts : ℝ) ∧
      dualStrongestN (sparsity H) (avgUniformity H) p ≤ (#H.verts : ℝ) := by
  set p : ℝ := 1 / 3
  set T₁ : ℝ := regUnifLowerBoundN 1 3 p (1 / 4); set T₂ : ℝ := gapPhenomenonN 3 1 p
  set T₃ : ℝ := hittingBoundThresh 3 1 p; set T₄ : ℝ := epsViewDenom 3 p
  set T₅ : ℝ := ((3 : ℝ) ^ lowerBoundT * (7.6 * 10 ^ 6)) * (3 : ℝ) ^ lowerBoundT *
    (1 : ℝ) ^ lowerBoundT * p ^ (-lowerBoundT) * (1 - p) ^ (-(lowerBoundT / 2))
  set T₆ : ℝ := dualStrongerN 1 3 p; set T₇ : ℝ := dualStrongestN 1 3 p
  set M : ℝ := max (max (N₀ : ℝ) 9) (max T₁ (max T₂ (max T₃ (max T₄ (max T₅ (max T₆ T₇))))))
  obtain ⟨m, hmM⟩ := exists_nat_ge M
  have hm9 : (9 : ℝ) ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hmM
  have hm2 : 2 ≤ m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ))
  have hm1 : 1 ≤ m := by omega
  have hm_N0 : N₀ ≤ 3 * m := by
    have hnat : N₀ ≤ m := by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hmM
    omega
  set H := bipartiteThreeReg3Unif m
  have hV_card : #H.verts = 3 * m := bipartiteThreeReg3Unif_card_verts m
  have hE_card : #H.edges = 3 * m := bipartiteThreeReg3Unif_card_edges m
  have hV : H.verts.Nonempty := Finset.card_pos.mp (by rw [hV_card]; omega)
  have hE : H.edges.Nonempty := Finset.card_pos.mp (by rw [hE_card]; omega)
  have hunif : H.IsUniform 3 := bipartiteThreeReg3Unif_isUniform m
  have hreg : H.IsRegular 3 := bipartiteThreeReg3Unif_isRegular hm1
  have hsp : sparsity H = 1 := bipartiteThreeReg3Unif_sparsity hm1
  have hk_eq : avgUniformity H = 3 := by simpa using avgUniformity_of_isUniform hE hunif
  have hd_eq : avgDegree H = 3 := by simpa using avgDegree_of_isRegular hV hreg
  have hm_le_3m : (m : ℝ) ≤ (#H.verts : ℝ) := by
    rw [hV_card]; push_cast; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hε_mem : 1 - 1 / (m : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hm_pos).mpr (by linarith)), sub_lt_self 1 (by positivity)⟩
  have hε_sub : 1 - 1 / (m : ℝ) - p ^ (3 : ℕ) ∈ Set.Ioo (0 : ℝ) (1 - p ^ avgUniformity H) := by
    rw [hk_eq, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1m_le : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm2)
    have hp3 : p ^ (3 : ℕ) = 1 / 27 := by dsimp only [p]; norm_num
    rw [hp3]; exact ⟨by linarith, by linarith [div_pos one_pos hm_pos]⟩
  have hbound : ∀ X : ℝ, X ≤ max T₁ (max T₂ (max T₃ (max T₄ (max T₅ (max T₆ T₇))))) →
      X ≤ (#H.verts : ℝ) :=
    fun _ hX ↦ (hX.trans ((le_max_right _ _).trans hmM)).trans hm_le_3m
  refine ⟨m, by rw [hV_card]; exact hm_N0, hm2, hV, hE, hunif, hreg, hsp, hk_eq, hd_eq,
    hε_mem, hε_sub, bipartiteThreeReg3Unif_isConfiner hm1 (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [hV_card]; push_cast; ring
  · intro v hv
    rw [hreg v hv, hV_card, hE_card]
    have h3m_pos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := by positivity
    rw [Nat.cast_ofNat, Real.rpow_neg h3m_pos.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div,
      le_div_iff₀ (Real.sqrt_pos.mpr h3m_pos), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.sqrt_mul (by norm_num)]
    exact (Real.sqrt_le_sqrt (by push_cast; nlinarith)).trans_eq (Real.sqrt_sq h3m_pos.le)
  · rw [hsp]; exact hbound T₁ (le_max_left _ _)
  · rw [hsp]; exact hbound T₂ (by simp [le_max_iff])
  · rw [hk_eq, hsp]; exact hbound T₃ (by simp [le_max_iff])
  · rw [hk_eq]; exact hbound T₄ (by simp [le_max_iff])
  · rw [hk_eq, hsp]; exact hbound T₅ (by simp [le_max_iff])
  · rw [hsp, hk_eq]; exact hbound T₆ (by simp [le_max_iff])
  · rw [hsp, hk_eq]; exact hbound T₇ (by simp [le_max_iff])

/-- **Intended-Domain Joint Non-Vacuity Witness (Complete `2`-Uniform Graph)**: for every
`N₀ : ℕ`, there exists `t : ℕ` such that `H = completeTwoGraph (2 * t)` satisfies `#H.verts ≥ N₀`
and simultaneously inhabits all hypotheses of `typical_hypergeometric_convergence`,
`typical_chernoff_bound`, `typical_confinement_prob_bound`, `typical_behavior_showcase` (at
`p = 1/2`, `β = 1/2`), `isConfiner_sparsity_ge_log`, `isConfiner_lower_bound_i`, and
`isConfiner_edges_ge_show` (at `ε_conf = 3/8`). -/
theorem exists_complete_uniform_hypergraph_witness (N₀ : ℕ) :
    ∃ t : ℕ,
      let H := completeTwoGraph (2 * t)
      let p : ℝ := 1 / 2
      N₀ ≤ #H.verts ∧ 2 ≤ t ∧ H.verts.Nonempty ∧ H.edges.Nonempty ∧
      H.IsUniform 2 ∧ H.IsRegular (2 * t - 1) ∧ avgUniformity H = 2 ∧
      IsConfiner H (3 / 8 : ℝ) p ∧ (1 : ℝ) ≤ (3 / 8 : ℝ) * (#H.edges : ℝ) ∧
      (1 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 - p ^ avgUniformity H) ∧
      IsConfiner H (p ^ avgUniformity H + (1 / 8 : ℝ)) p ∧
      max (4 * avgUniformity H) (2 / (1 - p)) ≤ (#H.verts : ℝ) ∧
      epsViewDenom (avgUniformity H) p ≤ (#H.verts : ℝ) ∧
      (t : ℝ) = p * (#H.verts : ℝ) ∧
      max (4 * (2 : ℝ) ^ 2) (2 * (2 : ℝ) / (p * (1 - p))) ≤ (#H.verts : ℝ) ∧
      (∀ v ∈ H.verts, (H.degree v : ℝ) / (#H.edges : ℝ) ≤ (#H.verts : ℝ) ^ (-(1 / 2 : ℝ))) := by
  set p : ℝ := 1 / 2
  set T : ℝ := max (max (N₀ : ℝ) 16) (epsViewDenom 2 p)
  obtain ⟨t, htT⟩ := exists_nat_ge T
  have ht16 : (16 : ℝ) ≤ (t : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans htT
  have ht2 : 2 ≤ t := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (t : ℝ))
  have ht_N0 : N₀ ≤ 2 * t := by
    have hnat : N₀ ≤ t := by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans htT
    omega
  set H := completeTwoGraph (2 * t)
  have hV_card : #H.verts = 2 * t := completeTwoGraph_card_verts (2 * t)
  have hE_card : #H.edges = (2 * t).choose 2 := completeTwoGraph_card_edges (2 * t)
  have hV : H.verts.Nonempty := Finset.card_pos.mp (by rw [hV_card]; omega)
  have hE : H.edges.Nonempty :=
    Finset.card_pos.mp (by rw [hE_card]; exact Nat.choose_pos (by omega))
  have hunif : H.IsUniform 2 := completeTwoGraph_isUniform (2 * t)
  have hreg : H.IsRegular (2 * t - 1) := completeTwoGraph_isRegular (2 * t)
  have hk_eq : avgUniformity H = 2 := by simpa using avgUniformity_of_isUniform hE hunif
  have hconf : IsConfiner H (3 / 8 : ℝ) p := completeTwoGraph_isConfiner ht2
  have h2t_ge16 : (16 : ℝ) ≤ (#H.verts : ℝ) := by rw [hV_card]; push_cast; linarith
  have hcomp_conf : IsConfiner H (p ^ avgUniformity H + (1 / 8 : ℝ)) p := by
    rw [hk_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show p ^ 2 + (1 / 8 : ℝ) = 3 / 8 by dsimp only [p]; norm_num]; exact hconf
  refine ⟨t, by rw [hV_card]; exact ht_N0, ht2, hV, hE, hunif, hreg, hk_eq, hconf, ?_, ?_,
    hcomp_conf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE_card]
    have hchoose : 6 ≤ (2 * t).choose 2 := by
      rw [Nat.choose_two_right, show 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) by
        rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]]
      have : 3 ≤ 2 * t - 1 := by omega
      nlinarith
    have : (6 : ℝ) ≤ ((2 * t).choose 2 : ℝ) := by exact_mod_cast hchoose
    linarith
  · rw [hk_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [p]; norm_num
  · rw [hk_eq]; dsimp only [p]
    linarith [show max (4 * (2 : ℝ)) (2 / (1 - (1 / 2 : ℝ))) = 8 by norm_num]
  · rw [hk_eq]
    have ht_D : epsViewDenom 2 p ≤ (t : ℝ) := (le_max_right _ _).trans htT
    rw [hV_card]; push_cast; linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
  · rw [hV_card]; dsimp only [p]; push_cast; ring
  · dsimp only [p]
    linarith [show max (4 * (2 : ℝ) ^ 2) (2 * (2 : ℝ) / ((1 / 2 : ℝ) * (1 - 1 / 2))) = 16 by
      norm_num]
  · intro v hv
    rw [hreg v hv, hV_card, hE_card, Nat.choose_two_right,
      show 2 * t * (2 * t - 1) / 2 = t * (2 * t - 1) by
        rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]]
    have h2t1 : (0 : ℝ) < ((2 * t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * t - 1)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    rw [show (((2 * t - 1 : ℕ) : ℝ)) / (((t * (2 * t - 1) : ℕ) : ℝ)) = 1 / (t : ℝ) by
      push_cast; field_simp [h2t1.ne', ht_pos.ne']]
    have h2t_pos : (0 : ℝ) < ((2 * t : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg h2t_pos.le, ← Real.sqrt_eq_rpow, one_div,
      inv_le_inv₀ ht_pos (Real.sqrt_pos.mpr h2t_pos), Real.sqrt_le_iff]
    exact ⟨ht_pos.le, by push_cast; nlinarith⟩

end IntendedDomainWitnesses

end

end Papers.arxiv_2601_20039
