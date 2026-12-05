module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Alexander Lohse,
   "Design of Hierarchical Excitable Networks", arXiv:2603.06157 (v2),
   https://arxiv.org/abs/2603.06157v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06157.SimplexMethod

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ashwin--Postlethwaite Proposition 1: Realization of Oriented Digraphs by the Simplex Method

Proves that for any `1`- and `2`-cycle-free (`IsOriented`) finite digraph `G : Digraph (Fin n)`
and simplex interaction matrix `a` satisfying `a i i = 0`, `a i k > 0` when `G.Adj i k`, and
`a i k < 0` when `i ≠ k` and `¬ G.Adj i k` (`IsSimplexCoeff G a`), the v2 simplex vector field
`simplexVF a` (`\dot x_i = x_i(1 - ‖x‖^2 + ∑ k, a k i * x_k^2)`) realizes `G` inside invariant
coordinate 2-planes on the basis singletons `{basisVec i}` as a heteroclinic network, and hence as
an excitable network for every amplitude `δ > 0` (`arXiv:2603.06157v2`).

Also proves the 2D non-connection lemma: for `¬ G.Adj i k` (`i ≠ k`), `a i k < 0` gives local
stability of `basisVec i` against perturbations in `x_k`, ruling out excitable/heteroclinic
connections in the 2D invariant subspace `{x_l = 0 | l ≠ i, k}`.

## Main declarations

* `simplexVF_twoDim_exists`: global connecting integral curve `γ : ℝ → EuclideanSpace ℝ (Fin n)`
  with `Tendsto γ atBot (𝓝 (basisVec i))` and `Tendsto γ atTop (𝓝 (basisVec k))`, supported
  in `{x | x_i > 0, x_k > 0, ∀ l ∉ {i, k}, x_l = 0}`, whenever `i ≠ k`, `a i i = 0`, `a k k = 0`,
  `a i k > 0`, and `a k i < 0`.
* `simplexVF_hasHeteroclinicConn_of_pos_neg`: `HasHeteroclinicConn (simplexVF a) {e_i} {e_k}`.
* `simplexVF_hasExcitableConn_of_pos_neg`: `HasExcitableConn (simplexVF a) δ {e_i} {e_k}` for all
  `δ > 0`.
* `simplexVF_no_twoDim_conn_of_neg`: when `a i i = 0` and `a i k < 0`, no trajectory in the
  invariant 2D plane `{x_l = 0 | l ≠ i, k}` starting within `δ < 1` of `{basisVec i}` can have
  `ω`-limit in `{basisVec k}` (local stability of `e_i` against `x_k` perturbations).
* `simplexVF_realizes_twoDim_of_isSimplexCoeff`: full 2-plane realization and local
  non-connection theorem for oriented digraphs under `IsSimplexCoeff`.

## Source correspondence

* `paper1_revision.tex:204-234` (`Proposition 1` of Ashwin--Postlethwaite, `\eqref{eq:simplex}`,
  `\eqref{eq:simplex_coeff}`, `IsExcitableRealization`).
* `paper1_revision.tex:309-320`, `paper1_revision.tex:351` (existence of connecting trajectories and
  local non-existence of connections in `{x_l = 0 | l ≠ i, k}` when `¬ G.Adj i k`).

## Formalization notes

* Non-connection in `paper1_revision.tex:209, 302, 351` holds in coordinate 2-planes rather than
  globally across length-2 paths (see `Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06157

open Filter Metric Set Topology MeasureTheory

section TwoDimConnection

/-- The strictly increasing `C¹` diffeomorphism `Φ : (0, 1) → ℝ` given by
`Φ(s) = (1/(2p)) log s - (1/(2q)) log (1-s) + ((p-q)/(2pq)) log (p(1-s) + qs)`. -/
private noncomputable def twoDimPhi (p q s : ℝ) : ℝ :=
  (1 / (2 * p)) * Real.log s - (1 / (2 * q)) * Real.log (1 - s) +
    ((p - q) / (2 * p * q)) * Real.log (p * (1 - s) + q * s)

private lemma twoDimPhi_pos_weight {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs0 : 0 < s) (hs1 : s < 1) : 0 < p * (1 - s) + q * s := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs1
  nlinarith

private lemma hasDerivAt_twoDimPhi {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (twoDimPhi p q) (1 / (2 * s * (1 - s) * (p * (1 - s) + q * s))) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hw : 0 < p * (1 - s) + q * s := twoDimPhi_pos_weight hp hq hs0 hs1
  have hd1 : HasDerivAt (fun x ↦ (1 / (2 * p)) * Real.log x) ((1 / (2 * p)) * s⁻¹) s :=
    (Real.hasDerivAt_log hs0.ne').const_mul _
  have hd2 : HasDerivAt (fun x ↦ (1 / (2 * q)) * Real.log (1 - x))
      ((1 / (2 * q)) * ((1 - s)⁻¹ * (-1))) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s :=
      (hasDerivAt_id' s).const_sub 1
    have hlog := (Real.hasDerivAt_log h1s.ne').comp s hsub
    simpa [mul_assoc] using hlog.const_mul (1 / (2 * q))
  have hd3 : HasDerivAt (fun x ↦ ((p - q) / (2 * p * q)) * Real.log (p * (1 - x) + q * x))
      (((p - q) / (2 * p * q)) * ((p * (1 - s) + q * s)⁻¹ * (q - p))) s := by
    have hin : HasDerivAt (fun x ↦ p * (1 - x) + q * x) (q - p) s := by
      have h1 : HasDerivAt (fun x ↦ p * (1 - x)) (p * (-1)) s :=
        ((hasDerivAt_id' s).const_sub 1).const_mul p
      have h2 : HasDerivAt (fun x ↦ q * x) q s := by
        simpa using (hasDerivAt_id' s).const_mul q
      convert h1.add h2 using 1
      ring
    exact ((Real.hasDerivAt_log hw.ne').comp s hin).const_mul ((p - q) / (2 * p * q))
  have hd := (hd1.sub hd2).add hd3
  have hval : 1 / (2 * p) * s⁻¹ - 1 / (2 * q) * ((1 - s)⁻¹ * (-1)) +
      (p - q) / (2 * p * q) * ((p * (1 - s) + q * s)⁻¹ * (q - p)) =
      1 / (2 * s * (1 - s) * (p * (1 - s) + q * s)) := by
    field_simp [hp.ne', hq.ne', hs0.ne', h1s.ne', hw.ne']
    ring
  rw [← hval]
  exact hd

private lemma strictMonoOn_twoDimPhi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (twoDimPhi p q) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro s hs
    exact (hasDerivAt_twoDimPhi hp hq hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    have hd := hasDerivAt_twoDimPhi hp hq hs.1 hs.2
    rw [hd.deriv]
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hw : 0 < p * (1 - s) + q * s := twoDimPhi_pos_weight hp hq hs.1 hs.2
    have hs0 : 0 < s := hs.1
    positivity

private lemma tendsto_twoDimPhi_nhdsGT_zero {p q : ℝ} (hp : 0 < p) :
    Tendsto (twoDimPhi p q) (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun s : ℝ ↦ (1 / (2 * p)) * Real.log s) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atBot (by positivity) Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun s : ℝ ↦ (1 / (2 * q)) * Real.log (1 - s)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (1 / (2 * q)) * Real.log (1 - s)) 0 := by
      refine ContinuousAt.mul continuousAt_const ?_
      exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun s : ℝ ↦ ((p - q) / (2 * p * q)) * Real.log (p * (1 - s) + q * s))
      (𝓝[>] 0) (𝓝 (((p - q) / (2 * p * q)) * Real.log p)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ ((p - q) / (2 * p * q)) *
        Real.log (p * (1 - s) + q * s)) 0 := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine (Real.continuousAt_log (by simpa using hp.ne')).comp ?_
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add
        (continuousAt_const.mul continuousAt_id)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact (h1.atBot_add (h2.neg.add h3)).congr fun s ↦ by simp [twoDimPhi]; ring

private lemma tendsto_twoDimPhi_nhdsLT_one {p q : ℝ} (hq : 0 < q) :
    Tendsto (twoDimPhi p q) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun s : ℝ ↦ (1 / (2 * p)) * Real.log s) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (1 / (2 * p)) * Real.log s) 1 :=
      ContinuousAt.mul continuousAt_const (Real.continuousAt_log one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ ↦ -(1 / (2 * q)) * Real.log (1 - s)) (𝓝[<] 1) atTop := by
    have h1s : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : ContinuousAt (fun s : ℝ ↦ (1 : ℝ) - s) 1 :=
          continuousAt_const.sub continuousAt_id
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    have hlog := Real.tendsto_log_nhdsGT_zero.comp h1s
    have hneg : -(1 / (2 * q)) < 0 := neg_neg_of_pos (by positivity)
    exact Tendsto.const_mul_atBot_of_neg hneg hlog
  have h3 : Tendsto (fun s : ℝ ↦ ((p - q) / (2 * p * q)) * Real.log (p * (1 - s) + q * s))
      (𝓝[<] 1) (𝓝 (((p - q) / (2 * p * q)) * Real.log q)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ ((p - q) / (2 * p * q)) *
        Real.log (p * (1 - s) + q * s)) 1 := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine (Real.continuousAt_log (by simpa using hq.ne')).comp ?_
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add
        (continuousAt_const.mul continuousAt_id)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact (h2.atTop_add (h1.add h3)).congr fun s ↦ by simp [twoDimPhi]; ring

/-- The range of `twoDimPhi p q` on `Ioo 0 1` is all of `ℝ`. -/
private lemma image_twoDimPhi_Ioo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    twoDimPhi p q '' Ioo 0 1 = univ := by
  ext τ
  refine ⟨fun _ ↦ mem_univ _, fun _ ↦ ?_⟩
  have hbot := (tendsto_twoDimPhi_nhdsGT_zero (q := q) hp).eventually (eventually_le_atBot τ)
  have htop := (tendsto_twoDimPhi_nhdsLT_one (p := p) hq).eventually (eventually_ge_atTop τ)
  obtain ⟨s₁, hs₁_le, hs₁_mem⟩ := (hbot.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨s₂, hs₂_ge, hs₂_mem⟩ := (htop.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨hs₁_mem.1, hs₁_mem.2.trans (by norm_num)⟩
  have hs₂_Ioo : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hs₂_mem.1, hs₂_mem.2⟩
  have hle : s₁ ≤ s₂ :=
    ((strictMonoOn_twoDimPhi hp hq).le_iff_le hs₁_Ioo hs₂_Ioo).mp (hs₁_le.trans hs₂_ge)
  have hsub : Icc s₁ s₂ ⊆ Ioo 0 1 := Icc_subset_Ioo hs₁_Ioo.1 hs₂_Ioo.2
  have hcont : ContinuousOn (twoDimPhi p q) (Icc s₁ s₂) := fun s hs ↦
    (hasDerivAt_twoDimPhi hp hq (hsub hs).1 (hsub hs).2).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hτ⟩ := intermediate_value_Icc hle hcont ⟨hs₁_le, hs₂_ge⟩
  exact ⟨s, hsub hs, hτ⟩

private lemma existsUnique_twoDimPhi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    ∃! s ∈ Ioo (0 : ℝ) 1, twoDimPhi p q s = τ := by
  have hmem : τ ∈ twoDimPhi p q '' Ioo (0 : ℝ) 1 := by
    rw [image_twoDimPhi_Ioo hp hq]
    exact mem_univ τ
  rcases hmem with ⟨s, hs, rfl⟩
  exact ⟨s, ⟨hs, rfl⟩, fun s' ⟨hs', heq⟩ ↦ (strictMonoOn_twoDimPhi hp hq).injOn hs' hs heq⟩

/-- Inverse `twoDimS p q : ℝ → (0, 1)` of `twoDimPhi p q`, solving
`s'(τ) = 2 s (1 - s) (p (1 - s) + q s)` globally on `ℝ`. -/
private noncomputable def twoDimS (p q τ : ℝ) : ℝ :=
  by classical
     exact if h : 0 < p ∧ 0 < q then (existsUnique_twoDimPhi h.1 h.2 τ).choose else 1 / 2

private lemma twoDimS_spec {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    twoDimS p q τ ∈ Ioo (0 : ℝ) 1 ∧ twoDimPhi p q (twoDimS p q τ) = τ := by
  classical
  have h := (existsUnique_twoDimPhi hp hq τ).choose_spec.1
  simpa [twoDimS, hp, hq] using h

private lemma twoDimS_continuous {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (twoDimS p q) := by
  rw [continuous_iff_continuousAt]
  intro τ
  let s := twoDimS p q τ
  have hs : s ∈ Ioo (0 : ℝ) 1 := (twoDimS_spec hp hq τ).1
  rw [Metric.continuousAt_iff]
  intro ε hε
  let s₁ := max (s / 2) (s - ε / 2)
  let s₂ := min ((s + 1) / 2) (s + ε / 2)
  have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_max_of_lt_left (half_pos hs.1),
    max_lt (lt_trans (half_lt_self hs.1) hs.2) (by linarith [hs.2])⟩
  have hs₂_Ioo : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith [hs.1]) (by linarith [hs.1]),
    min_lt_of_left_lt (by linarith [hs.2])⟩
  have hs₁_lt : s₁ < s := max_lt (half_lt_self hs.1) (by linarith)
  have hs_lt₂ : s < s₂ := lt_min (by linarith [hs.2]) (by linarith)
  have hτ₁ : twoDimPhi p q s₁ < τ := by
    rw [← (twoDimS_spec hp hq τ).2]
    exact strictMonoOn_twoDimPhi hp hq hs₁_Ioo hs hs₁_lt
  have hτ₂ : τ < twoDimPhi p q s₂ := by
    rw [← (twoDimS_spec hp hq τ).2]
    exact strictMonoOn_twoDimPhi hp hq hs hs₂_Ioo hs_lt₂
  refine ⟨min (τ - twoDimPhi p q s₁) (twoDimPhi p q s₂ - τ),
    lt_min (sub_pos.mpr hτ₁) (sub_pos.mpr hτ₂), fun τ' hτ' ↦ ?_⟩
  rw [Real.dist_eq] at hτ' ⊢
  have hlt1 : twoDimPhi p q s₁ < τ' := by
    linarith [abs_lt.mp hτ', min_le_left (τ - twoDimPhi p q s₁) (twoDimPhi p q s₂ - τ)]
  have hlt2 : τ' < twoDimPhi p q s₂ := by
    linarith [abs_lt.mp hτ', min_le_right (τ - twoDimPhi p q s₁) (twoDimPhi p q s₂ - τ)]
  obtain ⟨hs', heq'⟩ := twoDimS_spec hp hq τ'
  have hs₁_lt' : s₁ < twoDimS p q τ' := by
    by_contra hle; push Not at hle
    have := ((strictMonoOn_twoDimPhi hp hq).le_iff_le hs' hs₁_Ioo).mpr hle
    linarith
  have hs'_lt₂ : twoDimS p q τ' < s₂ := by
    by_contra hle; push Not at hle
    have := ((strictMonoOn_twoDimPhi hp hq).le_iff_le hs₂_Ioo hs').mpr hle
    linarith
  rw [abs_lt]
  constructor <;>
    linarith [le_max_right (s / 2) (s - ε / 2), min_le_right ((s + 1) / 2) (s + ε / 2)]

private lemma hasDerivAt_twoDimS {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    HasDerivAt (twoDimS p q)
      (2 * twoDimS p q τ * (1 - twoDimS p q τ) *
        (p * (1 - twoDimS p q τ) + q * twoDimS p q τ)) τ := by
  let s := twoDimS p q τ
  have hs : s ∈ Ioo (0 : ℝ) 1 := (twoDimS_spec hp hq τ).1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hw : 0 < p * (1 - s) + q * s := twoDimPhi_pos_weight hp hq hs.1 hs.2
  have hs0 : 0 < s := hs.1
  let d : ℝ := 1 / (2 * s * (1 - s) * (p * (1 - s) + q * s))
  have hd_ne : d ≠ 0 := by positivity
  have hphi := hasDerivAt_twoDimPhi hp hq hs.1 hs.2
  have hinv := hphi.of_local_left_inverse (twoDimS_continuous hp hq).continuousAt hd_ne ?_
  · convert hinv using 1
    dsimp only [d, s]
    rw [one_div, inv_inv]
  · filter_upwards with x
    exact (twoDimS_spec hp hq x).2

private lemma twoDimS_tendsto_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimS p q) atBot (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun τ ↦ ha.trans (twoDimS_spec hp hq τ).1.1,
    fun b hb ↦ ?_⟩
  let s₀ := min (b / 2) (1 / 2)
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hb) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  rw [eventually_atBot]
  refine ⟨twoDimPhi p q s₀ - 1, fun τ hτ ↦ ?_⟩
  obtain ⟨hs, heq⟩ := twoDimS_spec hp hq τ
  have hlt : twoDimS p q τ < s₀ := by
    by_contra hle
    push Not at hle
    have hphi := ((strictMonoOn_twoDimPhi hp hq).le_iff_le hs₀ hs).mpr hle
    linarith
  exact hlt.trans_le ((min_le_left _ _).trans (by linarith))

private lemma twoDimS_tendsto_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimS p q) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_,
    fun b hb ↦ Eventually.of_forall fun τ ↦ (twoDimS_spec hp hq τ).1.2.trans hb⟩
  let s₀ := max ((a + 1) / 2) (1 / 2)
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_right (by norm_num), max_lt (by linarith) (by norm_num)⟩
  rw [eventually_atTop]
  refine ⟨twoDimPhi p q s₀ + 1, fun τ hτ ↦ ?_⟩
  obtain ⟨hs, heq⟩ := twoDimS_spec hp hq τ
  have hlt : s₀ < twoDimS p q τ := by
    by_contra hle
    push Not at hle
    have hphi := ((strictMonoOn_twoDimPhi hp hq).le_iff_le hs hs₀).mpr hle
    linarith
  exact lt_of_le_of_lt (by linarith [le_max_left ((a + 1) / 2) (1 / 2)]) hlt

/-- Integrating factor `μ(τ) = exp(2τ) * (p (1 - s(τ)) + q s(τ))` along `twoDimS p q`. -/
private noncomputable def twoDimMu (p q τ : ℝ) : ℝ :=
  Real.exp (2 * τ) * (p * (1 - twoDimS p q τ) + q * twoDimS p q τ)

private lemma twoDimMu_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    0 < twoDimMu p q τ := by
  have hs := (twoDimS_spec hp hq τ).1
  have hw := twoDimPhi_pos_weight hp hq hs.1 hs.2
  exact mul_pos (Real.exp_pos _) hw

private lemma twoDimMu_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    min p q * Real.exp (2 * τ) ≤ twoDimMu p q τ ∧
      twoDimMu p q τ ≤ max p q * Real.exp (2 * τ) := by
  have hs := (twoDimS_spec hp hq τ).1
  have h1s : 0 ≤ 1 - twoDimS p q τ := sub_nonneg.mpr hs.2.le
  have hs0 : 0 ≤ twoDimS p q τ := hs.1.le
  have hlo : min p q ≤ p * (1 - twoDimS p q τ) + q * twoDimS p q τ := by
    nlinarith [min_le_left p q, min_le_right p q]
  have hhi : p * (1 - twoDimS p q τ) + q * twoDimS p q τ ≤ max p q := by
    nlinarith [le_max_left p q, le_max_right p q]
  have hexp : 0 ≤ Real.exp (2 * τ) := (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · simpa only [twoDimMu, mul_comm (min p q)] using mul_le_mul_of_nonneg_left hlo hexp
  · simpa only [twoDimMu, mul_comm (max p q)] using mul_le_mul_of_nonneg_left hhi hexp

private lemma integrableOn_twoDimMu_Iic {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (c : ℝ) :
    IntegrableOn (twoDimMu p q) (Iic c) := by
  refine Integrable.mono'
    ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) c).const_mul (max p q)) ?_ ?_
  · refine (Continuous.continuousOn ?_).aestronglyMeasurable measurableSet_Iic
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul (continuous_const.sub (twoDimS_continuous hp hq))).add
        (continuous_const.mul (twoDimS_continuous hp hq)))
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with τ _
    rw [Real.norm_of_nonneg (twoDimMu_pos hp hq τ).le]
    exact (twoDimMu_bounds hp hq τ).2

private lemma integral_twoDimMu_Iic_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    0 < ∫ u in Iic τ, twoDimMu p q u := by
  have hbound : ∫ u in Iic τ, min p q * Real.exp (2 * u) ≤ ∫ u in Iic τ, twoDimMu p q u := by
    refine setIntegral_mono_on
      ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) τ).const_mul (min p q))
      (integrableOn_twoDimMu_Iic hp hq τ) measurableSet_Iic fun u _ ↦ (twoDimMu_bounds hp hq u).1
  have hcalc : ∫ u in Iic τ, min p q * Real.exp (2 * u) = min p q * (Real.exp (2 * τ) / 2) := by
    rw [integral_const_mul, integral_exp_mul_Iic (a := 2) (by norm_num) τ]
  have hmin : 0 < min p q := lt_min hp hq
  have hpos : 0 < min p q * (Real.exp (2 * τ) / 2) :=
    mul_pos hmin (div_pos (Real.exp_pos _) (by norm_num))
  linarith

/-- Radial amplitude `R(τ) = (2 * ∫_{-∞}^τ μ(u) du) / μ(τ)`. -/
private noncomputable def twoDimR (p q τ : ℝ) : ℝ :=
  (2 * ∫ u in Iic τ, twoDimMu p q u) / twoDimMu p q τ

private lemma twoDimR_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    min p q / max p q ≤ twoDimR p q τ ∧ twoDimR p q τ ≤ max p q / min p q := by
  have hmin : 0 < min p q := lt_min hp hq
  have hmax : 0 < max p q := lt_of_lt_of_le hmin min_le_max
  have hmu : 0 < twoDimMu p q τ := twoDimMu_pos hp hq τ
  have hlo : min p q * (Real.exp (2 * τ) / 2) ≤ ∫ u in Iic τ, twoDimMu p q u := by
    have h1 := setIntegral_mono_on
      ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) τ).const_mul (min p q))
      (integrableOn_twoDimMu_Iic hp hq τ) measurableSet_Iic fun u _ ↦ (twoDimMu_bounds hp hq u).1
    rwa [integral_const_mul, integral_exp_mul_Iic (a := 2) (by norm_num) τ] at h1
  have hhi : ∫ u in Iic τ, twoDimMu p q u ≤ max p q * (Real.exp (2 * τ) / 2) := by
    have h1 := setIntegral_mono_on
      (integrableOn_twoDimMu_Iic hp hq τ)
      ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) τ).const_mul (max p q))
      measurableSet_Iic fun u _ ↦ (twoDimMu_bounds hp hq u).2
    rwa [integral_const_mul, integral_exp_mul_Iic (a := 2) (by norm_num) τ] at h1
  have hmu_lo : min p q * Real.exp (2 * τ) ≤ twoDimMu p q τ := (twoDimMu_bounds hp hq τ).1
  have hmu_hi : twoDimMu p q τ ≤ max p q * Real.exp (2 * τ) := (twoDimMu_bounds hp hq τ).2
  have hexp_pos : 0 < Real.exp (2 * τ) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · rw [twoDimR, le_div_iff₀ hmu]
    nlinarith [div_mul_cancel₀ (min p q) hmax.ne', hlo, hmu_hi]
  · rw [twoDimR, div_le_iff₀ hmu]
    nlinarith [div_mul_cancel₀ (max p q) hmin.ne', hhi, hmu_lo]

private lemma twoDimR_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    0 < twoDimR p q τ :=
  div_pos (mul_pos (by norm_num) (integral_twoDimMu_Iic_pos hp hq τ)) (twoDimMu_pos hp hq τ)

private lemma continuous_twoDimMu {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (twoDimMu p q) := by
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_const.mul (continuous_const.sub (twoDimS_continuous hp hq))).add
      (continuous_const.mul (twoDimS_continuous hp hq)))

private lemma hasDerivAt_integral_twoDimMu {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in Iic x, twoDimMu p q u) (twoDimMu p q τ) τ := by
  have hint : ∀ x, IntegrableOn (twoDimMu p q) (Iic x) := integrableOn_twoDimMu_Iic hp hq
  have hdiff : ∀ x, ∫ u in Iic x, twoDimMu p q u =
      (∫ u in Iic (τ - 1), twoDimMu p q u) + ∫ u in (τ - 1)..x, twoDimMu p q u := by
    intro x
    have hsub := intervalIntegral.integral_Iic_sub_Iic (hint (τ - 1)) (hint x)
    linarith
  have hfun : (fun x ↦ ∫ u in Iic x, twoDimMu p q u) =
      fun x ↦ (∫ u in Iic (τ - 1), twoDimMu p q u) + ∫ u in (τ - 1)..x, twoDimMu p q u :=
    funext hdiff
  rw [hfun]
  have hftc := intervalIntegral.integral_hasDerivAt_right
    ((continuous_twoDimMu hp hq).intervalIntegrable (τ - 1) τ)
    ((continuous_twoDimMu hp hq).stronglyMeasurableAtFilter volume (𝓝 τ))
    (continuous_twoDimMu hp hq).continuousAt
  exact hftc.const_add _

private lemma hasDerivAt_twoDimMu {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    HasDerivAt (twoDimMu p q)
      (2 * twoDimMu p q τ * (1 + (q - p) * twoDimS p q τ * (1 - twoDimS p q τ))) τ := by
  let s := twoDimS p q τ
  have hs_d := hasDerivAt_twoDimS hp hq τ
  have hexp_d : HasDerivAt (fun x ↦ Real.exp (2 * x)) (2 * Real.exp (2 * τ)) τ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 τ := by
      simpa using (hasDerivAt_id' τ).const_mul (2 : ℝ)
    simpa [mul_comm] using h2.exp
  have hw_d : HasDerivAt (fun x ↦ p * (1 - twoDimS p q x) + q * twoDimS p q x)
      ((q - p) * (2 * s * (1 - s) * (p * (1 - s) + q * s))) τ := by
    have h1 : HasDerivAt (fun x ↦ p * (1 - twoDimS p q x))
        (p * (-(2 * s * (1 - s) * (p * (1 - s) + q * s)))) τ :=
      (hs_d.const_sub 1).const_mul p
    have h2 : HasDerivAt (fun x ↦ q * twoDimS p q x)
        (q * (2 * s * (1 - s) * (p * (1 - s) + q * s))) τ :=
      hs_d.const_mul q
    convert h1.add h2 using 1
    ring
  have hprod := hexp_d.mul hw_d
  have hfun : twoDimMu p q =
      (fun x ↦ Real.exp (2 * x)) * fun x ↦ p * (1 - twoDimS p q x) + q * twoDimS p q x := by
    ext x
    rfl
  rw [hfun]
  convert hprod using 1
  dsimp only [Pi.mul_apply, s]
  ring

private lemma hasDerivAt_twoDimR {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    HasDerivAt (twoDimR p q)
      (2 - 2 * twoDimR p q τ * (1 + (q - p) * twoDimS p q τ * (1 - twoDimS p q τ)))
      τ := by
  have hI_d := (hasDerivAt_integral_twoDimMu hp hq τ).const_mul (2 : ℝ)
  have hmu_d := hasDerivAt_twoDimMu hp hq τ
  have hmu_ne : twoDimMu p q τ ≠ 0 := (twoDimMu_pos hp hq τ).ne'
  have hquot := hI_d.div hmu_d hmu_ne
  have hfun : twoDimR p q = (fun y ↦ 2 * ∫ u in Iic y, twoDimMu p q u) / twoDimMu p q := by
    ext y
    rfl
  rw [hfun]
  convert hquot using 1
  simp only [Pi.div_apply]
  field_simp [hmu_ne]

/-- The reparametrization time `t(τ) = ∫_0^τ R(u)⁻¹ du`, with `t'(τ) = R(τ)⁻¹ > 0`, sending
`ℝ` onto `ℝ` because `R(u)⁻¹ ≥ min p q / max p q > 0`. -/
private noncomputable def twoDimT (p q τ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..τ, (twoDimR p q u)⁻¹

private lemma continuous_twoDimR {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (twoDimR p q) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_twoDimR hp hq τ).continuousAt

private lemma hasDerivAt_twoDimT {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (τ : ℝ) :
    HasDerivAt (twoDimT p q) (twoDimR p q τ)⁻¹ τ := by
  have hcont : Continuous fun u ↦ (twoDimR p q u)⁻¹ :=
    (continuous_twoDimR hp hq).inv₀ fun u ↦ (twoDimR_pos hp hq u).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 τ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 τ)) hcont.continuousAt

private lemma strictMono_twoDimT {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictMono (twoDimT p q) := by
  refine strictMono_of_deriv_pos fun τ ↦ ?_
  rw [(hasDerivAt_twoDimT hp hq τ).deriv]
  exact inv_pos.mpr (twoDimR_pos hp hq τ)

private lemma twoDimT_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∀ τ : ℝ, 0 ≤ τ → (min p q / max p q) * τ ≤ twoDimT p q τ) ∧
      (∀ τ : ℝ, τ ≤ 0 → twoDimT p q τ ≤ (min p q / max p q) * τ) := by
  let c : ℝ := min p q / max p q
  have hmin : 0 < min p q := lt_min hp hq
  have hmax : 0 < max p q := lt_of_lt_of_le hmin min_le_max
  have hinv_ge : ∀ u : ℝ, c ≤ (twoDimR p q u)⁻¹ := fun u ↦ by
    have hR := (twoDimR_bounds hp hq u).2
    have hRpos := twoDimR_pos hp hq u
    have hc_eq : c = (max p q / min p q)⁻¹ := by
      simp only [c, inv_div]
    rw [hc_eq]
    exact (inv_le_inv₀ (div_pos hmax hmin) hRpos).mpr hR
  have hcont : Continuous fun u ↦ (twoDimR p q u)⁻¹ :=
    (continuous_twoDimR hp hq).inv₀ fun u ↦ (twoDimR_pos hp hq u).ne'
  constructor
  · intro τ hτ
    have h1 := intervalIntegral.integral_mono_on hτ
      (intervalIntegrable_const (μ := volume) (a := 0) (b := τ) (c := c))
      (hcont.intervalIntegrable 0 τ) fun u _ ↦ hinv_ge u
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm, twoDimT] using h1
  · intro τ hτ
    have h1 := intervalIntegral.integral_mono_on hτ
      (intervalIntegrable_const (μ := volume) (a := τ) (b := 0) (c := c))
      (hcont.intervalIntegrable τ 0) fun u _ ↦ hinv_ge u
    simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h1
    have h2 : twoDimT p q τ = -∫ u in τ..0, (twoDimR p q u)⁻¹ := by
      rw [twoDimT, intervalIntegral.integral_symm]
    linarith

private lemma tendsto_twoDimT_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimT p q) atTop atTop := by
  have hc : 0 < min p q / max p q :=
    div_pos (lt_min hp hq) (lt_of_lt_of_le (lt_min hp hq) min_le_max)
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (twoDimT_bounds hp hq).1 τ hτ

private lemma tendsto_twoDimT_atBot {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimT p q) atBot atBot := by
  have hc : 0 < min p q / max p q :=
    div_pos (lt_min hp hq) (lt_of_lt_of_le (lt_min hp hq) min_le_max)
  refine tendsto_atBot_mono' atBot ?_ (Tendsto.const_mul_atBot hc tendsto_id)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with τ hτ
  exact (twoDimT_bounds hp hq).2 τ hτ

private lemma existsUnique_twoDimT {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    ∃! τ : ℝ, twoDimT p q τ = t := by
  have hbot := (tendsto_twoDimT_atBot hp hq).eventually (eventually_le_atBot t)
  have htop := (tendsto_twoDimT_atTop hp hq).eventually (eventually_ge_atTop t)
  obtain ⟨τ₁, hτ₁⟩ := hbot.exists
  obtain ⟨τ₂, hτ₂⟩ := htop.exists
  have hle : τ₁ ≤ τ₂ := (strictMono_twoDimT hp hq).le_iff_le.mp (hτ₁.trans hτ₂)
  have hcont : ContinuousOn (twoDimT p q) (Icc τ₁ τ₂) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_twoDimT hp hq u).continuousAt).continuousOn
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc hle hcont ⟨hτ₁, hτ₂⟩
  exact ⟨τ, hτ, fun τ' hτ' ↦ (strictMono_twoDimT hp hq).injective (hτ'.trans hτ.symm)⟩

/-- Global inverse `twoDimTau p q : ℝ → ℝ` of `twoDimT p q`. -/
private noncomputable def twoDimTau (p q t : ℝ) : ℝ :=
  by classical
     exact if h : 0 < p ∧ 0 < q then (existsUnique_twoDimT h.1 h.2 t).choose else 0

private lemma twoDimTau_spec {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    twoDimT p q (twoDimTau p q t) = t := by
  classical
  have h := (existsUnique_twoDimT hp hq t).choose_spec.1
  simpa [twoDimTau, hp, hq] using h

private lemma twoDimTau_continuous {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Continuous (twoDimTau p q) := by
  rw [continuous_iff_continuousAt]
  intro t
  let τ := twoDimTau p q t
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hτ₁ : twoDimT p q (τ - ε / 2) < t := by
    rw [← twoDimTau_spec hp hq t]
    exact strictMono_twoDimT hp hq (by linarith)
  have hτ₂ : t < twoDimT p q (τ + ε / 2) := by
    rw [← twoDimTau_spec hp hq t]
    exact strictMono_twoDimT hp hq (by linarith)
  refine ⟨min (t - twoDimT p q (τ - ε / 2)) (twoDimT p q (τ + ε / 2) - t),
    lt_min (sub_pos.mpr hτ₁) (sub_pos.mpr hτ₂), fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht' ⊢
  have hmin1 : min (t - twoDimT p q (τ - ε / 2)) (twoDimT p q (τ + ε / 2) - t) ≤
      t - twoDimT p q (τ - ε / 2) := min_le_left _ _
  have hmin2 : min (t - twoDimT p q (τ - ε / 2)) (twoDimT p q (τ + ε / 2) - t) ≤
      twoDimT p q (τ + ε / 2) - t := min_le_right _ _
  have hlt1 : twoDimT p q (τ - ε / 2) < t' := by linarith [abs_lt.mp ht']
  have hlt2 : t' < twoDimT p q (τ + ε / 2) := by linarith [abs_lt.mp ht']
  have h1 : τ - ε / 2 < twoDimTau p q t' := by
    rw [← twoDimTau_spec hp hq t'] at hlt1
    exact (strictMono_twoDimT hp hq).lt_iff_lt.mp hlt1
  have h2 : twoDimTau p q t' < τ + ε / 2 := by
    rw [← twoDimTau_spec hp hq t'] at hlt2
    exact (strictMono_twoDimT hp hq).lt_iff_lt.mp hlt2
  rw [abs_lt]
  constructor <;> linarith

private lemma hasDerivAt_twoDimTau {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    HasDerivAt (twoDimTau p q) (twoDimR p q (twoDimTau p q t)) t := by
  have hR_ne : (twoDimR p q (twoDimTau p q t))⁻¹ ≠ 0 :=
    inv_ne_zero (twoDimR_pos hp hq _).ne'
  have hinv := (hasDerivAt_twoDimT hp hq (twoDimTau p q t)).of_local_left_inverse
    (twoDimTau_continuous hp hq).continuousAt hR_ne (Eventually.of_forall (twoDimTau_spec hp hq))
  simpa [inv_inv] using hinv

private lemma twoDimTau_tendsto_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimTau p q) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨twoDimT p q M, fun t ht ↦ ?_⟩
  rw [← twoDimTau_spec hp hq t] at ht
  exact (strictMono_twoDimT hp hq).le_iff_le.mp ht

private lemma twoDimTau_tendsto_atBot {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimTau p q) atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro M
  refine ⟨twoDimT p q M, fun t ht ↦ ?_⟩
  rw [← twoDimTau_spec hp hq t] at ht
  exact (strictMono_twoDimT hp hq).le_iff_le.mp ht

private lemma twoDimR_tendsto_one_atBot {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimR p q) atBot (𝓝 1) := by
  have hs0 := twoDimS_tendsto_zero hp hq
  have hμ_ratio : Tendsto (fun τ ↦ twoDimMu p q τ / (p * Real.exp (2 * τ))) atBot (𝓝 1) := by
    have hfun : (fun τ ↦ twoDimMu p q τ / (p * Real.exp (2 * τ))) =
        fun τ ↦ (p * (1 - twoDimS p q τ) + q * twoDimS p q τ) / p := by
      ext τ
      have hexp : Real.exp (2 * τ) ≠ 0 := (Real.exp_pos _).ne'
      simp only [twoDimMu]
      field_simp [hexp, hp.ne']
    rw [hfun]
    have hlim : Tendsto (fun τ ↦ (p * (1 - twoDimS p q τ) + q * twoDimS p q τ) / p) atBot
        (𝓝 ((p * (1 - 0) + q * 0) / p)) :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).add
        (continuous_const.mul continuous_id)).div_const p).continuousAt.tendsto.comp hs0
    simpa [hp.ne'] using hlim
  have h_int_ratio : Tendsto (fun τ ↦ (∫ u in Iic τ, twoDimMu p q u) / (p * Real.exp (2 * τ) / 2))
      atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hμ_ev := Metric.tendsto_nhds.mp hμ_ratio (min (δ / 2) (1 / 2))
      (lt_min (half_pos hδ) (by norm_num))
    rw [eventually_atBot] at hμ_ev ⊢
    obtain ⟨M, hM⟩ := hμ_ev
    refine ⟨M, fun τ hτ ↦ ?_⟩
    have hbound : ∀ u ∈ Iic τ,
        (1 - min (δ / 2) (1 / 2)) * (p * Real.exp (2 * u)) ≤ twoDimMu p q u ∧
          twoDimMu p q u ≤ (1 + min (δ / 2) (1 / 2)) * (p * Real.exp (2 * u)) := by
      intro u hu
      have hdist := hM u (hu.trans hτ)
      rw [Real.dist_eq, abs_lt] at hdist
      have hden_pos : 0 < p * Real.exp (2 * u) := mul_pos hp (Real.exp_pos _)
      constructor
      · exact (le_div_iff₀ hden_pos).mp (by linarith)
      · exact (div_le_iff₀ hden_pos).mp (by linarith)
    have hint_base : IntegrableOn (fun u ↦ p * Real.exp (2 * u)) (Iic τ) :=
      (integrableOn_exp_mul_Iic (a := 2) (by norm_num) τ).const_mul p
    have hint_lo := setIntegral_mono_on
      (hint_base.const_mul (1 - min (δ / 2) (1 / 2)))
      (integrableOn_twoDimMu_Iic hp hq τ) measurableSet_Iic fun u hu ↦ (hbound u hu).1
    have hint_hi := setIntegral_mono_on
      (integrableOn_twoDimMu_Iic hp hq τ)
      (hint_base.const_mul (1 + min (δ / 2) (1 / 2)))
      measurableSet_Iic fun u hu ↦ (hbound u hu).2
    have hval : ∫ u in Iic τ, p * Real.exp (2 * u) = p * Real.exp (2 * τ) / 2 := by
      rw [integral_const_mul, integral_exp_mul_Iic (a := 2) (by norm_num) τ]
      ring
    rw [integral_const_mul, hval] at hint_lo hint_hi
    have hden_pos : 0 < p * Real.exp (2 * τ) / 2 := by positivity
    rw [Real.dist_eq, abs_lt]
    have hdiv_lo : 1 - min (δ / 2) (1 / 2) ≤
        (∫ u in Iic τ, twoDimMu p q u) / (p * Real.exp (2 * τ) / 2) :=
      (le_div_iff₀ hden_pos).mpr hint_lo
    have hdiv_hi : (∫ u in Iic τ, twoDimMu p q u) / (p * Real.exp (2 * τ) / 2) ≤
        1 + min (δ / 2) (1 / 2) :=
      (div_le_iff₀ hden_pos).mpr hint_hi
    constructor <;> linarith [min_le_left (δ / 2) (1 / 2)]
  have hquot : Tendsto (fun τ ↦ ((∫ u in Iic τ, twoDimMu p q u) / (p * Real.exp (2 * τ) / 2)) /
      (twoDimMu p q τ / (p * Real.exp (2 * τ)))) atBot (𝓝 (1 / 1)) :=
    h_int_ratio.div hμ_ratio one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards with τ
  have hexp : Real.exp (2 * τ) ≠ 0 := (Real.exp_pos _).ne'
  rw [twoDimR]
  field_simp [hp.ne', hexp, (twoDimMu_pos hp hq τ).ne']

private lemma twoDimR_tendsto_one_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (twoDimR p q) atTop (𝓝 1) := by
  have hs1 := twoDimS_tendsto_one hp hq
  have hμ_ratio : Tendsto (fun τ ↦ twoDimMu p q τ / (q * Real.exp (2 * τ))) atTop (𝓝 1) := by
    have hfun : (fun τ ↦ twoDimMu p q τ / (q * Real.exp (2 * τ))) =
        fun τ ↦ (p * (1 - twoDimS p q τ) + q * twoDimS p q τ) / q := by
      ext τ
      have hexp : Real.exp (2 * τ) ≠ 0 := (Real.exp_pos _).ne'
      simp only [twoDimMu]
      field_simp [hexp, hq.ne']
    rw [hfun]
    have hlim : Tendsto (fun τ ↦ (p * (1 - twoDimS p q τ) + q * twoDimS p q τ) / q) atTop
        (𝓝 ((p * (1 - 1) + q * 1) / q)) :=
      (((continuous_const.mul (continuous_const.sub continuous_id)).add
        (continuous_const.mul continuous_id)).div_const q).continuousAt.tendsto.comp hs1
    simpa [hq.ne'] using hlim
  have h_int_ratio : Tendsto (fun τ ↦ (∫ u in Iic τ, twoDimMu p q u) / (q * Real.exp (2 * τ) / 2))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hε : 0 < min (δ / 4) (1 / 2) := lt_min (by positivity) (by norm_num)
    have hμ_ev := Metric.tendsto_nhds.mp hμ_ratio (min (δ / 4) (1 / 2)) hε
    rw [eventually_atTop] at hμ_ev
    obtain ⟨M, hM⟩ := hμ_ev
    let C : ℝ := |∫ u in Iic M, twoDimMu p q u| + (3 / 2) * (q * Real.exp (2 * M) / 2)
    have hC : 0 < C := by positivity
    have hdec : Tendsto (fun τ ↦ C / (q * Real.exp (2 * τ) / 2)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun τ ↦ Real.exp (-(2 * τ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id))
      have hmul : Tendsto (fun τ ↦ (2 * C / q) * Real.exp (-(2 * τ))) atTop
          (𝓝 ((2 * C / q) * 0)) :=
        hexp.const_mul (2 * C / q)
      rw [mul_zero] at hmul
      refine hmul.congr fun τ ↦ ?_
      rw [Real.exp_neg]
      field_simp [hq.ne', (Real.exp_pos (2 * τ)).ne']
    have hdec_ev := Metric.tendsto_nhds.mp hdec (δ / 4) (by positivity)
    rw [eventually_atTop] at hdec_ev
    obtain ⟨M', hM'⟩ := hdec_ev
    rw [eventually_atTop]
    refine ⟨max M M', fun τ hτ ↦ ?_⟩
    have hMτ : M ≤ τ := (le_max_left M M').trans hτ
    have hM'τ : M' ≤ τ := (le_max_right M M').trans hτ
    have hsplit : ∫ u in Iic τ, twoDimMu p q u =
        (∫ u in Iic M, twoDimMu p q u) + ∫ u in M..τ, twoDimMu p q u := by
      have h := intervalIntegral.integral_Iic_sub_Iic (integrableOn_twoDimMu_Iic hp hq M)
        (integrableOn_twoDimMu_Iic hp hq τ)
      linarith
    have hbound : ∀ u ∈ Icc M τ,
        (1 - min (δ / 4) (1 / 2)) * (q * Real.exp (2 * u)) ≤ twoDimMu p q u ∧
          twoDimMu p q u ≤ (1 + min (δ / 4) (1 / 2)) * (q * Real.exp (2 * u)) := by
      intro u hu
      have hdist := hM u hu.1
      rw [Real.dist_eq, abs_lt] at hdist
      have hden_pos : 0 < q * Real.exp (2 * u) := mul_pos hq (Real.exp_pos _)
      constructor
      · exact (le_div_iff₀ hden_pos).mp (by linarith)
      · exact (div_le_iff₀ hden_pos).mp (by linarith)
    have hint_base : IntervalIntegrable (fun u ↦ q * Real.exp (2 * u)) volume M τ :=
      (Continuous.intervalIntegrable (by fun_prop) M τ)
    have hint_mu : IntervalIntegrable (twoDimMu p q) volume M τ :=
      (continuous_twoDimMu hp hq).intervalIntegrable M τ
    have hint_lo := intervalIntegral.integral_mono_on hMτ
      (hint_base.const_mul (1 - min (δ / 4) (1 / 2))) hint_mu fun u hu ↦ (hbound u hu).1
    have hint_hi := intervalIntegral.integral_mono_on hMτ hint_mu
      (hint_base.const_mul (1 + min (δ / 4) (1 / 2))) fun u hu ↦ (hbound u hu).2
    have hval : ∫ u in M..τ, q * Real.exp (2 * u) =
        q * Real.exp (2 * τ) / 2 - q * Real.exp (2 * M) / 2 := by
      have hderiv : ∀ x ∈ uIcc M τ,
          HasDerivAt (fun u ↦ q * Real.exp (2 * u) / 2) (q * Real.exp (2 * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
        have h2 := (h1.exp.const_mul q).div_const 2
        convert h2 using 1
        ring
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_base
    rw [intervalIntegral.integral_const_mul, hval] at hint_lo hint_hi
    have hden_pos : 0 < q * Real.exp (2 * τ) / 2 := by positivity
    have htail : C / (q * Real.exp (2 * τ) / 2) < δ / 4 := by
      have hd := hM' τ hM'τ
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hC hden_pos)] at hd
      exact hd
    have h1_lo : -|∫ u in Iic M, twoDimMu p q u| ≤ ∫ u in Iic M, twoDimMu p q u := neg_abs_le _
    have h1_hi : ∫ u in Iic M, twoDimMu p q u ≤ |∫ u in Iic M, twoDimMu p q u| := le_abs_self _
    have hm_pos : 0 ≤ q * Real.exp (2 * M) / 2 := by positivity
    have hlo_term : -(3 / 2 * (q * Real.exp (2 * M) / 2)) ≤
        -(1 - min (δ / 4) (1 / 2)) * (q * Real.exp (2 * M) / 2) := by
      have hcoef : 1 - min (δ / 4) (1 / 2) ≤ 3 / 2 := by linarith [min_le_right (δ / 4) (1 / 2)]
      nlinarith
    have hhi_term : -(1 + min (δ / 4) (1 / 2)) * (q * Real.exp (2 * M) / 2) ≤
        3 / 2 * (q * Real.exp (2 * M) / 2) := by
      have hcoef_nn : 0 ≤ 1 + min (δ / 4) (1 / 2) := by positivity
      nlinarith
    have hlo_all : (1 - min (δ / 4) (1 / 2)) * (q * Real.exp (2 * τ) / 2) - C ≤
        ∫ u in Iic τ, twoDimMu p q u := by
      rw [hsplit]
      dsimp only [C]
      nlinarith
    have hhi_all : ∫ u in Iic τ, twoDimMu p q u ≤
        (1 + min (δ / 4) (1 / 2)) * (q * Real.exp (2 * τ) / 2) + C := by
      rw [hsplit]
      dsimp only [C]
      nlinarith
    have hdiv_lo : (1 - min (δ / 4) (1 / 2)) - C / (q * Real.exp (2 * τ) / 2) ≤
        (∫ u in Iic τ, twoDimMu p q u) / (q * Real.exp (2 * τ) / 2) := by
      rw [le_div_iff₀ hden_pos]
      have : ((1 - min (δ / 4) (1 / 2)) - C / (q * Real.exp (2 * τ) / 2)) *
          (q * Real.exp (2 * τ) / 2) =
          (1 - min (δ / 4) (1 / 2)) * (q * Real.exp (2 * τ) / 2) - C := by
        field_simp [hden_pos.ne']
      linarith
    have hdiv_hi : (∫ u in Iic τ, twoDimMu p q u) / (q * Real.exp (2 * τ) / 2) ≤
        (1 + min (δ / 4) (1 / 2)) + C / (q * Real.exp (2 * τ) / 2) := by
      rw [div_le_iff₀ hden_pos]
      have : ((1 + min (δ / 4) (1 / 2)) + C / (q * Real.exp (2 * τ) / 2)) *
          (q * Real.exp (2 * τ) / 2) =
          (1 + min (δ / 4) (1 / 2)) * (q * Real.exp (2 * τ) / 2) + C := by
        field_simp [hden_pos.ne']
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (δ / 4) (1 / 2)]
  have hquot : Tendsto (fun τ ↦ ((∫ u in Iic τ, twoDimMu p q u) / (q * Real.exp (2 * τ) / 2)) /
      (twoDimMu p q τ / (q * Real.exp (2 * τ)))) atTop (𝓝 (1 / 1)) :=
    h_int_ratio.div hμ_ratio one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards with τ
  have hexp : Real.exp (2 * τ) ≠ 0 := (Real.exp_pos _).ne'
  rw [twoDimR]
  field_simp [hq.ne', hexp, (twoDimMu_pos hp hq τ).ne']

/-- Explicit 2D heteroclinic connecting curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` for `simplexVF a`
from `basisVec i` to `basisVec k` whenever `i ≠ k`, `a i i = 0`, `a k k = 0`, `a i k > 0`, and
`a k i < 0`. -/
private noncomputable def twoDimCurve {n : ℕ} (i k : Fin n) (p q t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let τ := twoDimTau p q t
  let R := twoDimR p q τ
  let s := twoDimS p q τ
  Real.sqrt (R * (1 - s)) • basisVec i + Real.sqrt (R * s) • basisVec k

private lemma twoDimCurve_eq {n : ℕ} {i k : Fin n} (hik : i ≠ k) (t : ℝ) {p q : ℝ} :
    let τ := twoDimTau p q t
    let R := twoDimR p q τ
    let s := twoDimS p q τ
    twoDimCurve i k p q t i = Real.sqrt (R * (1 - s)) ∧
      twoDimCurve i k p q t k = Real.sqrt (R * s) ∧
      ∀ l, l ≠ i → l ≠ k → twoDimCurve i k p q t l = 0 := by
  refine ⟨?_, ?_, fun l hli hlk ↦ ?_⟩
  · simp [twoDimCurve, hik]
  · simp [twoDimCurve, hik.symm]
  · simp [twoDimCurve, hli, hlk]

private lemma twoDimCurve_hasDerivAt {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} {i k : Fin n}
    (hik : i ≠ k) (hii : a i i = 0) (hkk : a k k = 0)
    (hp : 0 < a i k) (hq_neg : a k i < 0) (t : ℝ) :
    HasDerivAt (twoDimCurve i k (a i k) (-a k i))
      (simplexVF a (twoDimCurve i k (a i k) (-a k i) t)) t := by
  let p := a i k
  let q := -a k i
  have hq : 0 < q := neg_pos.mpr hq_neg
  let τ : ℝ := twoDimTau p q t
  let R : ℝ := twoDimR p q τ
  let s : ℝ := twoDimS p q τ
  have hs : s ∈ Ioo (0 : ℝ) 1 := (twoDimS_spec hp hq τ).1
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hR : 0 < R := twoDimR_pos hp hq τ
  have hτ_d : HasDerivAt (twoDimTau p q) R t := hasDerivAt_twoDimTau hp hq t
  have hR_d : HasDerivAt (fun x ↦ twoDimR p q (twoDimTau p q x))
      (R * (2 - 2 * R * (1 + (q - p) * s * (1 - s)))) t := by
    have hcomp := (hasDerivAt_twoDimR hp hq τ).comp t hτ_d
    refine hcomp.congr_deriv ?_
    change (2 - 2 * R * (1 + (q - p) * s * (1 - s))) * R =
      R * (2 - 2 * R * (1 + (q - p) * s * (1 - s)))
    ring
  have hs_d : HasDerivAt (fun x ↦ twoDimS p q (twoDimTau p q x))
      (R * (2 * s * (1 - s) * (p * (1 - s) + q * s))) t := by
    have hcomp := (hasDerivAt_twoDimS hp hq τ).comp t hτ_d
    refine hcomp.congr_deriv ?_
    change (2 * s * (1 - s) * (p * (1 - s) + q * s)) * R =
      R * (2 * s * (1 - s) * (p * (1 - s) + q * s))
    ring
  have hu_pos : 0 < R * (1 - s) := mul_pos hR h1s
  have hv_pos : 0 < R * s := mul_pos hR hs.1
  let d_u : ℝ := (R * (2 - 2 * R * (1 + (q - p) * s * (1 - s)))) * (1 - s) +
    R * (-(R * (2 * s * (1 - s) * (p * (1 - s) + q * s))))
  let d_v : ℝ := (R * (2 - 2 * R * (1 + (q - p) * s * (1 - s)))) * s +
    R * (R * (2 * s * (1 - s) * (p * (1 - s) + q * s)))
  have hu_d : HasDerivAt
      (fun x ↦ twoDimR p q (twoDimTau p q x) * (1 - twoDimS p q (twoDimTau p q x))) d_u t :=
    hR_d.mul (hs_d.const_sub 1)
  have hv_d : HasDerivAt
      (fun x ↦ twoDimR p q (twoDimTau p q x) * twoDimS p q (twoDimTau p q x)) d_v t :=
    hR_d.mul hs_d
  have hsqrt_u : HasDerivAt (fun x ↦ Real.sqrt (twoDimR p q (twoDimTau p q x) *
      (1 - twoDimS p q (twoDimTau p q x)))) (d_u / (2 * Real.sqrt (R * (1 - s)))) t :=
    hu_d.sqrt hu_pos.ne'
  have hsqrt_v : HasDerivAt (fun x ↦ Real.sqrt (twoDimR p q (twoDimTau p q x) *
      twoDimS p q (twoDimTau p q x))) (d_v / (2 * Real.sqrt (R * s))) t :=
    hv_d.sqrt hv_pos.ne'
  have hcurve : HasDerivAt (twoDimCurve i k p q)
      ((d_u / (2 * Real.sqrt (R * (1 - s)))) • basisVec i +
        (d_v / (2 * Real.sqrt (R * s))) • basisVec k) t :=
    (hsqrt_u.smul_const (basisVec i)).add (hsqrt_v.smul_const (basisVec k))
  convert hcurve using 1
  ext l
  have hcoord := twoDimCurve_eq hik t (p := p) (q := q)
  have hci : twoDimCurve i k p q t i = Real.sqrt (R * (1 - s)) := hcoord.1
  have hck : twoDimCurve i k p q t k = Real.sqrt (R * s) := hcoord.2.1
  have hcl : ∀ m, m ≠ i → m ≠ k → twoDimCurve i k p q t m = 0 := hcoord.2.2
  have hnorm_sq : ‖twoDimCurve i k p q t‖ ^ 2 = R := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∀ m : Fin n, ‖twoDimCurve i k p q t m‖ ^ 2 =
        (if m = i then R * (1 - s) else 0) + (if m = k then R * s else 0) := by
      intro m
      by_cases hmi : m = i
      · subst hmi
        simp only [↓reduceIte, hik, add_zero, Real.norm_eq_abs, sq_abs]
        rw [hci, Real.sq_sqrt hu_pos.le]
      · by_cases hmk : m = k
        · subst hmk
          simp only [hmi, ↓reduceIte, zero_add, Real.norm_eq_abs, sq_abs]
          rw [hck, Real.sq_sqrt hv_pos.le]
        · simp [hmi, hmk, hcl m hmi hmk]
    rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_i : ∑ m : Fin n, a m i * (twoDimCurve i k p q t m) ^ 2 = -q * (R * s) := by
    have hterm : ∀ m : Fin n, a m i * (twoDimCurve i k p q t m) ^ 2 =
        if m = k then -q * (R * s) else 0 := by
      intro m
      by_cases hmk : m = k
      · subst hmk
        simp only [↓reduceIte]
        rw [hck, Real.sq_sqrt hv_pos.le]
        dsimp only [q]
        ring
      · by_cases hmi : m = i
        · subst hmi
          simp [hii, hmk]
        · simp [hmk, hcl m hmi hmk]
    simp [hterm]
  have hsum_k : ∑ m : Fin n, a m k * (twoDimCurve i k p q t m) ^ 2 = p * (R * (1 - s)) := by
    have hterm : ∀ m : Fin n, a m k * (twoDimCurve i k p q t m) ^ 2 =
        if m = i then p * (R * (1 - s)) else 0 := by
      intro m
      by_cases hmi : m = i
      · subst hmi
        simp only [↓reduceIte]
        rw [hci, Real.sq_sqrt hu_pos.le]
      · by_cases hmk : m = k
        · subst hmk
          simp [hkk, hmi]
        · simp [hmi, hcl m hmi hmk]
    simp [hterm]
  by_cases hli : l = i
  · subst hli
    have hlhs : simplexVF a (twoDimCurve l k p q t) l =
        Real.sqrt (R * (1 - s)) * (1 - R + (-q * (R * s))) := by
      rw [simplexVF_apply, hci, hnorm_sq, hsum_i]
    have hrhs : ((d_u / (2 * Real.sqrt (R * (1 - s)))) • basisVec l +
          (d_v / (2 * Real.sqrt (R * s))) • basisVec k) l =
        d_u / (2 * Real.sqrt (R * (1 - s))) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, basisVec_apply, smul_eq_mul, ↓reduceIte,
        hik, mul_one, mul_zero, add_zero]
    rw [show (a l k) = p from rfl, show (-a k l) = q from rfl, hlhs, hrhs]
    have hsu_ne : Real.sqrt (R * (1 - s)) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hsq : Real.sqrt (R * (1 - s)) ^ 2 = R * (1 - s) :=
      Real.sq_sqrt hu_pos.le
    dsimp only [d_u]
    field_simp [hsu_ne]
    rw [hsq]
    ring
  · by_cases hlk : l = k
    · subst hlk
      have hlhs : simplexVF a (twoDimCurve i l p q t) l =
          Real.sqrt (R * s) * (1 - R + p * (R * (1 - s))) := by
        rw [simplexVF_apply, hck, hnorm_sq, hsum_k]
      have hrhs : ((d_u / (2 * Real.sqrt (R * (1 - s)))) • basisVec i +
            (d_v / (2 * Real.sqrt (R * s))) • basisVec l) l =
          d_v / (2 * Real.sqrt (R * s)) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, basisVec_apply, smul_eq_mul, hli,
          ↓reduceIte, mul_one, mul_zero, zero_add]
      rw [show (a i l) = p from rfl, show (-a l i) = q from rfl, hlhs, hrhs]
      have hsv_ne : Real.sqrt (R * s) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      have hsq : Real.sqrt (R * s) ^ 2 = R * s :=
        Real.sq_sqrt hv_pos.le
      dsimp only [d_v]
      field_simp [hsv_ne]
      rw [hsq]
      ring
    · have hlhs : simplexVF a (twoDimCurve i k p q t) l = 0 := by
        rw [simplexVF_apply, hcl l hli hlk, zero_mul]
      have hrhs : ((d_u / (2 * Real.sqrt (R * (1 - s)))) • basisVec i +
            (d_v / (2 * Real.sqrt (R * s))) • basisVec k) l = 0 := by
        simp [hli, hlk]
      rw [show (a i k) = p from rfl, show (-a k i) = q from rfl, hlhs, hrhs]

private lemma eq_of_mapClusterPt_of_tendsto {X α : Type*} [TopologicalSpace X] [T2Space X]
    {F : Filter α} {u : α → X} {x y : X} (hx : MapClusterPt x F u)
    (hy : Tendsto u F (𝓝 y)) : x = y := by
  by_contra hxy
  obtain ⟨U, V, hU_open, hV_open, hxU, hyV, hdisj⟩ := t2_separation hxy
  have hfreq : ∃ᶠ a in F, u a ∈ U := (mapClusterPt_iff_frequently.mp hx) U (hU_open.mem_nhds hxU)
  have hev : ∀ᶠ a in F, u a ∈ V := hy.eventually (hV_open.mem_nhds hyV)
  obtain ⟨a, haV, haU⟩ := (hev.and_frequently hfreq).exists
  exact hdisj.notMem_of_mem_left haU haV

/-- Existence of a global 2D connecting integral curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` for
`simplexVF a` from `basisVec i` to `basisVec k` supported on `{i, k}` whenever `i ≠ k`,
`a i i = 0`, `a k k = 0`, `a i k > 0`, and `a k i < 0`. -/
theorem simplexVF_twoDim_exists {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} {i k : Fin n}
    (hik : i ≠ k) (hii : a i i = 0) (hkk : a k k = 0) (hp : 0 < a i k) (hq : a k i < 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsMaximalIntegralCurve (simplexVF a) univ γ ∧
      Tendsto γ atBot (𝓝 (basisVec i)) ∧
      Tendsto γ atTop (𝓝 (basisVec k)) ∧
      (∀ t, 0 < γ t i ∧ 0 < γ t k ∧ ∀ l, l ≠ i → l ≠ k → γ t l = 0) := by
  let p := a i k
  let q := -a k i
  have hq_pos : 0 < q := neg_pos.mpr hq
  let γ := twoDimCurve i k p q
  have hmax : IsMaximalIntegralCurve (simplexVF a) univ γ :=
    ⟨⟨isOpen_univ, ordConnected_univ, mem_univ _,
      fun t _ ↦ twoDimCurve_hasDerivAt hik hii hkk hp hq t⟩, fun J' _ _ _ ↦ subset_univ J'⟩
  have hR_bot : Tendsto (fun t ↦ twoDimR p q (twoDimTau p q t)) atBot (𝓝 1) :=
    (twoDimR_tendsto_one_atBot hp hq_pos).comp (twoDimTau_tendsto_atBot hp hq_pos)
  have hR_top : Tendsto (fun t ↦ twoDimR p q (twoDimTau p q t)) atTop (𝓝 1) :=
    (twoDimR_tendsto_one_atTop hp hq_pos).comp (twoDimTau_tendsto_atTop hp hq_pos)
  have hs_bot : Tendsto (fun t ↦ twoDimS p q (twoDimTau p q t)) atBot (𝓝 0) :=
    (twoDimS_tendsto_zero hp hq_pos).comp (twoDimTau_tendsto_atBot hp hq_pos)
  have hs_top : Tendsto (fun t ↦ twoDimS p q (twoDimTau p q t)) atTop (𝓝 1) :=
    (twoDimS_tendsto_one hp hq_pos).comp (twoDimTau_tendsto_atTop hp hq_pos)
  have hbot : Tendsto γ atBot (𝓝 (basisVec i)) := by
    have hu : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t)))) atBot (𝓝 (Real.sqrt (1 * (1 - 0)))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (hR_bot.mul (tendsto_const_nhds.sub hs_bot))
    have hv : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        twoDimS p q (twoDimTau p q t))) atBot (𝓝 (Real.sqrt (1 * 0))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (hR_bot.mul hs_bot)
    have hu1 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t)))) atBot (𝓝 1) := by simpa using hu
    have hv0 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        twoDimS p q (twoDimTau p q t))) atBot (𝓝 0) := by simpa using hv
    have hsmul1 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t))) • basisVec i) atBot (𝓝 ((1 : ℝ) • basisVec i)) :=
      hu1.smul_const (basisVec i)
    have hsmul2 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        twoDimS p q (twoDimTau p q t)) • basisVec k) atBot (𝓝 ((0 : ℝ) • basisVec k)) :=
      hv0.smul_const (basisVec k)
    change Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t))) • basisVec i +
        Real.sqrt (twoDimR p q (twoDimTau p q t) *
          twoDimS p q (twoDimTau p q t)) • basisVec k) atBot (𝓝 (basisVec i))
    simpa using hsmul1.add hsmul2
  have htop : Tendsto γ atTop (𝓝 (basisVec k)) := by
    have hu : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t)))) atTop (𝓝 (Real.sqrt (1 * (1 - 1)))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (hR_top.mul (tendsto_const_nhds.sub hs_top))
    have hv : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        twoDimS p q (twoDimTau p q t))) atTop (𝓝 (Real.sqrt (1 * 1))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (hR_top.mul hs_top)
    have hu0 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t)))) atTop (𝓝 0) := by simpa using hu
    have hv1 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        twoDimS p q (twoDimTau p q t))) atTop (𝓝 1) := by simpa using hv
    have hsmul1 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t))) • basisVec i) atTop (𝓝 ((0 : ℝ) • basisVec i)) :=
      hu0.smul_const (basisVec i)
    have hsmul2 : Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        twoDimS p q (twoDimTau p q t)) • basisVec k) atTop (𝓝 ((1 : ℝ) • basisVec k)) :=
      hv1.smul_const (basisVec k)
    change Tendsto (fun t ↦ Real.sqrt (twoDimR p q (twoDimTau p q t) *
        (1 - twoDimS p q (twoDimTau p q t))) • basisVec i +
        Real.sqrt (twoDimR p q (twoDimTau p q t) *
          twoDimS p q (twoDimTau p q t)) • basisVec k) atTop (𝓝 (basisVec k))
    simpa using hsmul1.add hsmul2
  refine ⟨γ, hmax, hbot, htop, fun t ↦ ?_⟩
  have hc := twoDimCurve_eq hik t (p := p) (q := q)
  have hRpos := twoDimR_pos hp hq_pos (twoDimTau p q t)
  have hs := (twoDimS_spec hp hq_pos (twoDimTau p q t)).1
  exact ⟨hc.1 ▸ Real.sqrt_pos.mpr (mul_pos hRpos (sub_pos.mpr hs.2)),
    hc.2.1 ▸ Real.sqrt_pos.mpr (mul_pos hRpos hs.1), hc.2.2⟩

/-- Heteroclinic connection `[basisVec i → basisVec k]` for `simplexVF a` whenever `i ≠ k`,
`a i i = 0`, `a k k = 0`, `a i k > 0`, and `a k i < 0`. -/
theorem simplexVF_hasHeteroclinicConn_of_pos_neg {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {i k : Fin n} (hik : i ≠ k) (hii : a i i = 0) (hkk : a k k = 0) (hp : 0 < a i k)
    (hq : a k i < 0) :
    HasHeteroclinicConn (simplexVF a) {basisVec i} {basisVec k} := by
  obtain ⟨γ, hmax, hbot, htop, _⟩ := simplexVF_twoDim_exists hik hii hkk hp hq
  refine ⟨univ, γ, hmax, ⟨basisVec i, ?_⟩, ?_, ⟨basisVec k, ?_⟩, ?_⟩
  · rw [trajAlphaLimit_of_Iic_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hbot.mapClusterPt
  · rw [trajAlphaLimit_of_Iic_subset (subset_univ _)]
    intro y hy
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    rw [mem_singleton_iff]
    exact eq_of_mapClusterPt_of_tendsto hy hbot
  · rw [trajOmegaLimit_of_Ici_subset (subset_univ _), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact htop.mapClusterPt
  · rw [trajOmegaLimit_of_Ici_subset (subset_univ _)]
    intro y hy
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    rw [mem_singleton_iff]
    exact eq_of_mapClusterPt_of_tendsto hy htop

/-- Arbitrary-amplitude excitable connection `[basisVec i → basisVec k]_δ` (`δ > 0`) for
`simplexVF a` along the 2D heteroclinic connecting trajectory whenever `i ≠ k`, `a i i = 0`,
`a k k = 0`, `a i k > 0`, and `a k i < 0`. -/
theorem simplexVF_hasExcitableConn_of_pos_neg {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {i k : Fin n} (hik : i ≠ k) (hii : a i i = 0) (hkk : a k k = 0) (hp : 0 < a i k)
    (hq : a k i < 0) {δ : ℝ} (hδ : 0 < δ) :
    HasExcitableConn (simplexVF a) δ {basisVec i} {basisVec k} := by
  obtain ⟨γ, hmax, hbot, htop, _⟩ := simplexVF_twoDim_exists hik hii hkk hp hq
  have hev := Metric.tendsto_nhds.mp hbot δ hδ
  rw [eventually_atBot] at hev
  obtain ⟨s, hs⟩ := hev
  have hmax' := isMaximalIntegralCurve_shift (simplexVF_contDiff a) hmax (mem_univ s)
  have hshift : Tendsto (fun t ↦ s + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop s tendsto_id
  refine ⟨(fun t ↦ s + t) ⁻¹' univ, fun t ↦ γ (s + t), hmax', ?_, ⟨basisVec k, ?_⟩, ?_⟩
  · simpa [Metric.mem_thickening_iff, dist_comm] using hs s le_rfl
  · rw [trajOmegaLimit_of_Ici_subset (by simp), mem_omegaLimit_singleton_iff_mapClusterPt]
    exact (htop.comp hshift).mapClusterPt
  · rw [trajOmegaLimit_of_Ici_subset (by simp)]
    intro y hy
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    rw [mem_singleton_iff]
    exact eq_of_mapClusterPt_of_tendsto hy (htop.comp hshift)

private lemma twoDim_lyapunov_deriv_le {u v p q d r μ K : ℝ}
    (hr : 0 < r) (hr_half : r ≤ 1 / 2)
    (h1 : 2 * μ ≤ 4) (h2 : 2 * μ ≤ -2 * q) (hrK : K * r ≤ μ)
    (hK : K = 12 + 4 * |p| + 6 * |q| + 2 * |d|)
    (hu : |u| ≤ r) (hv : |v| ≤ r) :
    2 * u * ((1 + u) * (1 - ((1 + u) ^ 2 + v ^ 2) + p * v ^ 2)) +
      2 * v * (v * (1 - ((1 + u) ^ 2 + v ^ 2) + (q * (1 + u) ^ 2 + d * v ^ 2))) ≤
      -μ * (u ^ 2 + v ^ 2) := by
  have hu1 : |u| ≤ 1 := hu.trans (hr_half.trans (by norm_num))
  have hv1 : |v| ≤ 1 := hv.trans (hr_half.trans (by norm_num))
  let rem : ℝ :=
    -6 * u ^ 3 - 2 * u ^ 4 - 2 * u * v ^ 2 - 2 * u ^ 2 * v ^ 2 +
      2 * p * (u * v ^ 2 + u ^ 2 * v ^ 2) +
      (-4 * u + 2 * q * (2 * u + u ^ 2) - 2 * u ^ 2 - 2 * v ^ 2 + 2 * d * v ^ 2) * v ^ 2
  have hexp :
      2 * u * ((1 + u) * (1 - ((1 + u) ^ 2 + v ^ 2) + p * v ^ 2)) +
        2 * v * (v * (1 - ((1 + u) ^ 2 + v ^ 2) + (q * (1 + u) ^ 2 + d * v ^ 2))) =
      -4 * u ^ 2 + 2 * q * v ^ 2 + rem := by
    dsimp only [rem]; ring
  have h1' : |u| ^ 2 = u ^ 2 := sq_abs u
  have h2' : |v| ^ 2 = v ^ 2 := sq_abs v
  have hu3 : |u ^ 3| ≤ r * u ^ 2 := by
    rw [abs_pow, pow_succ', ← h1']
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have hu4 : |u ^ 4| ≤ r * u ^ 2 := by
    rw [abs_pow, show |u| ^ 4 = |u| * (|u| * u ^ 2) by rw [← h1']; ring]
    have hmul : |u| * (|u| * u ^ 2) ≤ r * (1 * u ^ 2) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_right hu1 (sq_nonneg _)) (by positivity) hr.le
    linarith
  have huv2 : |u * v ^ 2| ≤ r * v ^ 2 := by
    rw [abs_mul, abs_pow, h2']
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have hu2v2 : |u ^ 2 * v ^ 2| ≤ r * v ^ 2 := by
    rw [abs_mul, abs_pow, abs_pow, h1', h2']
    have hmul : u ^ 2 * v ^ 2 ≤ (r * 1) * v ^ 2 := by
      rw [← h1']
      exact mul_le_mul_of_nonneg_right (mul_le_mul hu hu1 (abs_nonneg _) hr.le |>.trans_eq'
        (by ring)) (sq_nonneg _)
    linarith
  have hv4 : |v ^ 2 * v ^ 2| ≤ r * v ^ 2 := by
    rw [abs_mul, abs_pow, h2']
    have hmul : v ^ 2 * v ^ 2 ≤ (r * 1) * v ^ 2 := by
      rw [← h2']
      exact mul_le_mul_of_nonneg_right (mul_le_mul hv hv1 (abs_nonneg _) hr.le |>.trans_eq'
        (by ring)) (sq_nonneg _)
    linarith
  have ha1 : |-6 * u ^ 3 - 2 * u ^ 4 - 2 * u * v ^ 2 - 2 * u ^ 2 * v ^ 2| ≤
      6 * |u ^ 3| + 2 * |u ^ 4| + 2 * |u * v ^ 2| + 2 * |u ^ 2 * v ^ 2| := by
    have t1 : |-6 * u ^ 3 - 2 * u ^ 4| ≤ 6 * |u ^ 3| + 2 * |u ^ 4| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (-6 : ℝ), abs_mul (2 : ℝ)]
      norm_num
    have t2 : |-6 * u ^ 3 - 2 * u ^ 4 - 2 * u * v ^ 2| ≤
        6 * |u ^ 3| + 2 * |u ^ 4| + 2 * |u * v ^ 2| := by
      refine (abs_sub _ _).trans (add_le_add t1 ?_)
      rw [mul_assoc, abs_mul (2 : ℝ)]; norm_num
    refine (abs_sub _ _).trans (add_le_add t2 ?_)
    rw [mul_assoc, abs_mul (2 : ℝ)]; norm_num
  have ha2 : |2 * p * (u * v ^ 2 + u ^ 2 * v ^ 2)| ≤ 2 * |p| * (|u * v ^ 2| + |u ^ 2 * v ^ 2|) := by
    rw [abs_mul, abs_mul (2 : ℝ), abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  have ha3 : |(-4 * u + 2 * q * (2 * u + u ^ 2) - 2 * u ^ 2 - 2 * v ^ 2 + 2 * d * v ^ 2) * v ^ 2| ≤
      4 * |u * v ^ 2| + 2 * |q| * (2 * |u * v ^ 2| + |u ^ 2 * v ^ 2|) +
        2 * |u ^ 2 * v ^ 2| + 2 * |v ^ 2 * v ^ 2| + 2 * |d| * |v ^ 2 * v ^ 2| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    have b1 : |-4 * u + 2 * q * (2 * u + u ^ 2)| ≤ 4 * |u| + 2 * |q| * (2 * |u| + |u ^ 2|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul (-4 : ℝ)]; norm_num
      · rw [abs_mul, abs_mul (2 : ℝ), abs_of_pos (by norm_num)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
        rw [abs_mul (2 : ℝ)]; norm_num
    have b2 : |-4 * u + 2 * q * (2 * u + u ^ 2) - 2 * u ^ 2 - 2 * v ^ 2 + 2 * d * v ^ 2| ≤
        4 * |u| + 2 * |q| * (2 * |u| + |u ^ 2|) +
          2 * |u ^ 2| + 2 * |v ^ 2| + 2 * |d| * |v ^ 2| := by
      have c1 : |-4 * u + 2 * q * (2 * u + u ^ 2) - 2 * u ^ 2| ≤
          4 * |u| + 2 * |q| * (2 * |u| + |u ^ 2|) + 2 * |u ^ 2| :=
        (abs_sub _ _).trans (add_le_add b1 (by rw [abs_mul (2 : ℝ)]; norm_num))
      have c2 : |-4 * u + 2 * q * (2 * u + u ^ 2) - 2 * u ^ 2 - 2 * v ^ 2| ≤
          4 * |u| + 2 * |q| * (2 * |u| + |u ^ 2|) +
            2 * |u ^ 2| + 2 * |v ^ 2| :=
        (abs_sub _ _).trans (add_le_add c1 (by rw [abs_mul (2 : ℝ)]; norm_num))
      refine (abs_add_le _ _).trans (add_le_add c2 ?_)
      rw [abs_mul, abs_mul (2 : ℝ), abs_of_pos (by norm_num)]
    refine (mul_le_mul_of_nonneg_right b2 (sq_nonneg v)).trans_eq ?_
    have e1 : |u| * v ^ 2 = |u * v ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    have e2 : |u ^ 2| * v ^ 2 = |u ^ 2 * v ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    have e3 : |v ^ 2| * v ^ 2 = |v ^ 2 * v ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
    rw [← e1, ← e2, ← e3]
    ring
  have hrem_abs : |rem| ≤ K * r * (u ^ 2 + v ^ 2) := by
    have htri : |rem| ≤
        6 * |u ^ 3| + 2 * |u ^ 4| + 2 * |u * v ^ 2| + 2 * |u ^ 2 * v ^ 2| +
          2 * |p| * (|u * v ^ 2| + |u ^ 2 * v ^ 2|) +
          (4 * |u * v ^ 2| + 2 * |q| * (2 * |u * v ^ 2| + |u ^ 2 * v ^ 2|) +
            2 * |u ^ 2 * v ^ 2| + 2 * |v ^ 2 * v ^ 2| + 2 * |d| * |v ^ 2 * v ^ 2|) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha1 ha2)) ha3)
    calc |rem| ≤ 6 * (r * u ^ 2) + 2 * (r * u ^ 2) + 2 * (r * v ^ 2) + 2 * (r * v ^ 2) +
            2 * |p| * (r * v ^ 2 + r * v ^ 2) +
            (4 * (r * v ^ 2) + 2 * |q| * (2 * (r * v ^ 2) + r * v ^ 2) +
              2 * (r * v ^ 2) + 2 * (r * v ^ 2) + 2 * |d| * (r * v ^ 2)) := by
          refine htri.trans ?_
          gcongr
      _ = 8 * (r * u ^ 2) + (12 + 4 * |p| + 6 * |q| + 2 * |d|) * (r * v ^ 2) := by ring
      _ ≤ K * r * (u ^ 2 + v ^ 2) := by
          have hle8 : 8 ≤ 12 + 4 * |p| + 6 * |q| + 2 * |d| := by
            linarith [abs_nonneg p, abs_nonneg q, abs_nonneg d]
          have hru : 0 ≤ r * u ^ 2 := mul_nonneg hr.le (sq_nonneg u)
          have hrv : 0 ≤ r * v ^ 2 := mul_nonneg hr.le (sq_nonneg v)
          rw [hK]
          nlinarith
  have hquad : -4 * u ^ 2 + 2 * q * v ^ 2 ≤ -(2 * μ) * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hrem_le : rem ≤ μ * (u ^ 2 + v ^ 2) :=
    (le_abs_self rem).trans (hrem_abs.trans (mul_le_mul_of_nonneg_right hrK (by positivity)))
  linarith [hexp, hquad, hrem_le]

/-- In the 2D coordinate plane `{x | ∀ l ≠ i, l ≠ k → x l = 0}`, if `a i i = 0` and `a i k < 0`,
then `basisVec i` is locally attracting inside `{x_l = 0 | l ≠ i, k}`, so no forward integral
curve starting sufficiently close to `basisVec i` inside this 2D plane can have `basisVec k` as an
`ω`-limit point (`paper1_revision.tex:351`). -/
theorem simplexVF_no_twoDim_conn_of_neg {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ} {i k : Fin n}
    (hik : i ≠ k) (hii : a i i = 0) (hik_neg : a i k < 0) :
    ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve (simplexVF a) J γ →
      (∀ l, l ≠ i → l ≠ k → γ 0 l = 0) →
      dist (γ 0) (basisVec i) < δ →
      ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ {basisVec k}) := by
  have hik_neg_pos : 0 < -a i k := neg_pos.mpr hik_neg
  let μ : ℝ := min 1 (-a i k)
  have hμ : 0 < μ := lt_min one_pos hik_neg_pos
  let K : ℝ := 12 + 4 * |a k i| + 6 * |a i k| + 2 * |a k k|
  have hK : 0 < K := by positivity
  let r : ℝ := min (1 / 2) (μ / K)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hμ hK)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_K : K * r ≤ μ := by
    have h1 := min_le_right (1 / 2) (μ / K)
    calc K * r ≤ K * (μ / K) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = μ := by field_simp [hK.ne']
  refine ⟨r, hr, fun J γ hmax hplane hdist ⟨hne, hsub⟩ ↦ ?_⟩
  rcases hne with ⟨y, hy⟩
  have hy_eq : y = basisVec k := mem_singleton_iff.mp (hsub hy)
  subst hy_eq
  by_cases hIci : Ici (0 : ℝ) ⊆ J
  · rw [trajOmegaLimit_of_Ici_subset hIci, mem_omegaLimit_singleton_iff_mapClusterPt] at hy
    have hzero : ∀ l, l ≠ i → l ≠ k → ∀ t ∈ J, γ t l = 0 := fun l hli hlk t ht ↦
      simplexVF_coord_zero hmax.1 (hplane l hli hlk) t ht
    let W : ℝ → ℝ := fun t ↦ (γ t i - 1) ^ 2 + (γ t k) ^ 2
    have hW_eq_dist : ∀ t ∈ J, W t = dist (γ t) (basisVec i) ^ 2 := fun t ht ↦ by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ m : Fin n, ‖(γ t - basisVec i) m‖ ^ 2 =
          (if m = i then (γ t i - 1) ^ 2 else 0) + (if m = k then (γ t k) ^ 2 else 0) := by
        intro m
        by_cases hmi : m = i
        · subst hmi
          simp [basisVec_apply, hik]
        · by_cases hmk : m = k
          · subst hmk
            simp [basisVec_apply, Ne.symm hik]
          · simp [basisVec_apply, hmi, hmk, hzero m hmi hmk t ht]
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W]
    let W' : ℝ → ℝ := fun t ↦ 2 * (γ t i - 1) * simplexVF a (γ t) i +
      2 * γ t k * simplexVF a (γ t) k
    have hW_hasDeriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt W (W' t) t := by
      intro t ht
      have htJ : t ∈ J := hIci ht
      have hγt : HasDerivAt γ (simplexVF a (γ t)) t := hmax.1.2.2.2 t htJ
      have hi_d : HasDerivAt (fun s ↦ γ s i) (simplexVF a (γ t) i) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp_hasDerivAt t hγt
      have hk_d : HasDerivAt (fun s ↦ γ s k) (simplexVF a (γ t) k) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).hasFDerivAt.comp_hasDerivAt t hγt
      have hsq_i : HasDerivAt (fun s ↦ (γ s i - 1) ^ 2)
          (2 * (γ t i - 1) * simplexVF a (γ t) i) t := by
        have h2 := (hi_d.sub_const 1).fun_pow 2
        convert h2 using 1
        ring
      have hsq_k : HasDerivAt (fun s ↦ (γ s k) ^ 2)
          (2 * γ t k * simplexVF a (γ t) k) t := by
        have h2 := hk_d.fun_pow 2
        convert h2 using 1
        ring
      exact hsq_i.add hsq_k
    have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici t) t := fun t ht ↦
      (hW_hasDeriv t ht).hasDerivWithinAt
    have hW_cont : ContinuousOn W (Ici 0) := fun t ht ↦
      (hW_hasDeriv t ht).continuousAt.continuousWithinAt
    have hW0_le : W 0 ≤ r ^ 2 := by
      rw [hW_eq_dist 0 hmax.1.2.2.1]
      exact sq_le_sq' (by linarith [dist_nonneg (x := γ 0) (y := basisVec i)]) hdist.le
    have hdec : ∀ s ∈ Ici (0 : ℝ), W s ≤ r ^ 2 → W' s ≤ -μ * W s := by
      intro s hs hWs
      have hsJ : s ∈ J := hIci hs
      let u : ℝ := γ s i - 1
      let v : ℝ := γ s k
      have hu2_le : u ^ 2 ≤ r ^ 2 := (le_add_of_nonneg_right (sq_nonneg v)).trans hWs
      have hv2_le : v ^ 2 ≤ r ^ 2 := (le_add_of_nonneg_left (sq_nonneg u)).trans hWs
      have hu_abs : |u| ≤ r := abs_le.mpr (abs_le_of_sq_le_sq' hu2_le hr.le)
      have hv_abs : |v| ≤ r := abs_le.mpr (abs_le_of_sq_le_sq' hv2_le hr.le)
      have hnorm_sq : ‖γ s‖ ^ 2 = (1 + u) ^ 2 + v ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ m : Fin n, ‖γ s m‖ ^ 2 =
            (if m = i then (1 + u) ^ 2 else 0) + (if m = k then v ^ 2 else 0) := by
          intro m
          by_cases hmi : m = i
          · subst hmi
            have hsq : γ s m ^ 2 = (1 + u) ^ 2 := by dsimp only [u]; ring
            simp [hik, hsq]
          · by_cases hmk : m = k
            · subst hmk; simp [hmi, v]
            · simp [hmi, hmk, hzero m hmi hmk s hsJ]
        rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_i : ∑ m : Fin n, a m i * (γ s m) ^ 2 = a k i * v ^ 2 := by
        have hterm : ∀ m : Fin n, a m i * (γ s m) ^ 2 = if m = k then a k i * v ^ 2 else 0 := by
          intro m
          by_cases hmk : m = k
          · subst hmk; simp [v]
          · by_cases hmi : m = i
            · subst hmi; simp [hii, hmk]
            · simp [hmk, hzero m hmi hmk s hsJ]
        simp [hterm]
      have hsum_k : ∑ m : Fin n, a m k * (γ s m) ^ 2 = a i k * (1 + u) ^ 2 + a k k * v ^ 2 := by
        have hterm : ∀ m : Fin n, a m k * (γ s m) ^ 2 =
            (if m = i then a i k * (1 + u) ^ 2 else 0) + (if m = k then a k k * v ^ 2 else 0) := by
          intro m
          by_cases hmi : m = i
          · subst hmi
            have hsq : γ s m ^ 2 = (1 + u) ^ 2 := by dsimp only [u]; ring
            simp [hik, hsq]
          · by_cases hmk : m = k
            · subst hmk; simp [hmi, v]
            · simp [hmi, hmk, hzero m hmi hmk s hsJ]
        rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hgu : γ s i = 1 + u := by dsimp only [u]; ring
      have hgv : γ s k = v := rfl
      have hW'_eq : W' s =
          2 * u * ((1 + u) * (1 - ((1 + u) ^ 2 + v ^ 2) + a k i * v ^ 2)) +
            2 * v * (v * (1 - ((1 + u) ^ 2 + v ^ 2) + (a i k * (1 + u) ^ 2 + a k k * v ^ 2))) := by
        dsimp only [W']
        rw [simplexVF_apply, simplexVF_apply, hgu, hgv, hnorm_sq, hsum_i, hsum_k]
        ring
      rw [hW'_eq]
      exact twoDim_lyapunov_deriv_le hr hr_half (by linarith [min_le_left (1 : ℝ) (-a i k)])
        (by linarith [min_le_right (1 : ℝ) (-a i k)]) hr_K rfl hu_abs hv_abs
    have hstay : ∀ t : ℝ, 0 ≤ t → W t ≤ r ^ 2 := fun t ht ↦
      (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ (sq_pos_of_pos hr) hW_cont hW_deriv
        hW0_le hdec ht).1
    have hfreq := (mapClusterPt_iff_frequently.mp hy) (Metric.ball (basisVec k) (1 / 4))
      (Metric.ball_mem_nhds _ (by norm_num))
    obtain ⟨t, ht_ball, ht0⟩ := (hfreq.and_eventually (eventually_ge_atTop (0 : ℝ))).exists
    have hdist_i : dist (γ t) (basisVec i) ≤ r := by
      have hW_t : dist (γ t) (basisVec i) ^ 2 ≤ r ^ 2 := by
        rw [← hW_eq_dist t (hIci ht0)]
        exact hstay t ht0
      exact le_of_sq_le_sq (by simpa [sq] using hW_t) hr.le
    have hdist_ik : dist (basisVec i) (basisVec k) < 1 := by
      calc dist (basisVec i) (basisVec k) ≤
            dist (basisVec i) (γ t) + dist (γ t) (basisVec k) :=
            dist_triangle _ _ _
        _ ≤ r + 1 / 4 :=
            add_le_add (by rw [dist_comm]; exact hdist_i) (Metric.mem_ball.mp ht_ball).le
        _ < 1 := by linarith
    have hdist_sq : dist (basisVec i) (basisVec k) ^ 2 < 1 ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := basisVec i) (y := basisVec k)]) hdist_ik
    rw [dist_eq_norm, norm_sq_basisVec_sub_basisVec hik] at hdist_sq
    norm_num at hdist_sq
  · rw [trajOmegaLimit_def] at hy
    classical
    simp only [hIci, ↓reduceIte, mem_empty_iff_false] at hy

/-- Full Ashwin--Postlethwaite Proposition 1 realization summary for an oriented (`1`- and
`2`-cycle-free) digraph `G : Digraph (Fin n)` and matrix `a` satisfying `IsSimplexCoeff G a`
(`\eqref{eq:simplex_coeff}`, `paper1_revision.tex:228, 351`): all singletons `{basisVec i}` are
pairwise disjoint invariant equilibria, every edge `G.Adj i k` gives both
`[basisVec i → basisVec k]` and `[basisVec i → basisVec k]_δ` for all `δ > 0` via a 2D connecting
curve in `{x_l = 0 | l ≠ i, k}`, and every non-edge `¬ G.Adj i k` rules out small-`δ`
connections in `{x_l = 0 | l ≠ i, k}`. -/
theorem simplexVF_realizes_twoDim_of_isSimplexCoeff {n : ℕ} {G : Digraph (Fin n)}
    (hG : G.IsOriented) {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsSimplexCoeff G a) :
    (∀ i, ({basisVec i} : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
        IsFlowInvariant (simplexVF a) {basisVec i}) ∧
      Pairwise (fun i k : Fin n ↦ Disjoint ({basisVec i} : Set (EuclideanSpace ℝ (Fin n)))
        {basisVec k}) ∧
      (∀ i k, i ≠ k → G.Adj i k →
        HasHeteroclinicConn (simplexVF a) {basisVec i} {basisVec k} ∧
        ∀ {δ : ℝ}, 0 < δ → HasExcitableConn (simplexVF a) δ {basisVec i} {basisVec k}) ∧
      (∀ i k, i ≠ k → ¬ G.Adj i k →
        ∃ δ > 0, ∀ J γ, IsMaximalIntegralCurve (simplexVF a) J γ →
          (∀ l, l ≠ i → l ≠ k → γ 0 l = 0) →
          dist (γ 0) (basisVec i) < δ →
          ¬ ((trajOmegaLimit J γ).Nonempty ∧ trajOmegaLimit J γ ⊆ {basisVec k})) := by
  refine ⟨fun i ↦ ⟨singleton_nonempty _,
      simplexVF_singleton_basisVec_invariant ha.1 i⟩, ?_, ?_, ?_⟩
  · intro i k hik
    rw [disjoint_singleton]
    intro heq
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
    simp [hik] at hcomp
  · intro i k hik hadj
    have hik_pos : 0 < a i k := ha.2.1 i k hik hadj
    have hki_neg : a k i < 0 := ha.2.2 k i hik.symm (hG hadj)
    exact ⟨simplexVF_hasHeteroclinicConn_of_pos_neg hik (ha.1 i) (ha.1 k) hik_pos hki_neg,
      fun hδ ↦ simplexVF_hasExcitableConn_of_pos_neg hik (ha.1 i) (ha.1 k) hik_pos hki_neg hδ⟩
  · intro i k hik hnot
    exact simplexVF_no_twoDim_conn_of_neg hik (ha.1 i) (ha.2.2 i k hik hnot)

end TwoDimConnection

end Papers.arxiv_2603_06157
