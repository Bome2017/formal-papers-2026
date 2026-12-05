module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Algebra
public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.QuantitativeIFT

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Control Regularity and Theorem A (`arXiv:2610.10813`)

Formalization of the differentiated Goh condition at Lebesgue points, compactness of the essential
graph, uniform bordered invertibility, and continuity of the control representative
along strong-Legendre abnormal extremals, using standard Lean axioms.
Smoothness and Theorem A continue in `Papers.arxiv_2610_10813.Smoothness`.

## Main results

* `gohMap_eq_zero_of_isLebesguePointOn`, `ae_mem_essentialPointSet`, `dense_essentialPointSet`:
  differentiated Goh condition at Lebesgue points and density.
* `isCompact_essentialGraph`, `mem_essentialGraph_properties`: compactness and pointwise
  identities on the closed essential graph.
* `legendreFormAt_ge_of_mem_essentialGraph`, `gohMap_eq_zero_iff_span_of_mem_essentialGraph`,
  `isUnit_borderedMatrix_of_mem_essentialGraph`,
  `isInvertible_borderedProdMap_of_mem_essentialGraph`, `exists_uniform_bordered_inv_bound`:
  uniform coercivity and bordered invertibility.
* `existsUnique_mem_essentialGraph_at`, `continuousControl`, `continuousOn_continuousControl`,
  `continuous_continuousControl`, `continuousControl_ae_eq`,
  `eqOn_continuousControl_of_continuousOn`: unique continuous representative.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

public section

/-! ### 1. Differentiated Goh at Lebesgue points and essential point set -/

section DifferentiatedGoh

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma t2Space_cotangentBundle [T2Space M] [IsManifold I 1 M] :
    T2Space (TauCeti.CotangentBundle I M) := by
  refine ⟨fun {z₁ z₂} hne ↦ ?_⟩
  by_cases hp : z₁.proj = z₂.proj
  · set e := trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) z₁.proj
    have hz₁ : z₁ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hz₂ : z₂ ∈ e.source := by
      dsimp only [e]; rw [hp]; exact FiberBundle.mem_trivializationAt_proj_source
    obtain ⟨U, V, hUo, hVo, hU, hV, hUV⟩ := t2_separation (fun h ↦ hne (e.injOn hz₁ hz₂ h))
    exact ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hUo,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hVo,
      ⟨hz₁, hU⟩, ⟨hz₂, hV⟩, Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp hUV h1.2 h2.2⟩
  · obtain ⟨U, V, hUo, hVo, hU, hV, hUV⟩ := t2_separation hp
    have hcont := FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    exact ⟨_ ⁻¹' U, _ ⁻¹' V, hUo.preimage hcont, hVo.preimage hcont, hU, hV,
      Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hUV h1 h2⟩

private lemma continuous_cotangent_apply_vf [IsManifold I 1 M]
    {Z : (x : M) → TangentSpace I x} (hZ : Continuous (T% Z)) :
    Continuous (fun z : TauCeti.CotangentBundle I M ↦ z.2 (Z z.proj)) :=
  continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp
    (Continuous.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) continuous_id
      (hZ.comp (FiberBundle.continuous_proj (E →L[ℝ] ℝ) _))))

private lemma measure_restrict_Icc_ball_pos' {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    0 < (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball t r) := by
  rw [Measure.restrict_apply measurableSet_ball]
  have hab : max (0 : ℝ) (t - r) < min (1 : ℝ) (t + r) :=
    max_lt (lt_min zero_lt_one (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  refine (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le ?_
  rw [← Real.volume_Ioo]; refine measure_mono fun τ hτ ↦ ?_
  simp only [mem_Ioo, lt_min_iff, max_lt_iff] at hτ
  exact ⟨Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩), ⟨hτ.1.1.le, hτ.2.1.le⟩⟩

private lemma measure_restrict_Icc_ball_lt_top' (t r : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball t r) < ⊤ := by
  rw [Measure.restrict_apply measurableSet_ball]
  exact (measure_mono Set.inter_subset_right).trans_lt isCompact_Icc.measure_lt_top

private lemma mlieBracket_controlField_left [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (w : EuclideanSpace ℝ (Fin d)) (Y : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mlieBracket I (controlField X w) Y x =
      ∑ k : Fin d, w k • VectorField.mlieBracket I (X k) Y x := by
  have hsum : ∀ s : Finset (Fin d),
      VectorField.mlieBracket I (fun y ↦ ∑ k ∈ s, w k • X k y) Y x =
        ∑ k ∈ s, w k • VectorField.mlieBracket I (X k) Y x := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact congrFun VectorField.mlieBracket_zero_left x
    | insert k s hk ih =>
      have h1 : (fun y ↦ ∑ j ∈ insert k s, w j • X j y) =
          (w k • X k) + fun y ↦ ∑ j ∈ s, w j • X j y := by ext y; simp [Finset.sum_insert hk]
      have hV1 : ContMDiff I I.tangent ∞ (T% (w k • X k)) := (hX k).const_smul_section
      have hV2 : ContMDiff I I.tangent ∞ (T% (fun y ↦ ∑ j ∈ s, w j • X j y)) :=
        ContMDiff.sum_section fun j _ ↦ (hX j).const_smul_section
      rw [h1, VectorField.mlieBracket_add_left (hV1.mdifferentiable (by simp) x)
          (hV2.mdifferentiable (by simp) x),
        VectorField.mlieBracket_const_smul_left ((hX k).mdifferentiable (by simp) x),
        ih, Finset.sum_insert hk]
  rw [show controlField X w = fun y ↦ ∑ k : Fin d, w k • X k y from
    funext (controlField_apply X w)]
  exact hsum Finset.univ

private lemma cotangent_mlieBracket_controlField [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d))
    (Y : (x : M) → TangentSpace I x) {x : M} (hx : z.proj = x) :
    z.2 (VectorField.mlieBracket I (controlField X w) Y x) =
      ∑ k : Fin d, w k * z.2 (VectorField.mlieBracket I (X k) Y x) := by
  rcases z with ⟨p, φ⟩; dsimp only at hx; subst hx
  rw [mlieBracket_controlField_left hX, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul]

private lemma gohMap_entry_eq_cotangent_mlieBracket [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) {x : M} (hx : z.proj = x)
    (i j : Fin d) :
    gohMap X z w i j =
      z.2 (VectorField.mlieBracket I (controlField X w) (VectorField.mlieBracket I (X i) (X j))
        x) := by
  rcases z with ⟨p, φ⟩; dsimp only at hx; subst hx
  rw [gohMap_apply, ← bracketTrilinear_jacobi hX ⟨p, φ⟩ w]
  simp only [show controlField X (EuclideanSpace.single i (1 : ℝ)) = X i from
    funext (controlField_single X i),
    show controlField X (EuclideanSpace.single j (1 : ℝ)) = X j from
      funext (controlField_single X j)]

private lemma integral_ball_Icc_eq_zero {g : ℝ → ℝ} (hg_int : IntegrableOn g (Icc (0 : ℝ) 1))
    (hg_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∫ τ in (0 : ℝ)..s, g τ = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    ∫ τ in Metric.ball t r, g τ ∂(volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  let s₁ := max (0 : ℝ) (t - r); let s₂ := min (1 : ℝ) (t + r)
  have hs₁ : s₁ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩
  have hs₂ : s₂ ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
  have hs₁₂ : s₁ ≤ s₂ := max_le (le_min zero_le_one (by linarith [ht.1, hr]))
    (le_min (by linarith [ht.2, hr]) (by linarith [hr]))
  have hae : (Icc (0 : ℝ) 1 ∩ Metric.ball t r : Set ℝ) =ᵐ[volume] Ioc s₁ s₂ := by
    have hIoo : Ioo s₁ s₂ ⊆ Icc (0 : ℝ) 1 ∩ Metric.ball t r := fun τ hτ ↦ by
      simp only [s₁, s₂, mem_Ioo, max_lt_iff, lt_min_iff] at hτ
      exact ⟨⟨hτ.1.1.le, hτ.2.1.le⟩, Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    have hsub : Icc (0 : ℝ) 1 ∩ Metric.ball t r ⊆ Icc s₁ s₂ := fun τ hτ ↦ by
      rw [mem_inter_iff, Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
      exact ⟨max_le hτ.1.1 (by linarith [hτ.2.1]), le_min hτ.1.2 (by linarith [hτ.2.2])⟩
    filter_upwards [Ioo_ae_eq_Icc, Ioo_ae_eq_Ioc] with τ h1 h2
    exact ⟨fun h ↦ h2.mp (h1.mpr (hsub h)), fun h ↦ hIoo (h2.mpr h)⟩
  rw [Measure.restrict_restrict measurableSet_ball, inter_comm,
    Measure.restrict_congr_set hae, ← intervalIntegral.integral_of_le hs₁₂]
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hs₁.1).mpr
    (hg_int.mono_set (Icc_subset_Icc_right hs₁.2))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hs₁₂).mpr
    (hg_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2))
  linarith [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    hg_zero s₁ hs₁, hg_zero s₂ hs₂]

section DifferentiatedGohComplete

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- **Differentiated Goh condition at Lebesgue points**:
at every Lebesgue point `t` of `u`, `gohMap X (lam t) (u t) = 0`. -/
theorem gohMap_eq_zero_of_isLebesguePointOn {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {t : ℝ} (ht : IsLebesguePointOn u t) :
    gohMap X (lam t) (u t) = 0 := by
  rw [isAdjointLift_def] at hlam; rw [satisfiesGoh_iff] at hgoh; rw [isLebesguePointOn_iff] at ht
  rcases hlam with ⟨_, hu_lp, hlam_proj, hlam_cont, hlam_int⟩
  have hu_int : IntegrableOn u (Icc (0 : ℝ) 1) volume := hu_lp.integrable (by norm_num)
  ext i j; rw [Matrix.zero_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Fin.elim0 i
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let Y : (x : M) → TangentSpace I x := VectorField.mlieBracket I (X i) (X j)
  have hY : ContMDiff I I.tangent ∞ (T% Y) := VectorField.contMDiff_mlieBracket (hX i) (hX j)
  let a : Fin d → ℝ → ℝ := fun k τ ↦ (lam τ).2 (VectorField.mlieBracket I (X k) Y (q τ))
  have ha_cont : ∀ k : Fin d, ContinuousOn (a k) (Icc (0 : ℝ) 1) := fun k ↦
    ((continuous_cotangent_apply_vf
      (VectorField.contMDiff_mlieBracket (hX k) hY).continuous).comp_continuousOn
        hlam_cont).congr fun τ hτ ↦ by dsimp only [a, Function.comp_apply]; rw [hlam_proj τ hτ]
  let g : ℝ → ℝ := fun τ ↦ (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) Y (q τ))
  have hg_eq : ∀ τ ∈ Icc (0 : ℝ) 1, g τ = ∑ k : Fin d, u τ k * a k τ := fun τ hτ ↦
    cotangent_mlieBracket_controlField hX (lam τ) (u τ) Y (hlam_proj τ hτ)
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) := by
    have hterm : ∀ k : Fin d, IntegrableOn (fun τ ↦ u τ k * a k τ) (Icc (0 : ℝ) 1) := fun k ↦ by
      obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha_cont k)
      have hmul : Integrable (fun τ ↦ a k τ * u τ k) (volume.restrict (Icc (0 : ℝ) 1)) :=
        ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hu_int).bdd_mul
          ((ha_cont k).aestronglyMeasurable measurableSet_Icc) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hMk τ hτ)
      exact hmul.congr (Eventually.of_forall fun τ ↦ mul_comm _ _)
    refine (integrable_finsetSum Finset.univ fun k _ ↦ hterm k).congr ?_
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun τ hτ ↦ (hg_eq τ hτ).symm)
  have hg_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∫ τ in (0 : ℝ)..s, g τ = 0 := fun s hs ↦ by
    have h1 := hlam_int Y hY s hs
    rw [hgoh s hs i j, hgoh 0 ⟨le_rfl, zero_le_one⟩ i j, zero_add] at h1; exact h1.symm
  let μs : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  choose Mk hMk using fun k ↦ isCompact_Icc.exists_bound_of_continuousOn (ha_cont k)
  let M_a : ℝ := ∑ k : Fin d, max (Mk k) 0
  have hMa : ∀ k : Fin d, ∀ τ ∈ Icc (0 : ℝ) 1, |a k τ| ≤ M_a := fun k τ hτ ↦
    (hMk k τ hτ).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun j _ ↦ le_max_right (Mk j) 0) (Finset.mem_univ k)))
  let C_u : ℝ := ∑ k : Fin d, |u t k|
  have hgt_lt : ∀ ε > 0, |g t| < ε := fun ε hε ↦ by
    have hδ_k : ∀ k : Fin d, ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, dist τ t < δ →
        |a k τ - a k t| ≤ ε / (3 * (C_u + 1)) := fun k ↦ by
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (ha_cont k t ht.1)
        (ε / (3 * (C_u + 1))) (by positivity)
      exact ⟨δ, hδ, fun τ hτ hdist ↦ (hb hτ hdist).le⟩
    choose δk hδk_pos hδk_le using hδ_k
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δk
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hδk_pos k
    have hδ₀_le : ∀ k, δ₀ ≤ δk k := fun k ↦ Finset.inf'_le δk (Finset.mem_univ k)
    obtain ⟨r₁, hr₁, hr₁_lt⟩ := Metric.mem_nhdsWithin_iff.mp
      (ht.2 (Metric.ball_mem_nhds 0 (show 0 < ε / (3 * ((d : ℝ) * M_a + 1)) by positivity)))
    let r : ℝ := min (δ₀ / 2) (r₁ / 2)
    have hr : 0 < r := lt_min (half_pos hδ₀_pos) (half_pos hr₁)
    have hr_u : ⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂μs < ε / (3 * ((d : ℝ) * M_a + 1)) := by
      have hd_r : dist r 0 < r₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact (min_le_right (δ₀ / 2) (r₁ / 2)).trans_lt (half_lt_self hr₁)
      have hball := hr₁_lt ⟨Metric.mem_ball.mpr hd_r, hr⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _)] at hball
      exact hball
    have hr0 : μs (Metric.ball t r) ≠ 0 := (measure_restrict_Icc_ball_pos' ht.1 hr).ne'
    have hr_top : μs (Metric.ball t r) ≠ ⊤ := (measure_restrict_Icc_ball_lt_top' t r).ne
    have havg0 : ⨍ τ in Metric.ball t r, g τ ∂μs = 0 := by
      rw [setAverage_eq, integral_ball_Icc_eq_zero hg_int hg_zero ht.1 hr, smul_zero]
    have hint_g : IntegrableOn g (Metric.ball t r) μs :=
      hg_int.integrable.mono_measure Measure.restrict_le_self
    have hint_u : Integrable (fun τ ↦ ‖u τ - u t‖) (μs.restrict (Metric.ball t r)) :=
      ((hu_int.integrable.mono_measure Measure.restrict_le_self).sub
        (integrableOn_const hr_top)).norm
    have h1 : ⨍ τ in Metric.ball t r, (g t - g τ) ∂μs = g t := by
      rw [show (fun τ ↦ g t - g τ) = (fun _ ↦ g t) - g from rfl,
        average_sub (integrableOn_const hr_top) hint_g, setAverage_const hr0 hr_top (g t),
        havg0, sub_zero]
    have hle_avg : |g t| ≤ ⨍ τ in Metric.ball t r, |g τ - g t| ∂μs := by
      calc |g t|
        _ = |⨍ τ in Metric.ball t r, (g t - g τ) ∂μs| := by rw [h1]
        _ = |(μs.real (Metric.ball t r))⁻¹ * ∫ τ in Metric.ball t r, (g t - g τ) ∂μs| := by
          rw [setAverage_eq, smul_eq_mul]
        _ = (μs.real (Metric.ball t r))⁻¹ * |∫ τ in Metric.ball t r, (g t - g τ) ∂μs| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
        _ ≤ (μs.real (Metric.ball t r))⁻¹ * ∫ τ in Metric.ball t r, |g τ - g t| ∂μs := by
          refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans_eq ?_)
            (inv_nonneg.mpr measureReal_nonneg)
          exact integral_congr_ae (Eventually.of_forall fun τ ↦ abs_sub_comm (g t) (g τ))
        _ = ⨍ τ in Metric.ball t r, |g τ - g t| ∂μs := by rw [setAverage_eq, smul_eq_mul]
    let K_u : ℝ := (d : ℝ) * M_a + 1
    let C_0 : ℝ := C_u * (ε / (3 * (C_u + 1)))
    have hmono : ⨍ τ in Metric.ball t r, |g τ - g t| ∂μs ≤
        ⨍ τ in Metric.ball t r, K_u * ‖u τ - u t‖ + C_0 ∂μs := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left (integral_mono_ae
        ((hint_g.sub (integrableOn_const hr_top)).abs)
        ((hint_u.const_mul K_u).add (integrableOn_const hr_top)) ?_)
        (inv_nonneg.mpr measureReal_nonneg)
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)] with τ hτb hτ
      have hdist : ∀ k, dist τ t < δk k := fun k ↦
        (Metric.mem_ball.mp hτb).trans_le ((min_le_left _ _).trans
          ((half_le_self hδ₀_pos.le).trans (hδ₀_le k)))
      rw [hg_eq τ hτ, hg_eq t ht.1, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k : Fin d, |u τ k * a k τ - u t k * a k t| ≤
          M_a * ‖u τ - u t‖ + |u t k| * (ε / (3 * (C_u + 1))) := fun k ↦ by
        rw [show u τ k * a k τ - u t k * a k t =
            (u τ k - u t k) * a k τ + u t k * (a k τ - a k t) by ring]
        have huk : |u τ k - u t k| ≤ ‖u τ - u t‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u τ - u t) k
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        exact add_le_add ((mul_le_mul huk (hMa k τ hτ) (abs_nonneg _) (norm_nonneg _)).trans_eq
          (mul_comm _ _)) (mul_le_mul_of_nonneg_left (hδk_le k τ hτ (hdist k)) (abs_nonneg _))
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
      have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
      nlinarith [norm_nonneg (u τ - u t)]
    have hrhs : ⨍ τ in Metric.ball t r, K_u * ‖u τ - u t‖ + C_0 ∂μs =
        K_u * (⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂μs) + C_0 := by
      have hfn : (fun τ ↦ K_u * ‖u τ - u t‖ + C_0) =
          (fun τ ↦ K_u * ‖u τ - u t‖) + (fun _ ↦ C_0) := rfl
      rw [hfn, average_add (hint_u.const_mul K_u) (integrableOn_const hr_top),
        average_const_mul, setAverage_const hr0 hr_top C_0]
    have hMa_nn : 0 ≤ M_a := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
    have hK_pos : 0 < K_u := by dsimp only [K_u]; positivity
    have hK_lt : K_u * (⨍ τ in Metric.ball t r, ‖u τ - u t‖ ∂μs) < ε / 3 := by
      refine (mul_lt_mul_of_pos_left hr_u hK_pos).trans_eq ?_
      dsimp only [K_u] at hK_pos ⊢; field_simp [hK_pos.ne']
    have hC_lt : C_0 < ε / 3 := by
      have hCu_nn : 0 ≤ C_u := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      have hdiv : C_u / (C_u + 1) < 1 := (div_lt_one (by linarith)).mpr (lt_add_one C_u)
      calc C_0 = (C_u / (C_u + 1)) * (ε / 3) := by dsimp only [C_0]; field_simp
        _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right hdiv (by positivity)
        _ = ε / 3 := one_mul _
    linarith [hle_avg.trans (hmono.trans_eq hrhs)]
  have hgt0 : g t = 0 := abs_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ (zero_add ε).symm ▸ (hgt_lt ε hε).le) (abs_nonneg _))
  exact (gohMap_entry_eq_cotangent_mlieBracket hX (lam t) (u t) (hlam_proj t ht.1) i j).trans hgt0

/-- Full-measure essential point set on `[0, 1]`. -/
theorem ae_mem_essentialPointSet {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ essentialPointSet X u lam c := by
  have hu_lp : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [isAdjointLift_def] at hlam; exact hlam.2.1
  rw [satisfiesStrongLegendre_def] at hLeg
  filter_upwards [ae_isLebesguePointOn_of_memLp hu_lp] with t ht
  rw [essentialPointSet_def, mem_ofPred_eq]
  exact ⟨ht, norm_eq_one_of_isLebesguePointOn hu_lp.aestronglyMeasurable hu ht,
    gohMap_eq_zero_of_isLebesguePointOn hX hlam hgoh ht, hLeg.2 t ht⟩

/-- Density of `essentialPointSet` in `[0, 1]`. -/
theorem dense_essentialPointSet {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    Icc (0 : ℝ) 1 ⊆ closure (essentialPointSet X u lam c) := by
  intro t ht; rw [Metric.mem_closure_iff]; intro r hr
  have hpos := measure_restrict_Icc_ball_pos' ht hr
  have hae := ae_mem_essentialPointSet hX hu hlam hgoh hLeg
  by_contra hnot; push Not at hnot
  exact hpos.ne' (measure_mono_null (t := {τ | τ ∉ essentialPointSet X u lam c})
    (fun τ hτ hmem ↦ (hnot τ hmem).not_gt (by rw [dist_comm]; exact Metric.mem_ball.mp hτ))
    (ae_iff.mp hae))

end DifferentiatedGohComplete

end DifferentiatedGoh

/-! ### 2. Compactness & properties of essential graph -/

section EssentialGraph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma bracketTrilinear_eq_sum [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z : TauCeti.CotangentBundle I M) (a b c : EuclideanSpace ℝ (Fin d)) :
    bracketTrilinear X z a b c = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, a i * b j * c k *
      z.2 (VectorField.mlieBracket I (VectorField.mlieBracket I (X i) (X j)) (X k) z.proj) := by
  have hdec : ∀ v : EuclideanSpace ℝ (Fin d),
      v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := fun v ↦ by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hdec a, hdec b, hdec c]
  rw [bracketTrilinear_sum_left hX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bracketTrilinear_smul_left hX, bracketTrilinear_sum_mid hX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bracketTrilinear_smul_mid hX, bracketTrilinear_sum_right hX, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bracketTrilinear_smul_right hX, bracketTrilinear_def,
    show controlField X (EuclideanSpace.single i 1) = X i from funext (controlField_single X i),
    show controlField X (EuclideanSpace.single j 1) = X j from funext (controlField_single X j),
    show controlField X (EuclideanSpace.single k 1) = X k from funext (controlField_single X k)]
  ring

private lemma continuous_bracketTrilinear [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) :
    Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        bracketTrilinear X p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        bracketTrilinear X p.1 p.2.1 p.2.2.1 p.2.2.2) = fun p ↦
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, p.2.1 i * p.2.2.1 j * p.2.2.2 k *
        p.1.2 (VectorField.mlieBracket I (VectorField.mlieBracket I (X i) (X j))
          (X k) p.1.proj) from funext fun p ↦ bracketTrilinear_eq_sum hX _ _ _ _]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ ?_
  have hsnd : Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2) := continuous_snd
  have hc1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
    (continuous_fst.comp hsnd)
  have hc2 := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
    (continuous_fst.comp (continuous_snd.comp hsnd))
  have hc3 := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
    (continuous_snd.comp (continuous_snd.comp hsnd))
  have hZ : Continuous (T% (VectorField.mlieBracket I
      (VectorField.mlieBracket I (X i) (X j)) (X k))) :=
    (VectorField.contMDiff_mlieBracket
      (VectorField.contMDiff_mlieBracket (hX i) (hX j)) (hX k)).continuous
  have hc4 : Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1.2 (VectorField.mlieBracket I (VectorField.mlieBracket I (X i) (X j))
          (X k) p.1.proj)) :=
    (continuous_cotangent_apply_vf hZ).comp continuous_fst
  exact ((hc1.mul hc2).mul hc3).mul hc4

private lemma continuous_gohMap [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) :
    Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      gohMap X p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have h1 := (continuous_bracketTrilinear hX).comp (continuous_fst.prodMk (continuous_snd.prodMk
    ((continuous_const (y := EuclideanSpace.single i (1 : ℝ))).prodMk
      (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))))
  have h2 := (continuous_bracketTrilinear hX).comp (continuous_fst.prodMk (continuous_snd.prodMk
    ((continuous_const (y := EuclideanSpace.single j (1 : ℝ))).prodMk
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))))
  rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      gohMap X p.1 p.2 i j) = fun p ↦
        bracketTrilinear X p.1 p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          bracketTrilinear X p.1 p.2 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) from
    funext fun p ↦ gohMap_apply X p.1 p.2 i j]
  exact h1.sub h2

/-- The closed essential graph `G = closure G₀` is compact. -/
theorem isCompact_essentialGraph [T2Space M] [IsManifold I 1 M] {d : ℕ}
    (X : Fin d → (x : M) → TangentSpace I x) (u : ℝ → EuclideanSpace ℝ (Fin d))
    {lam : ℝ → TauCeti.CotangentBundle I M} (hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1))
    (c : ℝ) :
    IsCompact (essentialGraph X u lam c) := by
  have : T2Space (TauCeti.CotangentBundle I M) := t2Space_cotangentBundle
  let K : Set (TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)) :=
    (lam '' Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hlam_cont).prod (isCompact_sphere 0 1)
  have hsub : essentialGraph₀ X u lam c ⊆ K := by
    rw [essentialGraph₀_def]; rintro _ ⟨t, ht, rfl⟩
    rw [essentialPointSet_def, mem_ofPred_eq, isLebesguePointOn_iff] at ht
    exact ⟨⟨t, ht.1.1, rfl⟩, by simpa [Metric.mem_sphere, dist_zero_right] using ht.2.1⟩
  rw [essentialGraph_def]
  exact hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr hsub)

/-- Every point `(z_*, w_*)` of the essential graph satisfies `|w_*| = 1`, `B(z_*) w_* = 0`, and
`R(z_*, w_*) w_* = 0`. -/
theorem mem_essentialGraph_properties [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}
    {ζ : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ essentialGraph X u lam c) :
    ‖ζ.2‖ = 1 ∧ gohMap X ζ.1 ζ.2 = 0 ∧ (legendreMatrix X ζ.1 ζ.2) *ᵥ ζ.2.ofLp = 0 := by
  rw [essentialGraph_def] at hζ
  have hnorm : ‖ζ.2‖ = 1 :=
    (isClosed_eq continuous_snd.norm continuous_const).closure_subset_iff.mpr
      (by rw [essentialGraph₀_def]; rintro _ ⟨t, ht, rfl⟩
          rw [essentialPointSet_def, mem_ofPred_eq, isLebesguePointOn_iff] at ht
          exact ht.2.1) hζ
  have hgoh : gohMap X ζ.1 ζ.2 = 0 :=
    (isClosed_eq (continuous_gohMap hX) continuous_const).closure_subset_iff.mpr
      (by rw [essentialGraph₀_def]; rintro _ ⟨t, ht, rfl⟩
          rw [essentialPointSet_def, mem_ofPred_eq, isLebesguePointOn_iff] at ht
          exact ht.2.2.1) hζ
  have hR : (legendreMatrix X ζ.1 ζ.2) *ᵥ ζ.2.ofLp = 0 := by
    rw [← isSymm_legendreMatrix_of_gohMap_eq_zero hgoh]
    exact legendreMatrix_transpose_mulVec_self hX ζ.1 ζ.2
  exact ⟨hnorm, hgoh, hR⟩

end EssentialGraph

/-! ### 3. Uniform coercivity & bordered invertibility -/

section UniformBorderedInvertibility

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma continuous_legendreMatrix [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) :
    Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      legendreMatrix X p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      legendreMatrix X p.1 p.2 i j) = fun p ↦ bracketTrilinear X p.1 p.2
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
    funext fun p ↦ legendreMatrix_apply X p.1 p.2 i j
  rw [heq]
  exact (continuous_bracketTrilinear hX).comp (continuous_fst.prodMk (continuous_snd.prodMk
    ((continuous_const (y := EuclideanSpace.single i (1 : ℝ))).prodMk
      (continuous_const (y := EuclideanSpace.single j (1 : ℝ))))))

private lemma continuous_borderedProdMap [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i))) :
    Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      borderedProdMap X p.1 p.2) := by
  let toCLM : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin d ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
        map_add' := fun A B ↦ by ext x i; simp
        map_smul' := fun r A ↦ by ext x i; simp }
  have hmat : Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      borderedMatrix X p.1 p.2) := by
    refine continuous_matrix fun a b ↦ ?_
    rcases a with i | _ <;> rcases b with j | _
    · rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
          borderedMatrix X p.1 p.2 (Sum.inl i) (Sum.inl j)) =
          fun p ↦ legendreMatrix X p.1 p.2 i j from
        funext fun p ↦ borderedMatrix_inl_inl X p.1 p.2 i j]
      exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_legendreMatrix hX))
    · rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
          borderedMatrix X p.1 p.2 (Sum.inl i) (Sum.inr _)) =
          fun p ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) p.2 from
        funext fun p ↦ borderedMatrix_inl_inr X p.1 p.2 i _]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
        continuous_snd
    · rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
          borderedMatrix X p.1 p.2 (Sum.inr _) (Sum.inl j)) =
          fun p ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) p.2 from
        funext fun p ↦ borderedMatrix_inr_inl X p.1 p.2 _ j]
      exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
        continuous_snd
    · rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
          borderedMatrix X p.1 p.2 (Sum.inr _) (Sum.inr _)) = fun _ ↦ (0 : ℝ) from
        funext fun p ↦ borderedMatrix_inr_inr X p.1 p.2 _ _]
      exact continuous_const
  have hclm : Continuous (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      borderedCLM X p.1 p.2) := by
    rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
        borderedCLM X p.1 p.2) = fun p ↦ toCLM (borderedMatrix X p.1 p.2) from
      funext fun p ↦ by rw [borderedCLM_def]; rfl]
    exact toCLM.continuous.comp hmat
  rw [show (fun p : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      borderedProdMap X p.1 p.2) = fun p ↦
      (sumFinOneEquivProd d : EuclideanSpace ℝ (Fin d ⊕ Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin d) × ℝ) ∘L
        (borderedCLM X p.1 p.2 ∘L
          ((sumFinOneEquivProd d).symm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] _)) from
      funext fun p ↦ borderedProdMap_def X p.1 p.2]
  exact continuous_const.clm_comp (hclm.clm_comp continuous_const)

/-- Strong Legendre coercivity passes to the closed essential graph. -/
theorem legendreFormAt_ge_of_mem_essentialGraph [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}
    {ζ : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ essentialGraph X u lam c)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ⟪y, ζ.2⟫_ℝ = 0) :
    c * ‖y‖ ^ 2 ≤ legendreFormAt X ζ.1 ζ.2 y := by
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ y - ⟪y, w⟫_ℝ • w
  let lhs : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ c * ‖proj p.2‖ ^ 2
  let rhs : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ legendreFormAt X p.1 p.2 (proj p.2)
  have hproj_cont : Continuous proj := by
    dsimp only [proj]; fun_prop
  have hlhs_cont : Continuous lhs :=
    continuous_const.mul ((hproj_cont.comp continuous_snd).norm.pow 2)
  have hrhs_eq : rhs = fun p ↦ bracketTrilinear X p.1 p.2 (proj p.2) (proj p.2) :=
    funext fun p ↦ legendreFormAt_def X p.1 p.2 (proj p.2)
  have hrhs_cont : Continuous rhs := by
    rw [hrhs_eq]
    exact (continuous_bracketTrilinear hX).comp
      (continuous_fst.prodMk (continuous_snd.prodMk
        ((hproj_cont.comp continuous_snd).prodMk (hproj_cont.comp continuous_snd))))
  rw [essentialGraph_def, mem_closure_iff_nhdsWithin_neBot] at hζ
  have : NeBot (𝓝[essentialGraph₀ X u lam c] ζ) := hζ
  have hle : lhs ≤ᶠ[𝓝[essentialGraph₀ X u lam c] ζ] rhs := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [essentialGraph₀_def] at hp
    rcases hp with ⟨t, ht, rfl⟩; rw [essentialPointSet_def, mem_ofPred_eq] at ht
    have hperp : ⟪proj (u t), u t⟫_ℝ = 0 := by
      simp only [proj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ht.2.1]
      ring
    exact ht.2.2.2 (proj (u t)) hperp
  have hlim := le_of_tendsto_of_tendsto
    (hlhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hle
  have hprojζ : proj ζ.2 = y := by simp [proj, hy]
  simpa only [lhs, rhs, hprojζ] using hlim

/-- On the essential graph, `ker B(z_*) = span{w_*}`. -/
theorem gohMap_eq_zero_iff_span_of_mem_essentialGraph [CompleteSpace E] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    {c : ℝ} (hc : 0 < c) {ζ : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ essentialGraph X u lam c) (a : EuclideanSpace ℝ (Fin d)) :
    gohMap X ζ.1 a = 0 ↔ a ∈ Submodule.span ℝ ({ζ.2} : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hnorm, hgoh, -⟩ := mem_essentialGraph_properties hX hζ
  rw [gohMap_eq_zero_iff_span hX hnorm hgoh hc
    (fun y hy ↦ legendreFormAt_ge_of_mem_essentialGraph hX hζ hy) a, Submodule.mem_span_singleton]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- On the essential graph, `borderedMatrix X ζ.1 ζ.2` is a unit. -/
theorem isUnit_borderedMatrix_of_mem_essentialGraph [CompleteSpace E] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    {c : ℝ} (hc : 0 < c) {ζ : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ essentialGraph X u lam c) :
    IsUnit (borderedMatrix X ζ.1 ζ.2) :=
  let ⟨hnorm, hgoh, _⟩ := mem_essentialGraph_properties hX hζ
  isUnit_borderedMatrix hX hnorm hgoh hc
    fun _ hy ↦ legendreFormAt_ge_of_mem_essentialGraph hX hζ hy

/-- On the essential graph, `borderedProdMap X ζ.1 ζ.2` is invertible. -/
theorem isInvertible_borderedProdMap_of_mem_essentialGraph [CompleteSpace E] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    {c : ℝ} (hc : 0 < c) {ζ : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ essentialGraph X u lam c) :
    (borderedProdMap X ζ.1 ζ.2).IsInvertible :=
  let ⟨hnorm, hgoh, _⟩ := mem_essentialGraph_properties hX hζ
  isInvertible_borderedProdMap hX hnorm hgoh hc
    fun _ hy ↦ legendreFormAt_ge_of_mem_essentialGraph hX hζ hy

/-- Uniform operator-norm bound for the inverse bordered operator along the compact essential
graph. -/
theorem exists_uniform_bordered_inv_bound [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1)) {c : ℝ} (hc : 0 < c) :
    ∃ M_inv > 0, ∀ ζ (hζ : ζ ∈ essentialGraph X u lam c),
      ‖(borderedProdEquiv
        (isUnit_borderedMatrix_of_mem_essentialGraph hX hc hζ)).symm.toContinuousLinearMap‖ ≤
        M_inv := by
  let G := essentialGraph X u lam c
  have hloc : ∀ ζ ∈ G, ∃ U : Set (TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ ζ ∈ U ∧ ∃ Mζ ≥ 0, ∀ η ∈ U, ‖(borderedProdMap X η.1 η.2).inverse‖ ≤ Mζ := by
    intro ζ hζ
    have hinvζ := isInvertible_borderedProdMap_of_mem_essentialGraph hX hc hζ
    let Mζ : ℝ := 2 * (‖(borderedProdMap X ζ.1 ζ.2).inverse‖ + 1)
    have hMζ_pos : 0 < ‖(borderedProdMap X ζ.1 ζ.2).inverse‖ + 1 := by positivity
    let U := (fun η : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d) ↦
      borderedProdMap X η.1 η.2) ⁻¹' Metric.ball (borderedProdMap X ζ.1 ζ.2) (Mζ⁻¹)
    refine ⟨U, Metric.isOpen_ball.preimage (continuous_borderedProdMap hX),
      Metric.mem_ball_self (by positivity), Mζ, by positivity, fun η hη ↦ ?_⟩
    have hlt : ‖borderedProdMap X η.1 η.2 - borderedProdMap X ζ.1 ζ.2‖ < Mζ⁻¹ := by
      simpa only [U, mem_preimage, Metric.mem_ball, dist_eq_norm] using hη
    have hmul : (‖(borderedProdMap X ζ.1 ζ.2).inverse‖ + 1) *
        ‖borderedProdMap X η.1 η.2 - borderedProdMap X ζ.1 ζ.2‖ < 1 / 2 :=
      (mul_lt_mul_of_pos_left hlt hMζ_pos).trans_eq (by dsimp [Mζ]; field_simp [hMζ_pos.ne'])
    have hle := hinvζ.norm_inverse_le_of_mul_norm_sub_lt (le_add_of_nonneg_right zero_le_one)
      (hmul.trans (by norm_num))
    have hden : 1 / 2 ≤ 1 - (‖(borderedProdMap X ζ.1 ζ.2).inverse‖ + 1) *
        ‖borderedProdMap X η.1 η.2 - borderedProdMap X ζ.1 ζ.2‖ := by linarith
    refine hle.trans (div_le_of_le_mul₀ (by linarith) (by positivity) ?_)
    have hM_half : Mζ * (1 / 2) = ‖(borderedProdMap X ζ.1 ζ.2).inverse‖ + 1 := by dsimp [Mζ]; ring
    linarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ Mζ by positivity)]
  choose U hUo hζU Mζ hMζ hU_bnd using fun ζ : G ↦ hloc ζ.1 ζ.2
  obtain ⟨s, hs⟩ := (isCompact_essentialGraph X u hlam_cont c).elim_finite_subcover U hUo
    fun ζ hζ ↦ mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hζU _⟩
  refine ⟨max (∑ ζ ∈ s, Mζ ζ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ζ hζ ↦ ?_⟩
  obtain ⟨ξ, hξs, hζξ⟩ := mem_iUnion₂.mp (hs hζ)
  have hinv_eq : (borderedProdEquiv
      (isUnit_borderedMatrix_of_mem_essentialGraph hX hc hζ)).symm.toContinuousLinearMap =
      (borderedProdMap X ζ.1 ζ.2).inverse := by
    let e := borderedProdEquiv (isUnit_borderedMatrix_of_mem_essentialGraph hX hc hζ)
    have hinvζ := isInvertible_borderedProdMap_of_mem_essentialGraph hX hc hζ
    refine ContinuousLinearMap.ext fun p ↦ e.injective ?_
    have h2 : e ((borderedProdMap X ζ.1 ζ.2).inverse p) = p := by
      change e.toContinuousLinearMap ((borderedProdMap X ζ.1 ζ.2).inverse p) = p
      rw [borderedProdEquiv_toContinuousLinearMap, hinvζ.self_apply_inverse]
    exact (e.apply_symm_apply p).trans h2.symm
  rw [hinv_eq]
  exact (hU_bnd ξ ζ hζξ).trans ((Finset.single_le_sum (fun a _ ↦ hMζ a) hξs).trans
    (le_max_left _ _))

end UniformBorderedInvertibility

/-! ### 4. Unique continuous representative -/

section ContinuousRepresentative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Fiber uniqueness on the closed essential graph. -/
theorem eq_of_mem_essentialGraph [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    {c : ℝ} (hc : 0 < c) {z : TauCeti.CotangentBundle I M} {w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : (z, w₁) ∈ essentialGraph X u lam c) (h₂ : (z, w₂) ∈ essentialGraph X u lam c) :
    w₁ = w₂ := by
  obtain ⟨hw₁, hgoh₁, -⟩ := mem_essentialGraph_properties hX h₁
  obtain ⟨hw₂, hgoh₂, -⟩ := mem_essentialGraph_properties hX h₂
  refine (unique_unit_gohMap_of_pos hd hX hw₁ hgoh₁ hc
    (fun y hy ↦ legendreFormAt_ge_of_mem_essentialGraph hX h₁ hy) hw₂ hgoh₂ ?_).symm
  exact fun y hy0 hy_perp ↦ (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hy0))).trans_le
    (legendreFormAt_ge_of_mem_essentialGraph hX h₂ hy_perp)

/-- At every time `t_* ∈ [0, 1]`, there exists a unique unit vector `w_*` such that
`(lam t_*, w_*) ∈ essentialGraph X u lam c`. -/
theorem existsUnique_mem_essentialGraph_at [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃! w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ (lam t, w) ∈ essentialGraph X u lam c := by
  have : T2Space (TauCeti.CotangentBundle I M) := t2Space_cotangentBundle
  have hc : 0 < c := by rw [satisfiesStrongLegendre_def] at hLeg; exact hLeg.1
  have hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1) := by
    rw [isAdjointLift_def] at hlam; exact hlam.2.2.2.1
  have hcl : t ∈ closure (essentialPointSet X u lam c) :=
    dense_essentialPointSet hX hu hlam hgoh hLeg ht
  rw [mem_closure_iff_nhdsWithin_neBot] at hcl
  have : NeBot (𝓝[essentialPointSet X u lam c] t) := hcl
  have hmem : ∀ᶠ τ in 𝓝[essentialPointSet X u lam c] t,
      (lam τ, u τ) ∈ essentialGraph X u lam c := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [essentialGraph_def, essentialGraph₀_def]; exact subset_closure ⟨τ, hτ, rfl⟩
  obtain ⟨ζ, _, hζ_cl⟩ := (isCompact_essentialGraph X u hlam_cont c).exists_mapClusterPt
    (Filter.tendsto_principal.mpr hmem)
  have hsub_Icc : essentialPointSet X u lam c ⊆ Icc (0 : ℝ) 1 := fun τ hτ ↦ by
    rw [essentialPointSet_def, mem_ofPred_eq, isLebesguePointOn_iff] at hτ; exact hτ.1.1
  have hlam_tend : Tendsto lam (𝓝[essentialPointSet X u lam c] t) (𝓝 (lam t)) :=
    (hlam_cont t ht).tendsto.mono_left (nhdsWithin_mono t hsub_Icc)
  have hfst_cl : ClusterPt ζ.1 (Filter.map lam (𝓝[essentialPointSet X u lam c] t)) := by
    simpa only [Filter.map_map, Function.comp_def] using
      hζ_cl.map continuous_fst.continuousAt tendsto_map
  have hζ_fst : ζ.1 = lam t := by
    have : NeBot (𝓝 ζ.1 ⊓ Filter.map lam (𝓝[essentialPointSet X u lam c] t)) := hfst_cl.neBot
    exact tendsto_nhds_unique (tendsto_id.mono_left inf_le_left)
      (tendsto_id.mono_left (inf_le_right.trans hlam_tend))
  have hζ_mem : (lam t, ζ.2) ∈ essentialGraph X u lam c := by rwa [← hζ_fst]
  refine ⟨ζ.2, ⟨(mem_essentialGraph_properties hX hζ_mem).1, hζ_mem⟩,
    fun w ⟨_, hw⟩ ↦ eq_of_mem_essentialGraph hd hX hc hw hζ_mem⟩

/-- Continuous representative `\bar u : ℝ → EuclideanSpace ℝ (Fin d)` along the extremal, clamped
outside `[0, 1]` via `Set.projIcc`. -/
def continuousControl [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ)
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if h : ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧
        (lam (Set.projIcc (0 : ℝ) 1 zero_le_one t), w) ∈ essentialGraph X u lam c
      then Classical.choose h else e1Vec d

lemma continuousControl_def [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c : ℝ) :
    continuousControl X u lam c = fun t ↦ by
      classical
      exact if h : ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧
          (lam (Set.projIcc (0 : ℝ) 1 zero_le_one t), w) ∈ essentialGraph X u lam c
        then Classical.choose h else e1Vec d := by rfl

private lemma continuousControl_projIcc [IsManifold I 1 M] {d : ℕ}
    (X : Fin d → (x : M) → TangentSpace I x)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ → TauCeti.CotangentBundle I M) (c t : ℝ) :
    continuousControl X u lam c (Set.projIcc (0 : ℝ) 1 zero_le_one t) =
      continuousControl X u lam c t := by
  rw [continuousControl_def]
  have hmem : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  dsimp only; rw [Set.projIcc_of_mem zero_le_one hmem]

/-- For every `t ∈ [0, 1]`, `(lam t, continuousControl X u lam c t) ∈ essentialGraph X u lam c`. -/
theorem continuousControl_mem_essentialGraph [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (lam t, continuousControl X u lam c t) ∈ essentialGraph X u lam c := by
  classical
  have hex := (existsUnique_mem_essentialGraph_at hd hX hu hlam hgoh hLeg ht).exists
  rw [continuousControl_def]; simp only [Set.projIcc_of_mem zero_le_one ht]
  rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2

/-- Global unit-norm property `‖continuousControl X u lam c t‖ = 1` for all `t : ℝ`. -/
theorem norm_continuousControl [IsManifold I 1 M] {d : ℕ} (hd : 2 ≤ d)
    (X : Fin d → (x : M) → TangentSpace I x) (u : ℝ → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → TauCeti.CotangentBundle I M) (c t : ℝ) :
    ‖continuousControl X u lam c t‖ = 1 := by
  classical
  rw [continuousControl_def]; dsimp only
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact norm_e1Vec (by omega)

/-- At every `t ∈ essentialPointSet X u lam c`, `continuousControl X u lam c t = u t`. -/
theorem continuousControl_eq_of_mem_essentialPointSet [CompleteSpace E] [T2Space M]
    [IsManifold I ∞ M] {d : ℕ} (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t : ℝ} (ht : t ∈ essentialPointSet X u lam c) :
    continuousControl X u lam c t = u t := by
  have hc : 0 < c := by rw [satisfiesStrongLegendre_def] at hLeg; exact hLeg.1
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
    rw [essentialPointSet_def, mem_ofPred_eq, isLebesguePointOn_iff] at ht; exact ht.1.1
  have h2 : (lam t, u t) ∈ essentialGraph X u lam c := by
    rw [essentialGraph_def, essentialGraph₀_def]; exact subset_closure ⟨t, ht, rfl⟩
  exact eq_of_mem_essentialGraph hd hX hc
    (continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg ht_Icc) h2

/-- `continuousControl` is a.e. equal to `u` on `[0, 1]`. -/
theorem continuousControl_ae_eq [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] {d : ℕ}
    (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    continuousControl X u lam c =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u := by
  filter_upwards [ae_mem_essentialPointSet hX hu hlam hgoh hLeg] with t ht
  exact continuousControl_eq_of_mem_essentialPointSet hd hX hu hlam hgoh hLeg ht

/-- Continuity of `continuousControl` on `[0, 1]`. -/
theorem continuousOn_continuousControl [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] {d : ℕ}
    (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    ContinuousOn (continuousControl X u lam c) (Icc (0 : ℝ) 1) := by
  have : T2Space (TauCeti.CotangentBundle I M) := t2Space_cotangentBundle
  have hc : 0 < c := by rw [satisfiesStrongLegendre_def] at hLeg; exact hLeg.1
  have hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1) := by
    rw [isAdjointLift_def] at hlam; exact hlam.2.2.2.1
  have hG_cl : IsClosed (essentialGraph X u lam c) := by
    rw [essentialGraph_def]; exact isClosed_closure
  intro t ht
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_nhds_of_unique_mapClusterPt
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ _
    simp only [Metric.mem_sphere, dist_zero_right, norm_continuousControl hd]
  · intro w _ hw_cl
    have : NeBot (𝓝[Icc (0 : ℝ) 1] t) := nhdsWithin_neBot_of_mem ht
    have : NeBot (Filter.comap (continuousControl X u lam c) (𝓝 w) ⊓ 𝓝[Icc (0 : ℝ) 1] t) := by
      rw [← Filter.map_neBot_iff (continuousControl X u lam c), inf_comm, Filter.push_pull,
        inf_comm]
      exact hw_cl.neBot
    have hpair_tend : Tendsto (fun τ ↦ (lam τ, continuousControl X u lam c τ))
        (Filter.comap (continuousControl X u lam c) (𝓝 w) ⊓ 𝓝[Icc (0 : ℝ) 1] t)
        (𝓝 (lam t, w)) :=
      ((hlam_cont t ht).tendsto.mono_left inf_le_right).prodMk_nhds
        (tendsto_iff_comap.mpr inf_le_left)
    have hpair_mem : ∀ᶠ τ in
        Filter.comap (continuousControl X u lam c) (𝓝 w) ⊓ 𝓝[Icc (0 : ℝ) 1] t,
        (lam τ, continuousControl X u lam c τ) ∈ essentialGraph X u lam c := by
      filter_upwards [Filter.mem_inf_of_right self_mem_nhdsWithin] with τ hτ
      exact continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg hτ
    exact eq_of_mem_essentialGraph hd hX hc (hG_cl.mem_of_tendsto hpair_tend hpair_mem)
      (continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg ht)

/-- Global continuity of `continuousControl` on `ℝ`. -/
theorem continuous_continuousControl [CompleteSpace E] [T2Space M] [IsManifold I ∞ M] {d : ℕ}
    (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    Continuous (continuousControl X u lam c) := by
  have heq : continuousControl X u lam c =
      fun t ↦ continuousControl X u lam c (Set.projIcc (0 : ℝ) 1 zero_le_one t) :=
    funext fun t ↦ (continuousControl_projIcc X u lam c t).symm
  rw [heq]
  exact (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_continuousControl hd hX hu hlam hgoh hLeg)).comp continuous_projIcc

/-- Uniqueness of continuous extension of `u|_{essentialPointSet}` to `[0, 1]`. -/
theorem eqOn_continuousControl_of_continuousOn [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (hd : 2 ≤ d) {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv_cont : ContinuousOn v (Icc (0 : ℝ) 1))
    (hv_eq : EqOn v u (essentialPointSet X u lam c)) :
    EqOn v (continuousControl X u lam c) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hcl : t ∈ closure (essentialPointSet X u lam c) :=
    dense_essentialPointSet hX hu hlam hgoh hLeg ht
  rw [mem_closure_iff_nhdsWithin_neBot] at hcl
  have : NeBot (𝓝[essentialPointSet X u lam c] t) := hcl
  have hsub : essentialPointSet X u lam c ⊆ Icc (0 : ℝ) 1 := fun τ hτ ↦ by
    rw [essentialPointSet_def, mem_ofPred_eq, isLebesguePointOn_iff] at hτ; exact hτ.1.1
  have hv_tend : Tendsto v (𝓝[essentialPointSet X u lam c] t) (𝓝 (v t)) :=
    (hv_cont t ht).tendsto.mono_left (nhdsWithin_mono t hsub)
  have hu_tend : Tendsto (continuousControl X u lam c) (𝓝[essentialPointSet X u lam c] t)
      (𝓝 (continuousControl X u lam c t)) :=
    ((continuousOn_continuousControl hd hX hu hlam hgoh hLeg t ht).tendsto).mono_left
      (nhdsWithin_mono t hsub)
  have hev : v =ᶠ[𝓝[essentialPointSet X u lam c] t] continuousControl X u lam c := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hv_eq hτ).trans
      (continuousControl_eq_of_mem_essentialPointSet hd hX hu hlam hgoh hLeg hτ).symm
  exact tendsto_nhds_unique hv_tend (hu_tend.congr' hev.symm)

end ContinuousRepresentative

end
end Papers.arxiv_2610_10813
