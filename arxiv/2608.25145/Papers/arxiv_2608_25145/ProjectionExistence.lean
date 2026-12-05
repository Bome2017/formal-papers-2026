module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2608_25145.VariationalFoundations

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Zero-Set Characterization, Convex-Order Projection, and Minimizer Realization

This module formalizes Section 5 (zero structure and invariance) and Section 6 of `arXiv:2608.25145`
(*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh), establishing weak lower
semicontinuity of the barycentric map objective, existence of optimal barycentric maps, the Gram
zero-set characterization, noisy isometric certificates and orthogonal invariance, the exact
ordinary-IGW projection formula over the convex-order cone, monotonicity under martingale target
refinements, comparison with ordinary IGW, and the complete forward/converse minimizer and Strassen
gluing correspondence, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».tendsto_lpCrossMoment_of_tendstoWeak`,
  `Papers.«arxiv-2608.25145».lpSecondMoment_norm_sq_eq_sSup_posSemidef`,
  `Papers.«arxiv-2608.25145».isWeaklyLSCOn_wigwLpObj`,
  `Papers.«arxiv-2608.25145».wigw_exists_map_minimizer`: weak continuity of $M_m$, positive
  semidefinite Fenchel representation of $\lVert S_m \rVert_F^2$, weak lower semicontinuity of
  $\mathcal{J}_\mu$ on $\mathcal{C}_\nu$, and existence of an optimal map $m^\star \in
  \mathcal{C}_\nu$.
- `Papers.«arxiv-2608.25145».wigw_eq_zero_iff_wigwSq_eq_zero`,
  `Papers.«arxiv-2608.25145».wigw_eq_zero_iff`,
  `Papers.«arxiv-2608.25145».wigw_eq_zero_of_linearIsometry_convexOrder`,
  `Papers.«arxiv-2608.25145».wigw_eq_zero_of_martingale_noise`,
  `Papers.«arxiv-2608.25145».wigw_eq_zero_of_rv_martingale_noise`,
  `Papers.«arxiv-2608.25145».wigw_eq_zero_of_linearIsometryEquiv_martingale_noise`,
  `Papers.«arxiv-2608.25145».exists_centered_not_cond_centered_noise`,
  `Papers.«arxiv-2608.25145».wigw_map_linearIsometryEquiv`: zero-set characterization, linear
  isometric embeddings with conditionally centered noise, sharpness counterexample for global
  centering, and orthogonal invariance on $O(d_x) \times O(d_y)$.
- `Papers.«arxiv-2608.25145».wigwSq_eq_projection_convexOrder`,
  `Papers.«arxiv-2608.25145».wigw_antitone_target_convexOrder`,
  `Papers.«arxiv-2608.25145».wigw_le_igw`: exact convex-order projection identity, target
  martingale-refinement monotonicity, and dominance by ordinary IGW.
- `Papers.«arxiv-2608.25145».wigw_forward_realization`,
  `Papers.«arxiv-2608.25145».wigw_converse_reconstruction`,
  `Papers.«arxiv-2608.25145».wigw_existence_and_gluing`: primal minimizer attainment across map,
  coupling, and projection formulations together with forward Strassen gluing and converse
  disintegration reconstruction.

## Source correspondence

- `main.tex` (`arXiv:2608.25145`):
  - Section 5 (`\label{cor:zero}`, `\label{cor:noisy-isometry}`, orthogonal-noise and
    orthogonal-invariance remarks, lines 1376–1467).
  - Section 6 (`\label{sec:projection}`, `\label{eq:projection-igw-objective}`,
    `\label{thm:projection}`, `\label{cor:target-refinement}`, `\label{cor:igw-comparison}`,
    `\label{thm:existence}`, lines 1468–1684).
- `proofs_appendix_v_4.tex` (`arXiv:2608.25145`):
  - `\label{proof:5.2}`, `\label{proof:5.3}`, `\label{proof:6.1}`, `\label{proof:6.2}`,
    `\label{proof:6.3}`, `\label{proof:6.4}`, `\label{eq:app-Sm-lsc}` (lines 448–644).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private analytic and measure-theoretic helpers -/

private lemma continuous_eval_toWeakSpace_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) :
    Continuous (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) := by
  rw [continuous_iff_continuousAt]
  intro w
  have ht : Tendsto (fun w' : WeakSpace ℝ E ↦ toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w'))
      (𝓝 w) (𝓝 (toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w))) := by
    rw [LinearEquiv.apply_symm_apply]
    exact tendsto_id.congr fun w' ↦ (LinearEquiv.apply_symm_apply _ w').symm
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ht) f

private lemma lowerSemicontinuousOn_add_real {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : LowerSemicontinuousOn f s) (hg : LowerSemicontinuousOn g s) :
    LowerSemicontinuousOn (fun x ↦ f x + g x) s := by
  intro x₀ hx₀ r hr
  set δ : ℝ := (f x₀ + g x₀ - r) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  filter_upwards [hf x₀ hx₀ (f x₀ - δ) (by linarith), hg x₀ hx₀ (g x₀ - δ) (by linarith)]
    with x hfx hgx
  dsimp only [δ] at hfx hgx ⊢
  linarith

private lemma lowerSemicontinuousOn_of_attained_sup {α ι : Type*} [TopologicalSpace α]
    {s : Set α} {G : α → ℝ} {Φ : ι → α → ℝ}
    (hlsc : ∀ i, LowerSemicontinuousOn (Φ i) s)
    (hle : ∀ x ∈ s, ∀ i, Φ i x ≤ G x)
    (hatt : ∀ x ∈ s, ∃ i, Φ i x = G x) :
    LowerSemicontinuousOn G s := by
  intro x₀ hx₀ r hr
  obtain ⟨i₀, hi₀⟩ := hatt x₀ hx₀
  rw [← hi₀] at hr
  filter_upwards [hlsc i₀ x₀ hx₀ r hr, self_mem_nhdsWithin] with x hx hxS
  exact hx.trans_le (hle x hxS i₀)

private lemma lowerSemicontinuousOn_coe_ereal {α : Type*} [TopologicalSpace α] {s : Set α}
    {f : α → ℝ} (hf : LowerSemicontinuousOn f s) :
    LowerSemicontinuousOn (fun x ↦ (f x : EReal)) s := by
  intro x₀ hx₀ y hy
  induction y with
  | bot =>
      exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | coe r =>
      have hr : r < f x₀ := EReal.coe_lt_coe_iff.mp hy
      exact (hf x₀ hx₀ r hr).mono fun _ hx ↦ EReal.coe_lt_coe_iff.mpr hx
  | top =>
      exact absurd hy (not_lt_of_ge le_top)

private lemma lp_norm_sq_eq_integral_eucl {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) :
    ‖m‖ ^ 2 = ∫ x, ‖m x‖ ^ 2 ∂μ := by
  rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 μ) _ _ m, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (m x))

private lemma integral_norm_mul_le_lp_norm {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (u v : Lp (Eucl dy) 2 μ) :
    Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ ∧
      (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (fun x ↦ ‖u x‖) 2 μ := (Lp.memLp u).norm
  have hv : MemLp (fun x ↦ ‖v x‖) 2 μ := (Lp.memLp v).norm
  have hint : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) μ := hu.integrable_mul hv
  refine ⟨hint, ?_⟩
  have hnn_int : 0 ≤ ∫ x, ‖u x‖ * ‖v x‖ ∂μ :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← Real.sqrt_sq hnn_int, ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  set A : ℝ := ∫ x, ‖u x‖ ^ 2 ∂μ
  set B : ℝ := ∫ x, ‖u x‖ * ‖v x‖ ∂μ
  set C : ℝ := ∫ x, ‖v x‖ ^ 2 ∂μ
  have hA_eq : A = ‖u‖ ^ 2 := (lp_norm_sq_eq_integral_eucl u).symm
  have hC_eq : C = ‖v‖ ^ 2 := (lp_norm_sq_eq_integral_eucl v).symm
  have hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := (Lp.memLp u).integrable_norm_pow two_ne_zero
  have hv2 : Integrable (fun x ↦ ‖v x‖ ^ 2) μ := (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (‖u x‖ - t * ‖v x‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun x ↦ (‖u x‖ - t * ‖v x‖) ^ 2) =
        fun x ↦ (‖u x‖ ^ 2 - 2 * t * (‖u x‖ * ‖v x‖)) + t ^ 2 * ‖v x‖ ^ 2 := by
      ext x; ring
    have h1 : Integrable (fun x ↦ ‖u x‖ ^ 2 - 2 * t * (‖u x‖ * ‖v x‖)) μ :=
      hu2.sub (hint.const_mul (2 * t))
    have h2 : Integrable (fun x ↦ t ^ 2 * ‖v x‖ ^ 2) μ := hv2.const_mul (t ^ 2)
    rw [hrew, integral_add h1 h2, integral_sub hu2 (hint.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  have hC_nn : 0 ≤ C := by rw [hC_eq]; exact sq_nonneg _
  suffices hBC : B ^ 2 ≤ A * C by rw [mul_pow, ← hA_eq, ← hC_eq]; exact hBC
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · rw [← hC0, mul_zero]
    by_contra hBp
    have hBne : B ≠ 0 := fun h0 ↦ hBp (by simp [h0])
    have ht := hquad ((A + 1) / (2 * B))
    have hc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
    rw [← hC0, mul_zero, add_zero, hc] at ht
    linarith
  · have ht := mul_nonneg hC_pos.le (hquad (B / C))
    have hc : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC_pos.ne']; ring
    linarith

private lemma integral_inner_toEuclideanLin_eq_lpSecondMoment {dx dy : ℕ}
    {μ : Measure (Eucl dx)} (m : Lp (Eucl dy) 2 μ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    ∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ = ⟪B, lpSecondMoment m⟫ := by
  have hm : MemLp (m : Eucl dx → Eucl dy) 2 μ := Lp.memLp m
  have hpt : ∀ x : Eucl dx, ⟪m x, B.toEuclideanLin (m x)⟫ =
      ∑ j : Fin dy, ∑ k : Fin dy, B j k * (m x j * m x k) := fun x ↦ by
    rw [eucl_inner_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ j k : Fin dy, Integrable (fun x ↦ B j k * (m x j * m x k)) μ :=
    fun j k ↦ (integrable_coord_mul_of_memLp_two hm hm j k).const_mul (B j k)
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k,
    lpSecondMoment_def, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint j k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mapSecondMoment_apply]

private lemma continuous_lpSecondMoment_entry {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (j k : Fin dy) :
    Continuous (fun m : Lp (Eucl dy) 2 μ ↦ lpSecondMoment m j k) := by
  rw [continuous_iff_continuousAt]
  intro m₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R : ℝ := 2 * ‖m₀‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  refine ⟨min 1 (ε / (2 * R)), lt_min zero_lt_one (div_pos hε (by positivity)), fun m hm_dist ↦ ?_⟩
  have hlt1 : ‖m - m₀‖ < 1 := by
    rw [← dist_eq_norm]; exact hm_dist.trans_le (min_le_left _ _)
  have hlt2 : ‖m - m₀‖ < ε / (2 * R) := by
    rw [← dist_eq_norm]; exact hm_dist.trans_le (min_le_right _ _)
  have hsum_norm : ‖m‖ + ‖m₀‖ ≤ R := by
    have htri : ‖m‖ ≤ ‖m - m₀‖ + ‖m₀‖ := norm_le_norm_sub_add m m₀
    dsimp only [R]; linarith
  have hi1 : Integrable (fun x ↦ m x j * m x k) μ :=
    integrable_coord_mul_of_memLp_two (Lp.memLp m) (Lp.memLp m) j k
  have hi2 : Integrable (fun x ↦ m₀ x j * m₀ x k) μ :=
    integrable_coord_mul_of_memLp_two (Lp.memLp m₀) (Lp.memLp m₀) j k
  obtain ⟨hd1_int, hd1_le⟩ := integral_norm_mul_le_lp_norm (m - m₀) m
  obtain ⟨hd2_int, hd2_le⟩ := integral_norm_mul_le_lp_norm (m - m₀) m₀
  have hae_bd : ∀ᵐ x ∂μ, |m x j * m x k - m₀ x j * m₀ x k| ≤
      ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ * ‖m x‖ +
        ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ * ‖m₀ x‖ := by
    filter_upwards [Lp.coeFn_sub m m₀] with x hx
    simp only [Pi.sub_apply] at hx
    have hcj : |(m x - m₀ x) j| ≤ ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ := by
      rw [← hx]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((m - m₀ : Lp (Eucl dy) 2 μ) x) j
    have hck : |(m x - m₀ x) k| ≤ ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ := by
      rw [← hx]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((m - m₀ : Lp (Eucl dy) 2 μ) x) k
    have hmj : |m₀ x j| ≤ ‖m₀ x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m₀ x) j
    have hmk : |m x k| ≤ ‖m x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m x) k
    have hsplit : m x j * m x k - m₀ x j * m₀ x k =
        (m x - m₀ x) j * m x k + m₀ x j * (m x - m₀ x) k := by
      simp only [PiLp.sub_apply]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hcj hmk (abs_nonneg _) (norm_nonneg _)
    · rw [abs_mul, mul_comm]; exact mul_le_mul hck hmj (abs_nonneg _) (norm_nonneg _)
  rw [Real.dist_eq, lpSecondMoment_def, lpSecondMoment_def, mapSecondMoment_apply,
    mapSecondMoment_apply, ← integral_sub hi1 hi2]
  have hint_abs : |∫ x, (m x j * m x k - m₀ x j * m₀ x k) ∂μ| ≤
      ‖m - m₀‖ * (‖m‖ + ‖m₀‖) := by
    calc |∫ x, (m x j * m x k - m₀ x j * m₀ x k) ∂μ|
        ≤ ∫ x, |m x j * m x k - m₀ x j * m₀ x k| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ * ‖m x‖ +
            ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ * ‖m₀ x‖) ∂μ :=
          integral_mono_ae (hi1.sub hi2).abs (hd1_int.fun_add hd2_int) hae_bd
      _ = (∫ x, ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ * ‖m x‖ ∂μ) +
            ∫ x, ‖(m - m₀ : Lp (Eucl dy) 2 μ) x‖ * ‖m₀ x‖ ∂μ := integral_add hd1_int hd2_int
      _ ≤ ‖m - m₀‖ * ‖m‖ + ‖m - m₀‖ * ‖m₀‖ := add_le_add hd1_le hd2_le
      _ = ‖m - m₀‖ * (‖m‖ + ‖m₀‖) := by ring
  have hprod : ‖m - m₀‖ * (‖m‖ + ‖m₀‖) ≤ (ε / (2 * R)) * R :=
    mul_le_mul hlt2.le hsum_norm (by positivity) (by positivity)
  have hhalf : (ε / (2 * R)) * R = ε / 2 := by field_simp [hR_pos.ne']
  linarith

private lemma inner_toEuclideanLin_symm_and_nonneg {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
    (∀ u v : Eucl d, ⟪u, B.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin u⟫) ∧
      ∀ w : Eucl d, 0 ≤ ⟪w, B.toEuclideanLin w⟫ := by
  have hB' := Matrix.posSemidef_iff_dotProduct_mulVec.mp hB
  refine ⟨fun u v ↦ ?_, fun w ↦ ?_⟩
  · rw [eucl_inner_eq_sum, eucl_inner_eq_sum]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hjk : B j k = B k j := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M k j) hB'.1
    rw [hjk]; ring
  · have hdot : ⟪w, B.toEuclideanLin w⟫ = WithLp.ofLp w ⬝ᵥ B *ᵥ WithLp.ofLp w := by
      rw [eucl_inner_eq_sum]
      simp [Matrix.toLpLin_apply, dotProduct]
    rw [hdot]
    simpa only [star_trivial] using hB'.2 (WithLp.ofLp w)

private lemma convexOn_quadForm_posSemidef {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    ConvexOn ℝ Set.univ (fun m : Lp (Eucl dy) 2 μ ↦
      2 * (∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) - ‖B‖ ^ 2) := by
  obtain ⟨hsymm, hnn⟩ := inner_toEuclideanLin_symm_and_nonneg hB
  have hint_q : ∀ m : Lp (Eucl dy) 2 μ, Integrable (fun x ↦ ⟪m x, B.toEuclideanLin (m x)⟫) μ := by
    intro m
    have hm := Lp.memLp m
    have hrew : (fun x ↦ ⟪m x, B.toEuclideanLin (m x)⟫) =
        fun x ↦ ∑ j : Fin dy, ∑ k : Fin dy, B j k * (m x j * m x k) := by
      ext x; rw [eucl_inner_eq_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_coord_mul_of_memLp_two hm hm j k).const_mul (B j k)
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  have hae_le : ∀ᵐ x ∂μ,
      ⟪(a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x,
          B.toEuclideanLin ((a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x)⟫ ≤
        a * ⟪m₁ x, B.toEuclideanLin (m₁ x)⟫ + b * ⟪m₂ x, B.toEuclideanLin (m₂ x)⟫ := by
    filter_upwards [Lp.coeFn_add (a • m₁) (b • m₂), Lp.coeFn_smul a m₁, Lp.coeFn_smul b m₂]
      with x hadd h1 h2
    simp only [Pi.add_apply, Pi.smul_apply] at hadd h1 h2
    rw [hadd, h1, h2]
    set u := m₁ x; set v := m₂ x
    have hdiff_nn : 0 ≤ ⟪u - v, B.toEuclideanLin (u - v)⟫ := hnn (u - v)
    have hdiff_exp : ⟪u - v, B.toEuclideanLin (u - v)⟫ =
        ⟪u, B.toEuclideanLin u⟫ - 2 * ⟪u, B.toEuclideanLin v⟫ + ⟪v, B.toEuclideanLin v⟫ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm v u]
      ring
    have hcomb_exp : ⟪a • u + b • v, B.toEuclideanLin (a • u + b • v)⟫ =
        a ^ 2 * ⟪u, B.toEuclideanLin u⟫ + 2 * a * b * ⟪u, B.toEuclideanLin v⟫ +
          b ^ 2 * ⟪v, B.toEuclideanLin v⟫ := by
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hsymm v u]
      ring
    have halg : (a * ⟪u, B.toEuclideanLin u⟫ + b * ⟪v, B.toEuclideanLin v⟫) -
        (a ^ 2 * ⟪u, B.toEuclideanLin u⟫ + 2 * a * b * ⟪u, B.toEuclideanLin v⟫ +
          b ^ 2 * ⟪v, B.toEuclideanLin v⟫) =
        a * b * ⟪u - v, B.toEuclideanLin (u - v)⟫ := by
      rw [hdiff_exp, show a = 1 - b by linarith]
      ring
    have hprod_nn : 0 ≤ a * b * ⟪u - v, B.toEuclideanLin (u - v)⟫ :=
      mul_nonneg (mul_nonneg ha hb) hdiff_nn
    rw [hcomb_exp]
    linarith
  have hint_le : ∫ x, ⟪(a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x,
        B.toEuclideanLin ((a • m₁ + b • m₂ : Lp (Eucl dy) 2 μ) x)⟫ ∂μ ≤
      a * (∫ x, ⟪m₁ x, B.toEuclideanLin (m₁ x)⟫ ∂μ) +
        b * ∫ x, ⟪m₂ x, B.toEuclideanLin (m₂ x)⟫ ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_q m₁).const_mul a) ((hint_q m₂).const_mul b)]
    exact integral_mono_ae (hint_q _)
      (((hint_q m₁).const_mul a).fun_add ((hint_q m₂).const_mul b)) hae_le
  simp only [smul_eq_mul]
  have hB_comb : a * ‖B‖ ^ 2 + b * ‖B‖ ^ 2 = ‖B‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  linarith

private lemma lpCrossMoment_entry_eq_dual {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (i : Fin dx) (j : Fin dy) :
    ∃ ℓ : StrongDual ℝ (Lp (Eucl dy) 2 μ), ∀ m : Lp (Eucl dy) 2 μ, ℓ m = lpCrossMoment m i j := by
  let e_j : Eucl dy := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let L_j : ℝ →L[ℝ] Eucl dy := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e_j
  have hc : MemLp (fun x : Eucl dx ↦ x i) 2 μ := memLp_coord_of_memLp hμ i
  have hg_mem : MemLp (fun x : Eucl dx ↦ L_j (x i)) 2 μ := L_j.comp_memLp' hc
  let g : Lp (Eucl dy) 2 μ := hg_mem.toLp (fun x ↦ L_j (x i))
  refine ⟨InnerProductSpace.toDual ℝ (Lp (Eucl dy) 2 μ) g, fun m ↦ ?_⟩
  rw [InnerProductSpace.toDual_apply_apply, L2.inner_def, lpCrossMoment_def, mapCrossMoment_apply]
  refine integral_congr_ae (hg_mem.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left, eucl_inner_eq_sum, Finset.sum_eq_single j]
  · simp [e_j]
  · intro k _ hkj
    simp [e_j, Pi.single_eq_of_ne hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma wigwMapObj_congr_ae_local {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m₁ m₂ : Eucl dx → Eucl dy} (h : m₁ =ᵐ[μ] m₂) :
    wigwMapObj μ m₁ = wigwMapObj μ m₂ := by
  rw [wigwMapObj_def, wigwMapObj_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hp1 hp2
  rw [hp1, hp2]

private lemma igwSq_nonneg_local {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    0 ≤ igwSq μ ν := by
  rw [igwSq_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨π, _, rfl⟩
  rw [igwCouplingObj_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma isCoupling_graph_and_igwCouplingObj {dx dy : ℕ} {μ : Measure (Eucl dx)}
    [IsProbabilityMeasure μ] {m : Eucl dx → Eucl dy} (hm_meas : Measurable m) :
    TauCeti.IsCoupling (μ.map fun x ↦ (x, m x)) μ (μ.map m) ∧
      igwCouplingObj (μ.map fun x ↦ (x, m x)) = wigwMapObj μ m := by
  let g : Eucl dx → Eucl dx × Eucl dy := fun x ↦ (x, m x)
  have hg_meas : Measurable g := measurable_id.prodMk hm_meas
  have hcoup : TauCeti.IsCoupling (μ.map g) μ (μ.map m) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hg_meas]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hg_meas]; rfl⟩
  refine ⟨hcoup, ?_⟩
  have hprod : (μ.map g).prod (μ.map g) = (μ.prod μ).map (Prod.map g g) :=
    Measure.map_prod_map μ μ hg_meas hg_meas
  have hcont : Continuous
      (fun q : (Eucl dx × Eucl dy) × (Eucl dx × Eucl dy) ↦
        (⟪q.1.1, q.2.1⟫ - ⟪q.1.2, q.2.2⟫) ^ 2) := by fun_prop
  rw [igwCouplingObj_def, hprod,
    integral_map (hg_meas.prodMap hg_meas).aemeasurable hcont.aestronglyMeasurable,
    wigwMapObj_def]
  rfl

private lemma strassen_gluing_of_measurable_map {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ]
    {m : Eucl dx → Eucl dy} (hm_meas : Measurable m)
    {κ : Kernel (Eucl dy) (Eucl dy)} [IsMarkovKernel κ]
    (hκ_comp : κ ∘ₘ (μ.map m) = ν)
    (hκ_bary : ∀ᵐ z ∂(μ.map m), ∫ y, y ∂(κ z) = z) :
    TauCeti.IsCoupling (μ ⊗ₘ κ.comap m hm_meas) μ ν ∧
      condMeanMap (μ ⊗ₘ κ.comap m hm_meas) =ᵐ[μ] m ∧
      wigwMapObj μ (condMeanMap (μ ⊗ₘ κ.comap m hm_meas)) = wigwMapObj μ m := by
  let κX : Kernel (Eucl dx) (Eucl dy) := κ.comap m hm_meas
  have hκX_comp : κX ∘ₘ μ = ν := by
    rw [← hκ_comp]
    ext s hs
    rw [Measure.bind_apply hs κX.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
      lintegral_map (Kernel.measurable_coe κ hs) hm_meas]
    rfl
  let π : Measure (Eucl dx × Eucl dy) := μ ⊗ₘ κX
  have hπ : TauCeti.IsCoupling π μ ν := (TauCeti.isCoupling_compProd_iff μ κX).2 hκX_comp
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hbary_μ : ∀ᵐ x ∂μ, ∫ y, y ∂(κ (m x)) = m x :=
    ae_of_ae_map hm_meas.aemeasurable hκ_bary
  have hcond_ae : condMeanMap π =ᵐ[μ] m := by
    filter_upwards [(hπ.ae_eq_condKernel_iff_compProd_eq κX).2 rfl, hbary_μ]
      with x hx_cond hx_bary
    rw [condMeanMap_apply, ← hx_cond, Kernel.comap_apply, hx_bary]
  exact ⟨hπ, hcond_ae, wigwMapObj_congr_ae_local hcond_ae⟩

/-! ### Weak lower semicontinuity of `wigwLpObj` and map minimizer existence -/

section WeakLSCAndMapExistence

/-- Weak-to-norm continuity of the cross-moment operator $m \mapsto M_m$: if $\mu$ has a finite
second moment and $u_n \rightharpoonup m$ weakly in $L^2(\mu; \mathbb{R}^{d_y})$, then
`lpCrossMoment (u n)` converges to `lpCrossMoment m` both entrywise and in Frobenius norm. -/
theorem tendsto_lpCrossMoment_of_tendstoWeak {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) {u : ℕ → Lp (Eucl dy) 2 μ}
    {m : Lp (Eucl dy) 2 μ} (hu : TendstoWeak u m) :
    Tendsto (fun n ↦ lpCrossMoment (u n)) atTop (𝓝 (lpCrossMoment m)) ∧
      Tendsto (fun n ↦ ‖lpCrossMoment (u n) - lpCrossMoment m‖) atTop (𝓝 0) := by
  have hentry : ∀ (i : Fin dx) (j : Fin dy),
      Tendsto (fun n ↦ lpCrossMoment (u n) i j) atTop (𝓝 (lpCrossMoment m i j)) := by
    intro i j
    obtain ⟨ℓ, hℓ⟩ := lpCrossMoment_entry_eq_dual hμ i j
    simpa only [hℓ] using (tendstoWeak_iff_forall_dual.mp hu) ℓ
  refine ⟨tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j, ?_⟩
  have hsq : Tendsto (fun n ↦ ‖lpCrossMoment (u n) - lpCrossMoment m‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖lpCrossMoment (u n) - lpCrossMoment m‖ ^ 2) =
        fun n ↦ ∑ i : Fin dx, ∑ j : Fin dy, (lpCrossMoment (u n) i j - lpCrossMoment m i j) ^ 2 :=
      funext fun n ↦ frobenius_norm_sq_eq_sum_sq (lpCrossMoment (u n) - lpCrossMoment m)
    rw [heq]
    have h0 : (0 : ℝ) = ∑ _i : Fin dx, ∑ _j : Fin dy, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    simpa using ((hentry i j).sub_const (lpCrossMoment m i j)).pow 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Positive-semidefinite Fenchel representation of $\lVert S_m \rVert_F^2$ on
$L^2(\mu; \mathbb{R}^{d_y})$:
$\lVert S_m \rVert_F^2 = \sup_{B \succeq 0} \{ 2 \int \langle m(x), B m(x) \rangle \, d\mu(x) -
\lVert B \rVert_F^2 \}$. -/
theorem lpSecondMoment_norm_sq_eq_sSup_posSemidef {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (m : Lp (Eucl dy) 2 μ) :
    ‖lpSecondMoment m‖ ^ 2 =
      sSup ((fun B : Matrix (Fin dy) (Fin dy) ℝ ↦
        2 * (∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) - ‖B‖ ^ 2) '' { B | B.PosSemidef }) := by
  set S : Matrix (Fin dy) (Fin dy) ℝ := lpSecondMoment m
  have hS_psd : S.PosSemidef := by
    dsimp only [S]
    rw [lpSecondMoment_def]
    exact posSemidef_mapSecondMoment (Lp.memLp m)
  have hub : ∀ B : Matrix (Fin dy) (Fin dy) ℝ,
      2 * (∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) - ‖B‖ ^ 2 ≤ ‖S‖ ^ 2 := fun B ↦ by
    rw [integral_inner_toEuclideanLin_eq_lpSecondMoment m B, two_mul_inner_sub_norm_sq B S]
    nlinarith [sq_nonneg ‖B - S‖]
  have hatt : 2 * (∫ x, ⟪m x, S.toEuclideanLin (m x)⟫ ∂μ) - ‖S‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [integral_inner_toEuclideanLin_eq_lpSecondMoment m S, two_mul_inner_sub_norm_sq S S]
    simp
  refine le_antisymm ?_ ?_
  · have hbdd : BddAbove ((fun B : Matrix (Fin dy) (Fin dy) ℝ ↦
        2 * (∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) - ‖B‖ ^ 2) '' { B | B.PosSemidef }) :=
      ⟨‖S‖ ^ 2, by rintro _ ⟨B, _, rfl⟩; exact hub B⟩
    exact hatt.symm.trans_le (le_csSup hbdd ⟨S, hS_psd, rfl⟩)
  · refine csSup_le ⟨_, S, hS_psd, rfl⟩ ?_
    rintro _ ⟨B, _, rfl⟩
    exact hub B

/-- Weak lower semicontinuity of `wigwLpObj` on `admissibleMapSet μ ν` in both extended-real
`IsWeaklyLSCOn` form and real-valued `LowerSemicontinuousOn` form on `WeakSpace`. -/
theorem isWeaklyLSCOn_wigwLpObj {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    IsWeaklyLSCOn (fun m ↦ (wigwLpObj m : EReal)) (admissibleMapSet μ ν) ∧
      LowerSemicontinuousOn
        (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
          wigwLpObj ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w))
        (toWeakSpace ℝ (Lp (Eucl dy) 2 μ) '' admissibleMapSet μ ν) := by
  set K : Set (Lp (Eucl dy) 2 μ) := admissibleMapSet μ ν
  set WK : Set (WeakSpace ℝ (Lp (Eucl dy) 2 μ)) := toWeakSpace ℝ (Lp (Eucl dy) 2 μ) '' K
  have hK_closed : IsClosed K := isClosed_admissibleMapSet hν
  have hK_conv : Convex ℝ K := convex_admissibleMapSet
  suffices hlsc_real : LowerSemicontinuousOn
      (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
        wigwLpObj ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)) WK by
    refine ⟨?_, hlsc_real⟩
    rw [isWeaklyLSCOn_def]
    exact lowerSemicontinuousOn_coe_ereal hlsc_real
  have hcross_cont : Continuous (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
      ‖secondMomentMatrix μ‖ ^ 2 -
        2 * ‖lpCrossMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)‖ ^ 2) := by
    have hentry : ∀ (i : Fin dx) (j : Fin dy),
        Continuous (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
          lpCrossMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) i j) := fun i j ↦ by
      obtain ⟨ℓ, hℓ⟩ := lpCrossMoment_entry_eq_dual hμ i j
      simpa only [hℓ] using continuous_eval_toWeakSpace_symm ℓ
    have hnorm_sq : Continuous (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
        ‖lpCrossMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)‖ ^ 2) := by
      have heq : (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
          ‖lpCrossMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)‖ ^ 2) =
          fun w ↦ ∑ i : Fin dx, ∑ j : Fin dy,
            (lpCrossMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w) i j) ^ 2 :=
        funext fun w ↦ frobenius_norm_sq_eq_sum_sq _
      rw [heq]
      fun_prop
    exact continuous_const.sub (continuous_const.mul hnorm_sq)
  let PSD := { B : Matrix (Fin dy) (Fin dy) ℝ // B.PosSemidef }
  let φ : PSD → Lp (Eucl dy) 2 μ → ℝ := fun B m ↦
    2 * (∫ x, ⟪m x, B.1.toEuclideanLin (m x)⟫ ∂μ) - ‖B.1‖ ^ 2
  have hφ_wlsc : ∀ B : PSD, LowerSemicontinuousOn
      (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦ φ B ((toWeakSpace ℝ _).symm w)) WK := by
    intro B
    have hφ_cont : Continuous (φ B) := by
      have heq : φ B = fun m ↦
          2 * (∑ j : Fin dy, ∑ k : Fin dy, B.1 j k * lpSecondMoment m j k) - ‖B.1‖ ^ 2 := by
        ext m
        dsimp only [φ]
        rw [integral_inner_toEuclideanLin_eq_lpSecondMoment m B.1,
          Matrix.frobenius_real_inner_eq_sum_mul]
      rw [heq]
      have hsum_cont : Continuous (fun m : Lp (Eucl dy) 2 μ ↦
          ∑ j : Fin dy, ∑ k : Fin dy, B.1 j k * lpSecondMoment m j k) := by
        have hc := fun (j k : Fin dy) ↦ continuous_lpSecondMoment_entry (μ := μ) j k
        fun_prop
      exact (continuous_const.mul hsum_cont).sub continuous_const
    exact isWeaklyLSCOn_of_continuousOn_of_convexOn hK_closed hK_conv hφ_cont.continuousOn
      ((convexOn_quadForm_posSemidef B.2).subset (subset_univ K) hK_conv)
  have hSm_wlsc : LowerSemicontinuousOn
      (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
        ‖lpSecondMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)‖ ^ 2) WK := by
    refine lowerSemicontinuousOn_of_attained_sup hφ_wlsc (fun w _ B ↦ ?_) (fun w _ ↦ ?_)
    · dsimp only [φ]
      rw [integral_inner_toEuclideanLin_eq_lpSecondMoment _ B.1, two_mul_inner_sub_norm_sq]
      nlinarith [sq_nonneg ‖B.1 - lpSecondMoment ((toWeakSpace ℝ _).symm w)‖]
    · let S := lpSecondMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)
      have hS_psd : S.PosSemidef := by
        dsimp only [S]
        rw [lpSecondMoment_def]
        exact posSemidef_mapSecondMoment (Lp.memLp _)
      refine ⟨⟨S, hS_psd⟩, ?_⟩
      dsimp only [φ]
      rw [integral_inner_toEuclideanLin_eq_lpSecondMoment _ S, two_mul_inner_sub_norm_sq S S]
      simp [S]
  have hsum :=
    lowerSemicontinuousOn_add_real hSm_wlsc hcross_cont.continuousOn.lowerSemicontinuousOn
  have hfun : (fun w : WeakSpace ℝ (Lp (Eucl dy) 2 μ) ↦
      wigwLpObj ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)) =
      fun w ↦ ‖lpSecondMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)‖ ^ 2 +
        (‖secondMomentMatrix μ‖ ^ 2 -
          2 * ‖lpCrossMoment ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)‖ ^ 2) := by
    ext w
    rw [wigwLpObj_eq_moment_norms hμ ((toWeakSpace ℝ (Lp (Eucl dy) 2 μ)).symm w)]
    ring
  rwa [hfun]

/-- Existence of an optimal barycentric map $m^\star \in \mathcal{C}_\nu$ minimizing `wigwLpObj`
and attaining `wigwSq μ ν` for $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$. -/
theorem wigw_exists_map_minimizer {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    ∃ mStar ∈ admissibleMapSet μ ν,
      IsMinOn wigwLpObj (admissibleMapSet μ ν) mStar ∧
      wigwLpObj mStar = wigwSq μ ν := by
  obtain ⟨_, hbdd, mStar, hmStar, hmin⟩ := direct_method_reflexive_real
    (surjective_inclusionInDoubleDual_hilbert (Lp (Eucl dy) 2 μ))
    (admissibleMapSet_nonempty hν) (isWeaklyClosed_admissibleMapSet hν)
    (isBounded_admissibleMapSet hν) (isWeaklyLSCOn_wigwLpObj hμ hν).2
  refine ⟨mStar, hmStar, hmin, ?_⟩
  rw [wigwSq_eq_sInf_admissibleMapSet hν]
  refine le_antisymm ?_ (csInf_le hbdd ⟨mStar, hmStar, rfl⟩)
  refine le_csInf ⟨wigwLpObj mStar, mStar, hmStar, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  exact isMinOn_iff.mp hmin m hm

end WeakLSCAndMapExistence

/-! ### Section 5: Zero-set characterization, noisy isometries, and orthogonal invariance -/

section ZeroSetAndInvariance

/-- Vanishing of `wigw μ ν` is equivalent to vanishing of `wigwSq μ ν`. -/
@[simp, grind =]
theorem wigw_eq_zero_iff_wigwSq_eq_zero {dx dy : ℕ} (μ : Measure (Eucl dx))
    (ν : Measure (Eucl dy)) :
    wigw μ ν = 0 ↔ wigwSq μ ν = 0 := by
  rw [wigw_def, Real.sqrt_eq_zero (wigwSq_nonneg μ ν)]

/-- Zero-set characterization of barycentric weak inner-product GW: for
$\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and $\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
$\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) = 0$ if and only if there exists an admissible Borel map
$m \in L^2(\mu; \mathbb{R}^{d_y})$ with $m_\# \mu \preceq_{\mathrm{cx}} \nu$ preserving pairwise
inner products $(\mu \otimes \mu)$-almost everywhere. -/
theorem wigw_eq_zero_iff {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    wigw μ ν = 0 ↔
      ∃ m : Eucl dx → Eucl dy, IsAdmissibleMeanMap μ ν m ∧
        ∀ᵐ p : Eucl dx × Eucl dx ∂(μ.prod μ), ⟪p.1, p.2⟫ = ⟪m p.1, m p.2⟫ := by
  rw [wigw_eq_zero_iff_wigwSq_eq_zero]
  constructor
  · intro h0
    obtain ⟨mStar, hmStar, _, hval⟩ := wigw_exists_map_minimizer hμ hν
    let m : Eucl dx → Eucl dy := (Lp.aestronglyMeasurable mStar).mk mStar
    have hm_meas : Measurable m := (Lp.aestronglyMeasurable mStar).measurable_mk
    have hm_ae : (mStar : Eucl dx → Eucl dy) =ᵐ[μ] m := (Lp.aestronglyMeasurable mStar).ae_eq_mk
    have hm_lp : MemLp m 2 μ := (Lp.memLp mStar).ae_eq hm_ae
    have hadm : IsAdmissibleMeanMap μ ν m := isAdmissibleMeanMap_iff.mpr
      ⟨hm_meas, hm_lp, lpPushforward_eq_map_of_ae_eq mStar hm_ae ▸
        mem_admissibleMapSet_iff.mp hmStar⟩
    have hobj0 : wigwMapObj μ m = 0 := by
      rw [← wigwMapObj_congr_ae_local hm_ae, ← wigwLpObj_def, hval, h0]
    have hint_m : Integrable (fun p : Eucl dx × Eucl dx ↦ (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2)
        (μ.prod μ) := by
      refine (integrable_wigwLpObj hμ mStar).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm_ae,
        Measure.quasiMeasurePreserving_snd.ae hm_ae] with p hp1 hp2
      rw [hp1, hp2]
    rw [wigwMapObj_def] at hobj0
    have hae_sq : (fun p : Eucl dx × Eucl dx ↦ (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2) =ᵐ[μ.prod μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_m).mp hobj0
    refine ⟨m, hadm, hae_sq.mono fun p hp ↦ ?_⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  · rintro ⟨m, hadm, hae⟩
    have hobj0 : wigwMapObj μ m = 0 := by
      rw [wigwMapObj_def]
      have hcongr : ∫ p, (⟪p.1, p.2⟫ - ⟪m p.1, m p.2⟫) ^ 2 ∂(μ.prod μ) =
          ∫ _ : Eucl dx × Eucl dx, (0 : ℝ) ∂(μ.prod μ) :=
        integral_congr_ae (hae.mono fun p hp ↦ by dsimp only; rw [hp, sub_self, sq, mul_zero])
      rw [hcongr, integral_zero]
    have hle : wigwSq μ ν ≤ 0 := by
      rw [wigwSq_eq_sInf_isAdmissibleMeanMap hν, ← hobj0]
      refine csInf_le ⟨0, ?_⟩ ⟨m, hadm, rfl⟩
      rintro _ ⟨f, _, rfl⟩
      rw [wigwMapObj_def]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    exact le_antisymm hle (wigwSq_nonneg μ ν)

/-- Isometric convex-order certificate: if $T : \mathbb{R}^{d_x} \to \mathbb{R}^{d_y}$ is a linear
isometric embedding ($T^\top T = I_{d_x}$) and $T_\# \mu \preceq_{\mathrm{cx}} \nu$ for
$\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and $\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$, then
$\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) = 0$. -/
theorem wigw_eq_zero_of_linearIsometry_convexOrder {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (T : Eucl dx →ₗᵢ[ℝ] Eucl dy) (hcx : ConvexOrder (μ.map T) ν) :
    wigw μ ν = 0 := by
  rw [wigw_eq_zero_iff hμ hν]
  have hT_lp : MemLp (fun x : Eucl dx ↦ T x) 2 μ :=
    (memLp_two_iff_integrable_sq_norm T.continuous.aestronglyMeasurable).mpr
      (by simpa only [T.norm_map, id_eq] using hμ.integrable_norm_pow two_ne_zero)
  exact ⟨T, isAdmissibleMeanMap_iff.mpr ⟨T.continuous.measurable, hT_lp, hcx⟩,
    Eventually.of_forall fun p ↦ (T.inner_map_map p.1 p.2).symm⟩

/-- Isometric embedding with conditionally centered noise (coupling form): if
$\pi \in \Pi(\mu, \nu)$ has residual $\xi = Y - T X$ satisfying $\int (y - T x) \, d\pi_x(y) = 0$
for $\mu$-almost every $x$, where $T : \mathbb{R}^{d_x} \to \mathbb{R}^{d_y}$ is a linear isometry,
then $m_\pi =^{\mathrm{a.e.}}_\mu T$, $T_\# \mu \preceq_{\mathrm{cx}} \nu$, and
$\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) = 0$. -/
theorem wigw_eq_zero_of_martingale_noise {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (T : Eucl dx →ₗᵢ[ℝ] Eucl dy) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν)
    (hξ : have : IsFiniteMeasure π := hπ.isFiniteMeasure
      ∀ᵐ x ∂μ, ∫ y, (y - T x) ∂(π.condKernel x) = 0) :
    condMeanMap π =ᵐ[μ] (fun x ↦ T x) ∧ ConvexOrder (μ.map T) ν ∧ wigw μ ν = 0 := by
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hadm := (condMeanMap_memLp_and_convexOrder hν hπ).1
  have hae_int : ∀ᵐ x ∂μ, Integrable (id : Eucl dy → Eucl dy) (π.condKernel x) :=
    Measure.ae_integrable_of_integrable_comp
      (hπ.condKernel_comp.symm ▸ (hasFiniteFirstMoment_of_memLp_two hν).integrable_id)
  have hae_eq : condMeanMap π =ᵐ[μ] fun x ↦ T x := by
    filter_upwards [hae_int, hξ] with x hx_int hx_ξ
    have hx_int' : Integrable (fun y : Eucl dy ↦ y) (π.condKernel x) := hx_int
    have hsub : ∫ y, (y - T x) ∂(π.condKernel x) =
        (∫ y, y ∂(π.condKernel x)) - T x := by
      rw [integral_sub hx_int' (integrable_const (T x)), integral_const, probReal_univ, one_smul]
    rw [condMeanMap_apply]
    exact sub_eq_zero.mp (hsub ▸ hx_ξ)
  have hcx : ConvexOrder (μ.map T) ν := by
    rw [← Measure.map_congr hae_eq]
    exact (isAdmissibleMeanMap_iff.mp hadm).2.2
  exact ⟨hae_eq, hcx, wigw_eq_zero_of_linearIsometry_convexOrder hμ hν T hcx⟩

/-- Isometric embedding with conditionally centered noise (random-variable conditional expectation
form): if $(X, Y)$ on a probability space $(\Omega, P)$ has marginal laws $P \circ X^{-1} = \mu \in
\mathcal{P}_2(\mathbb{R}^{d_x})$ and $P \circ Y^{-1} = \nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
$T : \mathbb{R}^{d_x} \to \mathbb{R}^{d_y}$ is a linear isometry, and
$\mathbb{E}[Y - T X \mid \sigma(X)] = 0$ almost surely, then $T_\# \mu \preceq_{\mathrm{cx}} \nu$
and $\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) = 0$. -/
theorem wigw_eq_zero_of_rv_martingale_noise {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dx dy : ℕ}
    {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (T : Eucl dx →ₗᵢ[ℝ] Eucl dy) {X : Ω → Eucl dx} {Y : Ω → Eucl dy}
    (hX : Measurable X) (hY : Measurable Y) (hX_law : P.map X = μ) (hY_law : P.map Y = ν)
    (hξ : P[(fun ω ↦ Y ω - T (X ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) :
    ConvexOrder (μ.map T) ν ∧ wigw μ ν = 0 := by
  have hX_int : Integrable X P :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp
      (hX_law.symm ▸ (hasFiniteFirstMoment_of_memLp_two hμ).integrable_id)
  have hY_int : Integrable Y P :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mp
      (hY_law.symm ▸ (hasFiniteFirstMoment_of_memLp_two hν).integrable_id)
  have hTX_int : Integrable (fun ω ↦ T (X ω)) P :=
    (memLp_one_iff_integrable.mp <|
      (memLp_congr_eNorm (T.continuous.measurable.comp hX).aestronglyMeasurable
        hX.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simp)).mpr
        (memLp_one_iff_integrable.mpr hX_int))
  have hTX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ T (X ω)) :=
    (T.continuous.measurable.comp (@comap_measurable Ω (Eucl dx) _ X)).stronglyMeasurable
  have hcond : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ T (X ω) := by
    have hsub := condExp_sub hY_int hTX_int (MeasurableSpace.comap X inferInstance)
    have hself := condExp_of_stronglyMeasurable hX.comap_le hTX_sm hTX_int
    rw [hself] at hsub
    filter_upwards [hsub, hξ] with ω h1 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h3
    exact sub_eq_zero.mp (by rw [← h1]; exact h3)
  have hcx_P : ConvexOrder (P.map (fun ω ↦ T (X ω))) (P.map Y) :=
    convexOrder_map_of_condExp_eq hX.comap_le hTX_int hY_int hcond
  have hmap_eq : P.map (fun ω ↦ T (X ω)) = μ.map T := by
    rw [← hX_law, Measure.map_map T.continuous.measurable hX]
    rfl
  rw [hmap_eq, hY_law] at hcx_P
  exact ⟨hcx_P, wigw_eq_zero_of_linearIsometry_convexOrder hμ hν T hcx_P⟩

/-- Orthogonal transformation with conditionally centered noise ($d_x = d_y = d$): for
$O \in O(d)$ and $\pi \in \Pi(\mu, \nu)$ with $\int (y - O x) \, d\pi_x(y) = 0$ for $\mu$-almost
every $x$, one has $O_\# \mu \preceq_{\mathrm{cx}} \nu$ and
$\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) = 0$. -/
theorem wigw_eq_zero_of_linearIsometryEquiv_martingale_noise {d : ℕ}
    {μ ν : Measure (Eucl d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl d → Eucl d) 2 μ) (hν : MemLp (id : Eucl d → Eucl d) 2 ν)
    (O : Eucl d ≃ₗᵢ[ℝ] Eucl d) {π : Measure (Eucl d × Eucl d)}
    (hπ : TauCeti.IsCoupling π μ ν)
    (hξ : have : IsFiniteMeasure π := hπ.isFiniteMeasure
      ∀ᵐ x ∂μ, ∫ y, (y - O x) ∂(π.condKernel x) = 0) :
    ConvexOrder (μ.map O) ν ∧ wigw μ ν = 0 := by
  have h := wigw_eq_zero_of_martingale_noise hμ hν O.toLinearIsometry hπ hξ
  exact ⟨h.2.1, h.2.2⟩

/-- Sharpness of conditional centering versus global centering: there exist probability measures
$\mu, \nu \in \mathcal{P}_2(\mathbb{R}^1)$, an orthogonal transformation $O \in O(1)$, and a joint
coupling $\pi \in \Pi(\mu, \nu)$ whose additive residual $\xi = Y - O X$ is globally centered
($\int (y - O x) \, d\pi(x, y) = 0$), yet $\mathbb{E}[\xi \mid X = x] \ne 0$ for $\mu$-almost every
$x$ and $\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) > 0$. -/
theorem exists_centered_not_cond_centered_noise :
    ∃ (μ ν : Measure (Eucl 1)) (O : Eucl 1 ≃ₗᵢ[ℝ] Eucl 1) (π : Measure (Eucl 1 × Eucl 1)),
      ∃ (hπ_fin : IsFiniteMeasure π),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        MemLp (id : Eucl 1 → Eucl 1) 2 μ ∧ MemLp (id : Eucl 1 → Eucl 1) 2 ν ∧
        TauCeti.IsCoupling π μ ν ∧
        (∫ q, (q.2 - O q.1) ∂π = 0) ∧
        (have : IsFiniteMeasure π := hπ_fin
          ∀ᵐ x ∂μ, ∫ y, (y - O x) ∂(π.condKernel x) ≠ 0) ∧
        ¬ (have : IsFiniteMeasure π := hπ_fin
          ∀ᵐ x ∂μ, ∫ y, (y - O x) ∂(π.condKernel x) = 0) ∧
        0 < wigw μ ν := by
  let e₁ : Eucl 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let μ : Measure (Eucl 1) := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₁) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e₁
  let ν : Measure (Eucl 1) := Measure.dirac 0
  let O : Eucl 1 ≃ₗᵢ[ℝ] Eucl 1 := LinearIsometryEquiv.refl ℝ (Eucl 1)
  let π : Measure (Eucl 1 × Eucl 1) := μ.prod ν
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let _ : IsProbabilityMeasure ν := inferInstance
  have int_μ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : Eucl 1 → E), Integrable f μ ∧ ∫ x, f x ∂μ = (2⁻¹ : ℝ) • f (-e₁) + (2⁻¹ : ℝ) • f e₁ :=
    fun f ↦ by
      have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₁)) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by simp)
      have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac e₁) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by simp)
      refine ⟨h1.add_measure h2, ?_⟩
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp
  have hμ_mem : MemLp (id : Eucl 1 → Eucl 1) 2 μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (int_μ fun x ↦ ‖x‖ ^ 2).1
  have hν_mem : MemLp (id : Eucl 1 → Eucl 1) 2 ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (integrable_dirac eNorm_lt_top)
  have hπ : TauCeti.IsCoupling π μ ν := TauCeti.isCoupling_prod μ ν
  let hπ_fin : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hglob : ∫ q, (q.2 - O q.1) ∂π = 0 := by
    have hi1 : Integrable (fun q : Eucl 1 × Eucl 1 ↦ q.2) π :=
      hπ.integrable_comp_snd (f := fun y : Eucl 1 ↦ y) (integrable_dirac eNorm_lt_top)
    have hi2 : Integrable (fun q : Eucl 1 × Eucl 1 ↦ O q.1) π :=
      hπ.integrable_comp_fst (f := fun x : Eucl 1 ↦ O x) (int_μ fun x ↦ O x).1
    rw [integral_sub hi1 hi2,
      hπ.integral_comp_snd (f := fun y : Eucl 1 ↦ y) aestronglyMeasurable_id,
      hπ.integral_comp_fst (f := fun x : Eucl 1 ↦ O x) O.continuous.aestronglyMeasurable,
      integral_dirac, (int_μ fun x ↦ O x).2]
    ext i
    simp [O, e₁]
  have hcond_ae : Kernel.const (Eucl 1) ν =ᵐ[μ] π.condKernel :=
    (hπ.ae_eq_condKernel_iff_compProd_eq (Kernel.const (Eucl 1) ν)).2 Measure.compProd_const
  have hsupp_ae : ∀ᵐ x ∂μ, x = -e₁ ∨ x = e₁ := by
    rw [ae_iff]
    have hcompl : { x : Eucl 1 | ¬ (x = -e₁ ∨ x = e₁) } = ({-e₁, e₁} : Set (Eucl 1))ᶜ := by
      ext x; simp [or_comm]
    rw [hcompl]
    simp [μ]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : Eucl 1 ↦ v 0) h0
    simp [e₁] at hval
  have hae_ne : ∀ᵐ x ∂μ, ∫ y, (y - O x) ∂(π.condKernel x) ≠ 0 := by
    filter_upwards [hcond_ae, hsupp_ae] with x hx_k hx_s
    rw [← hx_k, Kernel.const_apply, integral_dirac]
    change 0 - x ≠ 0
    rw [zero_sub]
    rcases hx_s with rfl | rfl
    · simpa using he₁_ne
    · exact neg_ne_zero.mpr he₁_ne
  have hnot_cond : ¬ (∀ᵐ x ∂μ, ∫ y, (y - O x) ∂(π.condKernel x) = 0) := by
    intro hall
    obtain ⟨x, hne, heq⟩ := (hae_ne.and hall).exists
    exact hne heq
  have hwigw_pos : 0 < wigw μ ν := by
    have hall_zero : ∀ m ∈ admissibleMapSet μ ν, m = 0 := fun m hm ↦ by
      have h0 := (norm_sq_le_secondMoment_of_mem_admissibleMapSet hν_mem hm).2
      have hle : ‖m‖ ^ 2 ≤ 0 := by simpa [secondMoment_def, ν] using h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg ‖m‖)))
    have himg : (wigwLpObj '' admissibleMapSet μ ν) = {wigwLpObj (0 : Lp (Eucl 1) 2 μ)} := by
      rw [Set.image_congr (fun m hm ↦ congrArg wigwLpObj (hall_zero m hm)),
        Set.Nonempty.image_const (admissibleMapSet_nonempty (μ := μ) hν_mem)]
    have hS_μ : ‖secondMomentMatrix μ‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one,
        secondMomentMatrix_apply, (int_μ fun x : Eucl 1 ↦ x 0 * x 0).2]
      simp [e₁]
      norm_num
    have hobj0 : wigwLpObj (0 : Lp (Eucl 1) 2 μ) = 1 := by
      have h0 : (0 : Lp (Eucl 1) 2 μ) =ᵐ[μ] fun _ : Eucl 1 ↦ 0 := Lp.coeFn_zero (Eucl 1) 2 μ
      rw [wigwLpObj_def, wigwMapObj_congr_ae_local h0,
        wigwMapObj_eq_moment_norms hμ_mem (memLp_const 0), hS_μ,
        show mapSecondMoment μ (fun _ : Eucl 1 ↦ (0 : Eucl 1)) = 0 by ext; simp,
        show mapCrossMoment μ (fun _ : Eucl 1 ↦ (0 : Eucl 1)) = 0 by ext; simp, norm_zero]
      ring
    rw [wigw_def, wigwSq_eq_sInf_admissibleMapSet hν_mem, himg, csInf_singleton, hobj0,
      Real.sqrt_one]
    exact zero_lt_one
  exact ⟨μ, ν, O, π, hπ_fin, inferInstance, inferInstance, hμ_mem, hν_mem, hπ, hglob, hae_ne,
    hnot_cond, hwigw_pos⟩

private lemma wigwSq_map_linearIsometryEquiv_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : Eucl dx ≃ₗᵢ[ℝ] Eucl dx) (V : Eucl dy ≃ₗᵢ[ℝ] Eucl dy) :
    wigwSq (μ.map U) (ν.map V) ≤ wigwSq μ ν := by
  have hU_meas : Measurable U := U.continuous.measurable
  have hV_meas : Measurable V := V.continuous.measurable
  have _ : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (ν.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV_meas.aemeasurable).mpr inferInstance
  rw [wigwSq_def (μ := μ) (ν := ν)]
  refine le_csInf ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  dsimp only
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let _ : IsMarkovKernel (π.condKernel.map V) := Kernel.IsMarkovKernel.map π.condKernel hV_meas
  let κ₁ : Kernel (Eucl dx) (Eucl dy) :=
    (π.condKernel.map V).comap U.symm U.symm.continuous.measurable
  have hκ₁_comp : κ₁ ∘ₘ (μ.map U) = ν.map V := by
    ext s hs
    rw [Measure.bind_apply hs κ₁.aemeasurable,
      lintegral_map (Kernel.measurable_coe κ₁ hs) hU_meas,
      Measure.map_apply hV_meas hs, ← hπ.condKernel_comp,
      Measure.bind_apply (hV_meas hs) π.condKernel.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.comap_apply, U.symm_apply_apply, Kernel.map_apply _ hV_meas,
      Measure.map_apply hV_meas hs]
  let π' : Measure (Eucl dx × Eucl dy) := (μ.map U) ⊗ₘ κ₁
  have hπ' : TauCeti.IsCoupling π' (μ.map U) (ν.map V) :=
    (TauCeti.isCoupling_compProd_iff (μ.map U) κ₁).2 hκ₁_comp
  let _ : IsFiniteMeasure π' := hπ'.isFiniteMeasure
  have hcond_ae_U : ∀ᵐ x' ∂(μ.map U), π'.condKernel x' = κ₁ x' :=
    ((hπ'.ae_eq_condKernel_iff_compProd_eq κ₁).2 rfl).symm
  have hcond_ae : ∀ᵐ x ∂μ, condMeanMap π' (U x) = V (condMeanMap π x) := by
    filter_upwards [ae_of_ae_map hU_meas.aemeasurable hcond_ae_U] with x hx
    rw [condMeanMap_apply, hx, Kernel.comap_apply, U.symm_apply_apply,
      Kernel.map_apply _ hV_meas,
      integral_map (f := fun y : Eucl dy ↦ y) hV_meas.aemeasurable aestronglyMeasurable_id,
      show (fun x_1 : Eucl dy ↦ V x_1) = fun x_1 ↦ V.toContinuousLinearEquiv x_1 from rfl,
      V.toContinuousLinearEquiv.integral_comp_comm, condMeanMap_apply]
    rfl
  have hm'_meas : Measurable (condMeanMap π') := by
    rw [funext (condMeanMap_apply π')]
    exact measurable_id.stronglyMeasurable.integral_kernel.measurable
  have hobj_eq : wigwMapObj (μ.map U) (condMeanMap π') = wigwMapObj μ (condMeanMap π) := by
    have hprod : (μ.map U).prod (μ.map U) = (μ.prod μ).map (Prod.map U U) :=
      Measure.map_prod_map μ μ hU_meas hU_meas
    have hmeas_int : Measurable (fun q : Eucl dx × Eucl dx ↦
        (⟪q.1, q.2⟫ - ⟪condMeanMap π' q.1, condMeanMap π' q.2⟫) ^ 2) :=
      ((continuous_inner.measurable.sub
        (continuous_inner.measurable.comp
          ((hm'_meas.comp measurable_fst).prodMk (hm'_meas.comp measurable_snd)))).pow_const 2)
    rw [wigwMapObj_def, hprod,
      integral_map (hU_meas.prodMap hU_meas).aemeasurable hmeas_int.aestronglyMeasurable,
      wigwMapObj_def]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcond_ae,
      Measure.quasiMeasurePreserving_snd.ae hcond_ae] with p hp1 hp2
    change (⟪U p.1, U p.2⟫ - ⟪condMeanMap π' (U p.1), condMeanMap π' (U p.2)⟫) ^ 2 = _
    rw [U.inner_map_map, hp1, hp2, V.inner_map_map]
  rw [wigwSq_def, ← hobj_eq]
  refine csInf_le ⟨0, ?_⟩ ⟨π', hπ', rfl⟩
  rintro _ ⟨γ, _, rfl⟩
  dsimp only
  rw [wigwMapObj_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Orthogonal invariance of barycentric weak inner-product GW: for probability measures $\mu$ on
$\mathbb{R}^{d_x}$ and $\nu$ on $\mathbb{R}^{d_y}$ and orthogonal transformations
$U \in O(d_x)$, $V \in O(d_y)$, pushing forward along $U$ and $V$ preserves both `wigwSq` and
`wigw`. -/
theorem wigw_map_linearIsometryEquiv {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (U : Eucl dx ≃ₗᵢ[ℝ] Eucl dx) (V : Eucl dy ≃ₗᵢ[ℝ] Eucl dy) :
    wigwSq (μ.map U) (ν.map V) = wigwSq μ ν ∧
      wigw (μ.map U) (ν.map V) = wigw μ ν := by
  have _ : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff U.continuous.measurable.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (ν.map V) :=
    (Measure.isProbabilityMeasure_map_iff V.continuous.measurable.aemeasurable).mpr inferInstance
  have h1 := wigwSq_map_linearIsometryEquiv_le (μ := μ) (ν := ν) U V
  have h2 := wigwSq_map_linearIsometryEquiv_le (μ := μ.map U) (ν := ν.map V) U.symm V.symm
  have hU_inv : (μ.map U).map U.symm = μ := by
    rw [Measure.map_map U.symm.continuous.measurable U.continuous.measurable]
    have hid : (U.symm : Eucl dx → Eucl dx) ∘ U = id := funext U.symm_apply_apply
    rw [hid, Measure.map_id]
  have hV_inv : (ν.map V).map V.symm = ν := by
    rw [Measure.map_map V.symm.continuous.measurable V.continuous.measurable]
    have hid : (V.symm : Eucl dy → Eucl dy) ∘ V = id := funext V.symm_apply_apply
    rw [hid, Measure.map_id]
  rw [hU_inv, hV_inv] at h2
  have heq : wigwSq (μ.map U) (ν.map V) = wigwSq μ ν := le_antisymm h1 h2
  exact ⟨heq, by rw [wigw_def, wigw_def, heq]⟩

end ZeroSetAndInvariance

/-! ### Section 6: Convex-order projection, target monotonicity, and minimizer realization -/

section ProjectionAndExistence

/-- Exact projection in convex order: for every $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
$\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu) =
\inf_{\eta \in \mathcal{P}_2(\mathbb{R}^{d_y}),\ \eta \preceq_{\mathrm{cx}} \nu}
\mathrm{IGW}^2(\mu, \eta)$. -/
theorem wigwSq_eq_projection_convexOrder {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    wigwSq μ ν =
      sInf ((fun η : Measure (Eucl dy) ↦ igwSq μ η) ''
        { η | IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧
          ConvexOrder η ν }) := by
  set P : Set (Measure (Eucl dy)) :=
    { η | IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν }
  have hν_P : ν ∈ P := ⟨inferInstance, hν, ConvexOrder.refl (hasFiniteFirstMoment_of_memLp_two hν)⟩
  have hP_bdd : BddBelow ((fun η : Measure (Eucl dy) ↦ igwSq μ η) '' P) :=
    ⟨0, by rintro _ ⟨η, _, rfl⟩; exact igwSq_nonneg_local μ η⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ν, hν_P, rfl⟩ ?_
    rintro _ ⟨η, ⟨hη_prob, hη_lp, hη_cx⟩, rfl⟩
    let _ : IsProbabilityMeasure η := hη_prob
    dsimp only
    rw [igwSq_def]
    refine le_csInf ⟨_, μ.prod η, TauCeti.isCoupling_prod μ η, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hadm_η, _⟩ := condMeanMap_mem_admissibleMapSet hη_lp hγ
    obtain ⟨hm_meas, hm_lp, hm_cx⟩ := isAdmissibleMeanMap_iff.mp hadm_η
    have hadm_ν : IsAdmissibleMeanMap μ ν (condMeanMap γ) :=
      isAdmissibleMeanMap_iff.mpr ⟨hm_meas, hm_lp, hm_cx.trans hη_cx⟩
    have hle1 : wigwSq μ ν ≤ wigwMapObj μ (condMeanMap γ) := by
      rw [wigwSq_eq_sInf_isAdmissibleMeanMap hν]
      refine csInf_le ⟨0, ?_⟩ ⟨condMeanMap γ, hadm_ν, rfl⟩
      rintro _ ⟨f, _, rfl⟩
      rw [wigwMapObj_def]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    exact hle1.trans (wigwMapObj_condMeanMap_le_igwCouplingObj hμ hη_lp hγ).2
  · rw [wigwSq_eq_sInf_isAdmissibleMeanMap hν]
    obtain ⟨m₀, hm₀⟩ := admissibleMapSet_nonempty (μ := μ) hν
    let f₀ : Eucl dx → Eucl dy := (Lp.aestronglyMeasurable m₀).mk m₀
    have hf₀_ae : (m₀ : Eucl dx → Eucl dy) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable m₀).ae_eq_mk
    have hf₀_adm : IsAdmissibleMeanMap μ ν f₀ := isAdmissibleMeanMap_iff.mpr
      ⟨(Lp.aestronglyMeasurable m₀).measurable_mk, (Lp.memLp m₀).ae_eq hf₀_ae,
        lpPushforward_eq_map_of_ae_eq m₀ hf₀_ae ▸ mem_admissibleMapSet_iff.mp hm₀⟩
    refine le_csInf ⟨_, f₀, hf₀_adm, rfl⟩ ?_
    rintro _ ⟨m, hadm, rfl⟩
    obtain ⟨hm_meas, hm_lp, hm_cx⟩ := isAdmissibleMeanMap_iff.mp hadm
    let η : Measure (Eucl dy) := μ.map m
    have hη_P : η ∈ P :=
      ⟨(Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance,
       (memLp_map_measure_iff aestronglyMeasurable_id hm_meas.aemeasurable).mpr hm_lp,
       hm_cx⟩
    obtain ⟨hcoup, hobj_eq⟩ := isCoupling_graph_and_igwCouplingObj (μ := μ) hm_meas
    have higw_le : igwSq μ η ≤ wigwMapObj μ m := by
      rw [igwSq_def, ← hobj_eq]
      refine csInf_le ⟨0, ?_⟩ ⟨μ.map fun x ↦ (x, m x), hcoup, rfl⟩
      rintro _ ⟨γ, _, rfl⟩
      rw [igwCouplingObj_def]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    exact (csInf_le hP_bdd ⟨η, hη_P, rfl⟩).trans higw_le

/-- Monotonicity under target martingale refinement: for $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$
and $\nu, \widetilde{\nu} \in \mathcal{P}_2(\mathbb{R}^{d_y})$ with
$\nu \preceq_{\mathrm{cx}} \widetilde{\nu}$, one has
$\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \widetilde{\nu}) \le \mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu)$
and $\mathrm{wIGW}_{\mathrm{bar}}(\mu, \widetilde{\nu}) \le \mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu)$.
-/
theorem wigw_antitone_target_convexOrder {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν νTilde : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure νTilde]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    (hνTilde : MemLp (id : Eucl dy → Eucl dy) 2 νTilde)
    (hcx : ConvexOrder ν νTilde) :
    wigwSq μ νTilde ≤ wigwSq μ ν ∧ wigw μ νTilde ≤ wigw μ ν := by
  have hsq : wigwSq μ νTilde ≤ wigwSq μ ν := by
    rw [wigwSq_eq_projection_convexOrder hμ hνTilde, wigwSq_eq_projection_convexOrder hμ hν]
    refine csInf_le_csInf
      ⟨0, by rintro _ ⟨η, _, rfl⟩; exact igwSq_nonneg_local μ η⟩
      ⟨_, ν, ⟨inferInstance, hν, ConvexOrder.refl (hasFiniteFirstMoment_of_memLp_two hν)⟩, rfl⟩
      (Set.image_mono fun η ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hcx⟩)
  exact ⟨hsq, by rw [wigw_def, wigw_def]; exact Real.sqrt_le_sqrt hsq⟩

/-- Comparison with ordinary IGW: for every $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and
$\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
$\mathrm{wIGW}_{\mathrm{bar}}^2(\mu, \nu) \le \mathrm{IGW}^2(\mu, \nu)$ and
$\mathrm{wIGW}_{\mathrm{bar}}(\mu, \nu) \le \mathrm{IGW}(\mu, \nu)$. -/
theorem wigw_le_igw {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    wigwSq μ ν ≤ igwSq μ ν ∧ wigw μ ν ≤ igw μ ν := by
  have hsq : wigwSq μ ν ≤ igwSq μ ν := by
    rw [wigwSq_eq_projection_convexOrder hμ hν]
    exact csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact igwSq_nonneg_local μ η⟩
      ⟨ν, ⟨inferInstance, hν, ConvexOrder.refl (hasFiniteFirstMoment_of_memLp_two hν)⟩, rfl⟩
  exact ⟨hsq, by rw [wigw_def, igw_def]; exact Real.sqrt_le_sqrt hsq⟩

/-- Forward realization from an optimal barycentric map $m^\star \in \mathcal{C}_\nu$:
its pushforward law $\eta^\star = (m^\star)_\# \mu$ minimizes the convex-order projection problem,
the deterministic graph coupling $(\mathrm{id}, m^\star)_\# \mu$ minimizes the ordinary IGW
coupling problem between $\mu$ and $\eta^\star$, a centered Strassen Markov kernel $\kappa^\star$
pushing $\eta^\star$ to $\nu$ exists, and for every Borel representative $m_0$ of $m^\star$ (in
particular $m^\star$ itself) and every centered Markov kernel $\kappa$ from $\eta^\star$ to $\nu$,
the glued measure $\mu \otimes (\kappa \circ m_0)$ belongs to $\Pi(\mu, \nu)$, has conditional mean
$m^\star$ almost everywhere, and minimizes the coupling primal. -/
theorem wigw_forward_realization {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {mStar : Lp (Eucl dy) 2 μ} (hmStar : mStar ∈ admissibleMapSet μ ν)
    (hmin_m : IsMinOn wigwLpObj (admissibleMapSet μ ν) mStar) :
    let P := { η : Measure (Eucl dy) |
      IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν }
    let ηStar := lpPushforward mStar
    ηStar ∈ P ∧
    IsMinOn (igwSq μ) P ηStar ∧
    igwSq μ ηStar = wigwSq μ ν ∧
    TauCeti.IsCoupling (μ.map fun x ↦ (x, mStar x)) μ ηStar ∧
    IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar }
      (μ.map fun x ↦ (x, mStar x)) ∧
    igwCouplingObj (μ.map fun x ↦ (x, mStar x)) = wigwSq μ ν ∧
    (∃ κStar : Kernel (Eucl dy) (Eucl dy),
      IsMarkovKernel κStar ∧ κStar ∘ₘ ηStar = ν ∧ ∀ᵐ z ∂ηStar, ∫ y, y ∂(κStar z) = z) ∧
    ∀ {mRep : Eucl dx → Eucl dy} (hm_meas : Measurable mRep),
      mRep =ᵐ[μ] (mStar : Eucl dx → Eucl dy) →
      ∀ (κ : Kernel (Eucl dy) (Eucl dy)) [IsMarkovKernel κ],
        κ ∘ₘ ηStar = ν → (∀ᵐ z ∂ηStar, ∫ y, y ∂(κ z) = z) →
        TauCeti.IsCoupling (μ ⊗ₘ κ.comap mRep hm_meas) μ ν ∧
        condMeanMap (μ ⊗ₘ κ.comap mRep hm_meas) =ᵐ[μ] (mStar : Eucl dx → Eucl dy) ∧
        IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π)) { π | TauCeti.IsCoupling π μ ν }
          (μ ⊗ₘ κ.comap mRep hm_meas) ∧
        wigwMapObj μ (condMeanMap (μ ⊗ₘ κ.comap mRep hm_meas)) = wigwSq μ ν := by
  intro P ηStar
  have hm_meas0 : Measurable (mStar : Eucl dx → Eucl dy) := mStar.1.measurable
  have hη_prob : IsProbabilityMeasure ηStar := by
    dsimp only [ηStar]
    rw [lpPushforward_def]
    exact (Measure.isProbabilityMeasure_map_iff hm_meas0.aemeasurable).mpr inferInstance
  have hη_lp : MemLp (id : Eucl dy → Eucl dy) 2 ηStar := by
    dsimp only [ηStar]
    rw [lpPushforward_def]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm_meas0.aemeasurable).mpr
      (Lp.memLp mStar)
  have hη_cx : ConvexOrder ηStar ν := mem_admissibleMapSet_iff.mp hmStar
  have hη_P : ηStar ∈ P := ⟨hη_prob, hη_lp, hη_cx⟩
  have hm_opt : wigwLpObj mStar = wigwSq μ ν := by
    rw [wigwSq_eq_sInf_admissibleMapSet hν]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, mStar, hmStar, rfl⟩ ?_
      rintro _ ⟨m, hm, rfl⟩
      exact isMinOn_iff.mp hmin_m m hm
    · refine csInf_le ⟨0, ?_⟩ ⟨mStar, hmStar, rfl⟩
      rintro _ ⟨m, _, rfl⟩
      rw [wigwLpObj_def, wigwMapObj_def]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hcoup_graph, hobj_graph⟩ := isCoupling_graph_and_igwCouplingObj (μ := μ) hm_meas0
  have hcoup_η : TauCeti.IsCoupling (μ.map fun x ↦ (x, mStar x)) μ ηStar := by
    simpa only [ηStar, lpPushforward_def] using hcoup_graph
  have hobj_graph_eq : igwCouplingObj (μ.map fun x ↦ (x, mStar x)) = wigwSq μ ν := by
    rw [hobj_graph, ← wigwLpObj_def, hm_opt]
  have higw_le_W : igwSq μ ηStar ≤ wigwSq μ ν := by
    rw [igwSq_def, ← hobj_graph_eq]
    refine csInf_le ⟨0, ?_⟩ ⟨μ.map fun x ↦ (x, mStar x), hcoup_η, rfl⟩
    rintro _ ⟨γ, _, rfl⟩
    rw [igwCouplingObj_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hW_le_P : ∀ η ∈ P, wigwSq μ ν ≤ igwSq μ η := by
    intro η hη
    rw [wigwSq_eq_projection_convexOrder hμ hν]
    exact csInf_le ⟨0, by rintro _ ⟨η', _, rfl⟩; exact igwSq_nonneg_local μ η'⟩ ⟨η, hη, rfl⟩
  have higw_eq_W : igwSq μ ηStar = wigwSq μ ν :=
    le_antisymm higw_le_W (hW_le_P ηStar hη_P)
  have hmin_P : IsMinOn (igwSq μ) P ηStar :=
    isMinOn_iff.mpr fun η hη ↦ higw_eq_W.le.trans (hW_le_P η hη)
  have hmin_graph : IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar }
      (μ.map fun x ↦ (x, mStar x)) := by
    refine isMinOn_iff.mpr fun γ hγ ↦ ?_
    rw [hobj_graph_eq, ← higw_eq_W, igwSq_def]
    refine csInf_le ⟨0, ?_⟩ ⟨γ, hγ, rfl⟩
    rintro _ ⟨γ', _, rfl⟩
    rw [igwCouplingObj_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  let _ : IsProbabilityMeasure ηStar := hη_prob
  obtain ⟨κStar, hκStar_dil⟩ :=
    (strassen_characterization (hasFiniteFirstMoment_of_memLp_two hη_lp)
      (hasFiniteFirstMoment_of_memLp_two hν)).2.2.2.1.mp hη_cx
  have hex_κ : ∃ κStar : Kernel (Eucl dy) (Eucl dy),
      IsMarkovKernel κStar ∧ κStar ∘ₘ ηStar = ν ∧ ∀ᵐ z ∂ηStar, ∫ y, y ∂(κStar z) = z :=
    ⟨κStar, hκStar_dil.isMarkovKernel, hκStar_dil.comp_eq,
      hκStar_dil.ae_barycenter.mono fun _ hz ↦ hz.2⟩
  refine ⟨hη_P, hmin_P, higw_eq_W, hcoup_η, hmin_graph, hobj_graph_eq, hex_κ, ?_⟩
  intro mRep hm_meas hm_ae κ _ hκ_comp hκ_bary
  have hmap_eq : μ.map mRep = ηStar :=
    (lpPushforward_eq_map_of_ae_eq mStar hm_ae.symm).symm
  obtain ⟨hπ, hcond_rep, hobj_rep⟩ := strassen_gluing_of_measurable_map hm_meas
    (hmap_eq.symm ▸ hκ_comp) (hmap_eq.symm ▸ hκ_bary)
  have hcond_star : condMeanMap (μ ⊗ₘ κ.comap mRep hm_meas) =ᵐ[μ] (mStar : Eucl dx → Eucl dy) :=
    hcond_rep.trans hm_ae
  have hval_π : wigwMapObj μ (condMeanMap (μ ⊗ₘ κ.comap mRep hm_meas)) = wigwSq μ ν := by
    rw [hobj_rep, wigwMapObj_congr_ae_local hm_ae, ← wigwLpObj_def, hm_opt]
  have hmin_π : IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π))
      { π | TauCeti.IsCoupling π μ ν } (μ ⊗ₘ κ.comap mRep hm_meas) := by
    refine isMinOn_iff.mpr fun π hπ' ↦ ?_
    change wigwMapObj μ (condMeanMap (μ ⊗ₘ κ.comap mRep hm_meas)) ≤
      wigwMapObj μ (condMeanMap π)
    rw [hval_π, wigwSq_def]
    refine csInf_le ⟨0, ?_⟩ ⟨π, hπ', rfl⟩
    rintro _ ⟨π'', _, rfl⟩
    dsimp only
    rw [wigwMapObj_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨hπ, hcond_star, hmin_π, hval_π⟩

/-- Converse reconstruction from an optimal convex-order projection law $\eta^\star$:
an inner ordinary-IGW optimal coupling $\gamma^\star \in \Pi(\mu, \eta^\star)$ exists, and for
every inner optimizer $\gamma^\star$ and every Markov disintegration kernel $\gamma_K$ satisfying
$\mu \otimes \gamma_K = \gamma^\star$ (in particular $\gamma^\star.\mathrm{condKernel}$ yielding
`condMeanMap γStar`), the conditional mean map $\widehat{m}(x) = \int z \, d(\gamma_K(x))(z)$ is
admissible, minimizes the barycentric map problem, pushes $\mu$ to an optimal projection law, and
glues via any centered Strassen Markov kernel from $\widehat{m}_\# \mu$ to $\nu$ into an optimal
coupling in $\Pi(\mu, \nu)$. -/
theorem wigw_converse_reconstruction {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν)
    {ηStar : Measure (Eucl dy)}
    (hη_mem : ηStar ∈ { η : Measure (Eucl dy) |
      IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν })
    (hmin_η : IsMinOn (igwSq μ) { η : Measure (Eucl dy) |
      IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν } ηStar) :
    (∃ γStar : Measure (Eucl dx × Eucl dy),
      TauCeti.IsCoupling γStar μ ηStar ∧
      IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar } γStar ∧
      igwCouplingObj γStar = wigwSq μ ν) ∧
    ∀ {γStar : Measure (Eucl dx × Eucl dy)},
      TauCeti.IsCoupling γStar μ ηStar →
      IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar } γStar →
      ∀ (γK : Kernel (Eucl dx) (Eucl dy)) [IsMarkovKernel γK],
        μ ⊗ₘ γK = γStar →
        let mHat : Eucl dx → Eucl dy := fun x ↦ ∫ z, z ∂(γK x)
        mHat =ᵐ[μ] condMeanMap γStar ∧
        IsAdmissibleMeanMap μ ν mHat ∧
        wigwMapObj μ mHat = wigwSq μ ν ∧
        (∃ mHatLp ∈ admissibleMapSet μ ν,
          (mHatLp : Eucl dx → Eucl dy) =ᵐ[μ] mHat ∧
          IsMinOn wigwLpObj (admissibleMapSet μ ν) mHatLp ∧
          wigwLpObj mHatLp = wigwSq μ ν) ∧
        IsMinOn (igwSq μ) { η : Measure (Eucl dy) |
          IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν }
          (μ.map mHat) ∧
        (∃ κHat : Kernel (Eucl dy) (Eucl dy),
          IsMarkovKernel κHat ∧ κHat ∘ₘ (μ.map mHat) = ν ∧
          ∀ᵐ z ∂(μ.map mHat), ∫ y, y ∂(κHat z) = z) ∧
        ∀ (hm_meas : Measurable mHat) (κ : Kernel (Eucl dy) (Eucl dy)) [IsMarkovKernel κ],
          κ ∘ₘ (μ.map mHat) = ν → (∀ᵐ z ∂(μ.map mHat), ∫ y, y ∂(κ z) = z) →
          TauCeti.IsCoupling (μ ⊗ₘ κ.comap mHat hm_meas) μ ν ∧
          condMeanMap (μ ⊗ₘ κ.comap mHat hm_meas) =ᵐ[μ] mHat ∧
          IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π)) { π | TauCeti.IsCoupling π μ ν }
            (μ ⊗ₘ κ.comap mHat hm_meas) ∧
          wigwMapObj μ (condMeanMap (μ ⊗ₘ κ.comap mHat hm_meas)) = wigwSq μ ν := by
  obtain ⟨hη_prob, hη_lp, hη_cx⟩ := hη_mem
  let _ : IsProbabilityMeasure ηStar := hη_prob
  have higw_eq_W : igwSq μ ηStar = wigwSq μ ν := by
    rw [wigwSq_eq_projection_convexOrder hμ hν]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, ηStar, ⟨hη_prob, hη_lp, hη_cx⟩, rfl⟩ ?_
      rintro _ ⟨η, hη, rfl⟩
      exact isMinOn_iff.mp hmin_η η hη
    · exact csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact igwSq_nonneg_local μ η⟩
        ⟨ηStar, ⟨hη_prob, hη_lp, hη_cx⟩, rfl⟩
  obtain ⟨γ₀, hγ₀, hmin_γ₀, hval_γ₀⟩ := igw_exists_minimizer hμ hη_lp
  refine ⟨⟨γ₀, hγ₀, hmin_γ₀, hval_γ₀.trans higw_eq_W⟩, ?_⟩
  intro γStar hγStar hmin_γ γK _ hγK_eq mHat
  let _ : IsFiniteMeasure γStar := hγStar.isFiniteMeasure
  have hγ_val : igwCouplingObj γStar = wigwSq μ ν := by
    rw [← higw_eq_W, igwSq_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, γStar, hγStar, rfl⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      exact isMinOn_iff.mp hmin_γ γ hγ
    · refine csInf_le ⟨0, ?_⟩ ⟨γStar, hγStar, rfl⟩
      rintro _ ⟨γ, _, rfl⟩
      rw [igwCouplingObj_def]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  have hae_K : γK =ᵐ[μ] γStar.condKernel :=
    (hγStar.ae_eq_condKernel_iff_compProd_eq γK).2 hγK_eq
  have hmHat_ae_cond : mHat =ᵐ[μ] condMeanMap γStar := by
    filter_upwards [hae_K] with x hx
    dsimp only [mHat]
    rw [hx, condMeanMap_apply]
  have hmHat_meas : Measurable mHat :=
    measurable_id.stronglyMeasurable.integral_kernel.measurable
  obtain ⟨hadm_cond_η, _⟩ := condMeanMap_mem_admissibleMapSet hη_lp hγStar
  obtain ⟨_, hcond_lp, hcond_cx_η⟩ := isAdmissibleMeanMap_iff.mp hadm_cond_η
  have hmHat_lp : MemLp mHat 2 μ := hcond_lp.ae_eq hmHat_ae_cond.symm
  have hmHat_cx : ConvexOrder (μ.map mHat) ν := by
    rw [Measure.map_congr hmHat_ae_cond]
    exact hcond_cx_η.trans hη_cx
  have hadm_mHat : IsAdmissibleMeanMap μ ν mHat :=
    isAdmissibleMeanMap_iff.mpr ⟨hmHat_meas, hmHat_lp, hmHat_cx⟩
  let mHatLp : Lp (Eucl dy) 2 μ := hmHat_lp.toLp mHat
  have hmHatLp_ae : (mHatLp : Eucl dx → Eucl dy) =ᵐ[μ] mHat := hmHat_lp.coeFn_toLp
  have hmHatLp_mem : mHatLp ∈ admissibleMapSet μ ν := by
    rw [mem_admissibleMapSet_iff, lpPushforward_eq_map_of_ae_eq mHatLp hmHatLp_ae]
    exact hmHat_cx
  have hmHat_le : wigwMapObj μ mHat ≤ wigwSq μ ν := by
    rw [wigwMapObj_congr_ae_local hmHat_ae_cond, ← hγ_val]
    exact (wigwMapObj_condMeanMap_le_igwCouplingObj hμ hη_lp hγStar).2
  have hW_le_m : ∀ m ∈ admissibleMapSet μ ν, wigwSq μ ν ≤ wigwLpObj m := by
    intro m hm
    rw [wigwSq_eq_sInf_admissibleMapSet hν]
    refine csInf_le ⟨0, ?_⟩ ⟨m, hm, rfl⟩
    rintro _ ⟨m', _, rfl⟩
    rw [wigwLpObj_def, wigwMapObj_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hmHat_lp_eq_m : wigwLpObj mHatLp = wigwMapObj μ mHat := by
    rw [wigwLpObj_def]
    exact wigwMapObj_congr_ae_local hmHatLp_ae
  have hmHat_val : wigwMapObj μ mHat = wigwSq μ ν :=
    le_antisymm hmHat_le ((hW_le_m mHatLp hmHatLp_mem).trans_eq hmHat_lp_eq_m)
  have hmin_mHatLp : IsMinOn wigwLpObj (admissibleMapSet μ ν) mHatLp := by
    refine isMinOn_iff.mpr fun m hm ↦ ?_
    rw [hmHat_lp_eq_m, hmHat_val]
    exact hW_le_m m hm
  have hfwd := wigw_forward_realization hμ hν hmHatLp_mem hmin_mHatLp
  have hmap_push : lpPushforward mHatLp = μ.map mHat :=
    lpPushforward_eq_map_of_ae_eq mHatLp hmHatLp_ae
  have hmin_proj_hat : IsMinOn (igwSq μ) { η : Measure (Eucl dy) |
      IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν }
      (μ.map mHat) := hmap_push ▸ hfwd.2.1
  have hex_κHat : ∃ κHat : Kernel (Eucl dy) (Eucl dy),
      IsMarkovKernel κHat ∧ κHat ∘ₘ (μ.map mHat) = ν ∧
      ∀ᵐ z ∂(μ.map mHat), ∫ y, y ∂(κHat z) = z := hmap_push ▸ hfwd.2.2.2.2.2.2.1
  refine ⟨hmHat_ae_cond, hadm_mHat, hmHat_val,
    ⟨mHatLp, hmHatLp_mem, hmHatLp_ae, hmin_mHatLp, hmHat_lp_eq_m.trans hmHat_val⟩,
    hmin_proj_hat, hex_κHat, ?_⟩
  intro hm_meas' κ _ hκ_comp hκ_bary
  obtain ⟨hπ, hcond_ae, hmin_π, hval_π⟩ := hfwd.2.2.2.2.2.2.2 hm_meas' hmHatLp_ae.symm κ
    (hmap_push.symm ▸ hκ_comp) (hmap_push.symm ▸ hκ_bary)
  exact ⟨hπ, hcond_ae.trans hmHatLp_ae, hmin_π, hval_π⟩

/-- Complete existence of minimizers and Strassen coupling realization in $\mathcal{P}_2$:
for $\mu \in \mathcal{P}_2(\mathbb{R}^{d_x})$ and $\nu \in \mathcal{P}_2(\mathbb{R}^{d_y})$,
(a) the map problem over $\mathcal{C}_\nu$, the coupling problem over $\Pi(\mu, \nu)$, and the
convex-order projection problem over $\{ \eta \in \mathcal{P}_2(\mathbb{R}^{d_y}) : \eta
\preceq_{\mathrm{cx}} \nu \}$ all admit minimizers with common optimal value `wigwSq μ ν`;
(b) every optimal map $m^\star \in \mathcal{C}_\nu$ pushes $\mu$ to an optimal projection law
$\eta^\star = (m^\star)_\# \mu$ with optimal deterministic coupling $(\mathrm{id}, m^\star)_\# \mu$,
and glues via any centered Strassen Markov kernel from $\eta^\star$ to $\nu$ (which exists) into an
optimal coupling $\pi^\star \in \Pi(\mu, \nu)$ realizing $m^\star$ as `condMeanMap πStar`; and
(c) conversely, every optimal projection law $\eta^\star$ admits an optimal ordinary-IGW coupling
$\gamma^\star \in \Pi(\mu, \eta^\star)$, and for every such $\gamma^\star$ and every Markov
disintegration $\mu \otimes \gamma_K = \gamma^\star$, the conditional mean map
$\widehat{m}(x) = \int z \, d(\gamma_K(x))(z)$ minimizes the map problem and glues via Strassen's
theorem to an optimal coupling in $\Pi(\mu, \nu)$. -/
theorem wigw_existence_and_gluing {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    let P := { η : Measure (Eucl dy) |
      IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧ ConvexOrder η ν }
    ((∃ mStar ∈ admissibleMapSet μ ν,
        IsMinOn wigwLpObj (admissibleMapSet μ ν) mStar ∧ wigwLpObj mStar = wigwSq μ ν) ∧
      (∃ πStar : Measure (Eucl dx × Eucl dy),
        TauCeti.IsCoupling πStar μ ν ∧
        IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π)) { π | TauCeti.IsCoupling π μ ν } πStar ∧
        wigwMapObj μ (condMeanMap πStar) = wigwSq μ ν) ∧
      (∃ ηStar ∈ P, IsMinOn (igwSq μ) P ηStar ∧ igwSq μ ηStar = wigwSq μ ν)) ∧
    (∀ mStar ∈ admissibleMapSet μ ν, IsMinOn wigwLpObj (admissibleMapSet μ ν) mStar →
      let ηStar := lpPushforward mStar
      ηStar ∈ P ∧ IsMinOn (igwSq μ) P ηStar ∧
      TauCeti.IsCoupling (μ.map fun x ↦ (x, mStar x)) μ ηStar ∧
      IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar }
        (μ.map fun x ↦ (x, mStar x)) ∧
      (∃ κStar : Kernel (Eucl dy) (Eucl dy),
        IsMarkovKernel κStar ∧ κStar ∘ₘ ηStar = ν ∧ ∀ᵐ z ∂ηStar, ∫ y, y ∂(κStar z) = z) ∧
      (∀ (κ : Kernel (Eucl dy) (Eucl dy)) [IsMarkovKernel κ],
        κ ∘ₘ ηStar = ν → (∀ᵐ z ∂ηStar, ∫ y, y ∂(κ z) = z) →
        TauCeti.IsCoupling (μ ⊗ₘ κ.comap mStar mStar.1.measurable) μ ν ∧
        condMeanMap (μ ⊗ₘ κ.comap mStar mStar.1.measurable) =ᵐ[μ] (mStar : Eucl dx → Eucl dy) ∧
        IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π)) { π | TauCeti.IsCoupling π μ ν }
          (μ ⊗ₘ κ.comap mStar mStar.1.measurable)) ∧
      (∃ πStar : Measure (Eucl dx × Eucl dy),
        TauCeti.IsCoupling πStar μ ν ∧ condMeanMap πStar =ᵐ[μ] (mStar : Eucl dx → Eucl dy) ∧
        IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π)) { π | TauCeti.IsCoupling π μ ν } πStar)) ∧
    (∀ ηStar ∈ P, IsMinOn (igwSq μ) P ηStar →
      (∃ γStar : Measure (Eucl dx × Eucl dy),
        TauCeti.IsCoupling γStar μ ηStar ∧
        IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar } γStar) ∧
      ∀ γStar : Measure (Eucl dx × Eucl dy),
        TauCeti.IsCoupling γStar μ ηStar →
        IsMinOn igwCouplingObj { γ | TauCeti.IsCoupling γ μ ηStar } γStar →
        ∀ (γK : Kernel (Eucl dx) (Eucl dy)) [IsMarkovKernel γK],
          μ ⊗ₘ γK = γStar →
          let mHat : Eucl dx → Eucl dy := fun x ↦ ∫ z, z ∂(γK x)
          IsAdmissibleMeanMap μ ν mHat ∧ wigwMapObj μ mHat = wigwSq μ ν ∧
          (∃ mHatLp ∈ admissibleMapSet μ ν,
            (mHatLp : Eucl dx → Eucl dy) =ᵐ[μ] mHat ∧
            IsMinOn wigwLpObj (admissibleMapSet μ ν) mHatLp) ∧
          (∃ κHat : Kernel (Eucl dy) (Eucl dy),
            IsMarkovKernel κHat ∧ κHat ∘ₘ (μ.map mHat) = ν ∧
            ∀ᵐ z ∂(μ.map mHat), ∫ y, y ∂(κHat z) = z) ∧
          ∀ (hm_meas : Measurable mHat) (κ : Kernel (Eucl dy) (Eucl dy)) [IsMarkovKernel κ],
            κ ∘ₘ (μ.map mHat) = ν → (∀ᵐ z ∂(μ.map mHat), ∫ y, y ∂(κ z) = z) →
            TauCeti.IsCoupling (μ ⊗ₘ κ.comap mHat hm_meas) μ ν ∧
            condMeanMap (μ ⊗ₘ κ.comap mHat hm_meas) =ᵐ[μ] mHat ∧
            IsMinOn (fun π ↦ wigwMapObj μ (condMeanMap π)) { π | TauCeti.IsCoupling π μ ν }
              (μ ⊗ₘ κ.comap mHat hm_meas)) := by
  intro P
  obtain ⟨mStar₀, hmStar₀, hmin_m₀, hval_m₀⟩ := wigw_exists_map_minimizer hμ hν
  have hfwd₀ := wigw_forward_realization hμ hν hmStar₀ hmin_m₀
  obtain ⟨κ₀, hκ₀_mk, hκ₀_comp, hκ₀_bary⟩ := hfwd₀.2.2.2.2.2.2.1
  let _ : IsMarkovKernel κ₀ := hκ₀_mk
  obtain ⟨hπ₀, _, hmin_π₀, hval_π₀⟩ :=
    hfwd₀.2.2.2.2.2.2.2 mStar₀.1.measurable EventuallyEq.rfl κ₀ hκ₀_comp hκ₀_bary
  refine ⟨⟨⟨mStar₀, hmStar₀, hmin_m₀, hval_m₀⟩,
      ⟨_, hπ₀, hmin_π₀, hval_π₀⟩,
      ⟨lpPushforward mStar₀, hfwd₀.1, hfwd₀.2.1, hfwd₀.2.2.1⟩⟩,
    fun mStar hmStar hmin_m ↦ ?_,
    fun ηStar hη_mem hmin_η ↦ ?_⟩
  · have hfwd := wigw_forward_realization hμ hν hmStar hmin_m
    obtain ⟨κStar, hκ_mk, hκ_comp, hκ_bary⟩ := hfwd.2.2.2.2.2.2.1
    let _ : IsMarkovKernel κStar := hκ_mk
    obtain ⟨hπ_s, hcond_s, hmin_π_s, _⟩ :=
      hfwd.2.2.2.2.2.2.2 mStar.1.measurable EventuallyEq.rfl κStar hκ_comp hκ_bary
    refine ⟨hfwd.1, hfwd.2.1, hfwd.2.2.2.1, hfwd.2.2.2.2.1, hfwd.2.2.2.2.2.2.1,
      fun κ _ hcomp hbary ↦ ?_, ⟨_, hπ_s, hcond_s, hmin_π_s⟩⟩
    obtain ⟨h1, h2, h3, _⟩ := hfwd.2.2.2.2.2.2.2 mStar.1.measurable EventuallyEq.rfl κ hcomp hbary
    exact ⟨h1, h2, h3⟩
  · have hconv := wigw_converse_reconstruction hμ hν hη_mem hmin_η
    obtain ⟨γ₀, hγ₀, hmin_γ₀, _⟩ := hconv.1
    refine ⟨⟨γ₀, hγ₀, hmin_γ₀⟩, fun γStar hγStar hmin_γ γK _ hγK_eq ↦ ?_⟩
    have hc := hconv.2 hγStar hmin_γ γK hγK_eq
    obtain ⟨_, hadm, hval, ⟨mLp, hmLp_mem, hmLp_ae, hmLp_min, _⟩, _, hex_κ, hglue⟩ := hc
    refine ⟨hadm, hval, ⟨mLp, hmLp_mem, hmLp_ae, hmLp_min⟩, hex_κ,
      fun hm_meas κ _ hcomp hbary ↦ ?_⟩
    obtain ⟨h1, h2, h3, _⟩ := hglue hm_meas κ hcomp hbary
    exact ⟨h1, h2, h3⟩

end ProjectionAndExistence

end Papers.arxiv_2608_25145

end
