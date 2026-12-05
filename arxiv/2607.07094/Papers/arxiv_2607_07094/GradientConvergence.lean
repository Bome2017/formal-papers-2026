module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomei Sun, Anqiang Zhu, "A note on the
   first variation of the total mass", arXiv:2607.07094, https://arxiv.org/abs/2607.07094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2607_07094.Defs

import PaperLib.Analysis.Convex.LocallyUniformCompactness
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Uniform Gradient Convergence and Time Derivative of the $L_p$ Asplund Path

Formalization of Rockafellar's theorem on locally uniform convergence and uniform gradient
convergence on compact sets for pointwise convergent sequences of differentiable convex functions
(Theorem 2.1), together with the explicit time derivative of the
$L_p$ Asplund perturbation path $\varphi_t = \varphi \Box_p (\psi \cdot_p t)$ for $t > 0$ and
its right-hand derivative at $t = 0^+$ (Lemma 2.5).

## Main declarations

- `tendstoLocallyUniformlyOn_of_convexOn_tendsto`: pointwise convergence of convex functions on an
  open convex subset of a finite-dimensional real inner product space implies locally uniform
  convergence.
- `tendstoUniformlyOn_gradient_of_convexOn_tendsto`: uniform convergence of gradients on compact
  subsets for pointwise convergent differentiable convex functions.
- `tendstoUniformlyOn_gradient_of_convexOn_tendsto_nhdsWithin`: continuous-parameter version of
  uniform gradient convergence on compact subsets.

## Source correspondence

- `A_note_on_first_variation_of_logconcave_mass.tex`
  (`arXiv:2607.07094`): Section 2 (`\label{lem:dphitdt}`, and
  `\label{thm:gradunifconv}`).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2607_07094

/-! ### Locally Uniform Convergence and Uniform Gradient Convergence (Theorem 2.1) -/

section GradientUniformConvergence

/-- On an open convex subset `C` of a finite-dimensional real inner product space `E`, any point in
the `ℓ¹`-basis neighborhood around `x₀ ∈ C` of radius `δ > 0` lies in the convex hull of the
`2 * finrank ℝ E + 1` vertices `x₀` and `x₀ ± δ • b k`, yielding a uniform upper bound on any
convex function `u` on `C`. -/
private theorem apply_le_max_basis_vertices
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {x₀ : E} (hx₀ : x₀ ∈ C)
    {δ : ℝ} (hδ : 0 < δ)
    (hplus : ∀ k : Fin (Module.finrank ℝ E), x₀ + δ • Module.finBasis ℝ E k ∈ C)
    (hminus : ∀ k : Fin (Module.finrank ℝ E), x₀ - δ • Module.finBasis ℝ E k ∈ C)
    {u : E → ℝ} (hu : ConvexOn ℝ C u) {M : ℝ}
    (hu0 : u x₀ ≤ M)
    (huplus : ∀ k : Fin (Module.finrank ℝ E), u (x₀ + δ • Module.finBasis ℝ E k) ≤ M)
    (huminus : ∀ k : Fin (Module.finrank ℝ E), u (x₀ - δ • Module.finBasis ℝ E k) ≤ M)
    {z : E}
    (hz : ∑ k : Fin (Module.finrank ℝ E),
      |(Module.finBasis ℝ E).repr (z - x₀) k| < δ) :
    u z ≤ M := by
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → ℝ := fun k ↦ b.repr (z - x₀) k / δ
  let cp : Fin (Module.finrank ℝ E) → ℝ := fun k ↦ max (c k) 0
  let cm : Fin (Module.finrank ℝ E) → ℝ := fun k ↦ max (-c k) 0
  have hcp_nn : ∀ k, 0 ≤ cp k := fun k ↦ le_max_right _ _
  have hcm_nn : ∀ k, 0 ≤ cm k := fun k ↦ le_max_right _ _
  have hcpm_sub : ∀ k, cp k - cm k = c k := fun k ↦ max_zero_sub_eq_self (c k)
  have hcpm_add : ∀ k, cp k + cm k = |c k| := by
    intro k
    rcases le_total 0 (c k) with hk | hk
    · simp [cp, cm, max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hk]
    · simp [cp, cm, max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hk]
  have hsum_abs : ∑ k, |c k| ≤ 1 := by
    have h1 : ∑ k, |c k| = (∑ k, |b.repr (z - x₀) k|) / δ := by
      simp only [c, abs_div, abs_of_pos hδ, ← Finset.sum_div]
    rw [h1, div_le_one hδ]
    exact hz.le
  let w0 : ℝ := 1 - ∑ k, (cp k + cm k)
  have hw0_nn : 0 ≤ w0 := by
    dsimp [w0]
    simp only [hcpm_add]
    linarith
  have hw_sum : w0 + ∑ k, cp k + ∑ k, cm k = 1 := by
    dsimp [w0]
    rw [Finset.sum_add_distrib]
    ring
  have hz_eq :
      w0 • x₀ + ∑ k, cp k • (x₀ + δ • b k) + ∑ k, cm k • (x₀ - δ • b k) = z := by
    have hrepr : z - x₀ = ∑ k, b.repr (z - x₀) k • b k := (b.sum_repr (z - x₀)).symm
    have hcoeff : ∀ k, (cp k - cm k) * δ = b.repr (z - x₀) k := fun k ↦ by
      rw [hcpm_sub]
      exact div_mul_cancel₀ _ hδ.ne'
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul, smul_smul]
    calc w0 • x₀ + ((∑ k, cp k) • x₀ + ∑ k, (cp k * δ) • b k) +
          ((∑ k, cm k) • x₀ - ∑ k, (cm k * δ) • b k)
        = (w0 + ∑ k, cp k + ∑ k, cm k) • x₀ +
            ∑ k, ((cp k - cm k) * δ) • b k := by
          simp only [sub_mul, sub_smul, Finset.sum_sub_distrib, add_smul]
          abel
      _ = x₀ + ∑ k, b.repr (z - x₀) k • b k := by
          rw [hw_sum, one_smul]
          simp only [hcoeff]
      _ = x₀ + (z - x₀) := by rw [← hrepr]
      _ = z := add_sub_cancel x₀ z
  let ι := Option (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E))
  let w : ι → ℝ := fun
    | none => w0
    | some (Sum.inl k) => cp k
    | some (Sum.inr k) => cm k
  let v : ι → E := fun
    | none => x₀
    | some (Sum.inl k) => x₀ + δ • b k
    | some (Sum.inr k) => x₀ - δ • b k
  have hw_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := by
    rintro (_ | k | k) _
    · exact hw0_nn
    · exact hcp_nn k
    · exact hcm_nn k
  have hv_mem : ∀ i ∈ (Finset.univ : Finset ι), v i ∈ C := by
    rintro (_ | k | k) _
    · exact hx₀
    · exact hplus k
    · exact hminus k
  have hw_tot : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w]
    linarith
  have hv_comb : ∑ i ∈ (Finset.univ : Finset ι), w i • v i = z := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w, v]
    rw [← add_assoc]
    exact hz_eq
  have hle := ConvexOn.map_sum_le hu hw_nn hw_tot hv_mem
  rw [hv_comb] at hle
  calc u z ≤ ∑ i ∈ (Finset.univ : Finset ι), w i * u (v i) := hle
    _ ≤ ∑ i ∈ (Finset.univ : Finset ι), w i * M := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i hi)
      rcases i with _ | k | k
      · exact hu0
      · exact huplus k
      · exact huminus k
    _ = (∑ i ∈ (Finset.univ : Finset ι), w i) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw_tot, one_mul]

/-- Local equiboundedness and equicontinuity on a small ball around `x₀ ∈ C` for a pointwise
convergent sequence of convex functions on an open set `C` in a finite-dimensional real inner
product space. -/
private theorem exists_ball_eventually_lipschitzOnWith_of_convexOn_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_open : IsOpen C)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ i, ConvexOn ℝ C (f i)) (hg : ConvexOn ℝ C g)
    (hpt : ∀ x ∈ C, Tendsto (fun i ↦ f i x) atTop (nhds (g x)))
    {x₀ : E} (hx₀ : x₀ ∈ C) :
    ∃ (R L : ℝ), 0 < R ∧ 0 ≤ L ∧ Metric.ball x₀ (2 * R) ⊆ C ∧
      (∀ᶠ i in atTop, LipschitzOnWith (Real.toNNReal L) (f i) (Metric.ball x₀ R)) ∧
      LipschitzOnWith (Real.toNNReal L) g (Metric.ball x₀ R) := by
  let b := Module.finBasis ℝ E
  let coordSum : E → ℝ := fun z ↦ ∑ k : Fin (Module.finrank ℝ E), |b.repr (z - x₀) k|
  have hcoord_cont : Continuous coordSum := by
    have hlin : ∀ k : Fin (Module.finrank ℝ E), Continuous (fun z : E ↦ b.repr (z - x₀) k) :=
      fun k ↦
        ((b.coord k).continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)
    dsimp [coordSum]
    fun_prop
  have hcoord_zero : coordSum x₀ = 0 := by simp [coordSum]
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hC_open x₀ hx₀
  let B : ℝ := ∑ k : Fin (Module.finrank ℝ E), ‖b k‖
  set δ : ℝ := r₀ / (2 * (B + 1))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hδ_pos : 0 < δ := by positivity
  have hplus_mem : ∀ k : Fin (Module.finrank ℝ E), x₀ + δ • b k ∈ C := by
    intro k
    refine hr₀_ball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hk_le : ‖b k‖ ≤ B :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ k)
    calc δ * ‖b k‖ ≤ δ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = r₀ / 2 := by dsimp [δ]; field_simp [(by linarith : B + 1 ≠ 0)]
      _ < r₀ := half_lt_self hr₀_pos
  have hminus_mem : ∀ k : Fin (Module.finrank ℝ E), x₀ - δ • b k ∈ C := by
    intro k
    refine hr₀_ball ?_
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    have hk_le : ‖b k‖ ≤ B :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ k)
    calc δ * ‖b k‖ ≤ δ * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = r₀ / 2 := by dsimp [δ]; field_simp [(by linarith : B + 1 ≠ 0)]
      _ < r₀ := half_lt_self hr₀_pos
  let W : Set E := {z | coordSum z < δ}
  have hW_open : IsOpen W := isOpen_lt hcoord_cont continuous_const
  have hx₀_W : x₀ ∈ W := by simp [W, hcoord_zero, hδ_pos]
  have hW_sub_C : W ⊆ C := by
    intro z hz
    refine hr₀_ball ?_
    rw [mem_ball, dist_eq_norm]
    have hrepr : z - x₀ = ∑ k, b.repr (z - x₀) k • b k := (b.sum_repr (z - x₀)).symm
    calc ‖z - x₀‖ = ‖∑ k, b.repr (z - x₀) k • b k‖ := by rw [← hrepr]
      _ ≤ ∑ k, ‖b.repr (z - x₀) k • b k‖ := norm_sum_le _ _
      _ = ∑ k, |b.repr (z - x₀) k| * ‖b k‖ := by simp [norm_smul]
      _ ≤ ∑ k, |b.repr (z - x₀) k| * (B + 1) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hk_le : ‖b k‖ ≤ B :=
            Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ k)
          linarith
      _ = coordSum z * (B + 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ δ * (B + 1) := mul_le_mul_of_nonneg_right (le_of_lt hz) (by linarith)
      _ = r₀ / 2 := by dsimp [δ]; field_simp [(by linarith : B + 1 ≠ 0)]
      _ < r₀ := half_lt_self hr₀_pos
  let ι := Option (Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E))
  let v : ι → E := fun
    | none => x₀
    | some (Sum.inl k) => x₀ + δ • b k
    | some (Sum.inr k) => x₀ - δ • b k
  have hv_mem : ∀ j : ι, v j ∈ C := fun
    | none => hx₀
    | some (Sum.inl k) => hplus_mem k
    | some (Sum.inr k) => hminus_mem k
  have hev_v : ∀ j : ι, ∀ᶠ i in atTop, f i (v j) ≤ g (v j) + 1 := fun j ↦
    ((hpt (v j) (hv_mem j)).eventually (gt_mem_nhds (lt_add_one (g (v j))))).mono
      fun _ h ↦ h.le
  have hev_all : ∀ᶠ i in atTop, ∀ j : ι, f i (v j) ≤ g (v j) + 1 :=
    Filter.eventually_all.mpr hev_v
  set M : ℝ := max 1 (Finset.sup' Finset.univ Finset.univ_nonempty fun j : ι ↦ |g (v j)| + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_v_le : ∀ j : ι, g (v j) ≤ M := by
    intro j
    calc g (v j) ≤ |g (v j)| + 1 := by linarith [le_abs_self (g (v j))]
      _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun j : ι ↦ |g (v j)| + 1) :=
          Finset.le_sup' (fun j : ι ↦ |g (v j)| + 1) (Finset.mem_univ j)
      _ ≤ M := le_max_right _ _
  have hev_f_upper : ∀ᶠ i in atTop, ∀ z ∈ W, f i z ≤ M := by
    filter_upwards [hev_all] with i hi z hz
    have hvi : ∀ j : ι, f i (v j) ≤ M := fun j ↦ by
      linarith [hi j, le_abs_self (g (v j)),
        Finset.le_sup' (fun j : ι ↦ |g (v j)| + 1) (Finset.mem_univ j),
        (le_max_right 1 (Finset.sup' Finset.univ Finset.univ_nonempty fun j : ι ↦ |g (v j)| + 1))]
    exact apply_le_max_basis_vertices hx₀ hδ_pos hplus_mem hminus_mem (hf i)
      (hvi none) (fun k ↦ hvi (some (Sum.inl k))) (fun k ↦ hvi (some (Sum.inr k))) hz
  have hg_upper : ∀ z ∈ W, g z ≤ M := fun z hz ↦
    apply_le_max_basis_vertices hx₀ hδ_pos hplus_mem hminus_mem hg
      (hg_v_le none) (fun k ↦ hg_v_le (some (Sum.inl k)))
      (fun k ↦ hg_v_le (some (Sum.inr k))) hz
  have hW_symm : ∀ {z : E}, z ∈ W → x₀ - (z - x₀) ∈ W := by
    intro z hz
    dsimp [W, coordSum] at hz ⊢
    have hsub : x₀ - (z - x₀) - x₀ = -(z - x₀) := by abel
    simp only [hsub, map_neg, Finsupp.coe_neg, Pi.neg_apply, abs_neg]
    exact hz
  have hlower_of_upper : ∀ {u : E → ℝ}, ConvexOn ℝ C u → (∀ z ∈ W, u z ≤ M) →
      ∀ z ∈ W, 2 * u x₀ - M ≤ u z := by
    intro u hu hu_up z hz
    have hz' : x₀ - (z - x₀) ∈ W := hW_symm hz
    have hmid : ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (x₀ - (z - x₀))) = x₀ := by
      rw [← smul_add]
      have hadd : z + (x₀ - (z - x₀)) = (2 : ℝ) • x₀ := by
        rw [two_smul]
        abel
      rw [hadd, smul_smul]
      norm_num
    have hconv := hu.2 (hW_sub_C hz) (hW_sub_C hz') (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    linarith [hu_up _ hz']
  set C₀ : ℝ := M + 2 * (|g x₀| + 1)
  have hC₀_pos : 0 < C₀ := by positivity
  have hev_x₀ : ∀ᶠ i in atTop, g x₀ - 1 ≤ f i x₀ :=
    ((hpt x₀ hx₀).eventually (lt_mem_nhds (sub_one_lt (g x₀)))).mono fun _ h ↦ h.le
  have hev_f_abs : ∀ᶠ i in atTop, ∀ z ∈ W, |f i z| ≤ C₀ := by
    filter_upwards [hev_f_upper, hev_x₀] with i hup hx₀i z hz
    have hlow := hlower_of_upper (hf i) hup z hz
    have hupz := hup z hz
    dsimp [C₀]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (g x₀)]
    · linarith [abs_nonneg (g x₀)]
  have hg_abs : ∀ z ∈ W, |g z| ≤ C₀ := by
    intro z hz
    have hup := hg_upper z hz
    have hlow := hlower_of_upper hg hg_upper z hz
    dsimp [C₀]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (g x₀)]
    · linarith [abs_nonneg (g x₀)]
  obtain ⟨rW, hrW_pos, hrW_ball⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀_W
  set R : ℝ := rW / 2
  have hR_pos : 0 < R := half_pos hrW_pos
  have h2R_sub_W : Metric.ball x₀ (2 * R) ⊆ W := by
    have h2R : 2 * R = rW := mul_div_cancel₀ rW two_ne_zero
    rw [h2R]
    exact hrW_ball
  set L : ℝ := 2 * C₀ / R
  have hL_nn : 0 ≤ L := by positivity
  have hlip_of_abs : ∀ {u : E → ℝ}, ConvexOn ℝ C u → (∀ z ∈ W, |u z| ≤ C₀) →
      LipschitzOnWith (Real.toNNReal L) u (Metric.ball x₀ R) := by
    intro u hu habs
    have hu_shift : ConvexOn ℝ (Metric.ball (0 : E) (2 * R)) (fun y ↦ u (x₀ + y)) := by
      refine ⟨convex_ball 0 (2 * R), fun y hy z hz a b ha hb hab ↦ ?_⟩
      have hyC : x₀ + y ∈ C := hW_sub_C (h2R_sub_W (by simpa [dist_eq_norm] using hy))
      have hzC : x₀ + z ∈ C := hW_sub_C (h2R_sub_W (by simpa [dist_eq_norm] using hz))
      have hlin : x₀ + (a • y + b • z) = a • (x₀ + y) + b • (x₀ + z) := by
        calc x₀ + (a • y + b • z) = (a + b) • x₀ + (a • y + b • z) := by rw [hab, one_smul]
          _ = a • (x₀ + y) + b • (x₀ + z) := by simp only [add_smul, smul_add]; abel
      dsimp only
      rw [hlin]
      exact hu.2 hyC hzC ha hb hab
    have habs_shift : ∀ y ∈ Metric.ball (0 : E) (2 * R), |u (x₀ + y)| ≤ C₀ := by
      intro y hy
      exact habs (x₀ + y) (h2R_sub_W (by simpa [dist_eq_norm] using hy))
    have hlip0 := hu_shift.lipschitzOnWith_ball_of_abs_le hR_pos habs_shift
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
    have hy0 : y - x₀ ∈ Metric.ball (0 : E) R := by simpa [dist_eq_norm] using hy
    have hz0 : z - x₀ ∈ Metric.ball (0 : E) R := by simpa [dist_eq_norm] using hz
    have hstep := hlip0.dist_le_mul (y - x₀) hy0 (z - x₀) hz0
    simpa [add_sub_cancel, dist_eq_norm, sub_sub_sub_cancel_right] using hstep
  refine ⟨R, L, hR_pos, hL_nn, h2R_sub_W.trans hW_sub_C, ?_, hlip_of_abs hg hg_abs⟩
  filter_upwards [hev_f_abs] with i hi
  exact hlip_of_abs (hf i) hi

/-- **Rockafellar's locally uniform convergence theorem**: if a sequence of convex functions
`f i : E → ℝ` on an open subset `C` of a finite-dimensional real inner product space converges
pointwise on `C` to a convex function `g : E → ℝ`, then `f i → g` locally uniformly on `C`. -/
theorem tendstoLocallyUniformlyOn_of_convexOn_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_open : IsOpen C)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ i, ConvexOn ℝ C (f i)) (hg : ConvexOn ℝ C g)
    (hpt : ∀ x ∈ C, Tendsto (fun i ↦ f i x) atTop (nhds (g x))) :
    TendstoLocallyUniformlyOn f g atTop C := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x₀ hx₀
  obtain ⟨R, L, hR_pos, hL_nn, h2R_sub, hev_lip, hglip⟩ :=
    exists_ball_eventually_lipschitzOnWith_of_convexOn_tendsto hC_open hf hg hpt hx₀
  have hK_comp : IsCompact (Metric.closedBall x₀ (R / 2)) := isCompact_closedBall x₀ (R / 2)
  set η : ℝ := ε / (3 * (L + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨t, ht_sub, ht_cov⟩ :=
    hK_comp.elim_nhds_subcover (fun y : E ↦ Metric.ball y η)
      (fun y _ ↦ Metric.ball_mem_nhds y hη_pos)
  have ht_sub_C : ∀ y ∈ t, y ∈ C := fun y hy ↦
    h2R_sub ((Metric.closedBall_subset_ball (by linarith : R / 2 < 2 * R)) (ht_sub y hy))
  have hev_t : ∀ᶠ i in atTop, ∀ y ∈ t, dist (f i y) (g y) < ε / 3 := by
    refine (Filter.eventually_all_finset t).mpr fun y hy ↦ ?_
    exact (hpt y (ht_sub_C y hy)).eventually (Metric.ball_mem_nhds _ (by positivity))
  refine ⟨Metric.ball x₀ (R / 2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ (half_pos hR_pos)), ?_⟩
  filter_upwards [hev_lip, hev_t] with i hflip ht_i z hz
  have hz_closed : z ∈ Metric.closedBall x₀ (R / 2) := Metric.ball_subset_closedBall hz
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht_cov hz_closed)
  obtain ⟨hyt, hzy⟩ := Set.mem_iUnion.mp hy
  have hz_ballR : z ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hz
  have hy_ballR : y ∈ Metric.ball x₀ R :=
    (Metric.closedBall_subset_ball (by linarith : R / 2 < R)) (ht_sub y hyt)
  have hd1 : dist (f i z) (f i y) ≤ L * dist z y := by
    simpa [max_eq_left hL_nn] using hflip.dist_le_mul z hz_ballR y hy_ballR
  have hd2 : dist (g y) (g z) ≤ L * dist z y := by
    rw [dist_comm]
    simpa [max_eq_left hL_nn] using hglip.dist_le_mul z hz_ballR y hy_ballR
  have hd1_lt : dist (f i z) (f i y) < ε / 3 := by
    calc dist (f i z) (f i y) ≤ L * dist z y := hd1
      _ ≤ (L + 1) * dist z y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * η := mul_lt_mul_of_pos_left hzy (by linarith)
      _ = ε / 3 := by dsimp [η]; field_simp [(by linarith : L + 1 ≠ 0)]
  have hd2_lt : dist (g y) (g z) < ε / 3 := by
    calc dist (g y) (g z) ≤ L * dist z y := hd2
      _ ≤ (L + 1) * dist z y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * η := mul_lt_mul_of_pos_left hzy (by linarith)
      _ = ε / 3 := by dsimp [η]; field_simp [(by linarith : L + 1 ≠ 0)]
  have htri1 : dist (g z) (f i z) ≤ dist (f i z) (f i y) + dist (f i y) (g z) := by
    rw [dist_comm]
    exact dist_triangle _ _ _
  have htri2 : dist (f i y) (g z) ≤ dist (f i y) (g y) + dist (g y) (g z) :=
    dist_triangle _ _ _
  linarith [ht_i y hyt]

/-- On an open set `C`, any global subgradient of a differentiable function `g` at `x ∈ C` equals
`gradient g x`. -/
private theorem eq_gradient_of_forall_add_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {C : Set E} (hC_open : IsOpen C) {g : E → ℝ} {x y : E}
    (hx : x ∈ C) (hg_diff : DifferentiableAt ℝ g x)
    (hy : ∀ x' ∈ C, g x + inner ℝ (x' - x) y ≤ g x') :
    y = gradient g x := by
  have hgrad : HasGradientAt g (gradient g x) x := hg_diff.hasGradientAt
  have hinner_nonpos : ∀ v : E, inner ℝ v (y - gradient g x) ≤ 0 := by
    intro v
    have hlin : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (inner ℝ (gradient g x) v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hf0 : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g x)) (x + (0 : ℝ) • v) := by
        simpa using hgrad.hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • v))
          (InnerProductSpace.toDual ℝ E (gradient g x) v) 0 :=
        hf0.comp_hasDerivAt 0 h1
      rwa [InnerProductSpace.toDual_apply_apply] at hcomp
    have hslope := hlin.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    have hev_C : ∀ᶠ t : ℝ in nhdsWithin 0 ({0}ᶜ), x + t • v ∈ C := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (by simpa using hC_open.mem_nhds hx))
    have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        inner ℝ v y ≤ (g (x + t • v) - g x) / t := by
      have hle : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 ({0}ᶜ) :=
        nhdsWithin_mono 0 (fun _ (ht : _ ∈ Set.Ioi 0) ↦ ne_of_gt ht)
      filter_upwards [hle hev_C, self_mem_nhdsWithin] with t htC ht_pos
      have ht_pos' : 0 < t := ht_pos
      have hsub := hy (x + t • v) htC
      simp only [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real] at hsub
      rw [le_div_iff₀ ht_pos']
      linarith
    have hlim : Tendsto (fun t : ℝ ↦ (g (x + t • v) - g x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (gradient g x) v)) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi 0) ↦ ne_of_gt hs))
    have hle_lim : inner ℝ v y ≤ inner ℝ (gradient g x) v :=
      ge_of_tendsto hlim hev_pos
    rw [inner_sub_right, real_inner_comm (gradient g x) v]
    linarith
  have hnorm_sq : ‖y - gradient g x‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner_nonpos (y - gradient g x)
  have hzero : y - gradient g x = 0 := by
    refine norm_le_zero_iff.mp ?_
    nlinarith [norm_nonneg (y - gradient g x)]
  exact sub_eq_zero.mp hzero

/-- **Theorem 2.1**: Let $C \subset E$ be an open convex subset of a
finite-dimensional real inner product space, and let $f_i, g : E \to \mathbb{R}$ be convex and
differentiable on $C$. If $f_i(x) \to g(x)$ pointwise for all $x \in C$, then
$\nabla f_i \to \nabla g$ uniformly on every compact subset $K \subseteq C$. -/
theorem tendstoUniformlyOn_gradient_of_convexOn_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_open : IsOpen C)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ i, ConvexOn ℝ C (f i)) (hg : ConvexOn ℝ C g)
    (hf_diff : ∀ i, ∀ x ∈ C, DifferentiableAt ℝ (f i) x)
    (hg_diff : ∀ x ∈ C, DifferentiableAt ℝ g x)
    (hpt : ∀ x ∈ C, Tendsto (fun i ↦ f i x) atTop (nhds (g x)))
    {K : Set E} (hK : IsCompact K) (hKC : K ⊆ C) :
    TendstoUniformlyOn (fun i x ↦ gradient (f i) x) (gradient g) atTop K := by
  have hloc : TendstoLocallyUniformlyOn f g atTop C :=
    tendstoLocallyUniformlyOn_of_convexOn_tendsto hC_open hf hg hpt
  have hg_cont : ContinuousOn g C := ConvexOn.continuousOn hC_open hg
  have hgrad_cont : ContinuousOn (gradient g) C :=
    PaperLib.Optimization.continuousOn_gradient_of_convexOn_isOpen hC_open hg hg_diff
  have hgrad_ucont : UniformContinuousOn (gradient g) K :=
    hK.uniformContinuousOn_of_continuous (hgrad_cont.mono hKC)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hgrad_ucont (ε / 2) (half_pos hε)
  obtain ⟨t, _, ht_cov⟩ :=
    hK.elim_nhds_subcover (fun x₀ : E ↦ Metric.ball x₀ (δ / 3))
      (fun x₀ _ ↦ Metric.ball_mem_nhds x₀ (by positivity))
  have hev_piece : ∀ x₀ ∈ t, ∀ᶠ i in atTop,
      ∀ x ∈ K ∩ Metric.closedBall x₀ (δ / 3), dist (gradient g x) (gradient (f i) x) < ε := by
    intro x₀ hx₀
    let K₀ : Set E := K ∩ Metric.closedBall x₀ (δ / 3)
    have hK₀_comp : IsCompact K₀ := hK.inter_right isClosed_closedBall
    have hK₀_sub : K₀ ⊆ C := Set.inter_subset_left.trans hKC
    let V₀ : Set E := ⋃ z ∈ K₀, Metric.ball (gradient g z) (ε / 2)
    have hV₀_open : IsOpen V₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hKV₀ : (⋃ z ∈ K₀, {y | ∀ x' ∈ C, g z + inner ℝ (x' - z) y ≤ g x'}) ⊆ V₀ := by
      intro y hy
      obtain ⟨z, hzK₀, hzy⟩ := Set.mem_iUnion₂.mp hy
      have hy_eq : y = gradient g z :=
        eq_gradient_of_forall_add_inner_le hC_open (hK₀_sub hzK₀) (hg_diff z (hK₀_sub hzK₀)) hzy
      refine Set.mem_iUnion₂.mpr ⟨z, hzK₀, ?_⟩
      rw [hy_eq]
      exact Metric.mem_ball_self (half_pos hε)
    have hev_sub := TauCeti.eventually_biUnion_subset_of_tendstoLocallyUniformlyOn
      hC_open hg_cont hloc hK₀_comp hK₀_sub hV₀_open hKV₀
    filter_upwards [hev_sub] with i hi x hx
    have hxC : x ∈ C := hK₀_sub hx
    have hsub_grad : gradient (f i) x ∈
        {y | ∀ x' ∈ C, f i x + inner ℝ (x' - x) y ≤ f i x'} := by
      intro x' hx'C
      have h1 := (hf i).add_apply_sub_le_of_hasFDerivAt hxC (hf_diff i x hxC).hasFDerivAt hx'C
      simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h1
    have hmem_V₀ : gradient (f i) x ∈ V₀ :=
      hi (Set.mem_iUnion₂.mpr ⟨x, hx, hsub_grad⟩)
    obtain ⟨z, hzK₀, hz_ball⟩ := Set.mem_iUnion₂.mp hmem_V₀
    have hxz_dist : dist x z < δ := by
      have hx_b : dist x x₀ ≤ δ / 3 := Metric.mem_closedBall.mp hx.2
      have hz_b : dist z x₀ ≤ δ / 3 := Metric.mem_closedBall.mp hzK₀.2
      calc dist x z ≤ dist x x₀ + dist x₀ z := dist_triangle _ _ _
        _ = dist x x₀ + dist z x₀ := by rw [dist_comm x₀ z]
        _ ≤ δ / 3 + δ / 3 := add_le_add hx_b hz_b
        _ < δ := by linarith
    have hgx_gz : dist (gradient g x) (gradient g z) < ε / 2 :=
      hδ x hx.1 z hzK₀.1 hxz_dist
    have hgz_fi : dist (gradient g z) (gradient (f i) x) < ε / 2 := by
      rw [dist_comm]
      exact hz_ball
    calc dist (gradient g x) (gradient (f i) x)
        ≤ dist (gradient g x) (gradient g z) + dist (gradient g z) (gradient (f i) x) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hgx_gz hgz_fi
      _ = ε := add_halves ε
  have hev_all : ∀ᶠ i in atTop, ∀ x₀ ∈ t,
      ∀ x ∈ K ∩ Metric.closedBall x₀ (δ / 3), dist (gradient g x) (gradient (f i) x) < ε :=
    (Filter.eventually_all_finset t).mpr hev_piece
  filter_upwards [hev_all] with i hi x hxK
  obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.mp (ht_cov hxK)
  obtain ⟨hx₀t, hxx₀⟩ := Set.mem_iUnion.mp hx₀
  exact hi x₀ hx₀t x ⟨hxK, Metric.ball_subset_closedBall hxx₀⟩

/-- Continuous-parameter corollary of `tendstoUniformlyOn_gradient_of_convexOn_tendsto`:
for a family `F : ℝ → E → ℝ` indexed by `t ∈ S` with `s₀ ∈ S`, pointwise convergence
`F t x → F s₀ x` on `C` as `t → s₀` (`t ∈ S`) implies uniform convergence
`gradient (F t) → gradient (F s₀)` on every compact subset `K ⊆ C`. -/
theorem tendstoUniformlyOn_gradient_of_convexOn_tendsto_nhdsWithin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC_open : IsOpen C)
    {F : ℝ → E → ℝ} {S : Set ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hF : ∀ t ∈ S, ConvexOn ℝ C (F t))
    (hF_diff : ∀ t ∈ S, ∀ x ∈ C, DifferentiableAt ℝ (F t) x)
    (hpt : ∀ x ∈ C, Tendsto (fun t ↦ F t x) (nhdsWithin s₀ S) (nhds (F s₀ x)))
    {K : Set E} (hK : IsCompact K) (hKC : K ⊆ C) :
    TendstoUniformlyOn (fun t x ↦ gradient (F t) x) (gradient (F s₀)) (nhdsWithin s₀ S) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hnot
  have hbad : ∀ n : ℕ, ∃ t ∈ S ∩ Metric.ball s₀ (1 / ((n : ℝ) + 1)),
      ¬ ∀ x ∈ K, dist (gradient (F s₀) x) (gradient (F t) x) < ε := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : S ∩ Metric.ball s₀ (1 / ((n : ℝ) + 1)) ∈ nhdsWithin s₀ S :=
      inter_mem_nhdsWithin S (Metric.ball_mem_nhds s₀ hpos)
    by_contra hall
    push Not at hall
    exact hnot (Filter.mem_of_superset hmem fun t ht ↦ hall t ht)
  choose u hu_mem hu_bad using hbad
  have hu_S : ∀ n, u n ∈ S := fun n ↦ (hu_mem n).1
  have hu_tendsto : Tendsto u atTop (nhdsWithin s₀ S) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hu_S⟩
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hb : dist (u n) s₀ < 1 / ((n : ℝ) + 1) := (hu_mem n).2
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 1 / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ hn_pos]
      have hN_lt : 1 / r < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [div_lt_iff₀ hr] at hN_lt
      linarith
    exact hb.trans h1
  have hunif_seq := tendstoUniformlyOn_gradient_of_convexOn_tendsto hC_open
    (fun n ↦ hF (u n) (hu_S n)) (hF s₀ hs₀)
    (fun n ↦ hF_diff (u n) (hu_S n)) (hF_diff s₀ hs₀)
    (fun x hx ↦ (hpt x hx).comp hu_tendsto) hK hKC
  rw [Metric.tendstoUniformlyOn_iff] at hunif_seq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif_seq ε hε)
  exact hu_bad N (hN N le_rfl)

end GradientUniformConvergence

end Papers.arxiv_2607_07094
