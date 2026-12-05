module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13033.ExampleOne
public import Papers.arxiv_2605_13033.ExampleTwo
public import Papers.arxiv_2605_13033.ExampleThree

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separable Critical Points of the Dirichlet Energy: Example Completions

This module formalizes the remaining explicit boundary, pole, and local harmonic-extension
properties of Examples 1, 2, and 3 from Section 5 of Rafael López, *"Separable surfaces that are
critical points of the Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations

* `Papers.arxiv_2605_13033.tendsto_z₁_at_pos_pole`,
  `Papers.arxiv_2605_13033.tendsto_z₁_at_neg_pole`: vertical pole asymptotics `z₁ → ∓∞` at
  `((4m ± 1) x₀, (4n ± 1) x₀)` for `Σ₁` (Section 5.1, line 534).
* `Papers.arxiv_2605_13033.mem_closure_graph_z₂Fun_vertical_segments`: density of the graph of
  `z₂Fun` on `cuboidBase₂` along `{(-x₀, x₀, z)}` and `{(x₀, -x₀, z)}` for `z ∈ (-z₁_bd, z₁_bd)`
  (Section 5.2, lines 580–589).
* `Papers.arxiv_2605_13033.exists_harmonic_extension_sigma₃_L₁`,
  `Papers.arxiv_2605_13033.exists_harmonic_extension_sigma₃_L₂`,
  `Papers.arxiv_2605_13033.exists_harmonic_extension_sigma₃_L₃`: local `180°`-rotation harmonic
  extensions of `Σ₃` across `L₁`, `L₂`, and `L₃` (Section 5.3, line 627).
* `Papers.arxiv_2605_13033.not_exists_global_harmonic_graph_sigma2`,
  `Papers.arxiv_2605_13033.not_periodic_y_sigma3`,
  `Papers.arxiv_2605_13033.not_exists_global_harmonic_graph_sigma3`: ASCII-named disproofs of
  the refuted global-graph and double-periodicity claims in Propositions 5.2 and 5.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_13033

open Real Filter Set InnerProductSpace
open scoped ContDiff Topology

private lemma sqrt_two_pos : (0 : ℝ) < √2 := by positivity
private lemma sqrt_two_ne_zero : (√2 : ℝ) ≠ 0 := by positivity

private lemma artanh_neg (u : ℝ) : Real.artanh (-u) = -Real.artanh u := by
  by_cases h1 : 1 + u = 0
  · rw [show u = -1 by linarith]; simp [Real.artanh]
  · by_cases h2 : 1 - u = 0
    · rw [show u = 1 by linarith]; simp [Real.artanh]
    · rw [Real.artanh, Real.artanh, show (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ by
        rw [inv_div]; field_simp [h1, show 1 - -u ≠ 0 by intro h; apply h1; linarith]; ring,
        Real.sqrt_inv, Real.log_inv]

private lemma mem_ball_pt_coords {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hp : p ∈ Metric.ball c r) : |p 0 - c 0| < r ∧ |p 1 - c 1| < r := by
  have hdist : ‖p - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  exact ⟨(by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (p - c) (0 : Fin 2) : |p 0 - c 0| ≤ ‖p - c‖).trans_lt hdist,
    (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (p - c) (1 : Fin 2) : |p 1 - c 1| ≤ ‖p - c‖).trans_lt hdist⟩

private lemma coord_contDiffAt (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q i) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt (x := p)

/-! ### Section 5.1: Pole asymptotics for `Σ₁` -/

private lemma tendsto_artanh_nhdsLT_one :
    Filter.Tendsto Real.artanh (𝓝[<] (1 : ℝ)) Filter.atTop := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num)))
      self_mem_nhdsWithin
  have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), Real.artanh u = 1 / 2 * Real.log ((1 + u) / (1 - u)) :=
    Eventually.mono hmem fun _ hu ↦ Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hu)
  have hid : Filter.Tendsto (fun u : ℝ ↦ u) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1add : Filter.Tendsto (fun u : ℝ ↦ 1 + u) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hid
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have h1sub : Filter.Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hid; rwa [sub_self] at h,
       eventually_mem_nhdsWithin.mono fun _ (hu : _ < 1) ↦ sub_pos.mpr hu⟩
  have hratio : Filter.Tendsto (fun u : ℝ ↦ (1 + u) / (1 - u)) (𝓝[<] (1 : ℝ)) Filter.atTop := by
    simpa [div_eq_mul_inv] using h1add.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp h1sub)
  exact ((Real.tendsto_log_atTop.comp hratio).const_mul_atTop (by positivity)).congr'
    (hev.mono fun _ hx ↦ hx.symm)

/-- At the positive poles `((4m + 1)x₀, (4n + 1)x₀)`, `z₁(x, y) → -∞` along `poleSet₁ᶜ`. -/
theorem tendsto_z₁_at_pos_pole (m n : ℤ) :
    Filter.Tendsto z₁
      (nhdsWithin (pt ((4 * m + 1 : ℝ) * x₀) ((4 * n + 1 : ℝ) * x₀)) poleSet₁ᶜ)
      Filter.atBot := by
  let p₀ := pt ((4 * m + 1 : ℝ) * x₀) ((4 * n + 1 : ℝ) * x₀)
  have hf0 : f₁ (p₀ 0) = Real.pi / 4 := by
    rw [pt_zero, show (4 * (m : ℝ) + 1) * x₀ = x₀ + (m : ℝ) * (4 * x₀) by ring,
      f₁_periodic.int_mul, f₁_x₀]
  have hf1 : f₁ (p₀ 1) = Real.pi / 4 := by
    rw [pt_one, show (4 * (n : ℝ) + 1) * x₀ = x₀ + (n : ℝ) * (4 * x₀) by ring,
      f₁_periodic.int_mul, f₁_x₀]
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Real.sin (f₁ (p 0) + f₁ (p 1))
  have hs_cont : Continuous s := Real.continuous_sin.comp
    ((contDiff_f₁.continuous.comp (EuclideanSpace.proj 0).continuous).add
      (contDiff_f₁.continuous.comp (EuclideanSpace.proj 1).continuous))
  have hs0 : s p₀ = 1 := by
    simp [s, hf0, hf1, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring]
  have hs_tend : Filter.Tendsto s (nhdsWithin p₀ poleSet₁ᶜ) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨hs0 ▸ (hs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p (hp : p ∈ poleSet₁ᶜ)
    have hlt := abs_lt.1 ((abs_f₁_add_f₁_lt_pi_div_two_iff p).2 hp)
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨hlt.1.le, hlt.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt.2
  exact (Filter.tendsto_neg_atTop_atBot.comp
    ((tendsto_artanh_nhdsLT_one.comp hs_tend).const_mul_atTop
      (by positivity : (0 : ℝ) < 1 / √2))).congr fun p ↦ by simp [z₁_def, s, neg_mul]

/-- At the negative poles `((4m - 1)x₀, (4n - 1)x₀)`, `z₁(x, y) → +∞` along `poleSet₁ᶜ`. -/
theorem tendsto_z₁_at_neg_pole (m n : ℤ) :
    Filter.Tendsto z₁
      (nhdsWithin (pt ((4 * m - 1 : ℝ) * x₀) ((4 * n - 1 : ℝ) * x₀)) poleSet₁ᶜ)
      Filter.atTop := by
  let p₁ := pt ((4 * m - 1 : ℝ) * x₀) ((4 * n - 1 : ℝ) * x₀)
  let p₀ := pt ((4 * (-m : ℤ) + 1 : ℝ) * x₀) ((4 * (-n : ℤ) + 1 : ℝ) * x₀)
  have hp0_eq : -p₁ = p₀ := by ext i; fin_cases i <;> simp [p₁, p₀] <;> ring
  have hneg_mem : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ poleSet₁ᶜ → -p ∈ poleSet₁ᶜ := fun p hp ↦ by
    rw [Set.mem_compl_iff, ← abs_f₁_add_f₁_lt_pi_div_two_iff] at hp ⊢
    have hsum : f₁ ((-p) 0) + f₁ ((-p) 1) = -(f₁ (p 0) + f₁ (p 1)) := by simp [f₁_neg]; ring
    rwa [hsum, abs_neg]
  have htend_neg : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p)
      (nhdsWithin p₁ poleSet₁ᶜ) (nhdsWithin p₀ poleSet₁ᶜ) :=
    tendsto_nhdsWithin_iff.2
      ⟨hp0_eq ▸ (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
        eventually_mem_nhdsWithin.mono hneg_mem⟩
  have hz_neg : ∀ p : EuclideanSpace ℝ (Fin 2), z₁ (-p) = -z₁ p := fun p ↦ by
    have hsum : f₁ ((-p) 0) + f₁ ((-p) 1) = -(f₁ (p 0) + f₁ (p 1)) := by simp [f₁_neg]; ring
    rw [z₁_def, z₁_def, hsum, Real.sin_neg, artanh_neg]; ring
  exact (Filter.tendsto_neg_atBot_atTop.comp
    ((tendsto_z₁_at_pos_pole (-m) (-n)).comp htend_neg)).congr fun p ↦ by simp [hz_neg]

/-! ### Section 5.2: Vertical boundary segments on the cuboid for `Σ₂` -/

private lemma z₂Fun_neg_pair (x y : ℝ) : z₂Fun (pt (-x) (-y)) = -z₂Fun (pt x y) := by
  simp only [z₂Fun_def, pt_zero, pt_one, g₂_def, f₂_neg]
  rw [show -(-f₂ x + -f₂ y) = f₂ x + f₂ y by ring, Real.sinh_neg, Real.arctan_neg]; ring

private lemma mem_closure_graph_z₂Fun_neg_pos {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    ((-x₀, x₀, z) : ℝ × ℝ × ℝ) ∈
      closure {(x, y, z₂Fun (pt x y)) | (x : ℝ) (y : ℝ) (_ : pt x y ∈ cuboidBase₂)} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = min (ε / 2) x₀ := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_eq ▸ lt_min (half_pos hε) x₀_pos
  have hδ_lt : δ < ε := hδ_eq ▸ (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le : δ ≤ x₀ := hδ_eq ▸ min_le_right _ _
  obtain ⟨y₁, hy₁_eq⟩ : ∃ y₁ : ℝ, y₁ = x₀ - δ / 2 := ⟨_, rfl⟩
  have hy₁_mem : y₁ ∈ Set.Ioo (-x₀) x₀ :=
    ⟨by rw [hy₁_eq]; linarith [x₀_pos, hδ_le], by rw [hy₁_eq]; linarith⟩
  have hx_mem_nhds : Set.Ioo (-x₀) (-x₀ + δ) ∈ nhdsWithin (-x₀) (Set.Ioi (-x₀)) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (by change -x₀ < -x₀ + δ; linarith)))
  obtain ⟨x, hx_mem, hx_lt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem hx_mem_nhds (tendsto_f₂_left (Filter.Iio_mem_atBot (-h₂ z - f₂ y₁))))
  rw [Set.mem_preimage, Set.mem_Iio] at hx_lt
  have hx_Ioo : x ∈ Set.Ioo (-x₀) x₀ := ⟨hx_mem.1, by linarith [hx_mem.2]⟩
  have hy_mem_nhds : Set.Ioo y₁ x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hy₁_mem.2))
      self_mem_nhdsWithin
  obtain ⟨y₂, hy₂_mem, hy₂_gt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem hy_mem_nhds (tendsto_f₂_right (Filter.Ioi_mem_atTop (-h₂ z - f₂ x))))
  rw [Set.mem_preimage, Set.mem_Ioi] at hy₂_gt
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo hy₂_mem.1.le
    (contDiffOn_f₂.continuousOn.mono fun t ht ↦ ⟨hy₁_mem.1.trans_le ht.1, ht.2.trans_lt hy₂_mem.2⟩)
    ⟨by linarith [hx_lt], hy₂_gt⟩
  have hy_Ioo : y ∈ Set.Ioo (-x₀) x₀ := ⟨hy₁_mem.1.trans hy_mem.1, hy_mem.2.trans hy₂_mem.2⟩
  have hp_base : pt x y ∈ cuboidBase₂ :=
    (mem_cuboidBase₂_iff _).mpr ⟨by simpa using hx_Ioo, by simpa using hy_Ioo⟩
  have hz_eq : z₂Fun (pt x y) = z := by
    refine ((sigma₂_iff hp_base hz).mp ?_).symm
    rw [pt_zero, pt_one, g₂_def, hy_eq]; ring
  refine ⟨(x, y, z₂Fun (pt x y)), ⟨x, y, hp_base, rfl⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.dist_eq, abs_of_neg (by linarith [hx_mem.1])]; linarith [hx_mem.2]
  · rw [Real.dist_eq, abs_of_pos (by linarith [hy_Ioo.2])]; rw [hy₁_eq] at hy_mem
    linarith [hy_mem.1]
  · rw [hz_eq, dist_self]; exact hε

/-- The closure of the graph of `z₂Fun` on `cuboidBase₂` contains both vertical boundary segments
`{(-x₀, x₀, z) : |z| < z₁_bd}` and `{(x₀, -x₀, z) : |z| < z₁_bd}` of the cuboid, completing the
six boundary segments of `Σ₂` alongside `L₁..L₄`. -/
theorem mem_closure_graph_z₂Fun_vertical_segments {z : ℝ} (hz : z ∈ Set.Ioo (-z₁_bd) z₁_bd) :
    ((-x₀, x₀, z) : ℝ × ℝ × ℝ) ∈
        closure {(x, y, z₂Fun (pt x y)) | (x : ℝ) (y : ℝ) (_ : pt x y ∈ cuboidBase₂)} ∧
      ((x₀, -x₀, z) : ℝ × ℝ × ℝ) ∈
        closure {(x, y, z₂Fun (pt x y)) | (x : ℝ) (y : ℝ) (_ : pt x y ∈ cuboidBase₂)} ∧
      pt (-x₀) x₀ ∉ cuboidBase₂ ∧
      pt x₀ (-x₀) ∉ cuboidBase₂ := by
  refine ⟨mem_closure_graph_z₂Fun_neg_pos hz, ?_, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, ⟨x, y, hp_base, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
      (mem_closure_graph_z₂Fun_neg_pos (z := -z) ⟨by linarith [hz.2], by linarith [hz.1]⟩) ε hε
    have hp_neg : pt (-x) (-y) ∈ cuboidBase₂ := by
      rw [mem_cuboidBase₂_iff, pt_zero, pt_one] at hp_base ⊢
      exact ⟨⟨by linarith [hp_base.1.2], by linarith [hp_base.1.1]⟩,
        ⟨by linarith [hp_base.2.2], by linarith [hp_base.2.1]⟩⟩
    refine ⟨(-x, -y, z₂Fun (pt (-x) (-y))), ⟨-x, -y, hp_neg, rfl⟩, ?_⟩
    rw [z₂Fun_neg_pair, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hdist
    simp only [Real.dist_eq] at hdist ⊢
    exact ⟨by rw [show x₀ - -x = -(-x₀ - x) by ring, abs_neg]; exact hdist.1,
      by rw [show -x₀ - -y = -(x₀ - y) by ring, abs_neg]; exact hdist.2.1,
      by rw [show z - -z₂Fun (pt x y) = -(-z - z₂Fun (pt x y)) by ring, abs_neg]; exact hdist.2.2⟩
  · intro h; rw [mem_cuboidBase₂_iff, pt_zero] at h; exact lt_irrefl (-x₀) h.1.1
  · intro h; rw [mem_cuboidBase₂_iff, pt_zero] at h; exact lt_irrefl x₀ h.1.2

/-! ### Section 5.3: Local `180°`-rotation harmonic extensions of `Σ₃` across `L₁, L₂, L₃` -/

private def u₃ (x : ℝ) : ℝ :=
  (1 / Real.cosh (1 / 2)) * Real.tan (x / √2) + Real.tanh (1 / 2)

private def extL₁ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z₂_ex3 - √2 * Real.arctan ((1 + u₃ (p 0)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0))))

private def extL₂ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √2 * Real.arctan ((1 - u₃ (p 0)) / (Real.exp (g₃ (p 1) - 1) * (1 + u₃ (p 0))))

private def extL₃ (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √2 * Real.arctan (Real.exp (-f₃ (p 0) + 1) *
    ((√(Real.exp 1) - (Real.tanh (p 1 / √2))⁻¹) /
      (Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1))))

private lemma x_div_mem_of_strip {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / √2)) (Real.pi / √2)) :
    x / √2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact ⟨(show -(Real.pi / 2) = -(Real.pi / √2) / √2 by field_simp [sqrt_two_ne_zero]; linarith) ▸
      div_lt_div_of_pos_right hx.1 sqrt_two_pos,
    (show Real.pi / 2 = (Real.pi / √2) / √2 by field_simp [sqrt_two_ne_zero]; linarith) ▸
      div_lt_div_of_pos_right hx.2 sqrt_two_pos⟩

private lemma x₁_gt_neg_pi_div_sqrt_two : -(Real.pi / √2) < x₁_ex3 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show -(Real.pi / √2) = -√2 * (Real.pi / 2) by field_simp [sqrt_two_ne_zero]; linarith,
    x₁_ex3_def, neg_mul, neg_mul]
  exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.arctan_mem_Ioo _).2 sqrt_two_pos)

private lemma x₂_lt_pi_div_sqrt_two : x₂_ex3 < Real.pi / √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show Real.pi / √2 = √2 * (Real.pi / 2) by field_simp [sqrt_two_ne_zero]; linarith, x₂_ex3_def]
  exact mul_lt_mul_of_pos_left (Real.arctan_mem_Ioo _).2 sqrt_two_pos

private lemma strictMonoOn_u₃ : StrictMonoOn u₃ (Set.Ioo (-(Real.pi / √2)) (Real.pi / √2)) := by
  intro x hx y hy hxy
  dsimp only [u₃]
  gcongr
  exact strictMonoOn_tan (x_div_mem_of_strip hx) (x_div_mem_of_strip hy)
    (div_lt_div_of_pos_right hxy sqrt_two_pos)

private lemma one_sub_u₃_pos {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3) :
    0 < 1 - u₃ x := by
  have hx2 : u₃ x₂_ex3 = 1 := by
    rw [u₃, x₂_ex3_def, mul_div_cancel_left₀ _ sqrt_two_ne_zero, Real.tan_arctan,
      Real.tanh_eq_sinh_div_cosh]
    have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
    have hsub := Real.cosh_sub_sinh (1 / 2 : ℝ)
    field_simp [hch]; linarith
  have hlt := strictMonoOn_u₃ ⟨hx.1, hx.2.trans x₂_lt_pi_div_sqrt_two⟩
    ⟨x₁_gt_neg_pi_div_sqrt_two.trans x₁_ex3_lt_x₂_ex3, x₂_lt_pi_div_sqrt_two⟩ hx.2
  linarith

private lemma one_add_u₃_pos {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 (Real.pi / √2)) :
    0 < 1 + u₃ x := by
  have hx1 : u₃ x₁_ex3 = -1 := by
    rw [u₃, x₁_ex3_def, neg_mul, neg_div, mul_div_cancel_left₀ _ sqrt_two_ne_zero, Real.tan_neg,
      Real.tan_arctan, Real.tanh_eq_sinh_div_cosh]
    have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
    have hadd := Real.cosh_add_sinh (1 / 2 : ℝ)
    field_simp [hch]; linarith
  have hlt := strictMonoOn_u₃
    ⟨x₁_gt_neg_pi_div_sqrt_two, x₁_ex3_lt_x₂_ex3.trans x₂_lt_pi_div_sqrt_two⟩
    ⟨x₁_gt_neg_pi_div_sqrt_two.trans hx.1, hx.2⟩ hx.1
  linarith

private lemma contDiffAt_u₃ {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / √2)) (Real.pi / √2)) :
    ContDiffAt ℝ ∞ u₃ x := by
  have hcos : Real.cos (x / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip hx)).ne'
  have htan : ContDiffAt ℝ ∞ (fun t ↦ Real.tan (t / √2)) x :=
    ((Real.contDiff_sin.comp (contDiff_id.div_const √2)).contDiffAt.div
      (Real.contDiff_cos.comp (contDiff_id.div_const √2)).contDiffAt hcos).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Real.tan_eq_sin_div_cos])
  exact (contDiffAt_const.mul htan).add contDiffAt_const

private lemma sin_cos_reflect_combo {c x α β : ℝ}
    (hsin_c : Real.sin (c / √2) = α * Real.cos (c / √2)) :
    Real.sin ((2 * c - x) / √2) + β * Real.cos ((2 * c - x) / √2) =
      Real.cos (c / √2) ^ 2 *
        ((2 * α + β * (1 - α ^ 2)) * Real.cos (x / √2) +
          (2 * α * β - (1 - α ^ 2)) * Real.sin (x / √2)) := by
  have hsin' : Real.sin ((2 * c - x) / √2) =
      Real.sin (2 * (c / √2)) * Real.cos (x / √2) -
        Real.cos (2 * (c / √2)) * Real.sin (x / √2) := by
    rw [show (2 * c - x) / √2 = 2 * (c / √2) - x / √2 by ring, Real.sin_sub]
  have hcos' : Real.cos ((2 * c - x) / √2) =
      Real.cos (2 * (c / √2)) * Real.cos (x / √2) +
        Real.sin (2 * (c / √2)) * Real.sin (x / √2) := by
    rw [show (2 * c - x) / √2 = 2 * (c / √2) - x / √2 by ring, Real.cos_sub]
  have hcos2 : Real.cos (2 * (c / √2)) = Real.cos (c / √2) ^ 2 - Real.sin (c / √2) ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (c / √2)]
  rw [hsin', hcos', Real.sin_two_mul, hcos2, hsin_c]; ring

private lemma u₃_alg_ratio {t : ℝ} (hct : Real.cos (t / √2) ≠ 0) :
    1 + u₃ t = (Real.sin (t / √2) + Real.exp (1 / 2) * Real.cos (t / √2)) /
      (Real.cosh (1 / 2) * Real.cos (t / √2)) ∧
    1 - u₃ t = ((Real.exp (1 / 2))⁻¹ * Real.cos (t / √2) - Real.sin (t / √2)) /
      (Real.cosh (1 / 2) * Real.cos (t / √2)) := by
  have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
  have hadd := Real.cosh_add_sinh (1 / 2 : ℝ)
  have hsub := Real.cosh_sub_sinh (1 / 2 : ℝ)
  rw [u₃, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos, ← Real.exp_neg]
  refine ⟨?_, ?_⟩
  · field_simp [hch, hct]; rw [← hadd]; ring
  · field_simp [hch, hct]; rw [← hsub]; ring

private lemma extL₁_reflect {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3)
    (hx' : 2 * x₁_ex3 - p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3) :
    extL₁ (pt (2 * x₁_ex3 - p 0) (p 1)) = 2 * z₂_ex3 - extL₁ p := by
  set x := p 0; set e := Real.exp (1 / 2); have he : e ≠ 0 := (Real.exp_pos _).ne'
  have hca : Real.cos (x₁_ex3 / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip
    ⟨x₁_gt_neg_pi_div_sqrt_two, x₁_ex3_lt_x₂_ex3.trans x₂_lt_pi_div_sqrt_two⟩)).ne'
  have hcb : Real.cos (x / √2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip ⟨hx.1, hx.2.trans x₂_lt_pi_div_sqrt_two⟩)).ne'
  have hcb' : Real.cos ((2 * x₁_ex3 - x) / √2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip ⟨hx'.1, hx'.2.trans x₂_lt_pi_div_sqrt_two⟩)).ne'
  have hsa : Real.sin (x₁_ex3 / √2) = -e * Real.cos (x₁_ex3 / √2) := by
    have ht : Real.tan (x₁_ex3 / √2) = -e := by
      rw [x₁_ex3_def, neg_mul, neg_div, mul_div_cancel_left₀ _ sqrt_two_ne_zero, Real.tan_neg,
        Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos] at ht; field_simp [hca] at ht ⊢; exact ht
  obtain ⟨hp_b, hm_b⟩ := u₃_alg_ratio hcb; obtain ⟨hp_b', hm_b'⟩ := u₃_alg_ratio hcb'
  have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
  have hden_b : e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2) ≠ 0 := by
    intro h0; apply (one_sub_u₃_pos hx).ne'; rw [hm_b, h0, zero_div]
  have hnum : Real.sin ((2 * x₁_ex3 - x) / √2) + e * Real.cos ((2 * x₁_ex3 - x) / √2) =
      -(Real.cos (x₁_ex3 / √2) ^ 2 * (1 + e ^ 2) *
        (Real.sin (x / √2) + e * Real.cos (x / √2))) := by
    rw [sin_cos_reflect_combo hsa]; ring
  have hden : e⁻¹ * Real.cos ((2 * x₁_ex3 - x) / √2) - Real.sin ((2 * x₁_ex3 - x) / √2) =
      Real.cos (x₁_ex3 / √2) ^ 2 * (1 + e ^ 2) *
        (e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2)) := by
    have h := sin_cos_reflect_combo (x := x) (β := -e⁻¹) hsa
    have hf : (2 * (-e) + (-e⁻¹) * (1 - (-e) ^ 2)) * Real.cos (x / √2) +
        (2 * (-e) * (-e⁻¹) - (1 - (-e) ^ 2)) * Real.sin (x / √2) =
        -(1 + e ^ 2) * (e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2)) := by field_simp; ring
    rw [hf] at h; linear_combination -h
  have hc2 : Real.cos (x₁_ex3 / √2) ^ 2 * (1 + e ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hca) (by positivity)
  have hratio : (1 + u₃ (2 * x₁_ex3 - x)) / (1 - u₃ (2 * x₁_ex3 - x)) =
      -((1 + u₃ x) / (1 - u₃ x)) := by
    rw [hp_b', hm_b', hp_b, hm_b]
    change ((Real.sin ((2 * x₁_ex3 - x) / √2) + e * Real.cos ((2 * x₁_ex3 - x) / √2)) /
        (Real.cosh (1 / 2) * Real.cos ((2 * x₁_ex3 - x) / √2))) /
      ((e⁻¹ * Real.cos ((2 * x₁_ex3 - x) / √2) - Real.sin ((2 * x₁_ex3 - x) / √2)) /
        (Real.cosh (1 / 2) * Real.cos ((2 * x₁_ex3 - x) / √2))) =
      -((Real.sin (x / √2) + e * Real.cos (x / √2)) / (Real.cosh (1 / 2) * Real.cos (x / √2)) /
        ((e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2)) /
          (Real.cosh (1 / 2) * Real.cos (x / √2))))
    rw [hnum, hden]
    have hcb'' : Real.cos ((x₁_ex3 * 2 - x) / √2) ≠ 0 := by rwa [mul_comm x₁_ex3 2]
    field_simp [hch, hcb, hcb', hcb'', hc2, hden_b]
  have harg : (1 + u₃ (2 * x₁_ex3 - x)) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ (2 * x₁_ex3 - x))) =
      -((1 + u₃ x) / (Real.exp (1 - g₃ (p 1)) * (1 - u₃ x))) := by
    have h := congrArg (· * (Real.exp (1 - g₃ (p 1)))⁻¹) hratio
    simp only [div_eq_mul_inv, mul_inv] at h ⊢
    linear_combination h
  simp only [extL₁, pt_zero, pt_one]
  rw [harg, Real.arctan_neg]
  ring

private lemma extL₂_reflect {p : EuclideanSpace ℝ (Fin 2)}
    (hx : p 0 ∈ Set.Ioo x₁_ex3 (Real.pi / √2))
    (hx' : 2 * x₂_ex3 - p 0 ∈ Set.Ioo x₁_ex3 (Real.pi / √2)) :
    extL₂ (pt (2 * x₂_ex3 - p 0) (p 1)) = -extL₂ p := by
  set x := p 0; set e := Real.exp (1 / 2); have he : e ≠ 0 := (Real.exp_pos _).ne'
  have hca : Real.cos (x₂_ex3 / √2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip
    ⟨x₁_gt_neg_pi_div_sqrt_two.trans x₁_ex3_lt_x₂_ex3, x₂_lt_pi_div_sqrt_two⟩)).ne'
  have hcb : Real.cos (x / √2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip ⟨x₁_gt_neg_pi_div_sqrt_two.trans hx.1, hx.2⟩)).ne'
  have hcb' : Real.cos ((2 * x₂_ex3 - x) / √2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (x_div_mem_of_strip
      ⟨x₁_gt_neg_pi_div_sqrt_two.trans hx'.1, hx'.2⟩)).ne'
  have hsa : Real.sin (x₂_ex3 / √2) = e⁻¹ * Real.cos (x₂_ex3 / √2) := by
    have ht : Real.tan (x₂_ex3 / √2) = e⁻¹ := by
      rw [x₂_ex3_def, mul_div_cancel_left₀ _ sqrt_two_ne_zero, Real.tan_arctan, Real.exp_neg]
    rw [Real.tan_eq_sin_div_cos] at ht; field_simp [hca] at ht ⊢; exact ht
  obtain ⟨hp_b, hm_b⟩ := u₃_alg_ratio hcb; obtain ⟨hp_b', hm_b'⟩ := u₃_alg_ratio hcb'
  have hch := (Real.cosh_pos (1 / 2 : ℝ)).ne'
  have hden_b : Real.sin (x / √2) + e * Real.cos (x / √2) ≠ 0 := by
    intro h0; apply (one_add_u₃_pos hx).ne'; rw [hp_b, h0, zero_div]
  have hnum : e⁻¹ * Real.cos ((2 * x₂_ex3 - x) / √2) - Real.sin ((2 * x₂_ex3 - x) / √2) =
      -(Real.cos (x₂_ex3 / √2) ^ 2 * (1 + e⁻¹ ^ 2) *
        (e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2))) := by
    rw [show e⁻¹ * Real.cos ((2 * x₂_ex3 - x) / √2) - Real.sin ((2 * x₂_ex3 - x) / √2) =
        -(Real.sin ((2 * x₂_ex3 - x) / √2) + -e⁻¹ * Real.cos ((2 * x₂_ex3 - x) / √2)) by ring,
      sin_cos_reflect_combo (x := x) (β := -e⁻¹) hsa]; ring
  have hden : Real.sin ((2 * x₂_ex3 - x) / √2) + e * Real.cos ((2 * x₂_ex3 - x) / √2) =
      Real.cos (x₂_ex3 / √2) ^ 2 * (1 + e⁻¹ ^ 2) *
        (Real.sin (x / √2) + e * Real.cos (x / √2)) := by
    have h := sin_cos_reflect_combo (x := x) (β := e) hsa
    have hf : (2 * e⁻¹ + e * (1 - e⁻¹ ^ 2)) * Real.cos (x / √2) +
        (2 * e⁻¹ * e - (1 - e⁻¹ ^ 2)) * Real.sin (x / √2) =
        (1 + e⁻¹ ^ 2) * (Real.sin (x / √2) + e * Real.cos (x / √2)) := by field_simp; ring
    rw [hf] at h; linear_combination h
  have hc2 : Real.cos (x₂_ex3 / √2) ^ 2 * (1 + e⁻¹ ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hca) (by positivity)
  have hratio : (1 - u₃ (2 * x₂_ex3 - x)) / (1 + u₃ (2 * x₂_ex3 - x)) =
      -((1 - u₃ x) / (1 + u₃ x)) := by
    rw [hm_b', hp_b', hm_b, hp_b]
    change ((e⁻¹ * Real.cos ((2 * x₂_ex3 - x) / √2) - Real.sin ((2 * x₂_ex3 - x) / √2)) /
        (Real.cosh (1 / 2) * Real.cos ((2 * x₂_ex3 - x) / √2))) /
      ((Real.sin ((2 * x₂_ex3 - x) / √2) + e * Real.cos ((2 * x₂_ex3 - x) / √2)) /
        (Real.cosh (1 / 2) * Real.cos ((2 * x₂_ex3 - x) / √2))) =
      -((e⁻¹ * Real.cos (x / √2) - Real.sin (x / √2)) / (Real.cosh (1 / 2) * Real.cos (x / √2)) /
        ((Real.sin (x / √2) + e * Real.cos (x / √2)) / (Real.cosh (1 / 2) * Real.cos (x / √2))))
    rw [hnum, hden]
    have hcb'' : Real.cos ((x₂_ex3 * 2 - x) / √2) ≠ 0 := by rwa [mul_comm x₂_ex3 2]
    field_simp [hch, hcb, hcb', hcb'', hc2, hden_b]
  have harg : (1 - u₃ (2 * x₂_ex3 - x)) / (Real.exp (g₃ (p 1) - 1) * (1 + u₃ (2 * x₂_ex3 - x))) =
      -((1 - u₃ x) / (Real.exp (g₃ (p 1) - 1) * (1 + u₃ x))) := by
    have h := congrArg (· * (Real.exp (g₃ (p 1) - 1))⁻¹) hratio
    simp only [div_eq_mul_inv, mul_inv] at h ⊢
    linear_combination h
  simp only [extL₂, pt_zero, pt_one]
  rw [harg, Real.arctan_neg]
  ring

private lemma exp_neg_f₃_eq {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    Real.exp (-f₃ x) = (1 - u₃ x) / (1 + u₃ x) := by
  have h1p : 0 < 1 + u₃ x := one_add_u₃_pos ⟨hx.1, hx.2.trans x₂_lt_pi_div_sqrt_two⟩
  have h1m : 0 < 1 - u₃ x := one_sub_u₃_pos ⟨x₁_gt_neg_pi_div_sqrt_two.trans hx.1, hx.2⟩
  rw [f₃_def, show (1 / Real.cosh (1 / 2)) * Real.tan (x / √2) + Real.tanh (1 / 2) = u₃ x from rfl,
    Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
    show -(2 * (1 / 2 * Real.log ((1 + u₃ x) / (1 - u₃ x)))) =
      Real.log (((1 + u₃ x) / (1 - u₃ x))⁻¹) by rw [Real.log_inv]; ring,
    Real.exp_log (inv_pos.mpr (div_pos h1p h1m)), inv_div]

private lemma extL₁_eq_z₃Fun {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    extL₁ p = z₃Fun p := by
  have h1p : 0 < 1 + u₃ (p 0) := one_add_u₃_pos ⟨hx.1, hx.2.trans x₂_lt_pi_div_sqrt_two⟩
  have h1m : 0 < 1 - u₃ (p 0) := one_sub_u₃_pos ⟨x₁_gt_neg_pi_div_sqrt_two.trans hx.1, hx.2⟩
  have hinv := Real.arctan_inv_of_pos (div_pos (mul_pos (Real.exp_pos (1 - g₃ (p 1))) h1m) h1p)
  rw [inv_div] at hinv
  have hexp : Real.exp (-f₃ (p 0) - g₃ (p 1) + 1) =
      Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0)) / (1 + u₃ (p 0)) := by
    rw [show -f₃ (p 0) - g₃ (p 1) + 1 = (1 - g₃ (p 1)) + (-f₃ (p 0)) by ring, Real.exp_add,
      exp_neg_f₃_eq hx]; ring
  rw [extL₁, hinv, z₃Fun_def, hexp, z₂_ex3_def]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [sqrt_two_ne_zero]; rw [h2]; ring

private lemma extL₂_eq_z₃Fun {p : EuclideanSpace ℝ (Fin 2)} (hx : p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    extL₂ p = z₃Fun p := by
  have h1p : 0 < 1 + u₃ (p 0) := one_add_u₃_pos ⟨hx.1, hx.2.trans x₂_lt_pi_div_sqrt_two⟩
  have hexp : Real.exp (-f₃ (p 0) - g₃ (p 1) + 1) =
      (1 - u₃ (p 0)) / (Real.exp (g₃ (p 1) - 1) * (1 + u₃ (p 0))) := by
    rw [show -f₃ (p 0) - g₃ (p 1) + 1 = -(g₃ (p 1) - 1) + (-f₃ (p 0)) by ring, Real.exp_add,
      Real.exp_neg, exp_neg_f₃_eq hx]
    field_simp [(Real.exp_pos (g₃ (p 1) - 1)).ne', h1p.ne']
  rw [extL₂, z₃Fun_def, hexp]

private lemma extL₃_eq_z₃Fun {p : EuclideanSpace ℝ (Fin 2)} (hy : p 1 ∈ Set.Ioi y₁_ex3) :
    extL₃ p = z₃Fun p := by
  have hg := Real.exp_log (g₃Arg_pos_on_Ioi_y₁ hy)
  have harg : (√(Real.exp 1) - (Real.tanh (p 1 / √2))⁻¹) /
      (Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1)) = Real.exp (-g₃ (p 1)) := by
    rw [Real.exp_neg, g₃_def, hg, g₃Arg_def, inv_div]
  rw [extL₃, harg, ← Real.exp_add, z₃Fun_def]; ring_nf

private lemma extL₃_reflect {p : EuclideanSpace ℝ (Fin 2)} (hy : p 1 ∈ Set.Ioo 0 (2 * y₁_ex3)) :
    extL₃ (pt (p 0) (2 * y₁_ex3 - p 1)) = -extL₃ p := by
  simp only [extL₃, pt_zero, pt_one]; rw [← mul_neg, ← Real.arctan_neg]; congr 2; rw [← mul_neg]
  congr 1
  set e := Real.exp (1 / 2); have he : e ≠ 0 := (Real.exp_pos _).ne'
  have he1 : Real.exp 1 = e ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hsqe : √(Real.exp 1) = e :=
    (Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le).2 (by rw [← he1])
  have hchb_eq : Real.cosh (y₁_ex3 / √2) = e * Real.sinh (y₁_ex3 / √2) := by
    have ht : Real.tanh (y₁_ex3 / √2) = e⁻¹ := by
      rw [y₁_ex3_def, mul_div_cancel_left₀ _ sqrt_two_ne_zero,
        Real.tanh_artanh ⟨by linarith [Real.exp_pos (-(1 / 2 : ℝ))],
          Real.exp_lt_one_iff.mpr (by norm_num)⟩, Real.exp_neg]
    rw [Real.tanh_eq_sinh_div_cosh] at ht
    field_simp [(Real.cosh_pos _).ne', he] at ht ⊢; linear_combination -ht
  have hsht : Real.sinh (p 1 / √2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (div_pos hy.1 sqrt_two_pos)).ne'
  have hsht' : Real.sinh ((2 * y₁_ex3 - p 1) / √2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (div_pos (by linarith [hy.2]) sqrt_two_pos)).ne'
  have hden1 : Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1) ≠ 0 := by
    have ht0 : 0 < Real.tanh (p 1 / √2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (div_pos hy.1 sqrt_two_pos)) (Real.cosh_pos _)
    have hv : 1 < (Real.tanh (p 1 / √2))⁻¹ := (one_lt_inv₀ ht0).mpr (Real.tanh_lt_one _)
    have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [hsqe, he1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [hsqe, he1] at hden1 ⊢; simp_rw [Real.tanh_eq_sinh_div_cosh, inv_div] at hden1 ⊢
  have hden1' : e * Real.cosh (p 1 / √2) - Real.sinh (p 1 / √2) ≠ 0 := by
    intro h0; apply hden1; field_simp [hsht]; linear_combination e * h0
  have hsh' : Real.sinh ((2 * y₁_ex3 - p 1) / √2) =
      Real.sinh (2 * (y₁_ex3 / √2)) * Real.cosh (p 1 / √2) -
        Real.cosh (2 * (y₁_ex3 / √2)) * Real.sinh (p 1 / √2) := by
    rw [show (2 * y₁_ex3 - p 1) / √2 = 2 * (y₁_ex3 / √2) - p 1 / √2 by ring, Real.sinh_sub]
  have hch' : Real.cosh ((2 * y₁_ex3 - p 1) / √2) =
      Real.cosh (2 * (y₁_ex3 / √2)) * Real.cosh (p 1 / √2) -
        Real.sinh (2 * (y₁_ex3 / √2)) * Real.sinh (p 1 / √2) := by
    rw [show (2 * y₁_ex3 - p 1) / √2 = 2 * (y₁_ex3 / √2) - p 1 / √2 by ring, Real.cosh_sub]
  set A := Real.sinh (y₁_ex3 / √2) ^ 2 * (e ^ 2 - 1)
  have hA : A ≠ 0 := mul_ne_zero
    (pow_ne_zero 2 (Real.sinh_pos_iff.mpr (div_pos y₁_ex3_pos sqrt_two_pos)).ne')
    (sub_pos.mpr (by rw [← he1]; exact Real.one_lt_exp_iff.mpr one_pos)).ne'
  have hnum'_eq : e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) - Real.cosh ((2 * y₁_ex3 - p 1) / √2) =
      A * (Real.cosh (p 1 / √2) - e * Real.sinh (p 1 / √2)) := by
    rw [hsh', hch', Real.sinh_two_mul, Real.cosh_two_mul, hchb_eq]; dsimp only [A]; ring
  have hden'_eq : e ^ 2 * Real.cosh ((2 * y₁_ex3 - p 1) / √2) -
      e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) =
      A * (e * (e * Real.cosh (p 1 / √2) - Real.sinh (p 1 / √2))) := by
    rw [hsh', hch', Real.sinh_two_mul, Real.cosh_two_mul, hchb_eq]; dsimp only [A]; ring
  have hden2' : e ^ 2 * Real.cosh ((2 * y₁_ex3 - p 1) / √2) -
      e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) ≠ 0 := by
    rw [hden'_eq]; exact mul_ne_zero hA (mul_ne_zero he hden1')
  rw [show (e - Real.cosh ((2 * y₁_ex3 - p 1) / √2) / Real.sinh ((2 * y₁_ex3 - p 1) / √2)) /
      (e ^ 2 * (Real.cosh ((2 * y₁_ex3 - p 1) / √2) / Real.sinh ((2 * y₁_ex3 - p 1) / √2)) - e) =
      (e * Real.sinh ((2 * y₁_ex3 - p 1) / √2) - Real.cosh ((2 * y₁_ex3 - p 1) / √2)) /
        (e ^ 2 * Real.cosh ((2 * y₁_ex3 - p 1) / √2) - e * Real.sinh ((2 * y₁_ex3 - p 1) / √2)) by
      field_simp [hsht', hden2'], hnum'_eq, hden'_eq, mul_div_mul_left _ _ hA]
  field_simp [hsht, he, hden1']; ring

private lemma harmonicOnNhd_of_reflect_coord {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hU_cd : ContDiffOn ℝ ∞ w U)
    (i : Fin 2) (c C : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hHarm : ∀ p ∈ U, p i ≠ c →
      (∃ V, IsOpen V ∧ p ∈ V ∧ Set.EqOn w z₃Fun V ∧ V ⊆ domain₃) ∨
      (∃ V, IsOpen V ∧ p ∈ V ∧
        Set.EqOn w (fun q ↦ C + (-1 : ℝ) * z₃Fun (Φ q)) V ∧ V ⊆ Φ ⁻¹' domain₃)) :
    HarmonicOnNhd w U := by
  refine harmonicOnNhd_of_contDiffOn_of_eq_zero_coord_ne hU hU_cd i c fun p hp hne ↦ ?_
  rcases hHarm p hp hne with ⟨V, hVo, hpV, heq, hsub⟩ | ⟨V, hVo, hpV, heq, hsub⟩
  · exact (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (hVo.mem_nhds hpV)
      fun q hq ↦ (heq hq).symm)).1 (harmonicOnNhd_z₃Fun p (hsub hpV))
  · exact (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (hVo.mem_nhds hpV)
      fun q hq ↦ (heq hq).symm)).1
      (harmonicOnNhd_affine_combo harmonicOnNhd_z₃Fun Φ C (-1) p (hsub hpV))

/-- Local `180°`-rotation harmonic extension of `Σ₃` across
`L₁ = {(x₁_ex3, y, z₂_ex3) : y > y₁_ex3}`. -/
theorem exists_harmonic_extension_sigma₃_L₁ {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioi y₁_ex3) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd w (Metric.ball (pt x₁_ex3 y₀) r) ∧
      (∀ p ∈ Metric.ball (pt x₁_ex3 y₀) r ∩ domain₃, w p = z₃Fun p) ∧
      (∀ p ∈ Metric.ball (pt x₁_ex3 y₀) r,
        w (pt (2 * x₁_ex3 - p 0) (p 1)) = 2 * z₂_ex3 - w p) := by
  let r : ℝ := min (min (x₂_ex3 - x₁_ex3) (x₁_ex3 + Real.pi / √2)) (y₀ - y₁_ex3)
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr x₁_ex3_lt_x₂_ex3)
    (by linarith [x₁_gt_neg_pi_div_sqrt_two])) (sub_pos.mpr hy₀)
  have hr1 : r ≤ x₂_ex3 - x₁_ex3 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ x₁_ex3 + Real.pi / √2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ y₀ - y₁_ex3 := min_le_right _ _
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (x₁_ex3 - r) (x₁_ex3 + r) ∧ p 1 ∈ Set.Ioi y₁_ex3}
  have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous)
  have hB_U : Metric.ball (pt x₁_ex3 y₀) r ⊆ U := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := mem_ball_pt_coords hp; rw [pt_zero] at h0; rw [pt_one] at h1
    rw [abs_lt] at h0 h1; exact ⟨⟨by linarith, by linarith⟩, by change y₁_ex3 < p 1; linarith⟩
  have hU_strip : ∀ p ∈ U, p 0 ∈ Set.Ioo (-(Real.pi / √2)) x₂_ex3 := fun p hp ↦
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hU_cd : ContDiffOn ℝ ∞ extL₁ U := fun p hp ↦ by
    have hu_cd := ContDiffAt.comp (g := u₃) p
      (contDiffAt_u₃ ⟨(hU_strip p hp).1, (hU_strip p hp).2.trans x₂_lt_pi_div_sqrt_two⟩)
      (coord_contDiffAt 0 p)
    have hg_cd := ContDiffAt.comp (g := g₃) p
      (contDiffOn_g₃.contDiffAt (isOpen_Ioi.mem_nhds hp.2)) (coord_contDiffAt 1 p)
    have hden_ne : Real.exp (1 - g₃ (p 1)) * (1 - u₃ (p 0)) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (one_sub_u₃_pos (hU_strip p hp)).ne'
    exact (contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p
      ((contDiffAt_const.add hu_cd).div
        ((Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.sub hg_cd)).mul
          (contDiffAt_const.sub hu_cd)) hden_ne)))).contDiffWithinAt
  let Φ := planeAffineIso (-1) 1 (by norm_num) (by norm_num) false (pt (2 * x₁_ex3) 0)
  have hΦ : ∀ q, Φ q = pt (2 * x₁_ex3 - q 0) (q 1) := fun q ↦ by
    simp only [Φ, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  have hU_harm : HarmonicOnNhd extL₁ U :=
    harmonicOnNhd_of_reflect_coord hU hU_cd 0 x₁_ex3 (2 * z₂_ex3) Φ fun p hp hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inr ⟨U ∩ {q | q 0 < x₁_ex3},
          hU.inter (isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous), ⟨hp, hlt⟩,
          fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · have hqlt : q 0 < x₁_ex3 := hq.2
          have hq' : 2 * x₁_ex3 - q 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 :=
            ⟨by linarith, by linarith [hq.1.1.1]⟩
          dsimp only; rw [hΦ, ← extL₁_eq_z₃Fun (by simpa using hq'), extL₁_reflect (hU_strip q hq.1)
            ⟨x₁_gt_neg_pi_div_sqrt_two.trans hq'.1, hq'.2⟩]; ring
        · have hqlt : q 0 < x₁_ex3 := hq.2
          rw [Set.mem_preimage, hΦ, mem_domain₃_iff, pt_zero, pt_one]
          exact ⟨⟨by linarith, by linarith [hq.1.1.1]⟩, hq.1.2⟩
      · refine Or.inl ⟨U ∩ {q | x₁_ex3 < q 0},
          hU.inter (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous), ⟨hp, hgt⟩,
          fun q hq ↦ extL₁_eq_z₃Fun ⟨hq.2, (hU_strip q hq.1).2⟩,
          fun q hq ↦ (mem_domain₃_iff _).mpr ⟨⟨hq.2, (hU_strip q hq.1).2⟩, hq.1.2⟩⟩
  refine ⟨r, hr, extL₁, hU_harm.mono hB_U,
    fun p hp ↦ extL₁_eq_z₃Fun ((mem_domain₃_iff _).mp hp.2).1, fun p hp ↦ ?_⟩
  have hpU := hB_U hp
  exact extL₁_reflect (hU_strip p hpU) ⟨by linarith [hpU.1.2], by linarith [hpU.1.1]⟩

/-- Local `180°`-rotation harmonic extension of `Σ₃` across
`L₂ = {(x₂_ex3, y, 0) : y > y₁_ex3}`. -/
theorem exists_harmonic_extension_sigma₃_L₂ {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioi y₁_ex3) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd w (Metric.ball (pt x₂_ex3 y₀) r) ∧
      (∀ p ∈ Metric.ball (pt x₂_ex3 y₀) r ∩ domain₃, w p = z₃Fun p) ∧
      (∀ p ∈ Metric.ball (pt x₂_ex3 y₀) r, w (pt (2 * x₂_ex3 - p 0) (p 1)) = -w p) := by
  let r : ℝ := min (min (x₂_ex3 - x₁_ex3) (Real.pi / √2 - x₂_ex3)) (y₀ - y₁_ex3)
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr x₁_ex3_lt_x₂_ex3)
    (sub_pos.mpr x₂_lt_pi_div_sqrt_two)) (sub_pos.mpr hy₀)
  have hr1 : r ≤ x₂_ex3 - x₁_ex3 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ Real.pi / √2 - x₂_ex3 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ y₀ - y₁_ex3 := min_le_right _ _
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (x₂_ex3 - r) (x₂_ex3 + r) ∧ p 1 ∈ Set.Ioi y₁_ex3}
  have hU : IsOpen U := (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous)
  have hB_U : Metric.ball (pt x₂_ex3 y₀) r ⊆ U := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := mem_ball_pt_coords hp; rw [pt_zero] at h0; rw [pt_one] at h1
    rw [abs_lt] at h0 h1; exact ⟨⟨by linarith, by linarith⟩, by change y₁_ex3 < p 1; linarith⟩
  have hU_strip : ∀ p ∈ U, p 0 ∈ Set.Ioo x₁_ex3 (Real.pi / √2) := fun p hp ↦
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hU_cd : ContDiffOn ℝ ∞ extL₂ U := fun p hp ↦ by
    have hu_cd := ContDiffAt.comp (g := u₃) p
      (contDiffAt_u₃ ⟨x₁_gt_neg_pi_div_sqrt_two.trans (hU_strip p hp).1, (hU_strip p hp).2⟩)
      (coord_contDiffAt 0 p)
    have hg_cd := ContDiffAt.comp (g := g₃) p
      (contDiffOn_g₃.contDiffAt (isOpen_Ioi.mem_nhds hp.2)) (coord_contDiffAt 1 p)
    have hden_ne : Real.exp (g₃ (p 1) - 1) * (1 + u₃ (p 0)) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' (one_add_u₃_pos (hU_strip p hp)).ne'
    exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p
      ((contDiffAt_const.sub hu_cd).div
        ((Real.contDiff_exp.contDiffAt.comp p (hg_cd.sub contDiffAt_const)).mul
          (contDiffAt_const.add hu_cd)) hden_ne))).contDiffWithinAt
  let Φ := planeAffineIso (-1) 1 (by norm_num) (by norm_num) false (pt (2 * x₂_ex3) 0)
  have hΦ : ∀ q, Φ q = pt (2 * x₂_ex3 - q 0) (q 1) := fun q ↦ by
    simp only [Φ, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  have hU_harm : HarmonicOnNhd extL₂ U :=
    harmonicOnNhd_of_reflect_coord hU hU_cd 0 x₂_ex3 0 Φ fun p hp hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inl ⟨U ∩ {q | q 0 < x₂_ex3},
          hU.inter (isOpen_Iio.preimage (EuclideanSpace.proj 0).continuous), ⟨hp, hlt⟩,
          fun q hq ↦ extL₂_eq_z₃Fun ⟨(hU_strip q hq.1).1, hq.2⟩,
          fun q hq ↦ (mem_domain₃_iff _).mpr ⟨⟨(hU_strip q hq.1).1, hq.2⟩, hq.1.2⟩⟩
      · refine Or.inr ⟨U ∩ {q | x₂_ex3 < q 0},
          hU.inter (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous), ⟨hp, hgt⟩,
          fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · have hqgt : x₂_ex3 < q 0 := hq.2
          have hq' : 2 * x₂_ex3 - q 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 :=
            ⟨by linarith [hq.1.1.2], by linarith⟩
          dsimp only; rw [hΦ, ← extL₂_eq_z₃Fun (by simpa using hq'), extL₂_reflect (hU_strip q hq.1)
            ⟨hq'.1, hq'.2.trans x₂_lt_pi_div_sqrt_two⟩]; ring
        · have hqgt : x₂_ex3 < q 0 := hq.2
          rw [Set.mem_preimage, hΦ, mem_domain₃_iff, pt_zero, pt_one]
          exact ⟨⟨by linarith [hq.1.1.2], by linarith⟩, hq.1.2⟩
  refine ⟨r, hr, extL₂, hU_harm.mono hB_U,
    fun p hp ↦ extL₂_eq_z₃Fun ((mem_domain₃_iff _).mp hp.2).1, fun p hp ↦ ?_⟩
  have hpU := hB_U hp
  exact extL₂_reflect (hU_strip p hpU) ⟨by linarith [hpU.1.2], by linarith [hpU.1.1]⟩

/-- Local `180°`-rotation harmonic extension of `Σ₃` across
`L₃ = {(x, y₁_ex3, 0) : x₁_ex3 < x < x₂_ex3}`. -/
theorem exists_harmonic_extension_sigma₃_L₃ {x₀' : ℝ} (hx₀ : x₀' ∈ Set.Ioo x₁_ex3 x₂_ex3) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      HarmonicOnNhd w (Metric.ball (pt x₀' y₁_ex3) r) ∧
      (∀ p ∈ Metric.ball (pt x₀' y₁_ex3) r ∩ domain₃, w p = z₃Fun p) ∧
      (∀ p ∈ Metric.ball (pt x₀' y₁_ex3) r, w (pt (p 0) (2 * y₁_ex3 - p 1)) = -w p) := by
  let r : ℝ := min (min (x₀' - x₁_ex3) (x₂_ex3 - x₀')) y₁_ex3
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) y₁_ex3_pos
  have hr1 : r ≤ x₀' - x₁_ex3 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ x₂_ex3 - x₀' := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ y₁_ex3 := min_le_right _ _
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo x₁_ex3 x₂_ex3 ∧ p 1 ∈ Set.Ioo 0 (2 * y₁_ex3)}
  have hU : IsOpen U := isOpen_rect_Ioo
  have hB_U : Metric.ball (pt x₀' y₁_ex3) r ⊆ U := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := mem_ball_pt_coords hp; rw [pt_zero] at h0; rw [pt_one] at h1
    rw [abs_lt] at h0 h1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hU_cd : ContDiffOn ℝ ∞ extL₃ U := fun p hp ↦ by
    have hf_cd := ContDiffAt.comp (g := f₃) p
      (contDiffOn_f₃.contDiffAt (isOpen_Ioo.mem_nhds hp.1)) (coord_contDiffAt 0 p)
    have ht_pos : 0 < Real.tanh (p 1 / √2) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (div_pos hp.2.1 sqrt_two_pos)) (Real.cosh_pos _)
    have htanh_cd : ContDiff ℝ ∞ Real.tanh := by
      rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
      exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'
    have hv_cd := (htanh_cd.contDiffAt.comp p ((coord_contDiffAt 1 p).div_const √2)).inv ht_pos.ne'
    have hden_pos : 0 < Real.exp 1 * (Real.tanh (p 1 / √2))⁻¹ - √(Real.exp 1) := by
      have hv : 1 < (Real.tanh (p 1 / √2))⁻¹ := (one_lt_inv₀ ht_pos).mpr (Real.tanh_lt_one _)
      have hsqe : √(Real.exp 1) = Real.exp (1 / 2) :=
        (Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le).2
          (by rw [sq, ← Real.exp_add]; norm_num)
      have he1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have he_gt : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
      rw [hsqe, he1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p
      ((Real.contDiff_exp.contDiffAt.comp p (hf_cd.neg.add contDiffAt_const)).mul
        ((contDiffAt_const.sub hv_cd).div ((contDiffAt_const.mul hv_cd).sub contDiffAt_const)
          hden_pos.ne')))).contDiffWithinAt
  let Φ := planeAffineIso 1 (-1) (by norm_num) (by norm_num) false (pt 0 (2 * y₁_ex3))
  have hΦ : ∀ q, Φ q = pt (q 0) (2 * y₁_ex3 - q 1) := fun q ↦ by
    simp only [Φ, planeAffineIso_false_apply]; ext i; fin_cases i <;> simp; ring
  have hU_harm : HarmonicOnNhd extL₃ U :=
    harmonicOnNhd_of_reflect_coord hU hU_cd 1 y₁_ex3 0 Φ fun p hp hne ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inr ⟨U ∩ {q | q 1 < y₁_ex3},
          hU.inter (isOpen_Iio.preimage (EuclideanSpace.proj 1).continuous), ⟨hp, hlt⟩,
          fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · have hqlt : q 1 < y₁_ex3 := hq.2
          dsimp only; rw [hΦ, ← extL₃_eq_z₃Fun (by simp only [pt_one, Set.mem_Ioi]; linarith),
            extL₃_reflect ⟨hq.1.2.1, by linarith⟩]; ring
        · have hqlt : q 1 < y₁_ex3 := hq.2
          rw [Set.mem_preimage, hΦ, mem_domain₃_iff, pt_zero, pt_one]
          exact ⟨hq.1.1, by change y₁_ex3 < 2 * y₁_ex3 - q 1; linarith⟩
      · refine Or.inl ⟨U ∩ {q | y₁_ex3 < q 1},
          hU.inter (isOpen_Ioi.preimage (EuclideanSpace.proj 1).continuous), ⟨hp, hgt⟩,
          fun q hq ↦ extL₃_eq_z₃Fun hq.2,
          fun q hq ↦ (mem_domain₃_iff _).mpr ⟨hq.1.1, hq.2⟩⟩
  exact ⟨r, hr, extL₃, hU_harm.mono hB_U,
    fun p hp ↦ extL₃_eq_z₃Fun ((mem_domain₃_iff _).mp hp.2).2,
    fun p hp ↦ extL₃_reflect (hB_U hp).2⟩

/-! ### ASCII-named disproofs for Propositions 5.2 and 5.3 -/

/-- Disproof of the global single-valued graph claim in Proposition 5.2 (`Σ₂`): no discrete set
`S ⊆ ℝ²` and harmonic function `u` on `ℝ² \ S` can agree with `z₂Fun` on `cuboidBase₂ \ S`. -/
theorem not_exists_global_harmonic_graph_sigma2 :
    ¬ ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsDiscrete S ∧ HarmonicOnNhd u Sᶜ ∧ Set.EqOn u z₂Fun (cuboidBase₂ \ S) :=
  not_exists_global_harmonic_graph_sigma₂

/-- Disproof of the double-periodicity claim in Proposition 5.3 (`Σ₃`): for every
`x ∈ (x₁_ex3, x₂_ex3)` and `T ≠ 0`, `y ↦ z₃Fun (pt x y)` is not `T`-periodic on `(y₁_ex3, ∞)`. -/
theorem not_periodic_y_sigma3 {x : ℝ} (hx : x ∈ Set.Ioo x₁_ex3 x₂_ex3) {T : ℝ} (hT : T ≠ 0) :
    ¬ (∀ y > y₁_ex3, y + T > y₁_ex3 → z₃Fun (pt x (y + T)) = z₃Fun (pt x y)) :=
  not_periodic_y_z₃Fun hx hT

/-- Disproof of the global single-valued graph claim in Proposition 5.3 (`Σ₃`): no discrete set
`S ⊆ ℝ²` and harmonic function `u` on `ℝ² \ S` can agree with `z₃Fun` on `domain₃ \ S`. -/
theorem not_exists_global_harmonic_graph_sigma3 :
    ¬ ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsDiscrete S ∧ HarmonicOnNhd u Sᶜ ∧ Set.EqOn u z₃Fun (domain₃ \ S) :=
  not_exists_global_harmonic_graph_sigma₃

end Papers.arxiv_2605_13033
