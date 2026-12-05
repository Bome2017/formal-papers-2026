module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Medial Axis of the Sharpness Curves $\mathcal{C}_\alpha$

This module formalizes Section 5 medial-axis lemmas of Borrelli–Follet–Thibert (*Submanifolds of
class $C^{1,\alpha}$ and sets with positive $\mu$-reach*, arXiv:2602.12999v1): the intermediate
algebraic inequalities, the emptiness of the medial axis for a positive branch of
$t \mapsto t^{1+\alpha}$, and the complete characterization of the medial axis and metric
projections of $\mathcal{C}_\alpha = \{(t, |t|^{1+\alpha}) \mid t \in \mathbb{R}\}$ for
$\alpha \in [0, 1)$, together with the boundary-case counterexample showing that the strict
intermediate inequalities fail at $\alpha = 0$. All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter

/-! ### Branch curve definition and Euclidean plane distance helpers -/

/-- The positive-branch graph $\{(t, t^{1+\alpha}) \mid t \in I\} \subseteq \mathbb{E}^2$. -/
noncomputable def sharpHalfCurve (α : ℝ) (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t ↦ !₂[t, t ^ (1 + α)]) '' I

/-- Unfolding formula for `sharpHalfCurve`. -/
lemma sharpHalfCurve_def (α : ℝ) (I : Set ℝ) :
    sharpHalfCurve α I = (fun t ↦ !₂[t, t ^ (1 + α)]) '' I := by rfl

/-- Membership characterization for `sharpHalfCurve`. -/
@[simp]
lemma mem_sharpHalfCurve_iff {α : ℝ} {I : Set ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sharpHalfCurve α I ↔ ∃ t ∈ I, !₂[t, t ^ (1 + α)] = p := by rfl

/-- The curve $\mathcal{C}_\alpha$ is closed in $\mathbb{E}^2$ for all $\alpha \ge 0$. -/
lemma isClosed_sharpCurve {α : ℝ} (hα : 0 ≤ α) : IsClosed (sharpCurve α) := by
  rw [sharpCurve_def]
  exact isClosed_eq (EuclideanSpace.proj (1 : Fin 2) |>.continuous)
    (((EuclideanSpace.proj (0 : Fin 2) |>.continuous).abs).rpow_const fun _ ↦
      Or.inr (by linarith))

/-- The curve $\mathcal{C}_\alpha$ is nonempty for all $\alpha \ge 0$. -/
lemma nonempty_sharpCurve {α : ℝ} (hα : 0 ≤ α) : (sharpCurve α).Nonempty :=
  ⟨!₂[0, 0], by simp [mem_sharpCurve_iff, Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0)]⟩

/-- Squared Euclidean distance formula in $\mathbb{E}^2$. -/
lemma dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma dist_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_fin2]

/-- Points of $\mathcal{C}_\alpha$ are uniquely determined by their first coordinate. -/
lemma eq_of_mem_sharpCurve {α : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ sharpCurve α) (hq : q ∈ sharpCurve α) (h0 : p 0 = q 0) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, mem_sharpCurve_iff] at hp hq ⊢
    rw [hp, hq, h0]

/-- Coordinate form of a point on $\mathcal{C}_\alpha$. -/
lemma sharpCurve_pt_eq {α : ℝ} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ sharpCurve α) :
    q = !₂[q 0, |q 0| ^ (1 + α)] := by
  ext i; fin_cases i
  · simp
  · simpa [mem_sharpCurve_iff] using hq

/-- Every point $(t, |t|^{1+\alpha})$ belongs to $\mathcal{C}_\alpha$. -/
lemma pt_mem_sharpCurve (α t : ℝ) : !₂[t, |t| ^ (1 + α)] ∈ sharpCurve α := by
  simp [mem_sharpCurve_iff]

/-! ### Intermediate inequalities and counterexample at $\alpha = 0$ -/

private lemma hasDerivAt_rpow_const_pos {x p : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

private lemma rpow_one_add_eq {x α : ℝ} (hx : 0 < x) : x ^ (1 + α) = x * x ^ α := by
  rw [Real.rpow_add hx, Real.rpow_one]

/-- First intermediate strict inequality for $\alpha \in (0, 1)$ and $0 \le t_1 < t_2$. -/
theorem lem_cas_pair_inegalite_intermediare_one {α t₁ t₂ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    (1 + 2 * α) * (t₂ ^ (1 + α) * t₁ ^ α - t₂ ^ α * t₁ ^ (1 + α)) <
      t₂ ^ (1 + 2 * α) - t₁ ^ (1 + 2 * α) := by
  obtain ⟨hα0, hα1⟩ := hα
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have ht₂_pos : 0 < t₂ := ht
    rw [Real.zero_rpow hα0.ne', Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0),
      Real.zero_rpow (by linarith : (1 : ℝ) + 2 * α ≠ 0)]
    simp only [mul_zero, sub_zero]
    positivity
  · set f : ℝ → ℝ := fun x ↦
      x ^ (1 + 2 * α) - t₁ ^ (1 + 2 * α) -
        (1 + 2 * α) * (x ^ (1 + α) * t₁ ^ α - x ^ α * t₁ ^ (1 + α))
    set g : ℝ → ℝ := fun x ↦
      (1 + 2 * α) * (x ^ (1 + α) - (1 + α) * x * t₁ ^ α + α * t₁ ^ (1 + α))
    have hpos : ∀ x ∈ Set.Ici t₁, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le ht₁_pos hx).ne'
    have hg_cont : ContinuousOn g (Set.Ici t₁) :=
      continuousOn_const.mul
        (((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx)).sub
          ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add continuousOn_const)
    have hg_deriv : ∀ x ∈ Set.Ioi t₁,
        HasDerivAt g ((1 + 2 * α) * (1 + α) * (x ^ α - t₁ ^ α)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ht₁_pos hx
      have h1 := hasDerivAt_rpow_const_pos (p := 1 + α) hx_pos
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 + α) * y * t₁ ^ α) ((1 + α) * t₁ ^ α) x := by
        simpa [mul_assoc] using ((hasDerivAt_id x).const_mul (1 + α)).mul_const (t₁ ^ α)
      have h3 := ((h1.sub h2).add_const (α * t₁ ^ (1 + α))).const_mul (1 + 2 * α)
      convert h3 using 1
      have : (1 + α) - 1 = α := by ring
      rw [this]; ring
    have hg_mono : StrictMonoOn g (Set.Ici t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₁) hg_cont fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hg_deriv x hx).deriv]
      have : 0 < x ^ α - t₁ ^ α := sub_pos.mpr (Real.rpow_lt_rpow ht₁_pos.le hx hα0)
      positivity
    have hg_t₁ : g t₁ = 0 := by
      simp only [g]
      rw [mul_assoc, ← rpow_one_add_eq ht₁_pos]
      ring
    have hf_cont : ContinuousOn f (Set.Ici t₁) :=
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx)).sub continuousOn_const).sub
        (continuousOn_const.mul
          (((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx)).mul continuousOn_const).sub
            ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx)).mul continuousOn_const)))
    have hf_deriv : ∀ x ∈ Set.Ioi t₁, HasDerivAt f (g x / x ^ (1 - α)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ht₁_pos hx
      have h1 := hasDerivAt_rpow_const_pos (p := 1 + 2 * α) hx_pos
      have h2 := (hasDerivAt_rpow_const_pos (p := 1 + α) hx_pos).mul_const (t₁ ^ α)
      have h3 := (hasDerivAt_rpow_const_pos (p := α) hx_pos).mul_const (t₁ ^ (1 + α))
      have h4 := (h1.sub_const (t₁ ^ (1 + 2 * α))).sub ((h2.sub h3).const_mul (1 + 2 * α))
      convert h4 using 1
      rw [div_eq_iff (Real.rpow_pos_of_pos hx_pos _).ne']
      have hp1 : x ^ (2 * α) * x ^ (1 - α) = x ^ (1 + α) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hp2 : x ^ α * x ^ (1 - α) = x := by rw [← Real.rpow_add hx_pos]; simp
      have hp3 : x ^ (α - 1) * x ^ (1 - α) = 1 := by rw [← Real.rpow_add hx_pos]; simp
      rw [show (1 + 2 * α) - 1 = 2 * α by ring, show (1 + α) - 1 = α by ring]
      simp only [g]
      linear_combination -(1 + 2 * α) * hp1 + (1 + 2 * α) * (1 + α) * t₁ ^ α * hp2 -
        (1 + 2 * α) * α * t₁ ^ (1 + α) * hp3
    have hf_mono : StrictMonoOn f (Set.Ici t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₁) hf_cont fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hf_deriv x hx).deriv]
      have hg_pos : 0 < g x := by rw [← hg_t₁]; exact hg_mono le_rfl (le_of_lt hx) hx
      exact div_pos hg_pos (Real.rpow_pos_of_pos (lt_trans ht₁_pos hx) _)
    have hf_pos : 0 < f t₂ := by
      have hf_t₁ : f t₁ = 0 := by simp only [f]; ring
      rw [← hf_t₁]
      exact hf_mono le_rfl (le_of_lt ht) ht
    simp only [f] at hf_pos
    linarith

/-- Second intermediate strict inequality for $\alpha \in (0, 1)$ and $0 \le t_1 < t_2$. -/
theorem lem_cas_pair_inegalite_intermediare_two {α t₁ t₂ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    2 * α * (t₂ ^ (1 + α) - t₁ ^ (1 + α)) <
      (1 + α) * (t₂ + t₁) * (t₂ ^ α - t₁ ^ α) := by
  obtain ⟨hα0, hα1⟩ := hα
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have ht₂_pos : 0 < t₂ := ht
    rw [Real.zero_rpow hα0.ne', Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0)]
    simp only [sub_zero, add_zero]
    rw [show (1 + α) * t₂ * t₂ ^ α = (1 + α) * (t₂ * t₂ ^ α) by ring, ← rpow_one_add_eq ht₂_pos]
    have hpos : 0 < t₂ ^ (1 + α) := Real.rpow_pos_of_pos ht₂_pos _
    nlinarith
  · set f : ℝ → ℝ := fun x ↦
      (1 - α) * x ^ (1 + α) - (1 + α) * x * t₁ ^ α + (1 + α) * t₁ * x ^ α -
        (1 - α) * t₁ ^ (1 + α)
    set g : ℝ → ℝ := fun x ↦
      (1 + α) * ((1 - α) * x - t₁ ^ α * x ^ (1 - α) + α * t₁)
    have hpos : ∀ x ∈ Set.Ici t₁, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le ht₁_pos hx).ne'
    have hg_cont : ContinuousOn g (Set.Ici t₁) :=
      continuousOn_const.mul
        (((continuousOn_const.mul continuousOn_id).sub
          (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx)))).add
          continuousOn_const)
    have hg_deriv : ∀ x ∈ Set.Ioi t₁,
        HasDerivAt g ((1 + α) * (1 - α) * (x ^ α - t₁ ^ α) * x ^ (-α)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ht₁_pos hx
      have h1 : HasDerivAt (fun y : ℝ ↦ (1 - α) * y) (1 - α) x := by
        simpa using (hasDerivAt_id x).const_mul (1 - α)
      have h2 := (hasDerivAt_rpow_const_pos (p := 1 - α) hx_pos).const_mul (t₁ ^ α)
      have h3 := ((h1.sub h2).add_const (α * t₁)).const_mul (1 + α)
      convert h3 using 1
      have hp : x ^ α * x ^ (-α) = 1 := by rw [← Real.rpow_add hx_pos]; simp
      rw [show (1 - α) - 1 = -α by ring]
      linear_combination (1 + α) * (1 - α) * hp
    have hg_mono : StrictMonoOn g (Set.Ici t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₁) hg_cont fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hg_deriv x hx).deriv]
      have hx_pos : 0 < x := lt_trans ht₁_pos hx
      have hsub : 0 < x ^ α - t₁ ^ α := sub_pos.mpr (Real.rpow_lt_rpow ht₁_pos.le hx hα0)
      have h1m : 0 < 1 - α := sub_pos.mpr hα1
      positivity
    have hg_t₁ : g t₁ = 0 := by
      simp only [g]
      have hp : t₁ ^ α * t₁ ^ (1 - α) = t₁ := by rw [← Real.rpow_add ht₁_pos]; simp
      rw [hp]; ring
    have hf_cont : ContinuousOn f (Set.Ici t₁) :=
      (((continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx))).sub
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).add
        (continuousOn_const.mul
          (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hpos x hx)))).sub
        continuousOn_const
    have hf_deriv : ∀ x ∈ Set.Ioi t₁, HasDerivAt f (g x / x ^ (1 - α)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ht₁_pos hx
      have h1 := (hasDerivAt_rpow_const_pos (p := 1 + α) hx_pos).const_mul (1 - α)
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 + α) * y * t₁ ^ α) ((1 + α) * t₁ ^ α) x := by
        simpa [mul_assoc] using ((hasDerivAt_id x).const_mul (1 + α)).mul_const (t₁ ^ α)
      have h3 := (hasDerivAt_rpow_const_pos (p := α) hx_pos).const_mul ((1 + α) * t₁)
      have h4 := ((h1.sub h2).add h3).sub_const ((1 - α) * t₁ ^ (1 + α))
      convert h4 using 1
      rw [div_eq_iff (Real.rpow_pos_of_pos hx_pos _).ne']
      have hp1 : x ^ α * x ^ (1 - α) = x := by rw [← Real.rpow_add hx_pos]; simp
      have hp2 : x ^ (α - 1) * x ^ (1 - α) = 1 := by rw [← Real.rpow_add hx_pos]; simp
      rw [show (1 + α) - 1 = α by ring]
      simp only [g]
      linear_combination -(1 + α) * (1 - α) * hp1 - (1 + α) * α * t₁ * hp2
    have hf_mono : StrictMonoOn f (Set.Ici t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici t₁) hf_cont fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hf_deriv x hx).deriv]
      have hg_pos : 0 < g x := by rw [← hg_t₁]; exact hg_mono le_rfl (le_of_lt hx) hx
      exact div_pos hg_pos (Real.rpow_pos_of_pos (lt_trans ht₁_pos hx) _)
    have hf_pos : 0 < f t₂ := by
      have hf_t₁ : f t₁ = 0 := by simp only [f]; ring
      rw [← hf_t₁]
      exact hf_mono le_rfl (le_of_lt ht) ht
    have hm1 := (rpow_one_add_eq (α := α) ht₁_pos).symm
    have hm2 := (rpow_one_add_eq (α := α) (lt_trans ht₁_pos ht)).symm
    simp only [f] at hf_pos
    have hexpand :
        (1 + α) * (t₂ + t₁) * (t₂ ^ α - t₁ ^ α) - 2 * α * (t₂ ^ (1 + α) - t₁ ^ (1 + α)) =
          (1 - α) * t₂ ^ (1 + α) - (1 + α) * t₂ * t₁ ^ α + (1 + α) * t₁ * t₂ ^ α -
            (1 - α) * t₁ ^ (1 + α) := by
      linear_combination (1 + α) * hm2 - (1 + α) * hm1
    linarith

/-- Boundary-case counterexample at $\alpha = 0$: both strict intermediate inequalities fail
(reducing to equalities for every $0 \le t_1 < t_2$, illustrated at $t_1 = 1, t_2 = 2$). -/
theorem counterexample_lem_cas_pair_alpha_zero :
    ¬ (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
        (1 + 2 * (0 : ℝ)) * (t₂ ^ (1 + (0 : ℝ)) * t₁ ^ (0 : ℝ) -
          t₂ ^ (0 : ℝ) * t₁ ^ (1 + (0 : ℝ))) <
          t₂ ^ (1 + 2 * (0 : ℝ)) - t₁ ^ (1 + 2 * (0 : ℝ))) ∧
    ¬ (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ →
        2 * (0 : ℝ) * (t₂ ^ (1 + (0 : ℝ)) - t₁ ^ (1 + (0 : ℝ))) <
          (1 + (0 : ℝ)) * (t₂ + t₁) * (t₂ ^ (0 : ℝ) - t₁ ^ (0 : ℝ))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h12 := h 1 2 (by norm_num) (by norm_num); norm_num at h12
  · have h12 := h 1 2 (by norm_num) (by norm_num); norm_num at h12

/-! ### Emptiness of the medial axis on a positive branch -/

private lemma first_order_sharp_branch {α u v t : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (htI : t ∈ I) (ht_pos : 0 < t)
    (hmin : ∀ s ∈ I, (t - u) ^ 2 + (t ^ (1 + α) - v) ^ 2 ≤
      (s - u) ^ 2 + (s ^ (1 + α) - v) ^ 2) :
    (t - u) + (1 + α) * t ^ α * (t ^ (1 + α) - v) = 0 := by
  set φ : ℝ → ℝ := fun s ↦ (s - u) ^ 2 + (s ^ (1 + α) - v) ^ 2
  have hloc : IsLocalMin φ t := Filter.mem_of_superset (hI_open.mem_nhds htI) hmin
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - u) ^ 2) (2 * (t - u)) t := by
    simpa using ((hasDerivAt_id t).sub_const u).fun_pow 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ (1 + α) - v) ^ 2)
      (2 * (t ^ (1 + α) - v) * ((1 + α) * t ^ α)) t := by
    have hr := (hasDerivAt_rpow_const_pos (p := 1 + α) ht_pos).sub_const v
    rw [show (1 + α) - 1 = α by ring] at hr
    simpa [mul_assoc, mul_comm, mul_left_comm] using hr.fun_pow 2
  have hderiv : HasDerivAt φ (2 * ((t - u) + (1 + α) * t ^ α * (t ^ (1 + α) - v))) t := by
    convert h1.add h2 using 1; ring
  linarith [hloc.hasDerivAt_eq_zero hderiv]

/-- For $\alpha \in [0, 1)$ and any open subset $I \subseteq (0, \infty)$, the positive branch
$\{(t, t^{1+\alpha}) \mid t \in I\}$ has empty medial axis core. -/
theorem lem_medial_axis_moitie_de_courbe {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_pos : I ⊆ Set.Ioi (0 : ℝ)) :
    Metric.medialAxisCore (sharpHalfCurve α I) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Metric.mem_medialAxisCore_iff.mp hp
  obtain ⟨t₁, ht₁I, rfl⟩ := (Metric.mem_metricProjSet_iff.mp hq₁).1
  obtain ⟨t₂, ht₂I, rfl⟩ := (Metric.mem_metricProjSet_iff.mp hq₂).1
  have ht_ne : t₁ ≠ t₂ := fun h ↦ hne (by subst h; rfl)
  wlog ht_lt : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ ht₂I hq₂ t₁ ht₁I hq₁ hne.symm ht_ne.symm
      (lt_of_le_of_ne (not_lt.mp ht_lt) ht_ne.symm)
  have ht₁_pos : 0 < t₁ := hI_pos ht₁I
  have ht₂_pos : 0 < t₂ := hI_pos ht₂I
  set u := p 0
  set v := p 1
  have hmin_of : ∀ {t}, t ∈ I → !₂[t, t ^ (1 + α)] ∈ Metric.metricProjSet (sharpHalfCurve α I) p →
      ∀ s ∈ I, (t - u) ^ 2 + (t ^ (1 + α) - v) ^ 2 ≤ (s - u) ^ 2 + (s ^ (1 + α) - v) ^ 2 := by
    intro t _ hmem s hs
    have hd := (Metric.mem_metricProjSet_iff.mp hmem).2 !₂[s, s ^ (1 + α)] ⟨s, hs, rfl⟩
    have hsq := pow_le_pow_left₀ dist_nonneg hd 2
    rw [dist_sq_fin2, dist_sq_fin2] at hsq
    simpa [u, v, sub_sq_comm] using hsq
  have h1 := first_order_sharp_branch hI_open ht₁I ht₁_pos (hmin_of ht₁I hq₁)
  have h2 := first_order_sharp_branch hI_open ht₂I ht₂_pos (hmin_of ht₂I hq₂)
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp only [add_zero, Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at h1 h2
    linarith
  · have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα.2⟩
    have heq_dist : (t₁ - u) ^ 2 + (t₁ ^ (1 + α) - v) ^ 2 =
        (t₂ - u) ^ 2 + (t₂ ^ (1 + α) - v) ^ 2 := by
      have hd := Metric.dist_eq_of_mem_metricProjSet hq₁ hq₂
      have hsq : dist p !₂[t₁, t₁ ^ (1 + α)] ^ 2 = dist p !₂[t₂, t₂ ^ (1 + α)] ^ 2 := by rw [hd]
      rw [dist_sq_fin2, dist_sq_fin2] at hsq
      simpa [u, v, sub_sq_comm] using hsq
    set a₁ := t₁ ^ α
    set a₂ := t₂ ^ α
    have hm1 : t₁ ^ (1 + α) = t₁ * a₁ := rpow_one_add_eq ht₁_pos
    have hm2 : t₂ ^ (1 + α) = t₂ * a₂ := rpow_one_add_eq ht₂_pos
    have hm1' : t₁ ^ (1 + 2 * α) = t₁ * a₁ ^ 2 := by
      rw [show (1 + 2 * α : ℝ) = 1 + α + α by ring, Real.rpow_add ht₁_pos, hm1]; ring
    have hm2' : t₂ ^ (1 + 2 * α) = t₂ * a₂ ^ 2 := by
      rw [show (1 + 2 * α : ℝ) = 1 + α + α by ring, Real.rpow_add ht₂_pos, hm2]; ring
    rw [hm1] at h1 heq_dist
    rw [hm2] at h2 heq_dist
    have hdet :
        (1 + α) * (t₂ * a₂ - t₁ * a₁) *
          ((t₂ * a₂ ^ 2 - t₁ * a₁ ^ 2) - (1 + 2 * α) * (t₂ * a₂ * a₁ - a₂ * t₁ * a₁)) +
        (t₂ - t₁) *
          ((1 + α) * (t₂ + t₁) * (a₂ - a₁) - 2 * α * (t₂ * a₂ - t₁ * a₁)) = 0 := by
      linear_combination
        (1 + α) * (a₂ - a₁) * heq_dist
        + 2 * ((t₁ * a₁ - t₂ * a₂) - (t₁ - t₂) * (1 + α) * a₂) * h1
        - 2 * ((t₁ * a₁ - t₂ * a₂) - (t₁ - t₂) * (1 + α) * a₁) * h2
    have hineq1 := lem_cas_pair_inegalite_intermediare_one hα_ioo ht₁_pos.le ht_lt
    have hineq2 := lem_cas_pair_inegalite_intermediare_two hα_ioo ht₁_pos.le ht_lt
    rw [hm1, hm2, hm1', hm2'] at hineq1
    rw [hm1, hm2] at hineq2
    have hpos1 : 0 < (t₂ * a₂ ^ 2 - t₁ * a₁ ^ 2) -
        (1 + 2 * α) * (t₂ * a₂ * a₁ - a₂ * t₁ * a₁) := by linarith
    have hpos2 : 0 < (1 + α) * (t₂ + t₁) * (a₂ - a₁) - 2 * α * (t₂ * a₂ - t₁ * a₁) := by linarith
    have hta : t₁ * a₁ < t₂ * a₂ := by
      rw [← hm1, ← hm2]; exact Real.rpow_lt_rpow ht₁_pos.le ht_lt (by linarith)
    have hterm1 : 0 < (1 + α) * (t₂ * a₂ - t₁ * a₁) *
        ((t₂ * a₂ ^ 2 - t₁ * a₁ ^ 2) - (1 + 2 * α) * (t₂ * a₂ * a₁ - a₂ * t₁ * a₁)) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hta)) hpos1
    have hterm2 : 0 < (t₂ - t₁) *
        ((1 + α) * (t₂ + t₁) * (a₂ - a₁) - 2 * α * (t₂ * a₂ - t₁ * a₁)) :=
      mul_pos (sub_pos.mpr ht_lt) hpos2
    linarith

/-! ### Complete determination of the medial axis of $\mathcal{C}_\alpha$ -/

/-- The auxiliary bijection $h_\alpha(t) = \frac{t^{1-\alpha}}{1+\alpha} + t^{1+\alpha}$
parametrizing the vertical coordinate of points on the medial axis of $\mathcal{C}_\alpha$. -/
noncomputable def sharpMedialHeight (α t : ℝ) : ℝ :=
  t ^ (1 - α) / (1 + α) + t ^ (1 + α)

/-- Unfolding formula for `sharpMedialHeight`. -/
lemma sharpMedialHeight_def (α : ℝ) :
    sharpMedialHeight α = fun t ↦ t ^ (1 - α) / (1 + α) + t ^ (1 + α) := by rfl

/-- Evaluation formula for `sharpMedialHeight`. -/
@[simp]
lemma sharpMedialHeight_apply (α t : ℝ) :
    sharpMedialHeight α t = t ^ (1 - α) / (1 + α) + t ^ (1 + α) := by rfl

/-- `sharpMedialHeight α` is strictly increasing on $[0, \infty)$ for $\alpha \in [0, 1)$. -/
lemma strictMonoOn_sharpMedialHeight {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    StrictMonoOn (sharpMedialHeight α) (Set.Ici 0) :=
  fun _ ha _ _ hab ↦
    add_lt_add
      (div_lt_div_of_pos_right (Real.rpow_lt_rpow ha hab (sub_pos.mpr hα.2)) (by linarith [hα.1]))
      (Real.rpow_lt_rpow ha hab (by linarith [hα.1]))

/-- `sharpMedialHeight α` maps $(0, \infty)$ bijectively onto $(0, \infty)$ for
$\alpha \in [0, 1)$. -/
lemma bijOn_sharpMedialHeight {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Set.BijOn (sharpMedialHeight α) (Set.Ioi 0) (Set.Ioi 0) := by
  have hmono := strictMonoOn_sharpMedialHeight hα
  have h0 : sharpMedialHeight α 0 = 0 := by
    simp [sharpMedialHeight_apply, Real.zero_rpow (sub_pos.mpr hα.2).ne',
      Real.zero_rpow (by linarith [hα.1] : (1 : ℝ) + α ≠ 0)]
  refine ⟨fun t ht ↦ ?_, (hmono.mono Ioi_subset_Ici_self).injOn, fun v hv ↦ ?_⟩
  · change 0 < sharpMedialHeight α t
    rw [← h0]; exact hmono le_rfl (le_of_lt ht) ht
  · have hcont : ContinuousOn (sharpMedialHeight α) (Set.Ici 0) :=
      ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_pos.mpr hα.2).le).div_const _).add
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [hα.1]))
    have htop : Tendsto (sharpMedialHeight α) atTop atTop :=
      tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
        simp only [sharpMedialHeight_apply, le_add_iff_nonneg_left]
        exact div_nonneg (Real.rpow_nonneg ht _) (by linarith [hα.1])⟩)
        (tendsto_rpow_atTop (by linarith [hα.1] : (0 : ℝ) < 1 + α))
    obtain ⟨t, ht, htv⟩ :=
      intermediate_value_Ici (a := (0 : ℝ)) hcont htop (by rw [h0]; exact hv.le)
    refine ⟨t, lt_of_le_of_ne ht ?_, htv⟩
    rintro rfl; rw [h0] at htv; exact hv.ne htv

/-- Explicit projection set of $(0, h_\alpha(t))$ onto $\mathcal{C}_\alpha$ for $t > 0$. -/
lemma metricProjSet_sharpCurve_of_height {α t : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (ht : 0 < t) :
    Metric.metricProjSet (sharpCurve α) !₂[0, sharpMedialHeight α t] =
      {!₂[t, t ^ (1 + α)], !₂[-t, t ^ (1 + α)]} := by
  set v := sharpMedialHeight α t
  set g : ℝ → ℝ := fun s ↦ s ^ 2 + (s ^ (1 + α) - v) ^ 2
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuousOn_id.pow 2).add
      (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith [hα.1])).sub
        continuousOn_const).pow 2)
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (2 * (1 + α) * s ^ α * (sharpMedialHeight α s - v)) s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).fun_pow 2
    have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ (1 + α) - v) ^ 2)
        (2 * (s ^ (1 + α) - v) * ((1 + α) * s ^ α)) s := by
      have hr := (hasDerivAt_rpow_const_pos (p := 1 + α) hs).sub_const v
      rw [show (1 + α) - 1 = α by ring] at hr
      simpa [mul_assoc, mul_comm, mul_left_comm] using hr.fun_pow 2
    convert h1.add h2 using 1
    simp only [sharpMedialHeight_apply]
    have hp : s ^ α * s ^ (1 - α) = s := by rw [← Real.rpow_add hs]; simp
    have h1a : (1 : ℝ) + α ≠ 0 := by linarith [hα.1]
    have hterm : 2 * (1 + α) * s ^ α * (s ^ (1 - α) / (1 + α)) = 2 * s := by
      calc 2 * (1 + α) * s ^ α * (s ^ (1 - α) / (1 + α))
          = 2 * (s ^ α * s ^ (1 - α)) := by field_simp [h1a]
        _ = 2 * s := by rw [hp]
    linear_combination hterm
  have hmono := strictMonoOn_sharpMedialHeight hα
  have hg_anti : StrictAntiOn g (Set.Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      (hg_cont.mono Icc_subset_Ici_self) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hg_deriv s hs.1).deriv]
    have hpos : 0 < 2 * (1 + α) * s ^ α :=
      mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hs.1 α)
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr (hmono (le_of_lt hs.1) ht.le hs.2))
  have hg_mono : StrictMonoOn g (Set.Ici t) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici t)
      (hg_cont.mono (Ici_subset_Ici.mpr ht.le)) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := lt_trans ht hs
    rw [(hg_deriv s hs_pos).deriv]
    have hpos : 0 < 2 * (1 + α) * s ^ α :=
      mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hs_pos α)
    exact mul_pos hpos (sub_pos.mpr (hmono ht.le hs_pos.le hs))
  have hg_min : ∀ s : ℝ, 0 ≤ s → g t ≤ g s ∧ (g s = g t → s = t) := by
    intro s hs
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hgt' : g t < g s := hg_anti ⟨hs, hlt.le⟩ ⟨ht.le, le_rfl⟩ hlt
      exact ⟨hgt'.le, fun heq ↦ absurd heq hgt'.ne'⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · have hgt' : g t < g s := hg_mono le_rfl hgt.le hgt
      exact ⟨hgt'.le, fun heq ↦ absurd heq hgt'.ne'⟩
  have hdist_eq : ∀ q ∈ sharpCurve α, dist !₂[0, v] q ^ 2 = g |q 0| := by
    intro q hq; rw [dist_sq_fin2, mem_sharpCurve_iff.mp hq]; simp [g, sq_abs, sub_sq_comm]
  have hmem_pos : !₂[t, t ^ (1 + α)] ∈ sharpCurve α := by simp [mem_sharpCurve_iff, abs_of_pos ht]
  have hmem_neg : !₂[-t, t ^ (1 + α)] ∈ sharpCurve α := by simp [mem_sharpCurve_iff, abs_of_pos ht]
  ext q
  simp only [Metric.mem_metricProjSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hqC, hle⟩
    have hsq1 := pow_le_pow_left₀ dist_nonneg (hle !₂[t, t ^ (1 + α)] hmem_pos) 2
    rw [hdist_eq q hqC, hdist_eq _ hmem_pos] at hsq1
    simp only [Matrix.cons_val_zero, abs_of_pos ht] at hsq1
    have heq_abs : |q 0| = t :=
      (hg_min |q 0| (abs_nonneg _)).2 (le_antisymm hsq1 (hg_min |q 0| (abs_nonneg _)).1)
    rcases eq_or_eq_neg_of_abs_eq heq_abs with h0 | h0
    · exact Or.inl (eq_of_mem_sharpCurve hqC hmem_pos (by simp [h0]))
    · exact Or.inr (eq_of_mem_sharpCurve hqC hmem_neg (by simp [h0]))
  · rintro (rfl | rfl)
    · refine ⟨hmem_pos, fun r hr ↦ ?_⟩
      have hsq : dist !₂[0, v] !₂[t, t ^ (1 + α)] ^ 2 ≤ dist !₂[0, v] r ^ 2 := by
        rw [hdist_eq _ hmem_pos, hdist_eq r hr]
        simpa [abs_of_pos ht] using (hg_min |r 0| (abs_nonneg _)).1
      exact le_of_sq_le_sq (by simpa [sq] using hsq) dist_nonneg
    · refine ⟨hmem_neg, fun r hr ↦ ?_⟩
      have hsq : dist !₂[0, v] !₂[-t, t ^ (1 + α)] ^ 2 ≤ dist !₂[0, v] r ^ 2 := by
        rw [hdist_eq _ hmem_neg, hdist_eq r hr]
        simpa [abs_of_pos ht] using (hg_min |r 0| (abs_nonneg _)).1
      exact le_of_sq_le_sq (by simpa [sq] using hsq) dist_nonneg

private lemma reflect_mem_metricProjSet {α : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.metricProjSet (sharpCurve α) p) :
    !₂[-q 0, q 1] ∈ Metric.metricProjSet (sharpCurve α) !₂[-p 0, p 1] := by
  rw [Metric.mem_metricProjSet_iff] at hq ⊢
  refine ⟨by simpa [mem_sharpCurve_iff] using hq.1, fun r hr ↦ ?_⟩
  have hle := hq.2 !₂[-r 0, r 1] (by simpa [mem_sharpCurve_iff] using hr)
  have h1 : dist !₂[-p 0, p 1] !₂[-q 0, q 1] = dist p q := by
    rw [dist_fin2, dist_fin2]; congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have h2 : dist !₂[-p 0, p 1] r = dist p !₂[-r 0, r 1] := by
    rw [dist_fin2, dist_fin2]; congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rwa [h1, h2]

private lemma hasDerivAt_abs_rpow_zero {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (1 + α)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 : |(0 : ℝ)| ^ (1 + α) = 0 := by
    simp [Real.zero_rpow (by linarith : (1 : ℝ) + α ≠ 0)]
  have hlim : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ |t| ^ α := continuous_abs.rpow_const fun _ ↦ Or.inr hα.le
    simpa [Real.zero_rpow hα.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  have hta : 0 < |t| := abs_pos.mpr ht
  rw [rpow_one_add_eq hta, ← mul_assoc, inv_mul_cancel₀ hta.ne', one_mul]

private lemma not_zero_and_pos_proj {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {p q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∈ Metric.metricProjSet (sharpCurve α) p)
    (hq₂ : q₂ ∈ Metric.metricProjSet (sharpCurve α) p)
    (ht₁ : 0 < q₁ 0) (ht₂ : q₂ 0 = 0) : False := by
  set t₁ := q₁ 0
  set u := p 0
  set v := p 1
  have hq₁_1 : q₁ 1 = t₁ ^ (1 + α) := by
    have := mem_sharpCurve_iff.mp (Metric.mem_metricProjSet_iff.mp hq₁).1
    rwa [abs_of_pos ht₁] at this
  have hq₂_1 : q₂ 1 = 0 := by
    have := mem_sharpCurve_iff.mp (Metric.mem_metricProjSet_iff.mp hq₂).1
    rwa [ht₂, abs_zero, Real.zero_rpow (by linarith [hα.1])] at this
  have hdist_eq : (t₁ - u) ^ 2 + (t₁ ^ (1 + α) - v) ^ 2 = u ^ 2 + v ^ 2 := by
    have hd := Metric.dist_eq_of_mem_metricProjSet hq₁ hq₂
    have hsq : dist p q₁ ^ 2 = dist p q₂ ^ 2 := by rw [hd]
    rw [dist_sq_fin2, dist_sq_fin2, hq₁_1, ht₂, hq₂_1] at hsq
    simp only [sub_zero] at hsq; linarith
  have hmin_all : ∀ s : ℝ, u ^ 2 + v ^ 2 ≤ (s - u) ^ 2 + (|s| ^ (1 + α) - v) ^ 2 := by
    intro s
    have hd := (Metric.mem_metricProjSet_iff.mp hq₂).2 !₂[s, |s| ^ (1 + α)] (pt_mem_sharpCurve α s)
    have hsq := pow_le_pow_left₀ dist_nonneg hd 2
    rw [dist_sq_fin2, dist_sq_fin2, ht₂, hq₂_1] at hsq
    simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq
    linarith
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp only [add_zero, Real.rpow_one] at hdist_eq hmin_all
    have huv : u + v ≤ 0 := by
      by_contra h
      push Not at h
      have hm := hmin_all ((u + v) / 4)
      rw [abs_of_pos (by linarith : (0 : ℝ) < (u + v) / 4)] at hm
      nlinarith
    nlinarith
  · have hu : u = 0 := by
      set φ : ℝ → ℝ := fun s ↦ (s - u) ^ 2 + (|s| ^ (1 + α) - v) ^ 2
      have h0 : |(0 : ℝ)| ^ (1 + α) = 0 := by
        simp [Real.zero_rpow (by linarith [hα.1] : (1 : ℝ) + α ≠ 0)]
      have hloc : IsLocalMin φ 0 := Filter.Eventually.of_forall fun s ↦ by
        change (0 - u) ^ 2 + (|(0 : ℝ)| ^ (1 + α) - v) ^ 2 ≤
          (s - u) ^ 2 + (|s| ^ (1 + α) - v) ^ 2
        rw [h0]; linarith [hmin_all s]
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - u) ^ 2) (-2 * u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).sub_const u).fun_pow 2
      have h2 : HasDerivAt (fun s : ℝ ↦ (|s| ^ (1 + α) - v) ^ 2) 0 0 := by
        simpa using ((hasDerivAt_abs_rpow_zero hα0).sub_const v).fun_pow 2
      have hderiv : HasDerivAt φ (-2 * u) 0 := by
        convert h1.add h2 using 1; ring
      linarith [hloc.hasDerivAt_eq_zero hderiv]
    rw [hu] at hdist_eq hmin_all
    simp only [sub_zero, zero_pow two_ne_zero, zero_add] at hdist_eq
    have hmin_pos : ∀ s ∈ Set.Ioi (0 : ℝ),
        (t₁ - 0) ^ 2 + (t₁ ^ (1 + α) - v) ^ 2 ≤ (s - 0) ^ 2 + (s ^ (1 + α) - v) ^ 2 := by
      intro s hs
      have hm := hmin_all s
      rw [abs_of_pos hs] at hm
      linarith
    have hfo := first_order_sharp_branch isOpen_Ioi ht₁ ht₁ hmin_pos
    simp only [sub_zero] at hfo
    have hmul : t₁ * t₁ ^ α = t₁ ^ (1 + α) := (rpow_one_add_eq ht₁).symm
    set y := t₁ ^ (1 + α)
    have hcomb : (1 - α) * t₁ ^ 2 + (1 + α) * y ^ 2 = 0 := by
      linear_combination -(1 + α) * hdist_eq + 2 * t₁ * hfo -
        2 * (1 + α) * (y - v) * hmul
    have hy : 0 < y := Real.rpow_pos_of_pos ht₁ _
    nlinarith [sub_pos.mpr hα.2, show 0 < 1 + α by linarith [hα.1],
      sq_pos_of_pos ht₁, sq_pos_of_pos hy]

private lemma not_both_pos_proj {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {p q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∈ Metric.metricProjSet (sharpCurve α) p)
    (hq₂ : q₂ ∈ Metric.metricProjSet (sharpCurve α) p)
    (hne : q₁ ≠ q₂) (h1 : 0 < q₁ 0) (h2 : 0 < q₂ 0) : False := by
  have hsub : sharpHalfCurve α (Set.Ioi 0) ⊆ sharpCurve α := by
    rintro _ ⟨t, ht, rfl⟩; simp [mem_sharpCurve_iff, abs_of_pos ht]
  have hmk : ∀ q ∈ Metric.metricProjSet (sharpCurve α) p, 0 < q 0 →
      q ∈ Metric.metricProjSet (sharpHalfCurve α (Set.Ioi 0)) p := by
    intro q hq hq0
    rw [Metric.mem_metricProjSet_iff]
    refine ⟨⟨q 0, hq0, ?_⟩, fun r hr ↦ (Metric.mem_metricProjSet_iff.mp hq).2 r (hsub hr)⟩
    have := sharpCurve_pt_eq (Metric.mem_metricProjSet_iff.mp hq).1
    rw [abs_of_pos hq0] at this; exact this.symm
  have hmem : p ∈ Metric.medialAxisCore (sharpHalfCurve α (Set.Ioi 0)) :=
    Metric.mem_medialAxisCore_iff.mpr ⟨q₁, hmk q₁ hq₁ h1, q₂, hmk q₂ hq₂ h2, hne⟩
  rw [lem_medial_axis_moitie_de_courbe hα isOpen_Ioi subset_rfl] at hmem
  exact hmem

/-- Complete characterization of the medial axis of $\mathcal{C}_\alpha$ for $\alpha \in [0, 1)$:
$\mathscr{M}(\mathcal{C}_\alpha) = \{0\} \times (0, \infty)$, and every point $p = (0, v)$ on the
medial axis has exactly two symmetric projections $(\pm t, t^{1+\alpha})$ where
$t = h_\alpha^{-1}(v) > 0$. -/
theorem lem_medial_axis_exemple_fonction_pair {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    Metric.medialAxisCore (sharpCurve α) =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 < p 1} ∧
    ∀ p ∈ Metric.medialAxisCore (sharpCurve α),
      ∃! t : ℝ, 0 < t ∧
        Metric.metricProjSet (sharpCurve α) p =
          {!₂[t, t ^ (1 + α)], !₂[-t, t ^ (1 + α)]} := by
  have hcore : Metric.medialAxisCore (sharpCurve α) =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ 0 < p 1} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hp
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Metric.mem_medialAxisCore_iff.mp hp
      have ht_ne : q₁ 0 ≠ q₂ 0 := fun h ↦
        hne (eq_of_mem_sharpCurve (Metric.mem_metricProjSet_iff.mp hq₁).1
          (Metric.mem_metricProjSet_iff.mp hq₂).1 h)
      have hne_refl : !₂[-q₁ 0, q₁ 1] ≠ !₂[-q₂ 0, q₂ 1] := fun h ↦
        ht_ne (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
      have h_opp : (0 < q₁ 0 ∧ q₂ 0 < 0) ∨ (0 < q₂ 0 ∧ q₁ 0 < 0) := by
        rcases lt_trichotomy (q₁ 0) 0 with h1 | h1 | h1 <;>
          rcases lt_trichotomy (q₂ 0) 0 with h2 | h2 | h2
        · exact False.elim (not_both_pos_proj hα (reflect_mem_metricProjSet hq₁)
            (reflect_mem_metricProjSet hq₂) hne_refl (by simp [h1]) (by simp [h2]))
        · exact False.elim (not_zero_and_pos_proj hα (reflect_mem_metricProjSet hq₁)
            (reflect_mem_metricProjSet hq₂) (by simp [h1]) (by simp [h2]))
        · exact Or.inr ⟨h2, h1⟩
        · exact False.elim (not_zero_and_pos_proj hα (reflect_mem_metricProjSet hq₂)
            (reflect_mem_metricProjSet hq₁) (by simp [h2]) (by simp [h1]))
        · exact False.elim (ht_ne (h1.trans h2.symm))
        · exact False.elim (not_zero_and_pos_proj hα hq₂ hq₁ h2 h1)
        · exact Or.inl ⟨h1, h2⟩
        · exact False.elim (not_zero_and_pos_proj hα hq₁ hq₂ h1 h2)
        · exact False.elim (not_both_pos_proj hα hq₁ hq₂ hne h1 h2)
      obtain ⟨r₁, hr₁, r₂, hr₂, hr₁_pos, hr₂_neg⟩ :
          ∃ r₁ ∈ Metric.metricProjSet (sharpCurve α) p,
            ∃ r₂ ∈ Metric.metricProjSet (sharpCurve α) p, 0 < r₁ 0 ∧ r₂ 0 < 0 := by
        rcases h_opp with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact ⟨q₁, hq₁, q₂, hq₂, h1, h2⟩
        · exact ⟨q₂, hq₂, q₁, hq₁, h2, h1⟩
      have hu : p 0 = 0 := by
        by_contra hne0
        have hsym_sq : ∀ r ∈ Metric.metricProjSet (sharpCurve α) p,
            (p 0 - r 0) ^ 2 ≤ (p 0 + r 0) ^ 2 := by
          intro r hr
          have hsym : !₂[-r 0, r 1] ∈ sharpCurve α := by
            simpa [mem_sharpCurve_iff] using (Metric.mem_metricProjSet_iff.mp hr).1
          have hsq := pow_le_pow_left₀ dist_nonneg
            ((Metric.mem_metricProjSet_iff.mp hr).2 _ hsym) 2
          rw [dist_sq_fin2, dist_sq_fin2] at hsq
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq
          linarith
        rcases lt_or_gt_of_ne hne0 with hu_neg | hu_pos
        · linarith [hsym_sq r₁ hr₁, mul_neg_of_neg_of_pos hu_neg hr₁_pos]
        · linarith [hsym_sq r₂ hr₂, mul_neg_of_pos_of_neg hu_pos hr₂_neg]
      have hv : 0 < p 1 := by
        have hr₁_1 : r₁ 1 = (r₁ 0) ^ (1 + α) := by
          have := mem_sharpCurve_iff.mp (Metric.mem_metricProjSet_iff.mp hr₁).1
          rwa [abs_of_pos hr₁_pos] at this
        have hmin : ∀ s ∈ Set.Ioi (0 : ℝ),
            (r₁ 0 - p 0) ^ 2 + ((r₁ 0) ^ (1 + α) - p 1) ^ 2 ≤
              (s - p 0) ^ 2 + (s ^ (1 + α) - p 1) ^ 2 := by
          intro s hs
          have hsC : !₂[s, s ^ (1 + α)] ∈ sharpCurve α := by
            simp [mem_sharpCurve_iff, abs_of_pos hs]
          have hsq := pow_le_pow_left₀ dist_nonneg
            ((Metric.mem_metricProjSet_iff.mp hr₁).2 _ hsC) 2
          rw [dist_sq_fin2, dist_sq_fin2, hr₁_1] at hsq
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq
          linarith
        have hfo := first_order_sharp_branch isOpen_Ioi hr₁_pos hr₁_pos hmin
        rw [hu, sub_zero] at hfo
        have hpos1 : 0 < (1 + α) * (r₁ 0) ^ α :=
          mul_pos (by linarith [hα.1]) (Real.rpow_pos_of_pos hr₁_pos α)
        exact lt_trans (Real.rpow_pos_of_pos hr₁_pos (1 + α)) (by nlinarith)
      exact ⟨hu, hv⟩
    · rintro ⟨hp0, hp1⟩
      obtain ⟨t, ht_pos, htv⟩ := (bijOn_sharpMedialHeight hα).2.2 hp1
      have ht0 : 0 < t := ht_pos
      have hp_eq : p = !₂[0, sharpMedialHeight α t] := by
        ext i; fin_cases i
        · simpa using hp0
        · simpa using htv.symm
      rw [hp_eq, Metric.mem_medialAxisCore_iff]
      have hproj := metricProjSet_sharpCurve_of_height hα ht0
      refine ⟨!₂[t, t ^ (1 + α)], by rw [hproj]; simp,
        !₂[-t, t ^ (1 + α)], by rw [hproj]; simp, fun heq ↦ ?_⟩
      have h0 : t = -t := by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      linarith
  refine ⟨hcore, fun p hp ↦ ?_⟩
  rw [hcore] at hp
  obtain ⟨t, ht_pos, htv⟩ := (bijOn_sharpMedialHeight hα).2.2 hp.2
  have ht0 : 0 < t := ht_pos
  have hp_eq : p = !₂[0, sharpMedialHeight α t] := by
    ext i; fin_cases i
    · simpa using hp.1
    · simpa using htv.symm
  refine ⟨t, ⟨ht0, hp_eq ▸ metricProjSet_sharpCurve_of_height hα ht0⟩,
    fun s ⟨hs_pos, hs_eq⟩ ↦ ?_⟩
  rw [hp_eq, metricProjSet_sharpCurve_of_height hα ht0] at hs_eq
  have hmem : !₂[s, s ^ (1 + α)] ∈ ({!₂[t, t ^ (1 + α)], !₂[-t, t ^ (1 + α)]} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hs_eq]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2
  · simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h1
  · have h0 : s = -t := by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h2
    linarith

end Papers.arxiv_2602_12999
