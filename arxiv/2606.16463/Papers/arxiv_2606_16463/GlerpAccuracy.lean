module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.Glerp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Second-Order Accuracy and Error Expansion of GLERP

This module formalizes Section 3.1 (`\label{prop:glerp_second_order}`) and the accompanying
remarks on leading error term and projection-matrix error from Shingyu Leung, *"Geodesic
Interpolation on the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"*
(`arXiv:2606.16463v1`):

1. **Vector interpolation error bounds**: second-order linear interpolation estimate
   (`norm_sub_line_interp_le`) and cubic $C^3$ remainder estimate
   (`norm_sub_line_interp_sub_quadratic_le`) proved via Hahn–Banach dual functionals and Rolle's
   theorem on closed intervals.
2. **Proposition 3.2 (`glerp_second_order_of_normalBall`, `glerp_second_order`)**:
   $d_{\mathrm{Gr}}(\gamma(t_i + \tau h), \mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau))
   \le C h^2$ uniformly for $0 \le \tau \le 1$ and sufficiently small $h > 0$.
3. **Remarks 3.3–3.4**: $C^3$ normal-coordinate leading error expansion
   (`glerp_leading_error_expansion`), exactness of `GLERP` when $\gamma$ is a Grassmann geodesic
   (`glerp_exact_of_geodesic`, `glerp_exact_of_isGeodesicCurveOn`), and uniform $O(h^2)$
   projector-matrix Frobenius error (`projMatrix_glerp_second_order`).

## Main declarations

* `Papers.«arxiv-2606.16463».norm_sub_line_interp_le`,
  `Papers.«arxiv-2606.16463».norm_sub_line_interp_sub_quadratic_le`: $O(h^2)$ and $C^3$ cubic
  error bounds for linear interpolation in normed spaces.
* `Papers.«arxiv-2606.16463».glerp_second_order_of_normalBall`,
  `Papers.«arxiv-2606.16463».glerp_second_order`: Proposition 3.2 (local and uniform $O(h^2)$
  accuracy of `GLERP`).
* `Papers.«arxiv-2606.16463».glerp_leading_error_expansion`,
  `Papers.«arxiv-2606.16463».glerp_exact_of_geodesic`,
  `Papers.«arxiv-2606.16463».glerp_exact_of_isGeodesicCurveOn`,
  `Papers.«arxiv-2606.16463».projMatrix_glerp_second_order`: Remarks 3.3–3.4.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 3.1, Proposition 3.2 (`\label{prop:glerp_second_order}`), leading error remark, and
    projection-matrix error remark.
-/

public section

open Bundle Matrix Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Vector-Valued Linear Interpolation Estimates via Rolle's Theorem -/

/-- **Second-order vector linear-interpolation estimate**: if $f : \mathbb{R} \to E$ is $C^1$ on
$[0, h]$ and twice differentiable on $(0, h)$ with $\|f''(t)\| \le M$, then for all
$s \in [0, h]$,
$\bigl\|f(s) - \bigl((1 - s/h)\, f(0) + (s/h)\, f(h)\bigr)\bigr\| \le \frac{s(h - s)}{2} M$. -/
theorem norm_sub_line_interp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {h M : ℝ} (hh : 0 < h)
    (hf : ContinuousOn f (Set.Icc 0 h)) (hf' : ContinuousOn f' (Set.Icc 0 h))
    (hdf : ∀ t ∈ Set.Ioo 0 h, HasDerivAt f (f' t) t)
    (hdf' : ∀ t ∈ Set.Ioo 0 h, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Set.Ioo 0 h, ‖f'' t‖ ≤ M) {s : ℝ} (hs : s ∈ Set.Icc 0 h) :
    ‖f s - ((1 - s / h) • f 0 + (s / h) • f h)‖ ≤ (s * (h - s) / 2) * M := by
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (f'' (h / 2))).trans (hM (h / 2) ⟨half_pos hh, half_lt_self hh⟩)
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simp
  rcases eq_or_lt_of_le hs.2 with rfl | hsh
  · simp [div_self hh.ne']
  set e : ℝ → E := fun t ↦ f t - ((1 - t / h) • f 0 + (t / h) • f h)
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (e s)
  let c : ℝ := φ (e s) / (s * (h - s))
  let ψ : ℝ → ℝ := fun t ↦ φ (e t) - c * (t * (h - t))
  let d : E := h⁻¹ • (f h - f 0)
  let ψ' : ℝ → ℝ := fun t ↦ φ (f' t - d) - c * (h - 2 * t)
  have he_eq : ∀ t : ℝ, e t = f t - f 0 - t • d := fun t ↦ by
    simp only [e, d, sub_smul, one_smul, smul_sub, div_eq_mul_inv]
    rw [smul_smul t h⁻¹ (f 0), smul_smul t h⁻¹ (f h), mul_comm t h⁻¹]
    abel
  have he_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt e (f' t - d) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ f t - f 0) (f' t) t := (hdf t ht).sub_const (f 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ t • d) ((1 : ℝ) • d) t := (hasDerivAt_id t).smul_const d
    rw [one_smul] at h2
    have h3 : (fun t : ℝ ↦ f t - f 0 - t • d) = e := funext fun r ↦ (he_eq r).symm
    rw [← h3]
    exact h1.sub h2
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 h) := by
    have he_cont : ContinuousOn e (Set.Icc 0 h) :=
      hf.sub (((continuousOn_const.sub (continuousOn_id.div_const h)).smul continuousOn_const).add
        ((continuousOn_id.div_const h).smul continuousOn_const))
    exact (φ.continuous.comp_continuousOn he_cont).sub
      (continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)))
  have hψ_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hφ_deriv : HasDerivAt (fun t : ℝ ↦ φ (e t)) (φ (f' t - d)) t :=
      φ.hasFDerivAt.comp_hasDerivAt t (he_deriv t ht)
    have hquad : HasDerivAt (fun t : ℝ ↦ c * (t * (h - t))) (c * (h - 2 * t)) t := by
      have hq : HasDerivAt (fun t : ℝ ↦ t * (h - t)) (1 * (h - t) + t * (-1)) t :=
        (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub h)
      convert hq.const_mul c using 1
      ring
    exact hφ_deriv.sub hquad
  have hψ_0 : ψ 0 = 0 := by
    have he0 : e 0 = 0 := by simp [e]
    simp [ψ, he0]
  have hψ_s : ψ s = 0 := by
    have hsh_ne : s * (h - s) ≠ 0 := mul_ne_zero hs0.ne' (sub_pos.2 hsh).ne'
    simp [ψ, c, div_mul_cancel₀ _ hsh_ne]
  have hψ_h : ψ h = 0 := by
    have heh : e h = 0 := by simp [e, div_self hh.ne']
    simp [ψ, heh]
  obtain ⟨c₁, hc₁, hψ'_c₁⟩ := exists_hasDerivAt_eq_zero hs0
    (hψ_cont.mono (Set.Icc_subset_Icc_right hsh.le)) (hψ_0.trans hψ_s.symm)
    fun t ht ↦ hψ_deriv t ⟨ht.1, ht.2.trans hsh⟩
  obtain ⟨c₂, hc₂, hψ'_c₂⟩ := exists_hasDerivAt_eq_zero hsh
    (hψ_cont.mono (Set.Icc_subset_Icc_left hs0.le)) (hψ_s.trans hψ_h.symm)
    fun t ht ↦ hψ_deriv t ⟨hs0.trans ht.1, ht.2⟩
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hψ'_cont : ContinuousOn ψ' (Set.Icc c₁ c₂) := by
    have hsub : Set.Icc c₁ c₂ ⊆ Set.Icc 0 h :=
      Set.Icc_subset_Icc hc₁.1.le hc₂.2.le
    exact ((φ.continuous.comp_continuousOn (hf'.sub continuousOn_const)).sub
      (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))).mono hsub
  have hψ'_deriv : ∀ t ∈ Set.Ioo c₁ c₂, HasDerivAt ψ' (φ (f'' t) + 2 * c) t := fun t ht ↦ by
    have ht0h : t ∈ Set.Ioo 0 h := ⟨hc₁.1.trans ht.1, ht.2.trans hc₂.2⟩
    have h1 : HasDerivAt (fun t : ℝ ↦ φ (f' t - d)) (φ (f'' t)) t :=
      φ.hasFDerivAt.comp_hasDerivAt t ((hdf' t ht0h).sub_const d)
    have h2 : HasDerivAt (fun t : ℝ ↦ c * (h - 2 * t)) (- (2 * c)) t := by
      have hlin : HasDerivAt (fun t : ℝ ↦ h - 2 * t) (-2) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_sub h
      convert hlin.const_mul c using 1
      ring
    convert h1.sub h2 using 1
    ring
  obtain ⟨ξ, hξ, hψ''_ξ⟩ := exists_hasDerivAt_eq_zero hc₁₂ hψ'_cont
    (hψ'_c₁.trans hψ'_c₂.symm) hψ'_deriv
  have hξ0h : ξ ∈ Set.Ioo 0 h := ⟨hc₁.1.trans hξ.1, hξ.2.trans hc₂.2⟩
  have h2c : 2 * c = - φ (f'' ξ) := eq_neg_of_add_eq_zero_right hψ''_ξ
  have hle_M : 2 * c ≤ M := by
    rw [h2c]
    calc - φ (f'' ξ) ≤ ‖φ (f'' ξ)‖ := neg_le_abs _
      _ ≤ ‖φ‖ * ‖f'' ξ‖ := φ.le_opNorm (f'' ξ)
      _ ≤ 1 * M := mul_le_mul hφ_norm (hM ξ hξ0h) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hsh_pos : 0 < s * (h - s) := mul_pos hs0 (sub_pos.2 hsh)
  have hnorm_eq : ‖e s‖ = (s * (h - s) / 2) * (2 * c) := by
    have hφ_eq' : φ (e s) = ‖e s‖ := by simpa using hφ_eq
    rw [← hφ_eq']
    dsimp only [c]
    field_simp [hsh_pos.ne']
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_left hle_M (by positivity)

/-- **Cubic $C^3$ linear-interpolation remainder estimate**: if $f : \mathbb{R} \to E$ is $C^2$
on $[0, h]$ and three times differentiable on $(0, h)$ with $\|f'''(t)\| \le M_3$, then for all
$\tau \in [0, 1]$,
$\bigl\|f(\tau h) - \bigl((1 - \tau)\, f(0) + \tau\, f(h)\bigr) +
\frac{1}{2}\tau(1 - \tau) h^2 f''(0)\bigr\| \le \frac{1}{3} M_3 h^3$. -/
theorem norm_sub_line_interp_sub_quadratic_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' f''' : ℝ → E} {h M₃ : ℝ} (hh : 0 < h)
    (hf : ContinuousOn f (Set.Icc 0 h)) (hf' : ContinuousOn f' (Set.Icc 0 h))
    (hf'' : ContinuousOn f'' (Set.Icc 0 h))
    (hdf : ∀ t ∈ Set.Ioo 0 h, HasDerivAt f (f' t) t)
    (hdf' : ∀ t ∈ Set.Ioo 0 h, HasDerivAt f' (f'' t) t)
    (hdf'' : ∀ t ∈ Set.Ioo 0 h, HasDerivAt f'' (f''' t) t)
    (hM₃ : ∀ t ∈ Set.Ioo 0 h, ‖f''' t‖ ≤ M₃)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖f (τ * h) - ((1 - τ) • f 0 + τ • f h) + ((1 / 2 : ℝ) * τ * (1 - τ) * h ^ 2) • f'' 0‖ ≤
      (1 / 3 : ℝ) * M₃ * h ^ 3 := by
  have hM₃_nonneg : 0 ≤ M₃ :=
    (norm_nonneg (f''' (h / 2))).trans (hM₃ (h / 2) ⟨half_pos hh, half_lt_self hh⟩)
  set g : ℝ → E := fun t ↦ f t - (f 0 + t • f' 0 + (t ^ 2 / 2) • f'' 0)
  set g' : ℝ → E := fun t ↦ f' t - (f' 0 + t • f'' 0)
  set g'' : ℝ → E := fun t ↦ f'' t - f'' 0
  have hg_cont : ContinuousOn g (Set.Icc 0 h) :=
    hf.sub ((continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
      (((continuousOn_id.pow 2).div_const 2).smul continuousOn_const))
  have hg'_cont : ContinuousOn g' (Set.Icc 0 h) :=
    hf'.sub (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
  have hg''_cont : ContinuousOn g'' (Set.Icc 0 h) := hf''.sub continuousOn_const
  have hg_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ f 0 + t • f' 0) (f' 0) t := by
      have hl := ((hasDerivAt_id t).smul_const (f' 0)).const_add (f 0)
      rwa [one_smul] at hl
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) • f'' 0) (t • f'' 0) t := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact hp.smul_const (f'' 0)
    exact (hdf t ht).sub (h1.add h2)
  have hg'_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ f' 0 + t • f'' 0) (f'' 0) t := by
      have hl := ((hasDerivAt_id t).smul_const (f'' 0)).const_add (f' 0)
      rwa [one_smul] at hl
    exact (hdf' t ht).sub h1
  have hg''_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g'' (f''' t) t := fun t ht ↦
    (hdf'' t ht).sub_const (f'' 0)
  have hg_bound : ∀ t ∈ Set.Icc 0 h, ‖g t‖ ≤ (t ^ 3 / 6) * M₃ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [g]
    obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (g t)
    let c : ℝ := φ (g t) / t ^ 3
    let χ : ℝ → ℝ := fun r ↦ φ (g r) - c * r ^ 3
    let χ' : ℝ → ℝ := fun r ↦ φ (g' r) - 3 * c * r ^ 2
    let χ'' : ℝ → ℝ := fun r ↦ φ (g'' r) - 6 * c * r
    have ht_sub : Set.Icc 0 t ⊆ Set.Icc 0 h := Set.Icc_subset_Icc_right ht.2
    have hχ_cont : ContinuousOn χ (Set.Icc 0 t) :=
      (φ.continuous.comp_continuousOn (hg_cont.mono ht_sub)).sub
        (continuousOn_const.mul (continuousOn_id.pow 3))
    have hχ_deriv : ∀ r ∈ Set.Ioo 0 t, HasDerivAt χ (χ' r) r := fun r hr ↦ by
      have hr0h : r ∈ Set.Ioo 0 h := ⟨hr.1, hr.2.trans_le ht.2⟩
      have h1 : HasDerivAt (fun r : ℝ ↦ φ (g r)) (φ (g' r)) r :=
        φ.hasFDerivAt.comp_hasDerivAt r (hg_deriv r hr0h)
      have h2 : HasDerivAt (fun r : ℝ ↦ c * r ^ 3) (3 * c * r ^ 2) r := by
        convert (hasDerivAt_pow 3 r).const_mul c using 1
        ring
      exact h1.sub h2
    have hχ_0 : χ 0 = 0 := by simp [χ, g]
    have hχ_t : χ t = 0 := by simp [χ, c, div_mul_cancel₀ _ (pow_ne_zero 3 ht0.ne')]
    obtain ⟨c₁, hc₁, hχ'_c₁⟩ :=
      exists_hasDerivAt_eq_zero ht0 hχ_cont (hχ_0.trans hχ_t.symm) hχ_deriv
    have hc₁_sub : Set.Icc 0 c₁ ⊆ Set.Icc 0 h :=
      Set.Icc_subset_Icc_right (hc₁.2.le.trans ht.2)
    have hχ'_cont : ContinuousOn χ' (Set.Icc 0 c₁) :=
      (φ.continuous.comp_continuousOn (hg'_cont.mono hc₁_sub)).sub
        (continuousOn_const.mul (continuousOn_id.pow 2))
    have hχ'_deriv : ∀ r ∈ Set.Ioo 0 c₁, HasDerivAt χ' (χ'' r) r := fun r hr ↦ by
      have hr0h : r ∈ Set.Ioo 0 h := ⟨hr.1, hr.2.trans (hc₁.2.trans_le ht.2)⟩
      have h1 : HasDerivAt (fun r : ℝ ↦ φ (g' r)) (φ (g'' r)) r :=
        φ.hasFDerivAt.comp_hasDerivAt r (hg'_deriv r hr0h)
      have h2 : HasDerivAt (fun r : ℝ ↦ 3 * c * r ^ 2) (6 * c * r) r := by
        convert (hasDerivAt_pow 2 r).const_mul (3 * c) using 1
        ring
      exact h1.sub h2
    have hχ'_0 : χ' 0 = 0 := by simp [χ', g']
    obtain ⟨c₂, hc₂, hχ''_c₂⟩ := exists_hasDerivAt_eq_zero hc₁.1 hχ'_cont
      (hχ'_0.trans hχ'_c₁.symm) hχ'_deriv
    have hc₂_sub : Set.Icc 0 c₂ ⊆ Set.Icc 0 h :=
      Set.Icc_subset_Icc_right (hc₂.2.le.trans (hc₁.2.le.trans ht.2))
    have hχ''_cont : ContinuousOn χ'' (Set.Icc 0 c₂) :=
      (φ.continuous.comp_continuousOn (hg''_cont.mono hc₂_sub)).sub
        (continuousOn_const.mul continuousOn_id)
    have hχ''_deriv : ∀ r ∈ Set.Ioo 0 c₂, HasDerivAt χ'' (φ (f''' r) - 6 * c) r := fun r hr ↦ by
      have hr0h : r ∈ Set.Ioo 0 h := ⟨hr.1, hr.2.trans (hc₂.2.trans (hc₁.2.trans_le ht.2))⟩
      have h1 : HasDerivAt (fun r : ℝ ↦ φ (g'' r)) (φ (f''' r)) r :=
        φ.hasFDerivAt.comp_hasDerivAt r (hg''_deriv r hr0h)
      have h2 : HasDerivAt (fun r : ℝ ↦ 6 * c * r) (6 * c) r := by
        simpa using (hasDerivAt_id r).const_mul (6 * c)
      exact h1.sub h2
    have hχ''_0 : χ'' 0 = 0 := by simp [χ'', g'']
    obtain ⟨ξ, hξ, hχ'''_ξ⟩ := exists_hasDerivAt_eq_zero hc₂.1 hχ''_cont
      (hχ''_0.trans hχ''_c₂.symm) hχ''_deriv
    have hξ0h : ξ ∈ Set.Ioo 0 h := ⟨hξ.1, hξ.2.trans (hc₂.2.trans (hc₁.2.trans_le ht.2))⟩
    have h6c : 6 * c = φ (f''' ξ) := (sub_eq_zero.1 hχ'''_ξ).symm
    have h6c_le : 6 * c ≤ M₃ := by
      rw [h6c]
      calc φ (f''' ξ) ≤ ‖φ (f''' ξ)‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖f''' ξ‖ := φ.le_opNorm (f''' ξ)
        _ ≤ 1 * M₃ := mul_le_mul hφ_norm (hM₃ ξ hξ0h) (norm_nonneg _) zero_le_one
        _ = M₃ := one_mul M₃
    have hnorm_eq : ‖g t‖ = (t ^ 3 / 6) * (6 * c) := by
      have hφ_eq' : φ (g t) = ‖g t‖ := by simpa using hφ_eq
      rw [← hφ_eq']
      dsimp only [c]
      field_simp [(pow_pos ht0 3).ne']
    rw [hnorm_eq]
    exact mul_le_mul_of_nonneg_left h6c_le (by positivity)
  have halg : f (τ * h) - ((1 - τ) • f 0 + τ • f h) +
      ((1 / 2 : ℝ) * τ * (1 - τ) * h ^ 2) • f'' 0 = g (τ * h) - τ • g h := by
    dsimp only [g]
    rw [show ((1 / 2 : ℝ) * τ * (1 - τ) * h ^ 2) • f'' 0 =
        τ • ((h ^ 2 / 2) • f'' 0) - ((τ * h) ^ 2 / 2) • f'' 0 by
      rw [smul_smul, ← sub_smul]; congr 1; ring]
    rw [show (τ * h) • f' 0 = τ • (h • f' 0) from (smul_smul τ h (f' 0)).symm]
    rw [sub_smul, one_smul, smul_sub, smul_add, smul_add]
    abel
  rw [halg]
  have hτh : τ * h ∈ Set.Icc 0 h := ⟨mul_nonneg hτ.1 hh.le, mul_le_of_le_one_left hh.le hτ.2⟩
  have h1 := hg_bound (τ * h) hτh
  have h2 := hg_bound h ⟨hh.le, le_rfl⟩
  calc ‖g (τ * h) - τ • g h‖
      ≤ ‖g (τ * h)‖ + ‖τ • g h‖ := norm_sub_le _ _
    _ = ‖g (τ * h)‖ + τ * ‖g h‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.1]
    _ ≤ ((τ * h) ^ 3 / 6) * M₃ + τ * ((h ^ 3 / 6) * M₃) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 hτ.1)
    _ = ((τ ^ 3 + τ) / 6) * M₃ * h ^ 3 := by ring
    _ ≤ (1 / 3 : ℝ) * M₃ * h ^ 3 := by
          have hτ3 : τ ^ 3 + τ ≤ 2 := by nlinarith [hτ.1, hτ.2, pow_le_one₀ hτ.1 hτ.2 (n := 3)]
          have hdiv : (τ ^ 3 + τ) / 6 ≤ 1 / 3 := by linarith
          have hMh : 0 ≤ M₃ * h ^ 3 := mul_nonneg hM₃_nonneg (pow_nonneg hh.le 3)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hdiv hMh

/-- **Exactness of `GLERP` on a geodesic segment**: if
$\gamma(t) = \mathrm{Exp}_{\mathcal{P}}((t - t_i)\, V)$ with $\|h V\| < \pi / 2$, then
$\mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau) = \gamma(t_i + \tau h)$ for every
$\tau \in \mathbb{R}$. -/
theorem glerp_exact_of_geodesic {r m : ℕ} (p : Grassmannian r m)
    (V : TangentSpace (GrassmannModel r m) p) {tᵢ h : ℝ} (hnorm : ‖h • V‖ < Real.pi / 2)
    (τ : ℝ) :
    let γ : ℝ → Grassmannian r m := fun t ↦ grassmannExp p ((t - tᵢ) • V)
    glerp (γ tᵢ) (γ (tᵢ + h)) τ = γ (tᵢ + τ * h) := by
  intro γ
  have h0 : γ tᵢ = p := by simp [γ, grassmannExp_zero]
  have hh : γ (tᵢ + h) =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) p (h • V) := by
    simp [γ, grassmannExp_eq_riemannianExp]
  have hlog : grassmannLog (γ tᵢ) (γ (tᵢ + h)) = h • V := by
    rw [h0, hh]
    exact grassmannLog_riemannianExp_of_norm_lt hnorm
  rw [glerp_def, hlog, h0, smul_smul]
  simp [γ]

/-- **Intrinsic geodesic exactness**: if $\gamma : (a, b) \to \mathrm{Gr}(r, m)$ is a Riemannian
geodesic (`IsGeodesicCurveOn`) with $t_i, t_i + h \in (a, b)$ and
$\|h\,\dot\gamma(t_i)\| < \pi / 2$, then
$\mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau) = \gamma(t_i + \tau h)$ whenever
$t_i + \tau h \in (a, b)$. -/
theorem glerp_exact_of_isGeodesicCurveOn {r m : ℕ} {γ : ℝ → Grassmannian r m} {a b tᵢ h τ : ℝ}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn (GrassmannModel r m) γ (Set.Ioo a b))
    (htᵢ : tᵢ ∈ Set.Ioo a b) (hth : tᵢ + h ∈ Set.Ioo a b) (htτ : tᵢ + τ * h ∈ Set.Ioo a b)
    (hnorm : ‖h • TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ tᵢ‖ < Real.pi / 2) :
    glerp (γ tᵢ) (γ (tᵢ + h)) τ = γ (tᵢ + τ * h) := by
  let V := TauCeti.Manifold.curveVelocity (GrassmannModel r m) γ tᵢ
  have hsub : ∀ t ∈ Set.Ioo a b, grassmannExp (γ tᵢ) ((t - tᵢ) • V) = γ t := fun t ht ↦ by
    rw [grassmannExp_eq_riemannianExp, TauCeti.Manifold.riemannianExp_smul]
    exact hγ.maximalGeodesic_sub_eq htᵢ ht
  have hh_eq : γ (tᵢ + h) =
      TauCeti.Manifold.riemannianExp (GrassmannModel r m) (Grassmannian r m) (γ tᵢ) (h • V) := by
    have h1 := hsub (tᵢ + h) hth
    rw [add_sub_cancel_left, grassmannExp_eq_riemannianExp] at h1
    exact h1.symm
  have hlog : grassmannLog (γ tᵢ) (γ (tᵢ + h)) = h • V := by
    rw [hh_eq]
    exact grassmannLog_riemannianExp_of_norm_lt hnorm
  rw [glerp_def, hlog, smul_smul]
  simpa only [add_sub_cancel_left] using hsub (tᵢ + τ * h) htτ

private lemma totalSpace_snd_cast_eq_acc {r m : ℕ} {p : Grassmannian r m}
    (z : TangentBundle (GrassmannModel r m) (Grassmannian r m)) (hp : z.proj = p) :
    ∃ v : TangentSpace (GrassmannModel r m) p,
      z = TotalSpace.mk' (GrassmannModelSpace r m) p v ∧ ‖v‖ = ‖z.2‖ := by
  obtain ⟨q, w⟩ := z
  cases hp
  exact ⟨w, rfl, rfl⟩

private lemma exists_chart_second_order_bound {r m : ℕ} (p₀ : Grassmannian r m)
    {γ : ℝ → Grassmannian r m} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 2 γ (Set.Icc a b)) :
    ∃ r₁ : ℝ, ∃ V₀ : Set (Grassmannian r m),
      0 < r₁ ∧ r₁ ≤ Real.pi / 2 ∧ IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      (∀ x ∈ V₀, TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m)
        x (Metric.ball 0 r₁)) ∧
      (∀ x ∈ V₀, ∀ y ∈ V₀, dist x y < r₁) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ tᵢ h : ℝ, 0 < h → Set.Icc tᵢ (tᵢ + h) ⊆ Set.Icc a b →
        (∀ t ∈ Set.Icc tᵢ (tᵢ + h), γ t ∈ V₀) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ) ≤ C * h ^ 2 := by
  let M := Grassmannian r m
  let I := GrassmannModel r m
  let E := GrassmannModelSpace r m
  let c := chartAt E p₀
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨r₁, ρ₀, V₀, logChart, expChart, hr₁, hr₁_pi, hρ₀, hV₀_open, hp₀_V₀, hV₀_sub, hcV₀,
    hB_sub, hUE_target, hnorm_dom, hlog_smooth, hexp_smooth, hdist_lt, hlog_self, hlog_exp⟩ :=
    exists_local_normalChart_data p₀
  let K_E : Set E := Metric.closedBall (c p₀) ρ₀
  let U_E : Set E := Metric.ball (c p₀) (2 * ρ₀)
  have hK_comp : IsCompact K_E := isCompact_closedBall (c p₀) ρ₀
  have hV₀_ball : ∀ x ∈ V₀, c x ∈ K_E := fun x hx ↦
    Metric.ball_subset_closedBall (hcV₀ ▸ ⟨x, hx, rfl⟩)
  have hV₀_norm : ∀ x ∈ V₀, TauCeti.Manifold.IsNormalDomain I M x (Metric.ball 0 r₁) :=
    fun x hx ↦ by
      have hnd := hnorm_dom (c x) (hB_sub (hV₀_ball x hx))
      change TauCeti.Manifold.IsNormalDomain I M (c.symm (c x)) (Metric.ball 0 r₁) at hnd
      rwa [c.left_inv (hV₀_sub hx)] at hnd
  have hV₀_dist : ∀ x ∈ V₀, ∀ y ∈ V₀, dist x y < r₁ := fun x hx y hy ↦ by
    have hd := hdist_lt (c x) (hB_sub (hV₀_ball x hx)) (c y) (hB_sub (hV₀_ball y hy))
    change dist (c.symm (c x)) (c.symm (c y)) < r₁ at hd
    rwa [c.left_inv (hV₀_sub hx), c.left_inv (hV₀_sub hy)] at hd
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨r₁, V₀, hr₁, hr₁_pi, hV₀_open, hp₀_V₀, hV₀_norm, hV₀_dist, 0, le_rfl,
      fun tᵢ h hh hsub _ _ _ ↦ ?_⟩
    have hti1 := hsub ⟨le_rfl, by linarith⟩
    have hti2 := hsub ⟨by linarith, le_rfl⟩
    linarith [hti1.1, hti2.2]
  have hK_prod_comp : IsCompact (K_E ×ˢ K_E) := hK_comp.prod hK_comp
  have hK_prod_sub : K_E ×ˢ K_E ⊆ U_E ×ˢ U_E := Set.prod_mono hB_sub hB_sub
  have hlog_c2 : ContDiffOn ℝ 2 logChart (U_E ×ˢ U_E) := hlog_smooth.of_le (by simp)
  have hU_open : IsOpen (U_E ×ˢ U_E) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hD1_cont : ContinuousOn (fderiv ℝ logChart) (K_E ×ˢ K_E) :=
    (hlog_c2.continuousOn_fderiv_of_isOpen hU_open (by simp)).mono hK_prod_sub
  have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ logChart)) (K_E ×ˢ K_E) := by
    have h : ContDiffOn ℝ 1 (fderiv ℝ logChart) (U_E ×ˢ U_E) :=
      hlog_c2.fderiv_of_isOpen hU_open (by norm_num)
    exact (h.continuousOn_fderiv_of_isOpen hU_open (by simp)).mono hK_prod_sub
  have hlog_cont : ContinuousOn logChart (K_E ×ˢ K_E) := hlog_c2.continuousOn.mono hK_prod_sub
  have hne_KE : (K_E ×ˢ K_E).Nonempty := ⟨(c p₀, c p₀),
    ⟨Metric.mem_closedBall_self hρ₀.le, Metric.mem_closedBall_self hρ₀.le⟩⟩
  obtain ⟨⟨uR, vR⟩, _, hR_max⟩ := hK_prod_comp.exists_isMaxOn hne_KE hlog_cont.norm
  obtain ⟨⟨u₁, v₁⟩, _, hD1_max⟩ := hK_prod_comp.exists_isMaxOn hne_KE hD1_cont.norm
  let E_B := stdOrthonormalBasis ℝ E
  have hD2_comp_bound : ∀ j k : Fin (Module.finrank ℝ E), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ z ∈ K_E ×ˢ K_E,
        ‖fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k)‖ ≤ C₂ := fun j k ↦ by
    have hcont : ContinuousOn
        (fun z : E × E ↦ ‖fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k)‖)
        (K_E ×ˢ K_E) :=
      ((hD2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const).norm
    obtain ⟨zjk, _, hzjk⟩ := hK_prod_comp.exists_isMaxOn hne_KE hcont
    exact ⟨max ‖fderiv ℝ (fderiv ℝ logChart) zjk (0, E_B j) (0, E_B k)‖ 0, le_max_right _ _,
      fun z hz ↦ (hzjk hz).trans (le_max_left _ _)⟩
  choose B₂ hB₂_nn hB₂_le using hD2_comp_bound
  let R : ℝ := max ‖logChart (uR, vR)‖ 1
  let M_L1 : ℝ := max ‖fderiv ℝ logChart (u₁, v₁)‖ 0
  let M_L2 : ℝ := ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E), B₂ j k
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_L1_nn : 0 ≤ M_L1 := le_max_right _ _
  have hM_L2_nn : 0 ≤ M_L2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hB₂_nn j k
  have hlog_norm_le : ∀ z ∈ K_E ×ˢ K_E, ‖logChart z‖ ≤ R := fun z hz ↦
    (hR_max hz).trans (le_max_left _ _)
  have hD1_norm_le : ∀ z ∈ K_E ×ˢ K_E, ‖fderiv ℝ logChart z‖ ≤ M_L1 := fun z hz ↦
    (hD1_max hz).trans (le_max_left _ _)
  have hD2_norm_le : ∀ z ∈ K_E ×ˢ K_E, ∀ v : E,
      ‖fderiv ℝ (fderiv ℝ logChart) z (0, v) (0, v)‖ ≤ M_L2 * ‖v‖ ^ 2 := fun z hz v ↦ by
    have hv : ((0 : E), v) =
        ∑ j : Fin (Module.finrank ℝ E), (E_B.repr v j) • ((0 : E), E_B j) := by
      calc ((0 : E), v) = ContinuousLinearMap.inr ℝ E E (∑ j, (E_B.repr v j) • E_B j) := by
            rw [E_B.sum_repr]; rfl
        _ = ∑ j, (E_B.repr v j) • ContinuousLinearMap.inr ℝ E E (E_B j) := by
            rw [map_sum]; simp_rw [ContinuousLinearMap.map_smul]
        _ = ∑ j, (E_B.repr v j) • ((0 : E), E_B j) := rfl
    have hL2_eq : fderiv ℝ (fderiv ℝ logChart) z (0, v) (0, v) =
        ∑ j, ∑ k, (E_B.repr v j * E_B.repr v k) •
          fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k) := by
      conv_lhs =>
        arg 1
        rw [hv, map_sum]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_apply]
      conv_lhs =>
        arg 2
        rw [hv, map_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_smul]
    rw [hL2_eq]
    have hcoeff : ∀ j, |E_B.repr v j| ≤ ‖v‖ := fun j ↦ by
      calc |E_B.repr v j| = ‖E_B.repr v j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖E_B.repr v‖ := PiLp.norm_apply_le _ j
        _ = ‖v‖ := E_B.repr.norm_map v
    calc ‖∑ j, ∑ k, (E_B.repr v j * E_B.repr v k) •
            fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k)‖
        ≤ ∑ j, ‖∑ k, (E_B.repr v j * E_B.repr v k) •
            fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ∑ k, ‖(E_B.repr v j * E_B.repr v k) •
            fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k)‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
      _ = ∑ j, ∑ k, (|E_B.repr v j| * |E_B.repr v k|) *
            ‖fderiv ℝ (fderiv ℝ logChart) z (0, E_B j) (0, E_B k)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
      _ ≤ ∑ j, ∑ k, (‖v‖ * ‖v‖) * B₂ j k := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul (mul_le_mul (hcoeff j) (hcoeff k) (abs_nonneg _) (norm_nonneg v))
              (hB₂_le j k z hz) (norm_nonneg _) (by positivity)
      _ = M_L2 * ‖v‖ ^ 2 := by
          simp_rw [← Finset.mul_sum, sq]
          dsimp only [M_L2]
          ring
  let K_exp : Set (E × E) := K_E ×ˢ Metric.closedBall (0 : E) R
  have hKexp_comp : IsCompact K_exp := hK_comp.prod (isCompact_closedBall 0 R)
  have hKexp_sub : K_exp ⊆ U_E ×ˢ Set.univ := Set.prod_mono hB_sub (Set.subset_univ _)
  have hUexp_open : IsOpen (U_E ×ˢ (Set.univ : Set E)) := Metric.isOpen_ball.prod isOpen_univ
  have hexp_md1 : ContMDiffOn 𝓘(ℝ, E × E) I ∞ expChart (U_E ×ˢ Set.univ) := by
    have hpair : ContMDiff 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun p : E × E ↦ p) :=
      ((ContinuousLinearMap.fst ℝ E E).contMDiff).prodMk
        ((ContinuousLinearMap.snd ℝ E E).contMDiff)
    exact hexp_smooth.comp hpair.contMDiffOn fun _ h ↦ h
  have hKexp_ne : K_exp.Nonempty := ⟨(c p₀, 0),
    ⟨Metric.mem_closedBall_self hρ₀.le, Metric.mem_closedBall_self hR_pos.le⟩⟩
  have hbasis_bound₁ : ∀ i : Fin (Module.finrank ℝ E), ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ z ∈ K_exp, ‖mfderiv 𝓘(ℝ, E × E) I expChart z (E_B i, 0)‖ ≤ B_i := fun i ↦ by
    have hcont : ContinuousOn
        (fun z : E × E ↦ ‖mfderiv 𝓘(ℝ, E × E) I expChart z (E_B i, 0)‖) K_exp :=
      (hexp_md1.continuousOn_norm_mfderiv (by simp) hUexp_open (E_B i, 0)).mono hKexp_sub
    obtain ⟨zᵢ, _, hzᵢ⟩ := hKexp_comp.exists_isMaxOn hKexp_ne hcont
    exact ⟨max ‖mfderiv 𝓘(ℝ, E × E) I expChart zᵢ (E_B i, 0)‖ 0, le_max_right _ _,
      fun z hz ↦ (hzᵢ hz).trans (le_max_left _ _)⟩
  have hbasis_bound₂ : ∀ i : Fin (Module.finrank ℝ E), ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ z ∈ K_exp, ‖mfderiv 𝓘(ℝ, E × E) I expChart z (0, E_B i)‖ ≤ B_i := fun i ↦ by
    have hcont : ContinuousOn
        (fun z : E × E ↦ ‖mfderiv 𝓘(ℝ, E × E) I expChart z (0, E_B i)‖) K_exp :=
      (hexp_md1.continuousOn_norm_mfderiv (by simp) hUexp_open (0, E_B i)).mono hKexp_sub
    obtain ⟨zᵢ, _, hzᵢ⟩ := hKexp_comp.exists_isMaxOn hKexp_ne hcont
    exact ⟨max ‖mfderiv 𝓘(ℝ, E × E) I expChart zᵢ (0, E_B i)‖ 0, le_max_right _ _,
      fun z hz ↦ (hzᵢ hz).trans (le_max_left _ _)⟩
  choose B₁ hB₁_nn hB₁_le using hbasis_bound₁
  choose B₂' hB₂'_nn hB₂'_le using hbasis_bound₂
  let L_exp : ℝ := ∑ i : Fin (Module.finrank ℝ E), (B₁ i + B₂' i)
  have hL_exp_nn : 0 ≤ L_exp :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (hB₁_nn i) (hB₂'_nn i)
  have hexp_mfderiv_le : ∀ z ∈ K_exp, ∀ w : E × E,
      ‖mfderiv 𝓘(ℝ, E × E) I expChart z w‖ ≤ L_exp * ‖w‖ := fun z hz w ↦ by
    have hw : w =
        ∑ i, (E_B.repr w.1 i) • (E_B i, (0 : E)) +
          ∑ i, (E_B.repr w.2 i) • ((0 : E), E_B i) := by
      calc w = ContinuousLinearMap.inl ℝ E E w.1 + ContinuousLinearMap.inr ℝ E E w.2 :=
            Prod.ext (by simp) (by simp)
        _ = ContinuousLinearMap.inl ℝ E E (∑ i, (E_B.repr w.1 i) • E_B i) +
              ContinuousLinearMap.inr ℝ E E (∑ i, (E_B.repr w.2 i) • E_B i) := by
            rw [E_B.sum_repr, E_B.sum_repr]
        _ = ∑ i, (E_B.repr w.1 i) • (E_B i, (0 : E)) +
              ∑ i, (E_B.repr w.2 i) • ((0 : E), E_B i) := by
            rw [map_sum, map_sum]
            simp_rw [ContinuousLinearMap.map_smul]
            rfl
    have hcoeff1 : ∀ i, |E_B.repr w.1 i| ≤ ‖w‖ := fun i ↦ by
      calc |E_B.repr w.1 i| = ‖E_B.repr w.1 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖E_B.repr w.1‖ := PiLp.norm_apply_le _ i
        _ = ‖w.1‖ := E_B.repr.norm_map w.1
        _ ≤ ‖w‖ := norm_fst_le w
    have hcoeff2 : ∀ i, |E_B.repr w.2 i| ≤ ‖w‖ := fun i ↦ by
      calc |E_B.repr w.2 i| = ‖E_B.repr w.2 i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖E_B.repr w.2‖ := PiLp.norm_apply_le _ i
        _ = ‖w.2‖ := E_B.repr.norm_map w.2
        _ ≤ ‖w‖ := norm_snd_le w
    let D : (E × E) →L[ℝ] TangentSpace I (expChart z) := mfderiv 𝓘(ℝ, E × E) I expChart z
    have hD_eq : mfderiv 𝓘(ℝ, E × E) I expChart z w =
        ∑ i, D ((E_B.repr w.1 i) • (E_B i, 0)) +
          ∑ i, D ((E_B.repr w.2 i) • (0, E_B i)) := by
      change D w = _
      conv_lhs => rw [hw]
      rw [D.map_add, map_sum, map_sum]
    rw [hD_eq]
    calc ‖∑ i, D ((E_B.repr w.1 i) • (E_B i, 0)) + ∑ i, D ((E_B.repr w.2 i) • (0, E_B i))‖
        ≤ ‖∑ i, D ((E_B.repr w.1 i) • (E_B i, 0))‖ +
            ‖∑ i, D ((E_B.repr w.2 i) • (0, E_B i))‖ := norm_add_le _ _
      _ ≤ ∑ i, ‖D ((E_B.repr w.1 i) • (E_B i, 0))‖ +
            ∑ i, ‖D ((E_B.repr w.2 i) • (0, E_B i))‖ :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ = ∑ i, |E_B.repr w.1 i| * ‖D (E_B i, 0)‖ +
            ∑ i, |E_B.repr w.2 i| * ‖D (0, E_B i)‖ := by
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
            rw [D.map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, ‖w‖ * B₁ i + ∑ i, ‖w‖ * B₂' i :=
          add_le_add
            (Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hcoeff1 i) (hB₁_le i z hz) (norm_nonneg _) (norm_nonneg w))
            (Finset.sum_le_sum fun i _ ↦
              mul_le_mul (hcoeff2 i) (hB₂'_le i z hz) (norm_nonneg _) (norm_nonneg w))
      _ = L_exp * ‖w‖ := by
          rw [← Finset.sum_add_distrib]
          simp_rw [← mul_add, ← Finset.mul_sum, L_exp]
          rw [mul_comm]
  let V_big_E : Set M := c.symm '' U_E
  have hV_big_sub : V_big_E ⊆ c.source := by
    rintro _ ⟨u, hu, rfl⟩
    exact c.map_target (hUE_target hu)
  have hV_big_open : IsOpen V_big_E := by
    have hV : V_big_E = c.source ∩ c ⁻¹' U_E := by
      ext x
      simp only [V_big_E, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨c.map_target (hUE_target hu), by rwa [c.right_inv (hUE_target hu)]⟩
      · rintro ⟨hx, hcx⟩
        exact ⟨c x, hcx, c.left_inv hx⟩
    rw [hV]
    exact c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  let K_M : Set M := c.symm '' K_E
  have hKM_compact : IsCompact K_M :=
    hK_comp.image_of_continuousOn (c.symm.continuousOn.mono (hB_sub.trans hUE_target))
  have hKM_closed : IsClosed K_M := hKM_compact.isClosed
  have hV₀_sub_KM : V₀ ⊆ K_M := fun x hx ↦ ⟨c x, hV₀_ball x hx, c.left_inv (hV₀_sub hx)⟩
  have hKM_sub_big : K_M ⊆ V_big_E := Set.image_mono hB_sub
  let S_t : Set ℝ := Set.Icc a b ∩ γ ⁻¹' V_big_E
  let K_t : Set ℝ := Set.Icc a b ∩ γ ⁻¹' K_M
  have hKt_sub_St : K_t ⊆ S_t := fun t ht ↦ ⟨ht.1, hKM_sub_big ht.2⟩
  have hKt_compact : IsCompact K_t :=
    isCompact_Icc.of_isClosed_subset
      (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hKM_closed)
      Set.inter_subset_left
  by_cases hKt_ne : K_t.Nonempty
  · have hSt_uniq : UniqueDiffOn ℝ S_t := fun t ht ↦ by
      have hpre : γ ⁻¹' V_big_E ∈ 𝓝[Set.Icc a b] t :=
        (hγ.continuousOn t ht.1).preimage_mem_nhdsWithin (hV_big_open.mem_nhds ht.2)
      have hnhds : 𝓝[S_t] t = 𝓝[Set.Icc a b] t := nhdsWithin_inter_of_mem' hpre
      exact (uniqueDiffOn_Icc hab_lt t ht.1).mono_nhds hnhds.ge
    let x : ℝ → E := fun t ↦ c (γ t)
    have hx_c2 : ContDiffOn ℝ 2 x S_t := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_chart (I := I) (x := p₀)).comp (hγ.mono Set.inter_subset_left)
        fun t ht ↦ hV_big_sub ht.2
    let x₁ : ℝ → E := derivWithin x S_t
    let x₂ : ℝ → E := derivWithin x₁ S_t
    have hx₁_c1 : ContDiffOn ℝ 1 x₁ S_t :=
      hx_c2.derivWithin hSt_uniq (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
    have hx₂_c0 : ContDiffOn ℝ 0 x₂ S_t := hx₁_c1.derivWithin hSt_uniq (by simp)
    obtain ⟨t₁, _, ht₁_max⟩ :=
      hKt_compact.exists_isMaxOn hKt_ne (hx₁_c1.continuousOn.mono hKt_sub_St).norm
    obtain ⟨t₂, _, ht₂_max⟩ :=
      hKt_compact.exists_isMaxOn hKt_ne (hx₂_c0.continuousOn.mono hKt_sub_St).norm
    let M_x1 : ℝ := max ‖x₁ t₁‖ 0
    let M_x2 : ℝ := max ‖x₂ t₂‖ 0
    have hMx1_nn : 0 ≤ M_x1 := le_max_right _ _
    have hMx2_nn : 0 ≤ M_x2 := le_max_right _ _
    have hx1_le : ∀ t ∈ K_t, ‖x₁ t‖ ≤ M_x1 := fun t ht ↦ (ht₁_max ht).trans (le_max_left _ _)
    have hx2_le : ∀ t ∈ K_t, ‖x₂ t‖ ≤ M_x2 := fun t ht ↦ (ht₂_max ht).trans (le_max_left _ _)
    let M_ξ : ℝ := M_L2 * M_x1 ^ 2 + M_L1 * M_x2
    let C : ℝ := (1 / 8 : ℝ) * L_exp * M_ξ
    have hMξ_nn : 0 ≤ M_ξ := by positivity
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨r₁, V₀, hr₁, hr₁_pi, hV₀_open, hp₀_V₀, hV₀_norm, hV₀_dist, C, hC_nn, ?_⟩
    intro tᵢ h hh hsub hγV τ hτ
    have hsub_Kt : Set.Icc tᵢ (tᵢ + h) ⊆ K_t := fun t ht ↦ ⟨hsub ht, hV₀_sub_KM (hγV t ht)⟩
    have hsub_St : Set.Icc tᵢ (tᵢ + h) ⊆ S_t := fun t ht ↦ hKt_sub_St (hsub_Kt ht)
    let u : E := x tᵢ
    have hu_KE : u ∈ K_E := hV₀_ball (γ tᵢ) (hγV tᵢ ⟨le_rfl, by linarith⟩)
    have hu_UE : u ∈ U_E := hB_sub hu_KE
    let φ : E → E := fun v ↦ logChart (u, v)
    have hφ_c2 : ContDiffOn ℝ 2 φ U_E :=
      hlog_c2.comp (contDiffOn_const.prodMk contDiffOn_id) fun v hv ↦ ⟨hu_UE, hv⟩
    have hDφ_cont : ContinuousOn (fderiv ℝ φ) U_E :=
      hφ_c2.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    have hD2φ_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) U_E :=
      ((hφ_c2.fderiv_of_isOpen Metric.isOpen_ball
        (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuousOn_fderiv_of_isOpen
        Metric.isOpen_ball (by simp))
    let ξ : ℝ → E := fun s ↦ φ (x (tᵢ + s))
    let ξ' : ℝ → E := fun s ↦ fderiv ℝ φ (x (tᵢ + s)) (x₁ (tᵢ + s))
    let ξ'' : ℝ → E := fun s ↦
      fderiv ℝ (fderiv ℝ φ) (x (tᵢ + s)) (x₁ (tᵢ + s)) (x₁ (tᵢ + s)) +
        fderiv ℝ φ (x (tᵢ + s)) (x₂ (tᵢ + s))
    have hs_mem : ∀ s ∈ Set.Icc 0 h, tᵢ + s ∈ Set.Icc tᵢ (tᵢ + h) := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx_mem_KE : ∀ s ∈ Set.Icc 0 h, x (tᵢ + s) ∈ K_E := fun s hs ↦
      hV₀_ball (γ (tᵢ + s)) (hγV (tᵢ + s) (hs_mem s hs))
    have hx_mem_UE : ∀ s ∈ Set.Icc 0 h, x (tᵢ + s) ∈ U_E := fun s hs ↦ hB_sub (hx_mem_KE s hs)
    have hx_cont : ContinuousOn (fun s ↦ x (tᵢ + s)) (Set.Icc 0 h) :=
      (hx_c2.continuousOn.mono hsub_St).comp (continuousOn_const.add continuousOn_id) hs_mem
    have hx₁_cont : ContinuousOn (fun s ↦ x₁ (tᵢ + s)) (Set.Icc 0 h) :=
      (hx₁_c1.continuousOn.mono hsub_St).comp (continuousOn_const.add continuousOn_id) hs_mem
    have hξ_cont : ContinuousOn ξ (Set.Icc 0 h) :=
      (hφ_c2.continuousOn.comp hx_cont hx_mem_UE)
    have hξ'_cont : ContinuousOn ξ' (Set.Icc 0 h) :=
      (hDφ_cont.comp hx_cont hx_mem_UE).clm_apply hx₁_cont
    have hIoo_sub_St : Set.Ioo tᵢ (tᵢ + h) ⊆ S_t := fun t ht ↦ hsub_St ⟨ht.1.le, ht.2.le⟩
    have hx_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt (fun s ↦ x (tᵢ + s)) (x₁ (tᵢ + s)) s :=
      fun s hs ↦ by
        have ht_oo : tᵢ + s ∈ Set.Ioo tᵢ (tᵢ + h) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hdw : HasDerivWithinAt x (x₁ (tᵢ + s)) S_t (tᵢ + s) :=
          ((hx_c2.differentiableOn (by simp)) (tᵢ + s) (hIoo_sub_St ht_oo)).hasDerivWithinAt
        have hda : HasDerivAt x (x₁ (tᵢ + s)) (tᵢ + s) :=
          hdw.hasDerivAt (isOpen_Ioo.mem_nhds ht_oo |> Filter.mem_of_superset <| hIoo_sub_St)
        simpa only [Function.comp_def, one_smul] using hda.scomp s ((hasDerivAt_id' s).const_add tᵢ)
    have hx₁_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt (fun s ↦ x₁ (tᵢ + s)) (x₂ (tᵢ + s)) s :=
      fun s hs ↦ by
        have ht_oo : tᵢ + s ∈ Set.Ioo tᵢ (tᵢ + h) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hdw : HasDerivWithinAt x₁ (x₂ (tᵢ + s)) S_t (tᵢ + s) :=
          ((hx₁_c1.differentiableOn (by simp)) (tᵢ + s) (hIoo_sub_St ht_oo)).hasDerivWithinAt
        have hda : HasDerivAt x₁ (x₂ (tᵢ + s)) (tᵢ + s) :=
          hdw.hasDerivAt (isOpen_Ioo.mem_nhds ht_oo |> Filter.mem_of_superset <| hIoo_sub_St)
        simpa only [Function.comp_def, one_smul] using hda.scomp s ((hasDerivAt_id' s).const_add tᵢ)
    have hξ_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt ξ (ξ' s) s := fun s hs ↦ by
      have hv_UE : x (tᵢ + s) ∈ U_E := hx_mem_UE s ⟨hs.1.le, hs.2.le⟩
      have hfd : HasFDerivAt φ (fderiv ℝ φ (x (tᵢ + s))) (x (tᵢ + s)) :=
        ((hφ_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hv_UE)).differentiableAt
          (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt s (hx_deriv s hs)
    have hξ'_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt ξ' (ξ'' s) s := fun s hs ↦ by
      have hv_UE : x (tᵢ + s) ∈ U_E := hx_mem_UE s ⟨hs.1.le, hs.2.le⟩
      have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (x (tᵢ + s))) (x (tᵢ + s)) :=
        (((hφ_c2.fderiv_of_isOpen Metric.isOpen_ball
          (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).contDiffAt
          (Metric.isOpen_ball.mem_nhds hv_UE)).differentiableAt (by simp)).hasFDerivAt
      have hc : HasDerivAt (fun s ↦ fderiv ℝ φ (x (tᵢ + s)))
          ((fderiv ℝ (fderiv ℝ φ) (x (tᵢ + s))) (x₁ (tᵢ + s))) s :=
        hfd.comp_hasDerivAt s (hx_deriv s hs)
      exact hc.clm_apply (hx₁_deriv s hs)
    have hξ''_le : ∀ s ∈ Set.Ioo 0 h, ‖ξ'' s‖ ≤ M_ξ := fun s hs ↦ by
      have hs_cc : s ∈ Set.Icc 0 h := ⟨hs.1.le, hs.2.le⟩
      have hv_KE : x (tᵢ + s) ∈ K_E := hx_mem_KE s hs_cc
      have hv_UE : x (tᵢ + s) ∈ U_E := hB_sub hv_KE
      have ht_Kt : tᵢ + s ∈ K_t := hsub_Kt (hs_mem s hs_cc)
      have hlog_at : ContDiffAt ℝ 2 logChart (u, x (tᵢ + s)) :=
        hlog_c2.contDiffAt (hU_open.mem_nhds ⟨hu_UE, hv_UE⟩)
      have hD1_eq : fderiv ℝ φ (x (tᵢ + s)) (x₂ (tᵢ + s)) =
          fderiv ℝ logChart (u, x (tᵢ + s)) (0, x₂ (tᵢ + s)) := by
        have hcomp : HasFDerivAt φ ((fderiv ℝ logChart (u, x (tᵢ + s))).comp
            (ContinuousLinearMap.inr ℝ E E)) (x (tᵢ + s)) :=
          (hlog_at.differentiableAt (by simp)).hasFDerivAt.comp (x (tᵢ + s))
            ((hasFDerivAt_const u (x (tᵢ + s))).prodMk (hasFDerivAt_id (x (tᵢ + s))))
        rw [hcomp.fderiv]
        rfl
      have hD2_eq : fderiv ℝ (fderiv ℝ φ) (x (tᵢ + s)) (x₁ (tᵢ + s)) (x₁ (tᵢ + s)) =
          fderiv ℝ (fderiv ℝ logChart) (u, x (tᵢ + s)) (0, x₁ (tᵢ + s)) (0, x₁ (tᵢ + s)) :=
        TauCeti.fderiv_fderiv_slice_right_apply hlog_at (x₁ (tᵢ + s)) (x₁ (tᵢ + s))
      have h1 : ‖fderiv ℝ (fderiv ℝ φ) (x (tᵢ + s)) (x₁ (tᵢ + s)) (x₁ (tᵢ + s))‖ ≤
          M_L2 * M_x1 ^ 2 := by
        rw [hD2_eq]
        have hL2 := hD2_norm_le (u, x (tᵢ + s)) ⟨hu_KE, hv_KE⟩ (x₁ (tᵢ + s))
        have hsq : ‖x₁ (tᵢ + s)‖ ^ 2 ≤ M_x1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hx1_le (tᵢ + s) ht_Kt) 2
        exact hL2.trans (mul_le_mul_of_nonneg_left hsq hM_L2_nn)
      have h2 : ‖fderiv ℝ φ (x (tᵢ + s)) (x₂ (tᵢ + s))‖ ≤ M_L1 * M_x2 := by
        rw [hD1_eq]
        have h2a := (fderiv ℝ logChart (u, x (tᵢ + s))).le_opNorm ((0 : E), x₂ (tᵢ + s))
        have hnorm0 : ‖((0 : E), x₂ (tᵢ + s))‖ = ‖x₂ (tᵢ + s)‖ := by
          simp [Prod.norm_def]
        rw [hnorm0] at h2a
        exact h2a.trans (mul_le_mul (hD1_norm_le (u, x (tᵢ + s)) ⟨hu_KE, hv_KE⟩)
          (hx2_le (tᵢ + s) ht_Kt) (norm_nonneg _) hM_L1_nn)
      calc ‖ξ'' s‖
          ≤ ‖fderiv ℝ (fderiv ℝ φ) (x (tᵢ + s)) (x₁ (tᵢ + s)) (x₁ (tᵢ + s))‖ +
              ‖fderiv ℝ φ (x (tᵢ + s)) (x₂ (tᵢ + s))‖ := norm_add_le _ _
        _ ≤ M_L2 * M_x1 ^ 2 + M_L1 * M_x2 := add_le_add h1 h2
    have hτh_mem : τ * h ∈ Set.Icc 0 h := ⟨mul_nonneg hτ.1 hh.le, mul_le_of_le_one_left hh.le hτ.2⟩
    have hvec := norm_sub_line_interp_le hh hξ_cont hξ'_cont hξ_deriv hξ'_deriv hξ''_le hτh_mem
    have hξ0 : ξ 0 = 0 := by
      simp only [ξ, φ, add_zero, u]
      exact hlog_self (x tᵢ) hu_UE
    have hline : ((1 - τ * h / h) • ξ 0 + (τ * h / h) • ξ h) = τ • ξ h := by
      rw [hξ0, smul_zero, zero_add, mul_div_cancel_right₀ _ hh.ne']
    rw [hline] at hvec
    have hquad_le : (τ * h) * (h - τ * h) / 2 ≤ h ^ 2 / 8 := by
      have hsq : 0 ≤ (1 - 2 * τ) ^ 2 := sq_nonneg _
      have hτ1 : τ * (1 - τ) ≤ 1 / 4 := by linarith
      calc (τ * h) * (h - τ * h) / 2 = (τ * (1 - τ)) / 2 * h ^ 2 := by ring
        _ ≤ (1 / 4) / 2 * h ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
        _ = h ^ 2 / 8 := by ring
    have hvec_h2 : ‖ξ (τ * h) - τ • ξ h‖ ≤ (h ^ 2 / 8) * M_ξ :=
      hvec.trans (mul_le_mul_of_nonneg_right hquad_le hMξ_nn)
    let a_pt : E × E := (u, ξ (τ * h))
    let b_pt : E × E := (u, τ • ξ h)
    have hseg_sub : ∀ z ∈ segment ℝ a_pt b_pt, z ∈ K_exp := fun z hz ↦ by
      rw [segment_eq_image] at hz
      rcases hz with ⟨α, hα, rfl⟩
      have hfst : ((1 - α) • a_pt + α • b_pt).1 = u := by
        simp [a_pt, b_pt, ← add_smul]
      have hsnd : ((1 - α) • a_pt + α • b_pt).2 = (1 - α) • ξ (τ * h) + α • (τ • ξ h) := rfl
      refine ⟨hfst ▸ hu_KE, ?_⟩
      rw [hsnd, mem_closedBall_zero_iff]
      have hnorm_a : ‖ξ (τ * h)‖ ≤ R :=
        hlog_norm_le (u, x (tᵢ + τ * h)) ⟨hu_KE, hx_mem_KE (τ * h) hτh_mem⟩
      have hnorm_b : ‖τ • ξ h‖ ≤ R := by
        rw [norm_smul, Real.norm_of_nonneg hτ.1]
        have hτR : τ * ‖ξ h‖ ≤ 1 * R :=
          mul_le_mul hτ.2 (hlog_norm_le (u, x (tᵢ + h)) ⟨hu_KE, hx_mem_KE h ⟨hh.le, le_rfl⟩⟩)
            (norm_nonneg _) zero_le_one
        simpa only [one_mul] using hτR
      calc ‖(1 - α) • ξ (τ * h) + α • (τ • ξ h)‖
          ≤ ‖(1 - α) • ξ (τ * h)‖ + ‖α • (τ • ξ h)‖ := norm_add_le _ _
        _ = (1 - α) * ‖ξ (τ * h)‖ + α * ‖τ • ξ h‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hα.2),
                Real.norm_of_nonneg hα.1]
        _ ≤ (1 - α) * R + α * R :=
              add_le_add (mul_le_mul_of_nonneg_left hnorm_a (sub_nonneg.2 hα.2))
                (mul_le_mul_of_nonneg_left hnorm_b hα.1)
        _ = R := by ring
    have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I)
      (f := expChart) (a := a_pt) (b := b_pt) (C := L_exp * ‖b_pt - a_pt‖)
      (fun z hz ↦ (hexp_md1.contMDiffAt (hUexp_open.mem_nhds (hKexp_sub (hseg_sub z hz)))).of_le
        (by simp))
      fun z hz ↦ hexp_mfderiv_le z (hseg_sub z hz) (b_pt - a_pt)
    have hnorm_ba : ‖b_pt - a_pt‖ = ‖ξ (τ * h) - τ • ξ h‖ := by
      have hsub : b_pt - a_pt = (0, τ • ξ h - ξ (τ * h)) := by
        ext <;> simp [a_pt, b_pt]
      rw [hsub, show ‖((0 : E), τ • ξ h - ξ (τ * h))‖ = ‖τ • ξ h - ξ (τ * h)‖ by
        simp [Prod.norm_def]]
      exact norm_sub_rev _ _
    have hexp_a : expChart a_pt = γ (tᵢ + τ * h) := by
      have hv_UE : x (tᵢ + τ * h) ∈ U_E := hx_mem_UE (τ * h) hτh_mem
      have h1 := (hlog_exp u hu_UE (x (tᵢ + τ * h)) hv_UE).1
      have hsx : c.symm (x (tᵢ + τ * h)) = γ (tᵢ + τ * h) :=
        c.left_inv (hV₀_sub (hγV (tᵢ + τ * h) (hs_mem (τ * h) hτh_mem)))
      dsimp only [a_pt, ξ, φ]
      rwa [hsx] at h1
    have hexp_b : expChart b_pt = glerp (γ tᵢ) (γ (tᵢ + h)) τ := by
      have hv_UE : x (tᵢ + h) ∈ U_E := hx_mem_UE h ⟨hh.le, le_rfl⟩
      have h2 := (hlog_exp u hu_UE (x (tᵢ + h)) hv_UE).2 τ
      have hsu : c.symm u = γ tᵢ :=
        c.left_inv (hV₀_sub (hγV tᵢ ⟨le_rfl, by linarith⟩))
      have hsv : c.symm (x (tᵢ + h)) = γ (tᵢ + h) :=
        c.left_inv (hV₀_sub (hγV (tᵢ + h) ⟨by linarith, le_rfl⟩))
      dsimp only [b_pt, ξ, φ]
      rwa [hsu, hsv] at h2
    rw [hexp_a, hexp_b, edist_dist] at hed
    have hdist_le : dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ) ≤
        L_exp * ‖ξ (τ * h) - τ • ξ h‖ := by
      rw [← hnorm_ba]
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL_exp_nn (norm_nonneg _))).1 hed
    calc dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ)
        ≤ L_exp * ‖ξ (τ * h) - τ • ξ h‖ := hdist_le
      _ ≤ L_exp * ((h ^ 2 / 8) * M_ξ) := mul_le_mul_of_nonneg_left hvec_h2 hL_exp_nn
      _ = C * h ^ 2 := by dsimp only [C]; ring
  · refine ⟨r₁, V₀, hr₁, hr₁_pi, hV₀_open, hp₀_V₀, hV₀_norm, hV₀_dist, 0, le_rfl,
      fun tᵢ h hh hsub hγV _ _ ↦ ?_⟩
    exfalso
    exact hKt_ne ⟨tᵢ, hsub ⟨le_rfl, by linarith⟩, hV₀_sub_KM (hγV tᵢ ⟨le_rfl, by linarith⟩)⟩

/-- **Local normal-neighborhood second-order accuracy of `GLERP`**: around any
$p_0 \in \mathrm{Gr}(r, m)$, for any $C^2$ curve $\gamma : [0, T] \to \mathrm{Gr}(r, m)$ there
exist an open normal-coordinate neighborhood $V_0$ of $p_0$ and a constant $C \ge 0$ (independent
of $h$, $t_i$, and $\tau$) such that whenever $[t_i, t_i + h] \subseteq [0, T]$ with
$\gamma([t_i, t_i + h]) \subseteq V_0$,
$d_{\mathrm{Gr}}(\gamma(t_i + \tau h), \mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau))
\le C h^2$ for all $\tau \in [0, 1]$. -/
theorem glerp_second_order_of_normalBall {r m : ℕ} (p₀ : Grassmannian r m)
    {γ : ℝ → Grassmannian r m} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 2 γ (Set.Icc 0 T)) :
    ∃ r₁ : ℝ, ∃ V₀ : Set (Grassmannian r m),
      0 < r₁ ∧ r₁ ≤ Real.pi / 2 ∧ IsOpen V₀ ∧ p₀ ∈ V₀ ∧
      (∀ x ∈ V₀, TauCeti.Manifold.IsNormalDomain (GrassmannModel r m) (Grassmannian r m)
        x (Metric.ball 0 r₁)) ∧
      (∀ x ∈ V₀, ∀ y ∈ V₀, dist x y < r₁) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ tᵢ h : ℝ, 0 < h → Set.Icc tᵢ (tᵢ + h) ⊆ Set.Icc 0 T →
        (∀ t ∈ Set.Icc tᵢ (tᵢ + h), γ t ∈ V₀) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ) ≤ C * h ^ 2 :=
  exists_chart_second_order_bound p₀ hT hγ

/-- **Uniform second-order accuracy of `GLERP`**: for any $T \ge 0$ and any $C^2$ curve
$\gamma : [0, T] \to \mathrm{Gr}(r, m)$, there exist $h_0 > 0$ and $C \ge 0$ (independent of $h$,
$t_i$, and $\tau$) such that for all $0 < h \le h_0$, all $[t_i, t_i + h] \subseteq [0, T]$, and
all $\tau \in [0, 1]$,
$d_{\mathrm{Gr}}(\gamma(t_i + \tau h), \mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau))
\le C h^2$. -/
theorem glerp_second_order {r m : ℕ} {γ : ℝ → Grassmannian r m} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 2 γ (Set.Icc 0 T)) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ tᵢ h : ℝ, 0 < h → h ≤ h₀ → Set.Icc tᵢ (tᵢ + h) ⊆ Set.Icc 0 T →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ) ≤ C * h ^ 2 := by
  have hchart : ∀ p₀ : Grassmannian r m, ∃ V₀ : Set (Grassmannian r m),
      IsOpen V₀ ∧ p₀ ∈ V₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ tᵢ h : ℝ, 0 < h → Set.Icc tᵢ (tᵢ + h) ⊆ Set.Icc 0 T →
          (∀ t ∈ Set.Icc tᵢ (tᵢ + h), γ t ∈ V₀) →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ) ≤ C * h ^ 2 := fun p₀ ↦ by
    obtain ⟨_, V₀, _, _, hV₀_open, hp₀_V₀, _, _, C, hC_nn, hC⟩ :=
      exists_chart_second_order_bound p₀ hT hγ
    exact ⟨V₀, hV₀_open, hp₀_V₀, C, hC_nn, hC⟩
  choose V₀ hV₀_open hp₀_V₀ C_p hC_nn hC_bound using hchart
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V₀ hV₀_open
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hp₀_V₀ x⟩
  have hcov_s : (Set.univ : Set (Grassmannian r m)) ⊆ ⋃ p : s, V₀ p.1 := by
    intro x hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (hs hx)
    obtain ⟨hp_s, hxp⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨⟨p, hp_s⟩, hxp⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun p : s ↦ hV₀_open p.1) hcov_s
  have huc : UniformContinuousOn γ (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ_pos
  let h₀ : ℝ := η / 2
  have hh₀_pos : 0 < h₀ := half_pos hη_pos
  let C : ℝ := ∑ p ∈ s, C_p p
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun p _ ↦ hC_nn p
  refine ⟨h₀, hh₀_pos, C, hC_nonneg, fun tᵢ h hh hh₀ hsub τ hτ ↦ ?_⟩
  obtain ⟨⟨p, hp_s⟩, hp_ball⟩ := hδ (γ tᵢ) (Set.mem_univ _)
  have hγV : ∀ t ∈ Set.Icc tᵢ (tᵢ + h), γ t ∈ V₀ p := fun t ht ↦ by
    apply hp_ball
    rw [Metric.mem_ball]
    refine hη t (hsub ht) tᵢ (hsub ⟨le_rfl, by linarith⟩) ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    dsimp only [h₀] at hh₀
    linarith [ht.2, hh₀, hh₀_pos]
  have hp_le : C_p p ≤ C := Finset.single_le_sum (fun q _ ↦ hC_nn q) hp_s
  exact (hC_bound p tᵢ h hh hsub hγV τ hτ).trans
    (mul_le_mul_of_nonneg_right hp_le (sq_nonneg h))

/-! ### 3. Leading Error Term and Projection-Matrix Error (Remarks 3.3–3.4) -/

/-- **Leading $C^3$ normal-coordinate error expansion of `GLERP`**:
for a $C^3$ curve $\gamma : [a, b] \to \mathrm{Gr}(r, m)$ and a fixed basepoint $t_i \in [a, b)$,
define $\xi(s) = \mathrm{Log}_{\mathcal{P}}(\gamma(t_i + s)) \in T_{\mathcal{P}}\mathrm{Gr}(r, m)$
with $\mathcal{P} = \gamma(t_i)$. Then there exist $h_0 > 0$, a fixed tangent vector
$V = \xi''(0) \in T_{\mathcal{P}}\mathrm{Gr}(r, m)$, and a constant $C \ge 0$ (independent of $h$
and $\tau$) such that for all $0 < h \le h_0$ and all $\tau \in [0, 1]$,
$\bigl\|\xi(\tau h) - \tau\,\xi(h) + \frac{1}{2}\tau(1 - \tau) h^2 V\bigr\| \le C h^3$. -/
theorem glerp_leading_error_expansion {r m : ℕ} {γ : ℝ → Grassmannian r m} {a b tᵢ : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 3 γ (Set.Icc a b))
    (htᵢ : tᵢ ∈ Set.Ico a b) :
    let P := γ tᵢ
    let ξ : ℝ → TangentSpace (GrassmannModel r m) P := fun s ↦ grassmannLog P (γ (tᵢ + s))
    ∃ h₀ > 0, tᵢ + h₀ ≤ b ∧ ∃ V : TangentSpace (GrassmannModel r m) P, ∃ C ≥ 0,
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖ξ (τ * h) - τ • ξ h + ((1 / 2 : ℝ) * τ * (1 - τ) * h ^ 2) • V‖ ≤ C * h ^ 3 := by
  intro P ξ
  let M := Grassmannian r m
  let I := GrassmannModel r m
  let E := GrassmannModelSpace r m
  let triv := trivializationAt E (TangentSpace I) P
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let e := triv.toPartialDiffeomorph I ∞
  obtain ⟨r₀, hr₀, W₀, hW₀, hnorm_W₀⟩ :=
    TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) P
  let r₁ := min r₀ (Real.pi / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁_pi : r₁ ≤ Real.pi / 2 := min_le_right _ _
  have hloc :=
    TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) P
  let Φ := hloc.localInverse
  let z₀ : TangentBundle I M := zeroSection E (TangentSpace I) P
  have hExp : (z₀.proj, TauCeti.Manifold.riemannianExp I M z₀.proj z₀.2) = (P, P) := by
    simp [z₀, zeroSection, TauCeti.Manifold.riemannianExp_zero]
  have hPP_src : (P, P) ∈ Φ.source := by
    rw [← hExp]; exact hloc.localInverse_mem_source
  have hΦ_PP : Φ (P, P) = z₀ := by
    rw [← hExp]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hΦ_contAt : ContinuousAt Φ (P, P) :=
    hloc.contMDiffOn_localInverse.continuousOn.continuousAt
      (hloc.localInverse_open_source.mem_nhds hPP_src)
  have hnorm_cont : Continuous fun z : TangentBundle I M ↦ ‖z.2‖ :=
    TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)
  have hev_norm : ∀ᶠ p : M × M in 𝓝 (P, P), ‖(Φ p).2‖ < r₁ := by
    have hcont : ContinuousAt (fun p : M × M ↦ ‖(Φ p).2‖) (P, P) :=
      hnorm_cont.continuousAt.comp hΦ_contAt
    have h0 : ‖(Φ (P, P)).2‖ < r₁ := by
      rw [hΦ_PP]
      change ‖(0 : TangentSpace I P)‖ < r₁
      simpa only [norm_zero] using hr₁
    exact hcont (isOpen_Iio.mem_nhds h0)
  have hev_all : {q : M | (P, q) ∈ Φ.source ∧ ‖(Φ (P, q)).2‖ < r₁} ∈ 𝓝 P := by
    have h1 : ∀ᶠ q : M in 𝓝 P, (P, q) ∈ Φ.source :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        (hloc.localInverse_open_source.mem_nhds hPP_src)
    have h2 : ∀ᶠ q : M in 𝓝 P, ‖(Φ (P, q)).2‖ < r₁ :=
      (continuousAt_const.prodMk continuousAt_id).eventually hev_norm
    exact h1.and h2
  have htriv_mem : P ∈ triv.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) P
  have hW_nhds : {q : M | (P, q) ∈ Φ.source ∧ ‖(Φ (P, q)).2‖ < r₁} ∩ W₀ ∈ 𝓝 P :=
    Filter.inter_mem hev_all hW₀
  obtain ⟨U, hU_sub, hU_open, hP_U⟩ := mem_nhds_iff.1 hW_nhds
  have hnorm_P : TauCeti.Manifold.IsNormalDomain I M P (Metric.ball 0 r₁) :=
    (hnorm_W₀ P (hU_sub hP_U).2).1.ball (Metric.ball_subset_ball (min_le_left _ _)) hr₁
  have hlog_eq : ∀ q ∈ U, grassmannLog P q =
      (triv.continuousLinearEquivAt ℝ P htriv_mem).symm (triv (Φ (P, q))).2 := fun q hq ↦ by
    have hmem := (hU_sub hq).1
    have hright := hloc.localInverse_right_inv hmem.1
    obtain ⟨w, hΦ_eq, hw_norm⟩ := totalSpace_snd_cast_eq_acc (Φ (P, q)) (congrArg Prod.fst hright)
    have hexp_w : TauCeti.Manifold.riemannianExp I M P w = q :=
      (congrArg (fun z : TangentBundle I M ↦
        TauCeti.Manifold.riemannianExp I M z.proj z.2) hΦ_eq).symm.trans (congrArg Prod.snd hright)
    have hw_lt : ‖w‖ < r₁ := hw_norm.symm ▸ hmem.2
    have hw_ball : w ∈ Metric.ball (0 : TangentSpace I P) r₁ := mem_ball_zero_iff.2 hw_lt
    have hw_rlog : TauCeti.Manifold.riemannianLog I M P (Metric.ball 0 r₁) q = w := by
      rw [← hexp_w]
      exact hnorm_P.riemannianLog_riemannianExp hw_ball
    have hq_mem : q ∈ TauCeti.Manifold.riemannianExp I M P '' Metric.ball 0 r₁ :=
      ⟨w, hw_ball, hexp_w⟩
    have hw_glog : grassmannLog P q = w := by
      rw [grassmannLog_eq_riemannianLog_of_norm_lt hq_mem (hw_rlog ▸ hw_lt.trans_le hr₁_pi),
        hw_rlog]
    rw [hw_glog, hΦ_eq]
    have hlin : (triv (TotalSpace.mk' E P w)).2 =
        triv.continuousLinearEquivAt ℝ P htriv_mem w := rfl
    rw [hlin, ContinuousLinearEquiv.symm_apply_apply]
  have hlog_smooth : ContMDiffOn I 𝓘(ℝ, TangentSpace I P) ∞ (grassmannLog P) U := by
    let L : TangentSpace I P ≃L[ℝ] E := triv.continuousLinearEquivAt ℝ P htriv_mem
    have hpair : ContMDiffOn I (I.prod I) ∞ (fun q : M ↦ (P, q)) U :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    have hPhi : ContMDiffOn I I.tangent ∞ (fun q : M ↦ Φ (P, q)) U :=
      hloc.contMDiffOn_localInverse.comp hpair fun q hq ↦ (hU_sub hq).1.1
    have hmaps : Set.MapsTo (fun q : M ↦ Φ (P, q)) U e.source := fun q hq ↦ by
      rw [Bundle.Trivialization.toPartialDiffeomorph_source, triv.source_eq, Set.mem_preimage]
      have hproj : (Φ (P, q)).proj = P :=
        congrArg Prod.fst (hloc.localInverse_right_inv (hU_sub hq).1.1)
      rw [hproj]
      exact htriv_mem
    have htriv_snd : ContMDiffOn I.tangent 𝓘(ℝ, E) ∞ (fun z : TangentBundle I M ↦ (triv z).2)
        e.source := by
      have h2 := contMDiff_snd.comp_contMDiffOn e.contMDiffOn
      exact h2.congr fun z _ ↦
        (congrArg Prod.snd
          (congrFun (Bundle.Trivialization.coe_toPartialDiffeomorph I ∞ triv) z)).symm
    have hLcomp : ContMDiffOn I 𝓘(ℝ, TangentSpace I P) ∞
        (fun q : M ↦ L.symm (triv (Φ (P, q))).2) U :=
      (L.symm : E →L[ℝ] TangentSpace I P).contMDiff.comp_contMDiffOn (htriv_snd.comp hPhi hmaps)
    exact hLcomp.congr fun q hq ↦ hlog_eq q hq
  have hca : ContinuousWithinAt γ (Set.Icc a b) tᵢ := hγ.continuousOn tᵢ ⟨htᵢ.1, htᵢ.2.le⟩
  have hev : γ ⁻¹' U ∈ 𝓝[Set.Icc a b] tᵢ := hca.preimage_mem_nhdsWithin (hU_open.mem_nhds hP_U)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  let h₀ : ℝ := min (δ / 2) (b - tᵢ)
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hδ_pos) (sub_pos.2 htᵢ.2)
  have hh₀_le : tᵢ + h₀ ≤ b := by linarith [min_le_right (δ / 2) (b - tᵢ)]
  let S₀ : Set ℝ := Set.Icc 0 h₀
  have hS₀_uniq : UniqueDiffOn ℝ S₀ := uniqueDiffOn_Icc hh₀_pos
  have hmap_Icc : Set.MapsTo (fun s : ℝ ↦ tᵢ + s) S₀ (Set.Icc a b) := fun s hs ↦
    ⟨by linarith [htᵢ.1, hs.1], by linarith [hs.2, min_le_right (δ / 2) (b - tᵢ)]⟩
  have hmap_U : Set.MapsTo (fun s : ℝ ↦ γ (tᵢ + s)) S₀ U := fun s hs ↦ by
    refine hδ_sub ⟨?_, hmap_Icc hs⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
    linarith [hs.2, min_le_left (δ / 2) (b - tᵢ)]
  have hγ_shift : ContMDiffOn 𝓘(ℝ) I 3 (fun s : ℝ ↦ γ (tᵢ + s)) S₀ :=
    hγ.comp (contMDiff_const.add contMDiff_id).contMDiffOn hmap_Icc
  have hξ_c3 : ContDiffOn ℝ 3 ξ S₀ := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (hlog_smooth.of_le (by simp)).comp hγ_shift hmap_U
  let ξ₁ : ℝ → TangentSpace I P := derivWithin ξ S₀
  let ξ₂ : ℝ → TangentSpace I P := derivWithin ξ₁ S₀
  let ξ₃ : ℝ → TangentSpace I P := derivWithin ξ₂ S₀
  have hξ₁_c2 : ContDiffOn ℝ 2 ξ₁ S₀ :=
    hξ_c3.derivWithin hS₀_uniq (show (2 : WithTop ℕ∞) + 1 ≤ 3 by norm_num)
  have hξ₂_c1 : ContDiffOn ℝ 1 ξ₂ S₀ :=
    hξ₁_c2.derivWithin hS₀_uniq (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hξ₃_c0 : ContDiffOn ℝ 0 ξ₃ S₀ := hξ₂_c1.derivWithin hS₀_uniq le_rfl
  have hS₀_ne : S₀.Nonempty := ⟨0, le_rfl, hh₀_pos.le⟩
  obtain ⟨s₀, _, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn hS₀_ne hξ₃_c0.continuousOn.norm
  let M₃ : ℝ := max ‖ξ₃ s₀‖ 0
  let C : ℝ := (1 / 3 : ℝ) * M₃
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num) (le_max_right _ _)
  refine ⟨h₀, hh₀_pos, hh₀_le, ξ₂ 0, C, hC_nn, fun h hh hh_le τ hτ ↦ ?_⟩
  have hIcc_sub : Set.Icc 0 h ⊆ S₀ := Set.Icc_subset_Icc_right hh_le
  have hIoo_sub : Set.Ioo 0 h ⊆ S₀ := Set.Ioo_subset_Icc_self.trans hIcc_sub
  have hξ_cont : ContinuousOn ξ (Set.Icc 0 h) := hξ_c3.continuousOn.mono hIcc_sub
  have hξ₁_cont : ContinuousOn ξ₁ (Set.Icc 0 h) := hξ₁_c2.continuousOn.mono hIcc_sub
  have hξ₂_cont : ContinuousOn ξ₂ (Set.Icc 0 h) := hξ₂_c1.continuousOn.mono hIcc_sub
  have hξ_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt ξ (ξ₁ s) s := fun s hs ↦
    ((hξ_c3.differentiableOn (by simp)) s (hIoo_sub hs)).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hIoo_sub)
  have hξ₁_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt ξ₁ (ξ₂ s) s := fun s hs ↦
    ((hξ₁_c2.differentiableOn (by simp)) s (hIoo_sub hs)).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hIoo_sub)
  have hξ₂_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt ξ₂ (ξ₃ s) s := fun s hs ↦
    ((hξ₂_c1.differentiableOn (by simp)) s (hIoo_sub hs)).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hIoo_sub)
  have hM₃_bnd : ∀ s ∈ Set.Ioo 0 h, ‖ξ₃ s‖ ≤ M₃ := fun s hs ↦
    (hs₀_max (hIoo_sub hs)).trans (le_max_left _ _)
  have hvec := norm_sub_line_interp_sub_quadratic_le hh hξ_cont hξ₁_cont hξ₂_cont
    hξ_deriv hξ₁_deriv hξ₂_deriv hM₃_bnd hτ
  have hξ0 : ξ 0 = 0 := by
    simp only [ξ, add_zero, P]
    exact grassmannLog_self (γ tᵢ)
  rw [hξ0, smul_zero, zero_add] at hvec
  exact hvec

/-- **Uniform second-order projection-matrix accuracy of `GLERP`**:
for any $T \ge 0$ and any $C^2$ curve $\gamma : [0, T] \to \mathrm{Gr}(r, m)$, there exist
$h_0 > 0$ and $C \ge 0$ such that the orthogonal projector $P = Y Y^T$ satisfies
$\|P_{\gamma(t_i + \tau h)} - P_{\mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau)}\|_F
\le C h^2$ uniformly for $0 < h \le h_0$, $[t_i, t_i + h] \subseteq [0, T]$, and
$\tau \in [0, 1]$. -/
theorem projMatrix_glerp_second_order {r m : ℕ} {γ : ℝ → Grassmannian r m} {T : ℝ} (hT : 0 ≤ T)
    (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 2 γ (Set.Icc 0 T)) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ tᵢ h : ℝ, 0 < h → h ≤ h₀ → Set.Icc tᵢ (tᵢ + h) ⊆ Set.Icc 0 T →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖projMatrix (γ (tᵢ + τ * h)) -
          projMatrix (glerp (γ tᵢ) (γ (tᵢ + h)) τ)‖ ≤ C * h ^ 2 := by
  obtain ⟨h₀, hh₀, C, hC, hbound⟩ := glerp_second_order hT hγ
  refine ⟨h₀, hh₀, Real.sqrt 2 * C, mul_nonneg (Real.sqrt_nonneg _) hC, ?_⟩
  intro tᵢ h hh hh₀_le hsub τ hτ
  have h1 := inv_sqrt_two_mul_frobenius_proj_sub_le_dist (γ (tᵢ + τ * h))
    (glerp (γ tᵢ) (γ (tᵢ + h)) τ)
  have h2 := hbound tᵢ h hh hh₀_le hsub τ hτ
  have hsq : 0 < Real.sqrt 2 := by positivity
  calc ‖projMatrix (γ (tᵢ + τ * h)) - projMatrix (glerp (γ tᵢ) (γ (tᵢ + h)) τ)‖
      = Real.sqrt 2 * ((1 / Real.sqrt 2 : ℝ) *
          ‖projMatrix (γ (tᵢ + τ * h)) - projMatrix (glerp (γ tᵢ) (γ (tᵢ + h)) τ)‖) := by
            field_simp [hsq.ne']
    _ ≤ Real.sqrt 2 * dist (γ (tᵢ + τ * h)) (glerp (γ tᵢ) (γ (tᵢ + h)) τ) :=
          mul_le_mul_of_nonneg_left h1 hsq.le
    _ ≤ Real.sqrt 2 * (C * h ^ 2) := mul_le_mul_of_nonneg_left h2 hsq.le
    _ = (Real.sqrt 2 * C) * h ^ 2 := by ring

/-- **Matrix-representative projection accuracy of `GLERP`**: for any orthonormal representatives
$Y$ of $\gamma(t_i + \tau h)$ and $\widehat{Y}$ of
$\mathrm{GLERP}(\gamma(t_i), \gamma(t_i + h); \tau)$, the Frobenius projector error
$\|Y Y^T - \widehat{Y} \widehat{Y}^T\|_F$ is uniformly $O(h^2)$. -/
theorem projMatrix_rep_glerp_second_order {r m : ℕ} {γ : ℝ → Grassmannian r m} {T : ℝ}
    (hT : 0 ≤ T) (hγ : ContMDiffOn 𝓘(ℝ) (GrassmannModel r m) 2 γ (Set.Icc 0 T)) :
    ∃ h₀ > 0, ∃ C ≥ 0, ∀ tᵢ h : ℝ, 0 < h → h ≤ h₀ → Set.Icc tᵢ (tᵢ + h) ⊆ Set.Icc 0 T →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ∀ (Y Y_hat : Matrix (Fin m) (Fin r) ℝ) (hY : Yᵀ * Y = 1) (hY_hat : Y_hatᵀ * Y_hat = 1),
          TauCeti.finiteGrassmannian.ofOrthonormalCols Y hY = γ (tᵢ + τ * h) →
          TauCeti.finiteGrassmannian.ofOrthonormalCols Y_hat hY_hat =
            glerp (γ tᵢ) (γ (tᵢ + h)) τ →
          ‖Y * Yᵀ - Y_hat * Y_hatᵀ‖ ≤ C * h ^ 2 := by
  obtain ⟨h₀, hh₀, C, hC, hbound⟩ := projMatrix_glerp_second_order hT hγ
  refine ⟨h₀, hh₀, C, hC, fun tᵢ h hh hh₀_le hsub τ hτ Y Y_hat hY hY_hat heq heq_hat ↦ ?_⟩
  rw [← projMatrix_ofOrthonormalCols Y hY, ← projMatrix_ofOrthonormalCols Y_hat hY_hat,
    heq, heq_hat]
  exact hbound tᵢ h hh hh₀_le hsub τ hτ

end Papers.arxiv_2606_16463
