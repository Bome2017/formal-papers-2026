module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2611_22213.Basic
public import Papers.arxiv_2611_22213.ContinuousLog

/-!
# Continuous Unitriangular Matrices on the Circle

This file formalizes Section 7 ("The circle") of Jürgen Leiterer,
*"On continuous unitriangular matrices on $\mathbb{R}^2$"* (`arXiv:2611.22213v1`),
lines 593–706 of `Sept2026.tex`.

## Main declarations

* `Complex.spherePuncturedHomeomorph`, `Complex.sphereDiffSingletonHomeomorph`:
  homeomorphisms between open intervals `(θ₀, θ₀ + 2π)` and punctured circles
  `Metric.sphere (0 : ℂ) t \ {p₀}`.
* `Complex.exists_homeomorph_isClosed_real_of_sphere`,
  `Complex.exists_continuousMap_exp_eq_of_isClosed_sphere`:
  embedding of proper closed subsets of a circle into `ℝ` and existence of continuous logarithms
  thereon.
* `Complex.exists_continuous_add_mul_eq_exp_sphere_of_ne_empty_ne_univ`,
  `Complex.exists_continuous_add_mul_ne_zero_sphere`:
  Bass stable rank 1 for `C(Metric.sphere (0 : ℂ) t, ℂ)`.
* `Complex.IsOpenCircleArc`, `Complex.isOpenCircleArc_def`,
  `Complex.exists_openCircleArc_partition_sphere_diff`,
  `Complex.set_radialProj_mem_arc_eq_annulusSector`:
  open $\mathbb{T}$-arcs, decomposition of the complement of a nonempty proper closed subset of
  $\mathbb{T}$ into pairwise disjoint open $\mathbb{T}$-arcs, and radial-projection bridge to
  `Complex.annulusSector`.
* `Complex.exists_continuous_add_mul_eq_exp_sphere`,
  `Complex.exists_continuous_add_mul_eq_exp_sphere_of_subset`:
  logarithmic extension `a + f * b = exp h` with `f = 0` on a proper closed set `Γ`.
* `Matrix.SpecialLinearGroup.sl2_factor_four_sphere_lower`,
  `Matrix.SpecialLinearGroup.sl2_factor_four_sphere_upper`,
  `Matrix.SpecialLinearGroup.vMin_sphere_eq_four`:
  4-factor alternating unitriangular decompositions on the circle and $V_{\min}(\mathbb{T}) = 4$.

## Source correspondence

Source file: `Sept2026.tex` (`arXiv:2611.22213v1`):

* Theorem `\label{27.9.2618}` (Statement):
  `Complex.exists_continuous_add_mul_eq_exp_sphere_of_ne_empty_ne_univ`, generalized by
  omitting the unnecessary `{z | p z = 0}.Nonempty` hypothesis.
* Theorem `\label{27.9.2618}`: `Complex.exists_continuous_add_mul_ne_zero_sphere`.
* Theorem `\label{21.10.26}` (i): `Matrix.SpecialLinearGroup.sl2_factor_four_sphere_lower`.
* Theorem `\label{21.10.26}` (ii): `Matrix.SpecialLinearGroup.sl2_factor_four_sphere_upper`.
* Equality $V_{\min}(\mathbb{T}) = 4$ (Section 7): `Matrix.SpecialLinearGroup.vMin_sphere_eq_four`.
* Definition `\label{20.7.26}`: `Complex.IsOpenCircleArc`.
* Remark `\label{20.7.26'}`: `Complex.exists_openCircleArc_partition_sphere_diff`.
* Theorem `\label{14.10.2613}`: `Complex.exists_continuous_add_mul_eq_exp_sphere`, generalized by
  omitting the redundant `{z | a z = 0} ∩ {z | b z = 0} = ∅` and unnecessary `Γ.Nonempty`
  hypotheses.

## Formalization Notes

None.
-/

public section

open Set Topology

namespace Complex

/-! ### Punctured circles and proper closed subsets -/

private lemma exp_ofReal_mul_I_mem_sphere {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    (t : ℂ) * exp ((θ : ℂ) * I) ∈ Metric.sphere (0 : ℂ) t := by
  rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg ht,
    norm_exp_ofReal_mul_I, mul_one]

private lemma exp_ofReal_mul_I_injOn_Ioo {θ₀ : ℝ} :
    Set.InjOn (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) (Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : θ₁ = θ₂ + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_mul,
      add_im, intCast_im, zero_add] at this
    simpa using this
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases Int.lt_or_gt_of_ne hk_ne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : θ₁ ≤ θ₂ - 2 * Real.pi := by nlinarith [Real.pi_pos]
      linarith [hθ₁.1, hθ₂.2]
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hgt
      have : θ₂ + 2 * Real.pi ≤ θ₁ := by nlinarith [Real.pi_pos]
      linarith [hθ₁.2, hθ₂.1]
  subst hk0
  simp at him
  linarith

private lemma mem_sphere_diff_singleton_iff_arg {t : ℝ} (ht : 0 < t) (θ₀ : ℝ) {z : ℂ} :
    z ∈ Metric.sphere (0 : ℂ) t \ {((t : ℂ) * exp ((θ₀ : ℂ) * I))} ↔
      z ∈ Metric.sphere (0 : ℂ) t ∧
        z * exp (-((θ₀ + Real.pi : ℝ) : ℂ) * I) ∈ slitPlane ∧
        θ₀ + Real.pi + arg (z * exp (-((θ₀ + Real.pi : ℝ) : ℂ) * I)) ∈
          Set.Ioo θ₀ (θ₀ + 2 * Real.pi) := by
  let α : ℝ := θ₀ + Real.pi
  constructor
  · rintro ⟨hzS, hz_ne⟩
    have hnorm : ‖z‖ = t := by simpa [Metric.mem_sphere, dist_zero_right] using hzS
    let w : ℂ := z * exp (-(α : ℂ) * I)
    have hw_norm : ‖w‖ = t := by
      rw [norm_mul, show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one, hnorm]
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, norm_zero] at hw_norm
      linarith
    have hw_slit : w ∈ slitPlane := by
      by_contra hnslit
      rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnslit
      obtain ⟨hre, him⟩ := hnslit
      have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
      have hre_abs : |w.re| = t := by
        calc
          |w.re| = ‖(w.re : ℂ)‖ := by rw [norm_real, Real.norm_eq_abs]
          _ = ‖w‖ := by rw [← hw_real]
          _ = t := hw_norm
      have hre_eq : w.re = -t := by
        rw [abs_of_nonpos hre] at hre_abs
        linarith
      have hw_eq : w = -(t : ℂ) := by rw [hw_real, hre_eq]; simp
      apply hz_ne
      change z = (t : ℂ) * exp ((θ₀ : ℂ) * I)
      calc
        z = w * exp ((α : ℂ) * I) := by
          simp only [w, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
        _ = (-(t : ℂ)) * exp ((α : ℂ) * I) := by rw [hw_eq]
        _ = (t : ℂ) * (exp (Real.pi * I) * exp ((α : ℂ) * I)) := by
          rw [exp_pi_mul_I]; ring
        _ = (t : ℂ) * exp (((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I) := by
          rw [← exp_add]
          congr 2
          simp only [α]
          push_cast
          ring
        _ = (t : ℂ) * exp ((θ₀ : ℂ) * I) := by
          congr 1
          rw [show ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I = (θ₀ : ℂ) * I + 2 * Real.pi * I by
            push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
    have harg_lt : arg w < Real.pi := by
      have h1 := (mem_slitPlane_iff_arg.mp hw_slit).1
      exact lt_of_le_of_ne (arg_le_pi w) h1
    have harg_gt : -Real.pi < arg w := neg_pi_lt_arg w
    refine ⟨hzS, hw_slit, ?_⟩
    change θ₀ + Real.pi + arg w ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hzS, hw_slit, _⟩
    refine ⟨hzS, ?_⟩
    intro hzeq
    rw [mem_singleton_iff] at hzeq
    have hneg : z * exp (-(α : ℂ) * I) = -(t : ℂ) := by
      rw [hzeq, mul_assoc, ← exp_add]
      have hexp : exp ((θ₀ : ℂ) * I + -(α : ℂ) * I) = -1 := by
        rw [show (θ₀ : ℂ) * I + -(α : ℂ) * I = -(Real.pi * I) by
          simp only [α]; push_cast; ring, exp_neg, exp_pi_mul_I]
        norm_num
      rw [hexp]
      ring
    have hnot : (-(t : ℂ)) ∉ slitPlane := by
      rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff]
      exact ⟨by simp [ht.le], by simp⟩
    exact hnot (hneg ▸ hw_slit)

/-- Homeomorphism between the open interval `(θ₀, θ₀ + 2π)` and the punctured circle
`Metric.sphere (0 : ℂ) t \ {(t : ℂ) * exp ((θ₀ : ℂ) * I)}` for `0 < t`. -/
noncomputable def spherePuncturedHomeomorph {t : ℝ} (ht : 0 < t) (θ₀ : ℝ) :
    Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ≃ₜ
      ↥(Metric.sphere (0 : ℂ) t \ {((t : ℂ) * exp ((θ₀ : ℂ) * I))}) :=
  let α : ℝ := θ₀ + Real.pi
  { toFun := fun ⟨θ, hθ⟩ ↦ ⟨(t : ℂ) * exp ((θ : ℂ) * I), by
      refine ⟨exp_ofReal_mul_I_mem_sphere ht.le θ, ?_⟩
      intro hmem
      rw [mem_singleton_iff] at hmem
      have heq : exp ((θ : ℂ) * I) = exp ((θ₀ : ℂ) * I) :=
        mul_left_cancel₀ (ofReal_ne_zero.mpr ht.ne') hmem
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
      have him : θ = θ₀ + k * (2 * Real.pi) := by
        have := congrArg Complex.im hk
        simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero,
          zero_mul, add_im, intCast_im, zero_add] at this
        simpa using this
      rcases le_or_gt k 0 with hk_le | hk_gt
      · have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk_le
        have : θ ≤ θ₀ := by nlinarith [Real.pi_pos]
        linarith [hθ.1]
      · have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk_gt
        have : θ₀ + 2 * Real.pi ≤ θ := by nlinarith [Real.pi_pos]
        linarith [hθ.2]⟩
    invFun := fun z ↦
      have hz := (mem_sphere_diff_singleton_iff_arg ht θ₀).mp z.2
      ⟨α + arg (z.1 * exp (-(α : ℂ) * I)), hz.2.2⟩
    left_inv := fun ⟨θ, hθ⟩ ↦ by
      ext1
      dsimp
      have hα₁ : -Real.pi < θ - α := by dsimp [α]; linarith [hθ.1]
      have hα₂ : θ - α < Real.pi := by dsimp [α]; linarith [hθ.2]
      have hrot : ((t : ℂ) * exp ((θ : ℂ) * I)) * exp (-(α : ℂ) * I) =
          (t : ℂ) * exp ((θ - α : ℝ) * I) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        push_cast
        ring
      rw [hrot, arg_real_mul _ ht, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hα₁, by linarith⟩]
      ring
    right_inv := fun ⟨z, hz⟩ ↦ by
      ext1
      dsimp
      have hzS : ‖z‖ = t := by
        simpa [Metric.mem_sphere, dist_zero_right] using hz.1
      have hnorm : ‖z * exp (-(α : ℂ) * I)‖ = t := by
        rw [norm_mul, show -(α : ℂ) * I = ((-α : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, mul_one, hzS]
      have hrepr := norm_mul_exp_arg_mul_I (z * exp (-(α : ℂ) * I))
      rw [hnorm] at hrepr
      calc
        (t : ℂ) * exp (((α + arg (z * exp (-(α : ℂ) * I)) : ℝ) : ℂ) * I)
          = ((t : ℂ) * exp (arg (z * exp (-(α : ℂ) * I)) * I)) * exp ((α : ℂ) * I) := by
            rw [mul_assoc, ← exp_add]
            congr 2
            push_cast
            ring
        _ = (z * exp (-(α : ℂ) * I)) * exp ((α : ℂ) * I) := by rw [hrepr]
        _ = z := by rw [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro z
      have hslit : z.1 * exp (-(α : ℂ) * I) ∈ slitPlane :=
        ((mem_sphere_diff_singleton_iff_arg ht θ₀).mp z.2).2.1
      have hrot_cont : ContinuousAt
          (fun w : ↥(Metric.sphere (0 : ℂ) t \ {((t : ℂ) * exp ((θ₀ : ℂ) * I))}) ↦
            (w : ℂ) * exp (-(α : ℂ) * I)) z :=
        continuous_subtype_val.continuousAt.mul continuousAt_const
      exact ContinuousAt.comp
        (f := fun w : ↥(Metric.sphere (0 : ℂ) t \ {((t : ℂ) * exp ((θ₀ : ℂ) * I))}) ↦
          (w : ℂ) * exp (-(α : ℂ) * I))
        (continuousAt_arg hslit) hrot_cont }

@[simp, grind =]
theorem spherePuncturedHomeomorph_apply {t : ℝ} (ht : 0 < t) (θ₀ : ℝ)
    (θ : Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) :
    ((spherePuncturedHomeomorph ht θ₀ θ :
      ↥(Metric.sphere (0 : ℂ) t \ {((t : ℂ) * exp ((θ₀ : ℂ) * I))})) : ℂ) =
      (t : ℂ) * exp ((θ.1 : ℂ) * I) := by
  simp [spherePuncturedHomeomorph]

@[simp, grind =]
theorem spherePuncturedHomeomorph_symm_apply {t : ℝ} (ht : 0 < t) (θ₀ : ℝ)
    (z : ↥(Metric.sphere (0 : ℂ) t \ {((t : ℂ) * exp ((θ₀ : ℂ) * I))})) :
    (((spherePuncturedHomeomorph ht θ₀).symm z : Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) : ℝ) =
      θ₀ + Real.pi + arg ((z : ℂ) * exp (-((θ₀ + Real.pi : ℝ) : ℂ) * I)) := by
  simp [spherePuncturedHomeomorph]

/-- Homeomorphism between `(arg p₀, arg p₀ + 2π)` and `Metric.sphere (0 : ℂ) t \ {p₀}` for
any point `p₀` on the circle `Metric.sphere (0 : ℂ) t` (`0 < t`). -/
noncomputable def sphereDiffSingletonHomeomorph {t : ℝ} (ht : 0 < t) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.sphere (0 : ℂ) t) :
    Set.Ioo (arg p₀) (arg p₀ + 2 * Real.pi) ≃ₜ ↥(Metric.sphere (0 : ℂ) t \ {p₀}) :=
  have hp₀_eq : (t : ℂ) * exp ((arg p₀ : ℂ) * I) = p₀ := by
    have hnorm : ‖p₀‖ = t := by simpa [Metric.mem_sphere, dist_zero_right] using hp₀
    simpa [hnorm] using norm_mul_exp_arg_mul_I p₀
  (spherePuncturedHomeomorph ht (arg p₀)).trans
    (Homeomorph.setCongr (by rw [hp₀_eq]))

@[simp, grind =]
theorem sphereDiffSingletonHomeomorph_apply {t : ℝ} (ht : 0 < t) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.sphere (0 : ℂ) t) (θ : Set.Ioo (arg p₀) (arg p₀ + 2 * Real.pi)) :
    ((sphereDiffSingletonHomeomorph ht hp₀ θ : ↥(Metric.sphere (0 : ℂ) t \ {p₀})) : ℂ) =
      (t : ℂ) * exp ((θ.1 : ℂ) * I) := by
  simp [sphereDiffSingletonHomeomorph, Homeomorph.setCongr]

@[simp, grind =]
theorem sphereDiffSingletonHomeomorph_symm_apply {t : ℝ} (ht : 0 < t) {p₀ : ℂ}
    (hp₀ : p₀ ∈ Metric.sphere (0 : ℂ) t) (z : ↥(Metric.sphere (0 : ℂ) t \ {p₀})) :
    (((sphereDiffSingletonHomeomorph ht hp₀).symm z :
      Set.Ioo (arg p₀) (arg p₀ + 2 * Real.pi)) : ℝ) =
      arg p₀ + Real.pi + arg ((z : ℂ) * exp (-((arg p₀ + Real.pi : ℝ) : ℂ) * I)) := by
  simp [sphereDiffSingletonHomeomorph, Homeomorph.setCongr]

/-- Every proper closed subset `Γ` of the circle `Metric.sphere (0 : ℂ) t` (`0 < t`) is
homeomorphic to a compact (and hence closed) subset of `ℝ`. -/
theorem exists_homeomorph_isClosed_real_of_sphere {t : ℝ} (ht : 0 < t)
    {Γ : Set (Metric.sphere (0 : ℂ) t)} (hΓ : IsClosed Γ) (hΓ_ne : Γ ≠ Set.univ) :
    ∃ K : Set ℝ, IsClosed K ∧ IsCompact K ∧ Nonempty (Γ ≃ₜ K) := by
  have hnot : ∃ q₀ : Metric.sphere (0 : ℂ) t, q₀ ∉ Γ := by
    by_contra! hall
    exact hΓ_ne (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨q₀, hq₀⟩ := hnot
  let γ := sphereDiffSingletonHomeomorph ht q₀.2
  let φ : Γ → ℝ := fun z ↦
    (γ.symm ⟨z.1.1, z.1.2, by
      intro hmem
      rw [mem_singleton_iff] at hmem
      exact hq₀ (Subtype.ext hmem ▸ z.2)⟩ : ℝ)
  have hφ_cont : Continuous φ := by
    refine continuous_subtype_val.comp (γ.symm.continuous.comp ?_)
    refine Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ heq
    have heq' := Subtype.ext heq
    have hinj := γ.symm.injective heq'
    exact Subtype.ext (Subtype.ext
      (congrArg (fun x : ↥(Metric.sphere (0 : ℂ) t \ {(q₀ : ℂ)}) ↦ (x : ℂ)) hinj))
  have hS_comp : CompactSpace (Metric.sphere (0 : ℂ) t) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 t)
  have hΓ_comp : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ.isCompact
  let K : Set ℝ := Set.range φ
  have hK_comp : IsCompact K := isCompact_range hφ_cont
  have hK_closed : IsClosed K := hK_comp.isClosed
  let e : Γ ≃ K := Equiv.ofInjective φ hφ_inj
  have he_cont : Continuous e := Continuous.subtype_mk hφ_cont _
  exact ⟨K, hK_closed, hK_comp, ⟨he_cont.homeoOfEquivCompactToT2⟩⟩

/-- Every nonvanishing continuous function on a proper closed subset `Γ` of the circle
`Metric.sphere (0 : ℂ) t` (`0 < t`) admits a continuous logarithm on `Γ`. -/
theorem exists_continuousMap_exp_eq_of_isClosed_sphere {t : ℝ} (ht : 0 < t)
    {Γ : Set (Metric.sphere (0 : ℂ) t)} (hΓ : IsClosed Γ) (hΓ_ne : Γ ≠ Set.univ)
    (u : C(Γ, ℂ)) (hu₀ : ∀ z : Γ, u z ≠ 0) :
    ∃ g : C(Γ, ℂ), ∀ z : Γ, u z = exp (g z) := by
  obtain ⟨K, hK_closed, _, ⟨ψ⟩⟩ := exists_homeomorph_isClosed_real_of_sphere ht hΓ hΓ_ne
  let uK : C(K, ℂ) := u.comp (ψ.symm : C(K, Γ))
  have huK₀ : ∀ x : K, uK x ≠ 0 := fun x ↦ hu₀ (ψ.symm x)
  obtain ⟨gK, hgK⟩ := exists_continuousMap_exp_eq_of_isClosed_real hK_closed uK huK₀
  refine ⟨gK.comp (ψ : C(Γ, K)), fun z ↦ ?_⟩
  simpa [uK] using hgK (ψ z)

/-! ### Bass stable rank 1 and logarithmic extension on the circle -/

/-- Statement inside the proof of Theorem `\label{27.9.2618}`: on `Metric.sphere (0 : ℂ) t`
(`0 < t`), if `p, q` have disjoint zero sets and `{z | p z = 0}` is a proper subset, then
`q + f * p = exp h` for continuous `f, h` with `f = 0` on `{z | p z = 0}`. This generalizes
the source statement by omitting the unnecessary `{z | p z = 0}.Nonempty` hypothesis. -/
theorem exists_continuous_add_mul_eq_exp_sphere_of_ne_empty_ne_univ {t : ℝ} (ht : 0 < t)
    (p q : C(Metric.sphere (0 : ℂ) t, ℂ))
    (hpq : {z | p z = 0} ∩ {z | q z = 0} = ∅)
    (hp_univ : {z | p z = 0} ≠ Set.univ) :
    ∃ f h : C(Metric.sphere (0 : ℂ) t, ℂ),
      (∀ z, q z + f z * p z = exp (h z)) ∧ (∀ z, p z = 0 → f z = 0) := by
  let Γ : Set (Metric.sphere (0 : ℂ) t) := {z | p z = 0}
  have hΓ_closed : IsClosed Γ := isClosed_eq p.continuous continuous_const
  let qΓ : C(Γ, ℂ) := q.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hqΓ₀ : ∀ z : Γ, qΓ z ≠ 0 := by
    intro ⟨z, hz⟩ hqz
    have hmem : z ∈ {z | p z = 0} ∩ {z | q z = 0} := ⟨hz, hqz⟩
    rw [hpq] at hmem
    exact hmem
  obtain ⟨u, hu⟩ := exists_continuousMap_exp_eq_of_isClosed_sphere ht hΓ_closed hp_univ qΓ hqΓ₀
  obtain ⟨h, f, _, hf0, heq⟩ :=
    exists_continuous_add_mul_eq_exp_of_isClosed p q hΓ_closed (le_refl Γ) u
      (fun z ↦ by simpa [qΓ] using hu z)
  exact ⟨f, h, heq, fun z hz ↦ hf0 z hz⟩

/-- Theorem `\label{27.9.2618}`: on the circle `Metric.sphere (0 : ℂ) t` (`0 < t`), if
continuous functions `p, q` have disjoint zero sets, then there exists a continuous `f` such that
`q z + f z * p z ≠ 0` everywhere. -/
theorem exists_continuous_add_mul_ne_zero_sphere {t : ℝ} (ht : 0 < t)
    (p q : C(Metric.sphere (0 : ℂ) t, ℂ))
    (hpq : {z | p z = 0} ∩ {z | q z = 0} = ∅) :
    ∃ f : C(Metric.sphere (0 : ℂ) t, ℂ), ∀ z, q z + f z * p z ≠ 0 := by
  by_cases hp_empty : {z | p z = 0} = ∅
  · have hp_ne : ∀ z, p z ≠ 0 := fun z hz ↦ by
      have : z ∈ ({z | p z = 0} : Set _) := hz
      rw [hp_empty] at this
      exact this
    let f : C(Metric.sphere (0 : ℂ) t, ℂ) :=
      ⟨fun z ↦ (1 - q z) / p z, (continuous_const.sub q.continuous).div p.continuous hp_ne⟩
    refine ⟨f, fun z ↦ ?_⟩
    simp [f, div_mul_cancel₀ _ (hp_ne z)]
  · by_cases hp_univ : {z | p z = 0} = Set.univ
    · refine ⟨0, fun z hqz ↦ ?_⟩
      simp only [ContinuousMap.zero_apply, zero_mul, add_zero] at hqz
      have hpz : z ∈ {z | p z = 0} := hp_univ ▸ Set.mem_univ z
      have hmem : z ∈ {z | p z = 0} ∩ {z | q z = 0} := ⟨hpz, hqz⟩
      rw [hpq] at hmem
      exact hmem
    · obtain ⟨f, h, heq, _⟩ :=
        exists_continuous_add_mul_eq_exp_sphere_of_ne_empty_ne_univ ht p q hpq hp_univ
      refine ⟨f, fun z ↦ ?_⟩
      rw [heq z]
      exact exp_ne_zero (h z)

/-- Theorem `\label{14.10.2613}`: on `Metric.sphere (0 : ℂ) t` (`0 < t`), given continuous
`a, b` and a proper closed subset `Γ` containing `{z | b z = 0}` on which `a` never vanishes,
there exist continuous `f, h` with `a z + f z * b z = exp (h z)` everywhere and `f z = 0` on
`Γ`. This generalizes the source statement by omitting the redundant `{a = 0} ∩ {b = 0} = ∅`
and unnecessary `Γ.Nonempty` hypotheses. -/
theorem exists_continuous_add_mul_eq_exp_sphere {t : ℝ} (ht : 0 < t)
    (a b : C(Metric.sphere (0 : ℂ) t, ℂ))
    {Γ : Set (Metric.sphere (0 : ℂ) t)} (hΓ : IsClosed Γ)
    (hΓ_univ : Γ ≠ Set.univ) (hb₀ : {z | b z = 0} ⊆ Γ) (ha : ∀ z ∈ Γ, a z ≠ 0) :
    ∃ f h : C(Metric.sphere (0 : ℂ) t, ℂ),
      (∀ z, a z + f z * b z = exp (h z)) ∧ (∀ z ∈ Γ, f z = 0) := by
  let aΓ : C(Γ, ℂ) := a.comp ⟨Subtype.val, continuous_subtype_val⟩
  have haΓ₀ : ∀ z : Γ, aΓ z ≠ 0 := fun ⟨z, hz⟩ ↦ ha z hz
  obtain ⟨u, hu⟩ := exists_continuousMap_exp_eq_of_isClosed_sphere ht hΓ hΓ_univ aΓ haΓ₀
  obtain ⟨h, f, _, hf0, heq⟩ :=
    exists_continuous_add_mul_eq_exp_of_isClosed b a hΓ hb₀ u
      (fun z ↦ by simpa [aΓ] using hu z)
  exact ⟨f, h, heq, hf0⟩

/-- Subset-of-`ℂ` variant of Theorem `\label{14.10.2613}` for `Γ ⊆ Metric.sphere (0 : ℂ) t`,
generalized by omitting the redundant `{a = 0} ∩ {b = 0} = ∅` and unnecessary `Γ.Nonempty`
hypotheses. -/
theorem exists_continuous_add_mul_eq_exp_sphere_of_subset {t : ℝ} (ht : 0 < t)
    (a b : C(Metric.sphere (0 : ℂ) t, ℂ))
    {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.sphere (0 : ℂ) t) (hΓ_closed : IsClosed Γ)
    (hΓ_proper : Γ ≠ Metric.sphere (0 : ℂ) t)
    (hb₀ : ∀ z : Metric.sphere (0 : ℂ) t, b z = 0 → (z : ℂ) ∈ Γ)
    (ha : ∀ z : Metric.sphere (0 : ℂ) t, (z : ℂ) ∈ Γ → a z ≠ 0) :
    ∃ f h : C(Metric.sphere (0 : ℂ) t, ℂ),
      (∀ z, a z + f z * b z = exp (h z)) ∧
        (∀ z : Metric.sphere (0 : ℂ) t, (z : ℂ) ∈ Γ → f z = 0) := by
  let ΓS : Set (Metric.sphere (0 : ℂ) t) := Subtype.val ⁻¹' Γ
  have hΓS_closed : IsClosed ΓS := hΓ_closed.preimage continuous_subtype_val
  have hΓS_univ : ΓS ≠ Set.univ := by
    intro huniv
    apply hΓ_proper
    refine Set.Subset.antisymm hΓ_sub fun z hz ↦ ?_
    have : (⟨z, hz⟩ : Metric.sphere (0 : ℂ) t) ∈ ΓS := huniv ▸ Set.mem_univ _
    exact this
  exact exists_continuous_add_mul_eq_exp_sphere ht a b hΓS_closed hΓS_univ
    (fun z hz ↦ hb₀ z hz) (fun z hz ↦ ha z hz)

/-! ### Open circle arcs and complement decomposition -/

/-- Definition `\label{20.7.26}`: an open $\mathbb{T}$-arc on the circle of radius `t` is a set
of the form `{(t : ℂ) * exp ((θ : ℂ) * I) | θ ∈ Set.Ioo θ₁ θ₂}` with `θ₁ < θ₂` and
`θ₂ - θ₁ ≤ 2 * π`. -/
def IsOpenCircleArc (t : ℝ) (Λ : Set ℂ) : Prop :=
  ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ - θ₁ ≤ 2 * Real.pi ∧
    Λ = {z : ℂ | ∃ θ ∈ Set.Ioo θ₁ θ₂, z = (t : ℂ) * exp ((θ : ℂ) * I)}

theorem isOpenCircleArc_def (t : ℝ) (Λ : Set ℂ) :
    IsOpenCircleArc t Λ ↔
      ∃ θ₁ θ₂ : ℝ, θ₁ < θ₂ ∧ θ₂ - θ₁ ≤ 2 * Real.pi ∧
        Λ = {z : ℂ | ∃ θ ∈ Set.Ioo θ₁ θ₂, z = (t : ℂ) * exp ((θ : ℂ) * I)} :=
  Iff.rfl

theorem isOpenCircleArc_nonempty {t : ℝ} {Λ : Set ℂ} (hΛ : IsOpenCircleArc t Λ) :
    Λ.Nonempty := by
  obtain ⟨θ₁, θ₂, hlt, _, rfl⟩ := hΛ
  exact ⟨(t : ℂ) * exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * I), (θ₁ + θ₂) / 2, ⟨by linarith, by linarith⟩,
    rfl⟩

theorem subset_sphere_of_isOpenCircleArc {t : ℝ} (ht : 0 ≤ t) {Λ : Set ℂ}
    (hΛ : IsOpenCircleArc t Λ) : Λ ⊆ Metric.sphere (0 : ℂ) t := by
  obtain ⟨θ₁, θ₂, _, _, rfl⟩ := hΛ
  rintro z ⟨θ, _, rfl⟩
  exact exp_ofReal_mul_I_mem_sphere ht θ

/-- Remark `\label{20.7.26'}`: the complement `Metric.sphere (0 : ℂ) t \ Γ` of any nonempty
proper closed subset `Γ ⊆ Metric.sphere (0 : ℂ) t` (`0 < t`) is a union of pairwise disjoint open
$\mathbb{T}$-arcs. -/
theorem exists_openCircleArc_partition_sphere_diff {t : ℝ} (ht : 0 < t)
    {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.sphere (0 : ℂ) t) (hΓ_closed : IsClosed Γ)
    (hΓ_ne : Γ.Nonempty) (hΓ_proper : Γ ≠ Metric.sphere (0 : ℂ) t) :
    ∃ (ι : Type) (θ₁ θ₂ : ι → ℝ),
      Nonempty ι ∧
      (∀ μ : ι, θ₁ μ < θ₂ μ ∧ θ₂ μ - θ₁ μ ≤ 2 * Real.pi) ∧
      (∀ μ : ι, IsOpenCircleArc t
        {z : ℂ | ∃ θ ∈ Set.Ioo (θ₁ μ) (θ₂ μ), z = (t : ℂ) * exp ((θ : ℂ) * I)}) ∧
      Pairwise (fun μ ν ↦
        Disjoint
          {z : ℂ | ∃ θ ∈ Set.Ioo (θ₁ μ) (θ₂ μ), z = (t : ℂ) * exp ((θ : ℂ) * I)}
          {z : ℂ | ∃ θ ∈ Set.Ioo (θ₁ ν) (θ₂ ν), z = (t : ℂ) * exp ((θ : ℂ) * I)}) ∧
      Metric.sphere (0 : ℂ) t \ Γ =
        ⋃ μ : ι, {z : ℂ | ∃ θ ∈ Set.Ioo (θ₁ μ) (θ₂ μ), z = (t : ℂ) * exp ((θ : ℂ) * I)} := by
  obtain ⟨p₀, hp₀_Γ⟩ := hΓ_ne
  have hp₀_S : p₀ ∈ Metric.sphere (0 : ℂ) t := hΓ_sub hp₀_Γ
  let θ₀ : ℝ := arg p₀
  have hp₀_eq : (t : ℂ) * exp ((θ₀ : ℂ) * I) = p₀ := by
    have hnorm : ‖p₀‖ = t := by simpa [Metric.mem_sphere, dist_zero_right] using hp₀_S
    simpa [θ₀, hnorm] using norm_mul_exp_arg_mul_I p₀
  let φ : ℝ → ℂ := fun θ ↦ (t : ℂ) * exp ((θ : ℂ) * I)
  have hφ_cont : Continuous φ := by fun_prop
  let U : Set ℝ := Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ∩ φ ⁻¹' Γᶜ
  have hU_open : IsOpen U := isOpen_Ioo.inter (hΓ_closed.isOpen_compl.preimage hφ_cont)
  let ι : Type := {C : Set ℝ // ∃ θ ∈ U, C = connectedComponentIn U θ}
  let θ₁ : ι → ℝ := fun μ ↦ sInf μ.1
  let θ₂ : ι → ℝ := fun μ ↦ sSup μ.1
  have hcomp_eq : ∀ μ : ι,
      μ.1 = Set.Ioo (θ₁ μ) (θ₂ μ) ∧ θ₁ μ < θ₂ μ ∧ θ₂ μ - θ₁ μ ≤ 2 * Real.pi := by
    intro μ
    obtain ⟨θ, hθU, hC⟩ := μ.2
    have hC_sub : μ.1 ⊆ U := hC ▸ connectedComponentIn_subset U θ
    have hC_sub_Ioo : μ.1 ⊆ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) := hC_sub.trans Set.inter_subset_left
    have hC_ne : μ.1.Nonempty := ⟨θ, hC ▸ mem_connectedComponentIn hθU⟩
    have hC_bddB : BddBelow μ.1 := ⟨θ₀, fun x hx ↦ (hC_sub_Ioo hx).1.le⟩
    have hC_bddA : BddAbove μ.1 := ⟨θ₀ + 2 * Real.pi, fun x hx ↦ (hC_sub_Ioo hx).2.le⟩
    have hC_open : IsOpen μ.1 := hC ▸ hU_open.connectedComponentIn
    have hC_ord : μ.1.OrdConnected :=
      (hC ▸ isPreconnected_connectedComponentIn (x := θ) (F := U)).ordConnected
    have hC_eq : μ.1 = Set.Ioo (θ₁ μ) (θ₂ μ) := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hC_open x hx
        have hx_lo : x - ε / 2 ∈ μ.1 := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith)
        have hx_hi : x + ε / 2 ∈ μ.1 := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hC_bddB hx_lo) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hC_bddA hx_hi)⟩
      · intro y hy
        obtain ⟨a, ha_mem, ha_lt⟩ := (csInf_lt_iff hC_bddB hC_ne).mp hy.1
        obtain ⟨b, hb_mem, hb_lt⟩ := (lt_csSup_iff hC_bddA hC_ne).mp hy.2
        exact hC_ord.out ha_mem hb_mem ⟨ha_lt.le, hb_lt.le⟩
    have hlt : θ₁ μ < θ₂ μ := by
      obtain ⟨x, hx⟩ := hC_ne
      have hx' : x ∈ Set.Ioo (θ₁ μ) (θ₂ μ) := hC_eq ▸ hx
      exact hx'.1.trans hx'.2
    have hle : θ₂ μ - θ₁ μ ≤ 2 * Real.pi := by
      have h1 : θ₀ ≤ θ₁ μ := le_csInf hC_ne fun x hx ↦ (hC_sub_Ioo hx).1.le
      have h2 : θ₂ μ ≤ θ₀ + 2 * Real.pi := csSup_le hC_ne fun x hx ↦ (hC_sub_Ioo hx).2.le
      linarith
    exact ⟨hC_eq, hlt, hle⟩
  let γ := sphereDiffSingletonHomeomorph ht hp₀_S
  have hι_ne : Nonempty ι := by
    obtain ⟨q, hqS, hqΓ⟩ :=
      Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hΓ_sub, hΓ_proper⟩)
    have hq_ne : q ≠ p₀ := fun h ↦ hqΓ (h ▸ hp₀_Γ)
    let α := (γ.symm ⟨q, hqS, hq_ne⟩ : ℝ)
    have hα_Ioo : α ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) := (γ.symm ⟨q, hqS, hq_ne⟩).2
    have hφα : φ α = q := by
      have hval := congrArg Subtype.val (γ.apply_symm_apply ⟨q, hqS, hq_ne⟩)
      simpa only [γ, sphereDiffSingletonHomeomorph_apply] using hval
    have hαU : α ∈ U := ⟨hα_Ioo, by simpa [hφα] using hqΓ⟩
    exact ⟨⟨connectedComponentIn U α, α, hαU, rfl⟩⟩
  refine ⟨ι, θ₁, θ₂, hι_ne, fun μ ↦ (hcomp_eq μ).2, fun μ ↦ ?_, fun μ ν hne ↦ ?_, ?_⟩
  · exact ⟨θ₁ μ, θ₂ μ, (hcomp_eq μ).2.1, (hcomp_eq μ).2.2, rfl⟩
  · dsimp only
    rw [Set.disjoint_left]
    rintro z ⟨α, hα, rfl⟩ ⟨β, hβ, heq⟩
    have hα_C : α ∈ μ.1 := (hcomp_eq μ).1.symm ▸ hα
    have hβ_C : β ∈ ν.1 := (hcomp_eq ν).1.symm ▸ hβ
    obtain ⟨a, haU, hμ⟩ := μ.2
    obtain ⟨b, hbU, hν⟩ := ν.2
    have hα_Ioo : α ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) :=
      ((hμ ▸ connectedComponentIn_subset U a) hα_C).1
    have hβ_Ioo : β ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) :=
      ((hν ▸ connectedComponentIn_subset U b) hβ_C).1
    have hαβ : α = β :=
      exp_ofReal_mul_I_injOn_Ioo hα_Ioo hβ_Ioo (mul_left_cancel₀ (ofReal_ne_zero.mpr ht.ne') heq)
    subst hαβ
    have hcomp_eq_α : connectedComponentIn U a = connectedComponentIn U α :=
      connectedComponentIn_eq (hμ ▸ hα_C)
    have hcomp_eq_β : connectedComponentIn U b = connectedComponentIn U α :=
      connectedComponentIn_eq (hν ▸ hβ_C)
    exact hne (Subtype.ext (hμ.trans (hcomp_eq_α.trans (hcomp_eq_β.symm.trans hν.symm))))
  · ext z
    simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzS, hzΓ⟩
      have hz_ne : z ≠ p₀ := fun h ↦ hzΓ (h ▸ hp₀_Γ)
      let α := (γ.symm ⟨z, hzS, hz_ne⟩ : ℝ)
      have hα_Ioo : α ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) := (γ.symm ⟨z, hzS, hz_ne⟩).2
      have hφα : φ α = z := by
        have hval := congrArg Subtype.val (γ.apply_symm_apply ⟨z, hzS, hz_ne⟩)
        simpa only [γ, sphereDiffSingletonHomeomorph_apply] using hval
      have hαU : α ∈ U := ⟨hα_Ioo, by simpa [hφα] using hzΓ⟩
      let μ : ι := ⟨connectedComponentIn U α, α, hαU, rfl⟩
      refine ⟨μ, α, ?_, hφα.symm⟩
      rw [← (hcomp_eq μ).1]
      exact mem_connectedComponentIn hαU
    · rintro ⟨μ, α, hα, rfl⟩
      have hα_C : α ∈ μ.1 := (hcomp_eq μ).1.symm ▸ hα
      obtain ⟨a, _, hμ⟩ := μ.2
      have hαU : α ∈ U := (hμ ▸ connectedComponentIn_subset U a) hα_C
      exact ⟨exp_ofReal_mul_I_mem_sphere ht.le α, hαU.2⟩

/-- Radial projection of an annulus onto an open circle arc equals the corresponding
`Complex.annulusSector`. -/
theorem set_radialProj_mem_arc_eq_annulusSector {t r₁ r₂ θ₁ θ₂ : ℝ} (ht : 0 < t)
    (hr₁ : 0 < r₁) :
    {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂ ∧
      ((t : ℂ) * (z / (‖z‖ : ℂ))) ∈
        {w : ℂ | ∃ θ ∈ Set.Ioo θ₁ θ₂, w = (t : ℂ) * exp ((θ : ℂ) * I)}} =
      annulusSector r₁ r₂ θ₁ θ₂ := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_annulusSector]
  refine and_congr_right fun hr₁z ↦ and_congr_right fun _ ↦ ?_
  have hz_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hr₁.trans hr₁z).ne'
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    have hdiv : z / (‖z‖ : ℂ) = exp ((θ : ℂ) * I) := mul_left_cancel₀ ht_ne heq
    exact (div_eq_iff hz_ne).mp hdiv |>.trans (mul_comm _ _)
  · intro hz
    nth_rw 1 [hz]
    rw [mul_div_cancel_left₀ _ hz_ne]

end Complex

namespace Matrix.SpecialLinearGroup

open scoped MatrixGroups

/-! ### Four-factor unitriangular decompositions and $V_{\min}(\mathbb{T}) = 4$ -/

/-- Theorem `\label{21.10.26}` (i): every continuous map `A : C(Metric.sphere (0 : ℂ) t, SL(2, ℂ))`
(`0 < t`) factors as `L(f₁) U(f₂) L(f₃) U(f₄)`. -/
theorem sl2_factor_four_sphere_lower {t : ℝ} (ht : 0 < t)
    (A : C(Metric.sphere (0 : ℂ) t, SL(2, ℂ))) :
    ∃ f₁ f₂ f₃ f₄ : C(Metric.sphere (0 : ℂ) t, ℂ),
      A = sl2LowerMap f₁ * sl2UpperMap f₂ * sl2LowerMap f₃ * sl2UpperMap f₄ := by
  let a : C(Metric.sphere (0 : ℂ) t, ℂ) :=
    ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0,
      (_root_.continuous_apply 0).comp (continuous_apply (fun z ↦ A z) A.continuous 0)⟩
  let b : C(Metric.sphere (0 : ℂ) t, ℂ) :=
    ⟨fun z ↦ (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
      (_root_.continuous_apply 1).comp (continuous_apply (fun z ↦ A z) A.continuous 0)⟩
  have hab : {z | a z = 0} ∩ {z | b z = 0} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha0 hb0
    have hdet : (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
        (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A z : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact (A z).det_coe
    change (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 at ha0
    change (A z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 at hb0
    rw [ha0, hb0] at hdet
    norm_num at hdet
  obtain ⟨g, hg⟩ := Complex.exists_continuous_add_mul_ne_zero_sphere ht a b hab
  let f₄ : C(Metric.sphere (0 : ℂ) t, ℂ) := -g
  let B : C(Metric.sphere (0 : ℂ) t, SL(2, ℂ)) := A * sl2UpperMap (-f₄)
  have hB : ∀ z, (B z : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by
    intro z
    have hgz := hg z
    simp only [B, f₄, ContinuousMap.coe_mul, Pi.mul_apply, coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sl2UpperMap_apply, neg_neg, sl2Upper_apply_zero_one,
      sl2Upper_apply_one_one, mul_one]
    simpa [a, b, add_comm, mul_comm] using hgz
  obtain ⟨f₁, f₂, f₃, hfact⟩ := sl2_factor_three_lower_of_b_ne_zero B hB
  refine ⟨f₁, f₂, f₃, f₄, ?_⟩
  have hmul := congrArg (· * sl2UpperMap f₄) hfact
  simpa [B, mul_assoc, ← sl2UpperMap_add] using hmul

/-- Theorem `\label{21.10.26}` (ii): every continuous map `A : C(Metric.sphere (0 : ℂ) t, SL(2, ℂ))`
(`0 < t`) factors as `U(g₁) L(g₂) U(g₃) L(g₄)`. -/
theorem sl2_factor_four_sphere_upper {t : ℝ} (ht : 0 < t)
    (A : C(Metric.sphere (0 : ℂ) t, SL(2, ℂ))) :
    ∃ g₁ g₂ g₃ g₄ : C(Metric.sphere (0 : ℂ) t, ℂ),
      A = sl2UpperMap g₁ * sl2LowerMap g₂ * sl2UpperMap g₃ * sl2LowerMap g₄ := by
  obtain ⟨f₁, f₂, f₃, f₄, hfact⟩ := sl2_factor_four_sphere_lower ht A⁻¹
  refine ⟨-f₄, -f₃, -f₂, -f₁, ?_⟩
  have hinv := congrArg (·⁻¹) hfact
  simpa [mul_assoc, mul_inv_rev] using hinv

/-- For every `0 < t`, $V_{\min}(\mathbb{T}) = 4$ for the circle `Metric.sphere (0 : ℂ) t`. -/
theorem vMin_sphere_eq_four {t : ℝ} (ht : 0 < t) :
    vMin (Metric.sphere (0 : ℂ) t) = 4 := by
  have hne : Nonempty (Metric.sphere (0 : ℂ) t) :=
    ⟨⟨(t : ℂ), by simp [Real.norm_of_nonneg ht.le]⟩⟩
  refine le_antisymm ?_ four_le_vMin
  rw [vMin_def]
  refine sInf_le ⟨4, rfl, fun A _ ↦ ?_⟩
  obtain ⟨f₁, f₂, f₃, f₄, hf⟩ := sl2_factor_four_sphere_lower ht A
  refine ⟨[sl2LowerMap f₁, sl2UpperMap f₂, sl2LowerMap f₃, sl2UpperMap f₄], by simp, ?_, ?_⟩
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> simp
  · simp [List.prod_cons, ← mul_assoc, ← hf]

end Matrix.SpecialLinearGroup

end
