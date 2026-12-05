module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.HorizontalClassification

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Erratum 2 Witness: Reflected Type III Foliation

Constructs the smooth reflected Type III horizontal-plane cyclic foliation
`typeIIIReflectedFoliation` (`s ∈ (-∞, 0)`, `a(s) = -coth s`, `b(s) = 0`, `r(s) = -1 / sinh s`)
and proves that it is a smooth, non-rotational, anisotropic minimal (`Λ = 0`) foliation with
distinct horizontal planes that is not congruent by any translation of `ℝ³` to any surface from
`\eqref{sol1}`–`\eqref{sol3}` of Theorem `\ref{T1}`(2).

## Main declarations

- `typeIIIReflectedFoliation`, `hasHorizontalPlanes_typeIIIReflectedFoliation`,
  `hasDistinctPlanes_typeIIIReflectedFoliation`, `isDirichletCAMC_zero_typeIIIReflectedFoliation`,
  `not_isSurfaceOfRevolutionAround_typeIIIReflectedFoliation`,
  `not_translate_of_paper_types_typeIIIReflectedFoliation`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 1 (Theorem 1.2(2), Equations (3)–(5))
and Section 3, under standard Lean axioms. Documents the missing `z`-reflection
branch (`ε = -1`, `r' > 0`) when congruence is restricted to translations of `ℝ³`.
-/

public section

namespace Papers.arxiv_2605_11646

open Function Set WithLp
open scoped ContDiff Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_comp_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x := hf.comp x hg

private lemma typeIIIReflected_smooth_a : ContDiffOn ℝ ⊤ (fun s ↦ -Real.coth s) (Set.Iio 0) := by
  have heq : (fun s ↦ -Real.coth s) = fun s ↦ -(Real.cosh s / Real.sinh s) := by
    funext s; rw [Real.coth_def]
  rw [heq]
  exact (Real.contDiff_cosh.contDiffOn.div Real.contDiff_sinh.contDiffOn fun _ hs ↦
    (Real.sinh_neg_iff.mpr hs).ne).neg

private lemma typeIIIReflected_smooth_r :
    ContDiffOn ℝ ⊤ (fun s ↦ -1 / Real.sinh s) (Set.Iio 0) :=
  contDiffOn_const.div Real.contDiff_sinh.contDiffOn fun _ hs ↦ (Real.sinh_neg_iff.mpr hs).ne

private lemma typeIIIReflected_r_pos : ∀ s ∈ Set.Iio (0 : ℝ), 0 < -1 / Real.sinh s := fun _ hs ↦
  div_pos_of_neg_of_neg (by norm_num) (Real.sinh_neg_iff.mpr hs)

private lemma typeIIIReflected_nonempty : (Set.Iio (0 : ℝ)).Nonempty := ⟨-1, by norm_num⟩

/-- Smooth reflected Type III horizontal-plane cyclic foliation (`s ∈ (-∞, 0)`, `a(s) = -coth s`,
`b(s) = 0`, `r(s) = -1 / sinh s`), witnessing the `ε = -1` branch of Type III. -/
def typeIIIReflectedFoliation : CyclicFoliation :=
  horizCircleFoliation (Set.Iio 0) (fun s ↦ -Real.coth s) (fun _ ↦ 0) (fun s ↦ -1 / Real.sinh s)
    isOpen_Iio typeIIIReflected_nonempty isPreconnected_Iio
    typeIIIReflected_smooth_a contDiffOn_const typeIIIReflected_smooth_r typeIIIReflected_r_pos

@[simp, grind =] theorem typeIIIReflectedFoliation_domain :
    typeIIIReflectedFoliation.domain = Set.Iio 0 :=
  horizCircleFoliation_domain _ _ _ _ _ _ _ _ _ _ _

@[simp, grind =] theorem typeIIIReflectedFoliation_param :
    typeIIIReflectedFoliation.param =
      horizCircleParam (fun s ↦ -Real.coth s) (fun _ ↦ 0) (fun s ↦ -1 / Real.sinh s) :=
  horizCircleFoliation_param _ _ _ _ _ _ _ _ _ _ _

/-- `typeIIIReflectedFoliation` has horizontal planes. -/
theorem hasHorizontalPlanes_typeIIIReflectedFoliation :
    typeIIIReflectedFoliation.HasHorizontalPlanes :=
  hasHorizontalPlanes_horizCircleFoliation _ _ _ _ _ _ _ _ _ _ _

/-- `typeIIIReflectedFoliation` has distinct foliation planes. -/
theorem hasDistinctPlanes_typeIIIReflectedFoliation :
    typeIIIReflectedFoliation.HasDistinctPlanes :=
  hasDistinctPlanes_horizCircleFoliation _ _ _ _ _ _ _ _ _ _ _

private lemma typeIIIReflected_derivs {s : ℝ} (hs : s < 0) :
    deriv (fun t ↦ -Real.coth t) s = 1 / Real.sinh s ^ 2 ∧
      deriv (deriv (fun t ↦ -Real.coth t)) s = -2 * Real.cosh s / Real.sinh s ^ 3 ∧
      deriv (fun t ↦ -1 / Real.sinh t) s = Real.cosh s / Real.sinh s ^ 2 ∧
      deriv (deriv (fun t ↦ -1 / Real.sinh t)) s =
        (Real.sinh s ^ 2 - 2 * Real.cosh s ^ 2) / Real.sinh s ^ 3 := by
  have hsh : ∀ t : ℝ, t < 0 → Real.sinh t ≠ 0 := fun _ ht ↦ (Real.sinh_neg_iff.mpr ht).ne
  have ha1 : ∀ t : ℝ, t < 0 → HasDerivAt (fun x ↦ -Real.coth x) (1 / Real.sinh t ^ 2) t :=
    fun t ht ↦ ((Real.hasDerivAt_coth ht.ne).fun_neg).congr_deriv (by ring)
  have hr1 : ∀ t : ℝ, t < 0 →
      HasDerivAt (fun x ↦ -1 / Real.sinh x) (Real.cosh t / Real.sinh t ^ 2) t := fun t ht ↦
    ((hasDerivAt_const t (-1 : ℝ)).fun_div (Real.hasDerivAt_sinh t) (hsh t ht)).congr_deriv
      (by ring)
  have hsh2_hd : HasDerivAt (fun t ↦ Real.sinh t ^ 2) (2 * Real.sinh s * Real.cosh s) s := by
    simpa [mul_assoc] using (Real.hasDerivAt_sinh s).fun_pow 2
  have ha2 : HasDerivAt (fun t ↦ 1 / Real.sinh t ^ 2) (-2 * Real.cosh s / Real.sinh s ^ 3) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_div hsh2_hd (pow_ne_zero 2 (hsh s hs))).congr_deriv
      (by field_simp [hsh s hs]; ring)
  have hr2 : HasDerivAt (fun t ↦ Real.cosh t / Real.sinh t ^ 2)
      ((Real.sinh s ^ 2 - 2 * Real.cosh s ^ 2) / Real.sinh s ^ 3) s :=
    ((Real.hasDerivAt_cosh s).fun_div hsh2_hd (pow_ne_zero 2 (hsh s hs))).congr_deriv
      (by field_simp [hsh s hs])
  exact ⟨(ha1 s hs).deriv,
    (ha2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs)
      fun t ht ↦ (ha1 t ht).deriv)).deriv,
    (hr1 s hs).deriv,
    (hr2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs)
      fun t ht ↦ (hr1 t ht).deriv)).deriv⟩

/-- `typeIIIReflectedFoliation` is anisotropic minimal (`IsDirichletCAMC 0`). -/
theorem isDirichletCAMC_zero_typeIIIReflectedFoliation :
    typeIIIReflectedFoliation.IsDirichletCAMC 0 := by
  refine isDirichletCAMC_zero_horizCircleFoliation_of_ode (Set.Iio 0) (fun s ↦ -Real.coth s)
    (fun _ ↦ 0) (fun s ↦ -1 / Real.sinh s) isOpen_Iio typeIIIReflected_nonempty isPreconnected_Iio
    typeIIIReflected_smooth_a contDiffOn_const typeIIIReflected_smooth_r typeIIIReflected_r_pos
    ?_ ?_
  · intro s hs
    rcases typeIIIReflected_derivs hs with ⟨ha1, _, hr1, _⟩
    refine ⟨0, ?_⟩
    rw [ha1, hr1, Real.cos_zero, Real.sin_zero, deriv_const, mul_one, mul_zero, add_zero]
    have hsh2 : 0 < Real.sinh s ^ 2 := sq_pos_of_ne_zero (Real.sinh_neg_iff.mpr hs).ne
    exact (add_pos (div_pos (Real.cosh_pos s) hsh2) (div_pos zero_lt_one hsh2)).ne'
  · intro s hs
    rcases typeIIIReflected_derivs hs with ⟨ha1, ha2, hr1, hr2⟩
    have hsh : Real.sinh s ≠ 0 := (Real.sinh_neg_iff.mpr hs).ne
    have hb1 : deriv (fun _ : ℝ ↦ (0 : ℝ)) s = 0 := deriv_const s 0
    have hb2 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) s = 0 := by
      rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 by funext t; exact deriv_const t 0]
      exact deriv_const s 0
    rw [ha1, ha2, hb1, hb2, hr1, hr2]
    refine ⟨by field_simp [hsh]; ring, by ring, ?_⟩
    field_simp [hsh]; linear_combination -Real.cosh_sq_sub_sinh_sq s

/-- `typeIIIReflectedFoliation` is not a surface of revolution around any vertical axis. -/
theorem not_isSurfaceOfRevolutionAround_typeIIIReflectedFoliation :
    ¬ ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround typeIIIReflectedFoliation.surface p₀
      (EuclideanSpace.single 2 1) := by
  change ¬ ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround
    (horizCircleFoliation (Set.Iio 0) (fun s ↦ -Real.coth s) (fun _ ↦ 0) (fun s ↦ -1 / Real.sinh s)
      isOpen_Iio typeIIIReflected_nonempty isPreconnected_Iio typeIIIReflected_smooth_a
      contDiffOn_const typeIIIReflected_smooth_r typeIIIReflected_r_pos).surface
    p₀ (EuclideanSpace.single 2 1)
  rw [exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_deriv_eq_zero]
  intro h
  have h1 := (h (-1) (by norm_num)).1
  rw [(typeIIIReflected_derivs (by norm_num : (-1 : ℝ) < 0)).1] at h1
  exact (div_ne_zero one_ne_zero (pow_ne_zero 2 (Real.sinh_neg_iff.mpr (by norm_num)).ne)) h1

private lemma radius_eq_of_translate_horizCircleParam
    {I₁ I₂ : Set ℝ} {a₁ b₁ r₁ a₂ b₂ r₂ : ℝ → ℝ}
    (hr₁ : ∀ s ∈ I₁, 0 < r₁ s) (hr₂ : ∀ s ∈ I₂, 0 < r₂ s) {v : ℝ³}
    (hsurf : (fun x ↦ x + v) '' (horizCircleParam a₁ b₁ r₁ '' {p : ℝ² | p 0 ∈ I₁}) =
      horizCircleParam a₂ b₂ r₂ '' {p : ℝ² | p 0 ∈ I₂})
    {s : ℝ} (hs : s ∈ I₂) : r₁ (s - v 2) = r₂ s := by
  have hmem2 : ∀ φ : ℝ, ∃ ψ : ℝ, s - v 2 ∈ I₁ ∧
      a₁ (s - v 2) + r₁ (s - v 2) * Real.cos ψ + v 0 = a₂ s + r₂ s * Real.cos φ := fun φ ↦ by
    have hx : horizCircleParam a₂ b₂ r₂ (toLp 2 ![s, φ]) ∈
        (fun x ↦ x + v) '' (horizCircleParam a₁ b₁ r₁ '' {p : ℝ² | p 0 ∈ I₁}) := by
      rw [hsurf]; exact ⟨toLp 2 ![s, φ], hs, rfl⟩
    rcases hx with ⟨_, ⟨q, hq, rfl⟩, hqv⟩
    have hq2 : q 0 = s - v 2 := by
      have h2 := congrArg (fun w : ℝ³ ↦ w 2) hqv
      simp only [PiLp.add_apply, horizCircleParam_apply_two, Matrix.cons_val_zero] at h2; linarith
    refine ⟨q 1, hq2 ▸ hq, ?_⟩
    have h0 := congrArg (fun w : ℝ³ ↦ w 0) hqv
    simpa only [PiLp.add_apply, horizCircleParam_apply_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, hq2] using h0
  rcases hmem2 0 with ⟨ψ0, ht, hx0⟩; rcases hmem2 Real.pi with ⟨ψpi, _, hxpi⟩
  have hmem1 : ∀ ψ : ℝ, ∃ φ : ℝ,
      a₂ s + r₂ s * Real.cos φ = a₁ (s - v 2) + r₁ (s - v 2) * Real.cos ψ + v 0 := fun ψ ↦ by
    have hx : horizCircleParam a₁ b₁ r₁ (toLp 2 ![s - v 2, ψ]) + v ∈
        horizCircleParam a₂ b₂ r₂ '' {p : ℝ² | p 0 ∈ I₂} := by
      rw [← hsurf]; exact ⟨_, ⟨toLp 2 ![s - v 2, ψ], ht, rfl⟩, rfl⟩
    rcases hx with ⟨q, _, hqv⟩
    have hq2 : q 0 = s := by
      have h2 := congrArg (fun w : ℝ³ ↦ w 2) hqv
      simp only [PiLp.add_apply, horizCircleParam_apply_two, Matrix.cons_val_zero] at h2; linarith
    refine ⟨q 1, ?_⟩
    have h0 := congrArg (fun w : ℝ³ ↦ w 0) hqv
    simpa only [PiLp.add_apply, horizCircleParam_apply_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, hq2] using h0
  rcases hmem1 0 with ⟨φ0, h1x0⟩; rcases hmem1 Real.pi with ⟨φpi, h1xpi⟩
  have hr1p := (hr₁ _ ht).le; have hr2p := (hr₂ s hs).le
  simp only [Real.cos_zero, Real.cos_pi, mul_one, mul_neg] at hx0 hxpi h1x0 h1xpi
  have hb1 : r₁ (s - v 2) * Real.cos ψ0 ≤ r₁ (s - v 2) := by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one ψ0) hr1p
  have hb2 : -r₁ (s - v 2) ≤ r₁ (s - v 2) * Real.cos ψpi := by
    simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ψpi) hr1p
  have hb3 : r₂ s * Real.cos φ0 ≤ r₂ s := by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one φ0) hr2p
  have hb4 : -r₂ s ≤ r₂ s * Real.cos φpi := by
    simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φpi) hr2p
  linarith

/-- **Erratum 2 geometric non-equivalence.** For any parameters `lam, mu, c` with
`lam² + mu² ≠ 0` and `c ≠ 0`, any domain `I` on which the radius is positive, and any translation
vector `v : ℝ³`, `typeIIIReflectedFoliation.surface` is not the translate by `v` of any
`\eqref{sol1}` (`typeIProfile lam mu c`), `\eqref{sol2}` (`typeIIProfile lam mu c 1`), or
`\eqref{sol3}` (`typeIIIProfile lam mu c 1`) surface. -/
theorem not_translate_of_paper_types_typeIIIReflectedFoliation
    {lam mu c : ℝ} (hK2 : lam ^ 2 + mu ^ 2 ≠ 0) (hc : c ≠ 0) {I : Set ℝ} {v : ℝ³} :
    ((∀ t ∈ I, 0 < (typeIProfile lam mu c).2.2 t) →
      (fun x ↦ x + v) ''
        (horizCircleParam (typeIProfile lam mu c).1 (typeIProfile lam mu c).2.1
          (typeIProfile lam mu c).2.2 '' {p : ℝ² | p 0 ∈ I}) ≠
        typeIIIReflectedFoliation.surface) ∧
    ((∀ t ∈ I, 0 < (typeIIProfile lam mu c 1).2.2 t) →
      (fun x ↦ x + v) ''
        (horizCircleParam (typeIIProfile lam mu c 1).1 (typeIIProfile lam mu c 1).2.1
          (typeIIProfile lam mu c 1).2.2 '' {p : ℝ² | p 0 ∈ I}) ≠
        typeIIIReflectedFoliation.surface) ∧
    ((∀ t ∈ I, 0 < (typeIIIProfile lam mu c 1).2.2 t) →
      (fun x ↦ x + v) ''
        (horizCircleParam (typeIIIProfile lam mu c 1).1 (typeIIIProfile lam mu c 1).2.1
          (typeIIIProfile lam mu c 1).2.2 '' {p : ℝ² | p 0 ∈ I}) ≠
        typeIIIReflectedFoliation.surface) := by
  have hK2_pos : 0 < lam ^ 2 + mu ^ 2 := lt_of_le_of_ne (by positivity) hK2.symm
  let K := Real.sqrt (lam ^ 2 + mu ^ 2)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hK2_pos
  have hsurf_refl : typeIIIReflectedFoliation.surface =
      horizCircleParam (fun s ↦ -Real.coth s) (fun _ ↦ 0) (fun s ↦ -1 / Real.sinh s) ''
        {p : ℝ² | p 0 ∈ Set.Iio (0 : ℝ)} := by
    rw [CyclicFoliation.surface_def, typeIIIReflectedFoliation_param,
      CyclicFoliation.paramDomain_def, typeIIIReflectedFoliation_domain]
  have hm1 : (-1 : ℝ) ∈ Set.Iio (0 : ℝ) := by norm_num
  have hinv_refl : ∀ {a b r : ℝ → ℝ}, (∀ t ∈ I, 0 < r t) →
      (fun x ↦ x + v) '' (horizCircleParam a b r '' {p : ℝ² | p 0 ∈ I}) =
        typeIIIReflectedFoliation.surface →
      (fun s ↦ (r (s - v 2))⁻¹) =ᶠ[𝓝 (-1 : ℝ)] fun s ↦ -Real.sinh s := fun hr1 hsurf ↦ by
    rw [hsurf_refl] at hsurf
    filter_upwards [isOpen_Iio.mem_nhds hm1] with s hs
    rw [radius_eq_of_translate_horizCircleParam hr1 typeIIIReflected_r_pos hsurf hs, inv_div,
      div_neg, div_one]
  have hsh_neg : 0 < -Real.sinh (-1) := neg_pos.mpr (Real.sinh_neg_iff.mpr hm1)
  have hd_neg_sinh : deriv (fun s ↦ -Real.sinh s) (-1) = -Real.cosh (-1) :=
    (Real.hasDerivAt_sinh (-1)).fun_neg.deriv
  have hdd_neg_sinh : deriv (deriv (fun s ↦ -Real.sinh s)) (-1) = -Real.sinh (-1) := by
    have hev : deriv (fun s ↦ -Real.sinh s) = fun s ↦ -Real.cosh s := by
      funext s; exact (Real.hasDerivAt_sinh s).fun_neg.deriv
    rw [hev]; exact (Real.hasDerivAt_cosh (-1)).fun_neg.deriv
  have hshift : ∀ s : ℝ, HasDerivAt (fun t ↦ t - v 2) 1 s := fun s ↦ by
    simpa using (hasDerivAt_id s).sub_const (v 2)
  refine ⟨fun hr1 hsurf ↦ ?_, fun hr1 hsurf ↦ ?_, fun hr1 hsurf ↦ ?_⟩
  · have hev := hinv_refl hr1 hsurf
    have hfun : (fun s ↦ ((typeIProfile lam mu c).2.2 (s - v 2))⁻¹) =
        fun s ↦ K * Real.cos (c * (s - v 2)) / c := by
      funext s; rw [typeIProfile_snd_snd_apply, inv_div]
    rw [hfun] at hev
    have hd1 : deriv (fun s ↦ K * Real.cos (c * (s - v 2)) / c) =
        fun s ↦ -K * Real.sin (c * (s - v 2)) := by
      funext s
      have hlin : HasDerivAt (fun t ↦ c * (t - v 2)) c s := by
        simpa using (hshift s).const_mul c
      exact ((((hasDerivAt_comp_fun (Real.hasDerivAt_cos _) hlin).const_mul K).div_const c
        ).congr_deriv (by field_simp [hc])).deriv
    have hd2 : deriv (deriv (fun s ↦ K * Real.cos (c * (s - v 2)) / c)) (-1) =
        -c ^ 2 * (K * Real.cos (c * (-1 - v 2)) / c) := by
      rw [hd1]
      have hlin : HasDerivAt (fun t ↦ c * (t - v 2)) c (-1) := by
        simpa using (hshift (-1)).const_mul c
      exact (((hasDerivAt_comp_fun (Real.hasDerivAt_sin _) hlin).const_mul (-K)).congr_deriv
        (by field_simp [hc])).deriv
    have hval : K * Real.cos (c * (-1 - v 2)) / c = -Real.sinh (-1) := hev.eq_of_nhds
    have h2eq : deriv (deriv (fun s ↦ K * Real.cos (c * (s - v 2)) / c)) (-1) =
        deriv (deriv (fun s ↦ -Real.sinh s)) (-1) := hev.deriv.deriv_eq
    rw [hd2, hdd_neg_sinh, hval] at h2eq
    nlinarith [sq_pos_of_ne_zero hc]
  · have hev := hinv_refl hr1 hsurf
    have hfun : (fun s ↦ ((typeIIProfile lam mu c 1).2.2 (s - v 2))⁻¹) =
        fun s ↦ 1 * K * (s - v 2) + c := by
      funext s; rw [typeIIProfile_snd_snd_apply, one_div, inv_inv]
    rw [hfun] at hev
    have hd1 : deriv (fun s ↦ 1 * K * (s - v 2) + c) (-1) = K :=
      ((((hshift (-1)).const_mul (1 * K)).add_const c).congr_deriv (by ring)).deriv
    have heq := hev.deriv_eq; rw [hd1, hd_neg_sinh] at heq; linarith [Real.cosh_pos (-1)]
  · have hev := hinv_refl hr1 hsurf
    have hfun : (fun s ↦ ((typeIIIProfile lam mu c 1).2.2 (s - v 2))⁻¹) =
        fun s ↦ K * Real.sinh (1 * c * (s - v 2)) / c := by
      funext s; rw [typeIIIProfile_snd_snd_apply, inv_div]
    rw [hfun] at hev
    have hlin : HasDerivAt (fun t ↦ 1 * c * (t - v 2)) c (-1) := by
      simpa using (hshift (-1)).const_mul (1 * c)
    have hd1 : deriv (fun s ↦ K * Real.sinh (1 * c * (s - v 2)) / c) (-1) =
        K * Real.cosh (1 * c * (-1 - v 2)) :=
      ((((hasDerivAt_comp_fun (Real.hasDerivAt_sinh _) hlin).const_mul K).div_const c).congr_deriv
        (by field_simp [hc])).deriv
    have heq := hev.deriv_eq; rw [hd1, hd_neg_sinh] at heq
    have hpos : 0 < K * Real.cosh (1 * c * (-1 - v 2)) := mul_pos hK_pos (Real.cosh_pos _)
    linarith [Real.cosh_pos (-1)]

end

end Papers.arxiv_2605_11646

end
