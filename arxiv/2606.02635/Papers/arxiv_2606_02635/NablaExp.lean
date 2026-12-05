module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02635.NablaCalculus

/-!
# Nabla Exponential `ê_λ(t, 0)` and General Nabla Solutions on `ℙ_{α, β}`

This module defines the nabla period-step base `nablaBase α β lam = (1 - β λ)⁻¹ exp(α λ)` and
the nabla exponential `nablaExp α β lam t = exp(λ t) / ((1 - β λ) exp(β λ))^k`, establishes
the duality `nablaBase α β lam = (deltaBase α β (-lam))⁻¹`, proves the variation-of-parameters
quotient derivative rule, and proves the complete general-solution characterization for
`x^∇(t) = λ x(t)` on `ℙ_{α, β}`.

## Main declarations

- `Papers.arxiv_2606_02635.nablaBase`, `Papers.arxiv_2606_02635.nablaBase_eq_inv_deltaBase_neg`,
  `Papers.arxiv_2606_02635.norm_nablaBase`: nabla period step base and duality with `deltaBase`.
- `Papers.arxiv_2606_02635.nablaExp`, `Papers.arxiv_2606_02635.nablaExp_add_offset`,
  `Papers.arxiv_2606_02635.nablaExp_step`, `Papers.arxiv_2606_02635.nablaExp_ne_zero`:
  nabla exponential `ê_λ(t, 0)` and its factored period-offset representation.
- `Papers.arxiv_2606_02635.isNablaSolution_nablaExp`,
  `Papers.arxiv_2606_02635.HasNablaDerivAt.div_nablaExp`,
  `Papers.arxiv_2606_02635.isNablaSolution_iff_eq_mul_nablaExp`: nabla exponential solution
  theorem, variation-of-parameters quotient derivative, and general solution characterization.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`:
- Section 2, Remark 2.4: `nablaBase`, `nablaExp`,
  `isNablaSolution_iff_eq_mul_nablaExp`.
- Section 3, Remark 3.2: `nablaExp_add_offset`.
- Section 4: `HasNablaDerivAt.div_nablaExp`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-- Period-step base `(1 - β λ)⁻¹ exp(α λ)` of the nabla exponential on `ℙ_{α, β}`. -/
noncomputable def nablaBase (α β : ℝ) (lam : ℂ) : ℂ :=
  (1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam)

theorem nablaBase_def (α β : ℝ) (lam : ℂ) :
    nablaBase α β lam = (1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam) := by rfl

@[simp, grind =]
theorem nablaBase_zero_right (α β : ℝ) : nablaBase α β 0 = 1 := by
  simp [nablaBase]

/-- Duality `nablaBase α β lam = (deltaBase α β (-lam))⁻¹` between nabla and delta step bases. -/
theorem nablaBase_eq_inv_deltaBase_neg (α β : ℝ) (lam : ℂ) :
    nablaBase α β lam = (deltaBase α β (-lam))⁻¹ := by
  rw [nablaBase, deltaBase_def, mul_inv, mul_neg, ← sub_eq_add_neg,
    ← Complex.exp_neg, mul_neg, neg_neg]

/-- Norm formula `‖nablaBase α β lam‖ = ‖1 - β λ‖⁻¹ exp(α Re(λ))`. -/
theorem norm_nablaBase (α β : ℝ) (lam : ℂ) :
    ‖nablaBase α β lam‖ = ‖1 - (β : ℂ) * lam‖⁻¹ * Real.exp (α * lam.re) := by
  rw [nablaBase, norm_mul, norm_inv, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Nabla regressivity condition `1 - β λ ≠ 0` whenever `0 < β` and `lam ≠ 1 / β`. -/
theorem one_sub_mul_ne_zero {β : ℝ} {lam : ℂ} (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    1 - (β : ℂ) * lam ≠ 0 := by
  intro h
  have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  apply hlam
  rw [eq_div_iff hb]
  linear_combination -h

/-- `nablaBase α β lam ≠ 0` whenever `0 < β` and `lam ≠ 1 / β`. -/
theorem nablaBase_ne_zero {α β : ℝ} {lam : ℂ} (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    nablaBase α β lam ≠ 0 :=
  mul_ne_zero (inv_ne_zero (one_sub_mul_ne_zero hβ hlam)) (Complex.exp_ne_zero _)

/-- Nabla exponential `ê_λ(t, 0) = exp(λ t) / ((1 - β λ) exp(β λ))^k` anchored at `0` on
`ℙ_{α, β}`, where `k = stepIndex α β t`. -/
noncomputable def nablaExp (α β : ℝ) (lam : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (lam * (t : ℂ)) /
    ((1 - (β : ℂ) * lam) * Complex.exp ((β : ℂ) * lam)) ^ stepIndex α β t

theorem nablaExp_def (α β : ℝ) (lam : ℂ) (t : ℝ) :
    nablaExp α β lam t =
      Complex.exp (lam * (t : ℂ)) /
        ((1 - (β : ℂ) * lam) * Complex.exp ((β : ℂ) * lam)) ^ stepIndex α β t := by rfl

@[simp, grind =]
theorem nablaExp_zero (α β : ℝ) (lam : ℂ) : nablaExp α β lam 0 = 1 := by
  simp [nablaExp]

/-- Factored period-offset representation
`nablaExp α β lam (k (α + β) + j) = (nablaBase α β lam)^k * exp(λ j)` for `j ∈ [0, α]`. -/
theorem nablaExp_add_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) (k : ℕ)
    (hj : j ∈ Set.Icc 0 α) :
    nablaExp α β lam ((k : ℝ) * (α + β) + j) =
      nablaBase α β lam ^ k * Complex.exp (lam * (j : ℂ)) := by
  rw [nablaExp, stepIndex_add_offset hα hβ k hj, nablaBase, mul_pow, mul_pow, div_eq_mul_inv,
    mul_inv, ← inv_pow, ← inv_pow]
  have hexp : lam * (((k : ℝ) * (α + β) + j : ℝ) : ℂ) =
      (k : ℂ) * ((α : ℂ) * lam) + (k : ℂ) * ((β : ℂ) * lam) + lam * (j : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
  have hcancel : Complex.exp ((β : ℂ) * lam) ^ k * (Complex.exp ((β : ℂ) * lam))⁻¹ ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
  calc
    Complex.exp ((α : ℂ) * lam) ^ k * Complex.exp ((β : ℂ) * lam) ^ k *
        Complex.exp (lam * (j : ℂ)) * ((1 - (β : ℂ) * lam)⁻¹ ^ k *
          (Complex.exp ((β : ℂ) * lam))⁻¹ ^ k)
        = ((1 - (β : ℂ) * lam)⁻¹ ^ k * Complex.exp ((α : ℂ) * lam) ^ k) *
            (Complex.exp ((β : ℂ) * lam) ^ k * (Complex.exp ((β : ℂ) * lam))⁻¹ ^ k) *
            Complex.exp (lam * (j : ℂ)) := by ring
    _ = ((1 - (β : ℂ) * lam)⁻¹ ^ k * Complex.exp ((α : ℂ) * lam) ^ k) *
          Complex.exp (lam * (j : ℂ)) := by rw [hcancel, mul_one]

/-- Evaluation of `nablaExp` at period boundaries `k (α + β)`. -/
theorem nablaExp_step {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) (k : ℕ) :
    nablaExp α β lam ((k : ℝ) * (α + β)) = nablaBase α β lam ^ k := by
  simpa using nablaExp_add_offset hα hβ lam k (Set.left_mem_Icc.mpr hα.le)

/-- Nabla regressivity ensures `nablaExp α β lam t ≠ 0` whenever `lam ≠ 1 / β` on
`timeScale α β`. -/
theorem nablaExp_ne_zero {α β t : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) (ht : t ∈ timeScale α β) :
    nablaExp α β lam t ≠ 0 := by
  have hj := stepOffset_mem_Icc hα hβ ht
  rw [← stepIndex_mul_add_stepOffset α β t, nablaExp_add_offset hα hβ lam _ hj]
  exact mul_ne_zero (pow_ne_zero _ (nablaBase_ne_zero hβ hlam)) (Complex.exp_ne_zero _)

private theorem hasDerivAt_const_mul_cexp_sub' (c : ℂ) (lam : ℂ) (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * Complex.exp (lam * ((u - a : ℝ) : ℂ)))
      (lam * (c * Complex.exp (lam * ((s - a : ℝ) : ℂ)))) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ((u - a : ℝ) : ℂ)) 1 s := by
    simpa only [← Complex.ofReal_sub, Complex.ofReal_one] using
      (hasDerivAt_id' s).ofReal_comp.sub_const (a : ℂ)
  have h2 : HasDerivAt (fun u : ℝ ↦ lam * ((u - a : ℝ) : ℂ)) lam s := by
    simpa using h1.const_mul lam
  have h3 := h2.cexp.const_mul c
  convert h3 using 1
  ring

/-- When `lam ≠ 1 / β`, `nablaExp α β lam` solves `x^∇(t) = λ x(t)` on `timeScale α β`. -/
theorem isNablaSolution_nablaExp {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaSolution α β lam (nablaExp α β lam) := by
  rw [isNablaSolution_iff]
  intro t ht
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t
  set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  let Ik := Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)
  let F : ℝ → ℂ := fun s ↦
    nablaBase α β lam ^ k * Complex.exp (lam * ((s - (k : ℝ) * (α + β) : ℝ) : ℂ))
  have hEqOn : Set.EqOn (nablaExp α β lam) F Ik := by
    intro s hs
    have hsj : s - (k : ℝ) * (α + β) ∈ Set.Icc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_eq : s = (k : ℝ) * (α + β) + (s - (k : ℝ) * (α + β)) := by ring
    conv_lhs => rw [hs_eq]
    exact nablaExp_add_offset hα hβ lam k hsj
  have htIk : t ∈ Ik := by rw [ht_eq]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hF_deriv : ∀ s, HasDerivAt F (lam * F s) s :=
    hasDerivAt_const_mul_cexp_sub' (nablaBase α β lam ^ k) lam ((k : ℝ) * (α + β))
  rcases eq_or_lt_of_le hj.1 with heq | hlt
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have ht0 : t = 0 := by rw [ht_eq, hk0, ← heq]; simp
      have hI0 : Ik = Set.Icc 0 α := by simp [Ik, hk0]
      rw [ht0, hasNablaDerivAt_zero_iff_Icc hα hβ, ← hI0, ← ht0, hEqOn htIk]
      exact (hF_deriv t).hasDerivWithinAt.congr hEqOn (hEqOn htIk)
    · have ht_k : t = (k : ℝ) * (α + β) := by linarith
      rw [ht_k, hasNablaDerivAt_iff_of_left_endpoint hα hβ hkpos]
      refine ⟨?_, ?_⟩
      · have hleft : (k : ℝ) * (α + β) ∈ Ik := ⟨le_rfl, by linarith⟩
        have hcontIk : ContinuousWithinAt (nablaExp α β lam) Ik ((k : ℝ) * (α + β)) :=
          (hF_deriv _).continuousAt.continuousWithinAt.congr hEqOn (hEqOn hleft)
        have hnhds := nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ hleft
        simpa only [ContinuousWithinAt, hnhds] using hcontIk
      · have hprev : (k : ℝ) * (α + β) - β = ((k - 1 : ℕ) : ℝ) * (α + β) + α := by
          rw [Nat.cast_sub hkpos]; push_cast; ring
        rw [hprev, nablaExp_step hα hβ lam k,
          nablaExp_add_offset hα hβ lam (k - 1) ⟨hα.le, le_rfl⟩]
        have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
        conv_lhs => rw [hk_succ]
        conv_rhs => rw [hk_succ]
        have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        have h1sub : 1 - (β : ℂ) * lam ≠ 0 := one_sub_mul_ne_zero hβ hlam
        rw [eq_div_iff hb, pow_succ, nablaBase]
        have hrel : (1 - (β : ℂ) * lam) *
            ((1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam)) =
              Complex.exp (lam * (α : ℂ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h1sub, one_mul, mul_comm]
        calc
          lam * (nablaBase α β lam ^ (k - 1) *
              ((1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam))) * (β : ℂ)
              = nablaBase α β lam ^ (k - 1) *
                  ((1 - (1 - (β : ℂ) * lam)) *
                    ((1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam))) := by ring
          _ = nablaBase α β lam ^ (k - 1) *
                ((1 - (β : ℂ) * lam)⁻¹ * Complex.exp ((α : ℂ) * lam)) -
              nablaBase α β lam ^ (k - 1) * Complex.exp (lam * (α : ℂ)) := by
                rw [sub_mul, one_mul, hrel, mul_sub]
  · rw [ht_eq, hasNablaDerivAt_iff_hasDerivWithinAt_Icc_of_pos_offset hα hβ k ⟨hlt, hj.2⟩]
    rw [← ht_eq, hEqOn htIk]
    exact (hF_deriv t).hasDerivWithinAt.congr hEqOn (hEqOn htIk)

/-- Any scalar multiple `c * nablaExp α β lam t` solves `x^∇(t) = λ x(t)` when `lam ≠ 1 / β`. -/
theorem isNablaSolution_mul_nablaExp {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) (c : ℂ) :
    IsNablaSolution α β lam (fun t ↦ c * nablaExp α β lam t) := by
  rw [isNablaSolution_iff]
  intro t ht
  have h := ((isNablaSolution_iff _ _ _ _).mp
    (isNablaSolution_nablaExp hα hβ hlam) t ht).const_mul c
  simpa [mul_left_comm] using h

/-- Variation-of-parameters quotient derivative: if `HasNablaDerivAt α β φ d t` and `lam ≠ 1 / β`,
then `s ↦ φ s / nablaExp α β lam s` has nabla derivative
`(d - lam * φ t) / nablaExp α β lam (backwardJump α β t)` at `t`. -/
theorem HasNablaDerivAt.div_nablaExp {α β t : ℝ} {lam d : ℂ} {φ : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) (ht : t ∈ timeScale α β)
    (hφ : HasNablaDerivAt α β φ d t) :
    HasNablaDerivAt α β (fun s ↦ φ s / nablaExp α β lam s)
      ((d - lam * φ t) / nablaExp α β lam (backwardJump α β t)) t := by
  have hgt : nablaExp α β lam t ≠ 0 := nablaExp_ne_zero hα hβ hlam ht
  have hgq : nablaExp α β lam (backwardJump α β t) ≠ 0 :=
    nablaExp_ne_zero hα hβ hlam (backwardJump_mem_timeScale hα hβ ht)
  have hdiv := hφ.div ht ((isNablaSolution_iff _ _ _ _).mp
    (isNablaSolution_nablaExp hα hβ hlam) t ht) hgt hgq
  have halg : (d * nablaExp α β lam t - φ t * (lam * nablaExp α β lam t)) /
      (nablaExp α β lam t * nablaExp α β lam (backwardJump α β t)) =
      (d - lam * φ t) / nablaExp α β lam (backwardJump α β t) := by
    field_simp [hgt, hgq]
  rwa [halg] at hdiv

/-- Complete characterization of solutions to `x^∇(t) = λ x(t)` on `timeScale α β` for
`lam ≠ 1 / β`: `x` is a nabla solution if and only if `x t = x 0 * nablaExp α β lam t` for all
`t ∈ timeScale α β`. -/
theorem isNablaSolution_iff_eq_mul_nablaExp {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : lam ≠ 1 / (β : ℂ)) (x : ℝ → ℂ) :
    IsNablaSolution α β lam x ↔ ∀ t ∈ timeScale α β, x t = x 0 * nablaExp α β lam t := by
  constructor
  · rw [isNablaSolution_iff]
    intro hx
    have hdash : ∀ (k : ℕ) {j : ℝ}, j ∈ Set.Icc 0 α →
        x ((k : ℝ) * (α + β) + j) = x ((k : ℝ) * (α + β)) * Complex.exp (lam * (j : ℂ)) := by
      intro k j hj
      let Ik := Set.Icc ((k : ℝ) * (α + β)) ((k : ℝ) * (α + β) + α)
      have hx_cont : ContinuousOn x Ik := by
        intro s hs
        have hsT : s ∈ timeScale α β := by
          rw [timeScale_def]
          exact Set.mem_iUnion.mpr ⟨k, hs⟩
        have hcontT := (hx s hsT).continuousWithinAt hsT
        have hnhds := nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ hs
        simpa only [ContinuousWithinAt, hnhds] using hcontT
      let g : ℝ → ℂ := fun u ↦
        Complex.exp (-lam * ((α - u : ℝ) : ℂ)) * x ((k : ℝ) * (α + β) + (α - u))
      have hg_cont : ContinuousOn g (Set.Icc 0 α) := by
        refine (Continuous.continuousOn ?_).mul ?_
        · fun_prop
        · refine hx_cont.comp (by fun_prop) (fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      have hg_deriv : ∀ u ∈ Set.Ico 0 α, HasDerivWithinAt g 0 (Set.Ici u) u := by
        intro u hu
        have hau : α - u ∈ Set.Ioc 0 α := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        let s := (k : ℝ) * (α + β) + (α - u)
        have hs_deriv : HasDerivWithinAt x (lam * x s) Ik s :=
          (hasNablaDerivAt_iff_hasDerivWithinAt_Icc_of_pos_offset hα hβ k hau).mp
            (hx s (mem_timeScale_of_mem_Icc k (Set.Ioc_subset_Icc_self hau)))
        have hIk_mem : Ik ∈ 𝓝[Set.Iic s] s := by
          have hopen : Set.Ioi ((k : ℝ) * (α + β)) ∈ 𝓝[Set.Iic s] s :=
            nhdsWithin_le_nhds (Ioi_mem_nhds (by dsimp [s]; linarith [hau.1]))
          filter_upwards [hopen, self_mem_nhdsWithin] with y hy1 hy2
          exact ⟨hy1.le, le_trans hy2 (by dsimp [s]; linarith [hau.2])⟩
        have hs_left : HasDerivWithinAt x (lam * x s) (Set.Iic s) s :=
          hs_deriv.mono_of_mem_nhdsWithin hIk_mem
        have hrefl : HasDerivWithinAt (fun v : ℝ ↦ (k : ℝ) * (α + β) + (α - v))
            (-1) (Set.Ici u) u := by
          have h1 : HasDerivAt (fun v : ℝ ↦ α - v) (-1) u := by
            simpa only [zero_sub] using (hasDerivAt_id' u).const_sub α
          simpa using (h1.const_add ((k : ℝ) * (α + β))).hasDerivWithinAt
        have hx_comp : HasDerivWithinAt (fun v : ℝ ↦ x ((k : ℝ) * (α + β) + (α - v)))
            ((-1 : ℝ) • (lam * x s)) (Set.Ici u) u :=
          HasDerivWithinAt.scomp u hs_left hrefl
            (fun v (hv : u ≤ v) ↦ show (k : ℝ) * (α + β) + (α - v) ≤ s by dsimp [s]; linarith)
        have hexp : HasDerivWithinAt (fun v : ℝ ↦ Complex.exp (-lam * ((α - v : ℝ) : ℂ)))
            (lam * Complex.exp (-lam * ((α - u : ℝ) : ℂ))) (Set.Ici u) u := by
          have h1r : HasDerivAt (fun v : ℝ ↦ α - v) (-1) u := by
            simpa only [zero_sub] using (hasDerivAt_id' u).const_sub α
          have h1 : HasDerivAt (fun v : ℝ ↦ ((α - v : ℝ) : ℂ)) (-1) u := by
            simpa using h1r.ofReal_comp
          have h2 : HasDerivAt (fun v : ℝ ↦ -lam * ((α - v : ℝ) : ℂ)) lam u := by
            simpa using h1.const_mul (-lam)
          have h3 := h2.cexp
          rw [mul_comm] at h3
          exact h3.hasDerivWithinAt
        have hmul := hexp.mul hx_comp
        convert hmul using 1
        simp [s]
        ring
      have hconst := constant_of_has_deriv_right_zero hg_cont hg_deriv
      have hju : α - j ∈ Set.Icc 0 α := ⟨by linarith [hj.2], by linarith [hj.1]⟩
      have h1 := hconst (α - j) hju
      have h2 := hconst α ⟨hα.le, le_rfl⟩
      have hg_end : g α = x ((k : ℝ) * (α + β)) := by simp [g]
      have hg_j : g (α - j) = Complex.exp (-lam * (j : ℂ)) * x ((k : ℝ) * (α + β) + j) := by
        simp [g]
      have heq : Complex.exp (-lam * (j : ℂ)) * x ((k : ℝ) * (α + β) + j) =
          x ((k : ℝ) * (α + β)) := by
        rw [← hg_j, h1, ← h2, hg_end]
      calc
        x ((k : ℝ) * (α + β) + j)
            = Complex.exp (lam * (j : ℂ)) * (Complex.exp (-lam * (j : ℂ)) *
                x ((k : ℝ) * (α + β) + j)) := by
              rw [← mul_assoc, ← Complex.exp_add]
              have : lam * (j : ℂ) + -lam * (j : ℂ) = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]
        _ = x ((k : ℝ) * (α + β)) * Complex.exp (lam * (j : ℂ)) := by rw [heq, mul_comm]
    have hstep : ∀ k : ℕ, x ((k : ℝ) * (α + β)) = x 0 * nablaBase α β lam ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let tk1 := ((k + 1 : ℕ) : ℝ) * (α + β)
        have htk1 : tk1 ∈ timeScale α β := mul_period_mem_timeScale hα.le (k + 1)
        have hjump := ((hasNablaDerivAt_iff_of_left_endpoint hα hβ (Nat.succ_pos k)).mp
          (hx tk1 htk1)).2
        have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        have h1sub : 1 - (β : ℂ) * lam ≠ 0 := one_sub_mul_ne_zero hβ hlam
        have hrel1 : (1 - (β : ℂ) * lam) * x tk1 = x (tk1 - β) := by
          rw [eq_div_iff hb] at hjump
          linear_combination -hjump
        have hprev : tk1 - β = (k : ℝ) * (α + β) + α := by dsimp [tk1]; push_cast; ring
        have hprev_val : x (tk1 - β) = x ((k : ℝ) * (α + β)) * Complex.exp (lam * (α : ℂ)) := by
          rw [hprev]
          exact hdash k ⟨hα.le, le_rfl⟩
        have hrel2 : x tk1 = (1 - (β : ℂ) * lam)⁻¹ * x (tk1 - β) := by
          rw [← hrel1, ← mul_assoc, inv_mul_cancel₀ h1sub, one_mul]
        change x tk1 = x 0 * nablaBase α β lam ^ (k + 1)
        rw [hrel2, hprev_val, ih, pow_succ, nablaBase]
        have hcomm : (α : ℂ) * lam = lam * (α : ℂ) := mul_comm _ _
        rw [hcomm]
        ring
    intro t ht
    have hj := stepOffset_mem_Icc hα hβ ht
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    conv_rhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [hdash _ hj, hstep _, nablaExp_add_offset hα hβ lam _ hj, mul_assoc]
  · rw [isNablaSolution_iff]
    intro h t ht
    have hsol := (isNablaSolution_iff _ _ _ _).mp
      (isNablaSolution_mul_nablaExp hα hβ hlam (x 0)) t ht
    have hEqOn : Set.EqOn (fun s ↦ x 0 * nablaExp α β lam s) x (timeScale α β) :=
      fun s hs ↦ (h s hs).symm
    rw [h t ht]
    exact hsol.congr hα hβ ht hEqOn

end Papers.arxiv_2606_02635
