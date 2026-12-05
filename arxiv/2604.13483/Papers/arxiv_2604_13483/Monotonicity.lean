/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Monotonicity Properties of Broximal Function Classes

Formalizes the monotonicity and non-monotonicity properties of the component classes
$\mathcal{F}_1(t)$, $\mathcal{F}_2(t)$, and Uniform Broximal Alignment
$\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t)$ from Appendix D.

## Main declarations

- `inF2_mono`: monotonicity $\mathcal{F}_2(t_1) \subseteq \mathcal{F}_2(t_2)$ for
  $0 \le t_1 \le t_2$.
- `nonmonotoneEx1Fun`, `inF1_nonmonotone_example1`: explicit five-point counterexample in
  $\mathcal{F}_1(1) \setminus \mathcal{F}_1(2)$.
- `nonmonotoneEx2Fun`, `inF1_nonmonotone_example2`: explicit three-point counterexample in
  $\mathcal{F}_1(3) \setminus \mathcal{F}_1(1)$.
- `inF1_not_monotone_forall`: for every pair $0 < t_1 < t_2$, neither
  $\mathcal{F}_1(t_1) \subseteq \mathcal{F}_1(t_2)$ nor
  $\mathcal{F}_1(t_2) \subseteq \mathcal{F}_1(t_1)$ holds in general.
- `inUniformBroximalAligned_mono`, `inUniformBroximalAligned_implies_as1`,
  `inUniformBroximalAligned_implies_inF1`: monotonicity of
  $\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t)$ and its inclusion in $\mathcal{F}_1(t)$.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Appendix D: `inF2_mono`.
- Appendix D: `nonmonotoneEx1Fun`, `inF1_nonmonotone_example1`,
  `nonmonotoneEx2Fun`, `inF1_nonmonotone_example2`, `inF1_not_monotone_forall`.
- Appendix D (`\label{sec:uba}` Theorem): `inUniformBroximalAligned_mono`,
  `inUniformBroximalAligned_implies_as1`, `inUniformBroximalAligned_implies_inF1`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

/-! ### Private two-dimensional Euclidean and finite-domain helpers -/

section Helpers

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma pt2_zero (a b : ℝ) : pt2 a b 0 = a := rfl

private lemma pt2_one (a b : ℝ) : pt2 a b 1 = b := rfl

private lemma pt2_ne_of_zero {a b c d : ℝ} (h : a ≠ c) : pt2 a b ≠ pt2 c d :=
  fun heq ↦ h (by simpa [pt2_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)

private lemma pt2_ne_of_one {a b c d : ℝ} (h : b ≠ d) : pt2 a b ≠ pt2 c d :=
  fun heq ↦ h (by simpa [pt2_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)

private lemma norm_sq_pt2_sub (a b c d : ℝ) :
    ‖pt2 a b - pt2 c d‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply, pt2_zero, pt2_zero, pt2_one, pt2_one]

private lemma inner_pt2_sub (a b c d e f : ℝ) :
    ⟪pt2 a b - pt2 c d, pt2 e f - pt2 c d⟫ = (a - c) * (e - c) + (b - d) * (f - d) := by
  rw [inner_fin2, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    pt2_zero, pt2_zero, pt2_zero, pt2_one, pt2_one, pt2_one]

private lemma norm_sub_le_iff_sq {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) :
    ‖x - y‖ ≤ t ↔ ‖x - y‖ ^ 2 ≤ t ^ 2 :=
  ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ by nlinarith [norm_nonneg (x - y)]⟩

private lemma lowerSemicontinuous_of_finite_effDom {E : Type*} [TopologicalSpace E] [T1Space E]
    {f : E → EReal} (hfin : (effDom f).Finite) :
    LowerSemicontinuous f := by
  intro x y hy
  have hclosed : IsClosed (effDom f \ {x}) := (hfin.subset sdiff_subset).isClosed
  have hnhds : (effDom f \ {x})ᶜ ∈ 𝓝 x := hclosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hnhds] with z hz
  by_cases hzx : z = x
  · rwa [hzx]
  · have hz_top : f z = ⊤ := by
      by_contra hne
      exact hz ⟨mem_effDom_iff.mpr hne, hzx⟩
    rw [hz_top]
    exact lt_of_lt_of_le hy le_top

end Helpers

/-! ### Monotonicity of function classes and Uniform Broximal Alignment -/

section Monotonicity

variable {d : ℕ}

/-- Monotonicity of $\mathcal{F}_2(t)$: if $0 \le t_1 \le t_2$, then
$\mathcal{F}_2(t_1) \subseteq \mathcal{F}_2(t_2)$. -/
theorem inF2_mono {X : Matrix (Fin d) (Fin d) ℝ} {t₁ t₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (h : InF2 X t₁ f) :
    InF2 X t₂ f := by
  obtain ⟨hprop, has2⟩ := inF2_iff.mp h
  rw [inF2_iff]
  refine ⟨hprop, satisfiesAs2_iff.mpr fun x hx hbrox2 ↦ ?_⟩
  have hx_brox2 : x ∈ brox X t₂ f x := by rw [hbrox2]; exact mem_singleton x
  have hbrox1 : brox X t₁ f x = {x} := by
    ext z
    rw [mem_singleton_iff]
    constructor
    · intro hz1
      have hz2 : z ∈ brox X t₂ f x := by
        rw [mem_brox_iff] at hz1 hx_brox2 ⊢
        exact ⟨xBall_subset_xBall X x ht hz1.1,
          fun y hy ↦ le_trans (hz1.2 x (self_mem_xBall X x ht₁)) (hx_brox2.2 y hy)⟩
      rwa [hbrox2, mem_singleton_iff] at hz2
    · intro hzx
      rw [hzx, mem_brox_iff]
      rw [mem_brox_iff] at hx_brox2
      exact ⟨self_mem_xBall X x ht₁, fun y hy ↦ hx_brox2.2 y (xBall_subset_xBall X x ht hy)⟩
  exact (satisfiesAs2_iff.mp has2) x hx hbrox1

private noncomputable def staircaseFun (t₁ t₂ : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if x = pt2 ((m : ℝ) * t₁) t₂ then ((1 / 2 : ℝ) : EReal)
    else if h : ∃ k ≤ m, x = pt2 ((k : ℝ) * t₁) 0 then ((h.choose : ℝ) : EReal)
    else ⊤

private lemma staircaseFun_props {t₁ t₂ : ℝ} {m : ℕ}
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (hm_gt : t₂ < (m : ℝ) * t₁) :
    InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₁ (staircaseFun t₁ t₂ m) ∧
      LowerSemicontinuous (staircaseFun t₁ t₂ m) ∧
      ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₂ (staircaseFun t₁ t₂ m) := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ ht
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ pt2 ((k : ℝ) * t₁) 0
  let q : EuclideanSpace ℝ (Fin 2) := pt2 ((m : ℝ) * t₁) t₂
  let f := staircaseFun t₁ t₂ m
  have hp_inj : Function.Injective p := fun j k hjk ↦ by
    have h0 : (j : ℝ) * t₁ = (k : ℝ) * t₁ := by
      simpa [p, pt2_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hjk
    exact Nat.cast_injective (mul_right_cancel₀ ht₁.ne' h0)
  have hp_ne_q : ∀ k, p k ≠ q := fun k ↦ pt2_ne_of_one ht₂.ne
  have hfq : f q = ((1 / 2 : ℝ) : EReal) := by
    classical simp [f, staircaseFun, q]
  have hfp : ∀ k ≤ m, f (p k) = ((k : ℝ) : EReal) := fun k hk ↦ by
    classical
    have hex : ∃ j ≤ m, p k = p j := ⟨k, hk, rfl⟩
    dsimp [f, staircaseFun, p, q]
    split_ifs with h1
    · exact absurd h1 (hp_ne_q k)
    · exact congrArg (fun n : ℕ ↦ ((n : ℝ) : EReal)) (hp_inj hex.choose_spec.2).symm
  have hdom_cases : ∀ x ∈ effDom f, x = q ∨ ∃ k ≤ m, x = p k := by
    intro x hx
    rw [mem_effDom_iff] at hx
    classical
    by_cases hxq : x = q
    · exact Or.inl hxq
    · by_cases hex : ∃ k ≤ m, x = p k
      · exact Or.inr hex
      · exfalso
        dsimp [f, staircaseFun, p, q] at hx
        split_ifs at hx with h1
        · exact hxq h1
        · exact hx rfl
  have hdom_fin : (effDom f).Finite := by
    refine ((finite_le_nat m).image p |>.insert q).subset fun x hx ↦ ?_
    rcases hdom_cases x hx with rfl | ⟨k, hk, rfl⟩
    · exact mem_insert q _
    · exact mem_insert_of_mem q ⟨k, hk, rfl⟩
  have hprop : VariationalAnalysis.IsProperPotential f := by
    rw [VariationalAnalysis.isProperPotential_iff]
    refine ⟨fun z ↦ ?_, p 0, by rw [hfp 0 (Nat.zero_le m)]; exact EReal.coe_ne_top _⟩
    classical dsimp [f, staircaseFun]
    split_ifs
    · exact EReal.coe_ne_bot _
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hmin : globalMinimizers f = {p 0} := by
    ext x
    rw [mem_globalMinimizers_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx_top, hx_min⟩
      have hle : f x ≤ ((0 : ℝ) : EReal) := by
        simpa [hfp 0 (Nat.zero_le m)] using hx_min (p 0)
      rcases hdom_cases x (mem_effDom_iff.mpr hx_top) with rfl | ⟨k, hk, rfl⟩
      · rw [hfq] at hle; exact absurd (EReal.coe_le_coe_iff.mp hle) (by norm_num)
      · rw [hfp k hk] at hle
        have hkz : k = 0 := Nat.cast_eq_zero.mp (le_antisymm (EReal.coe_le_coe_iff.mp hle)
          (Nat.cast_nonneg k))
        rw [hkz]
    · rintro rfl
      refine ⟨by rw [hfp 0 (Nat.zero_le m)]; exact EReal.coe_ne_top _, fun y ↦ ?_⟩
      rw [hfp 0 (Nat.zero_le m)]
      by_cases hyd : y ∈ effDom f
      · rcases hdom_cases y hyd with rfl | ⟨k, hk, rfl⟩
        · rw [hfq]; exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
        · rw [hfp k hk]; exact_mod_cast Nat.cast_nonneg k
      · rw [mem_effDom_iff, not_not] at hyd; rw [hyd]; exact le_top
  have hF1 : InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₁ f := by
    rw [inF1_iff]
    refine ⟨hprop, satisfiesAs1_iff.mpr ⟨p 0, satisfiesAs1At_iff.mpr ⟨by rw [hmin]; rfl, ?_⟩⟩⟩
    intro x hx u hu
    have hu_dom : u ∈ effDom f := mem_effDom_of_mem_brox ht₁.le hx.1 hu
    have hu_ball : ‖u - x‖ ^ 2 ≤ t₁ ^ 2 := by
      have hb := (mem_brox_iff.mp hu).1
      rwa [mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₁.le] at hb
    have hx_far : t₁ ^ 2 < ‖x - p 0‖ ^ 2 := by
      have hnot := hx.2
      rw [mem_globalMinimizers_add_xBall_iff] at hnot
      have hp0_not : p 0 ∉ xBall 1 x t₁ := fun hb ↦ hnot ⟨p 0, by rw [hmin]; rfl, hb⟩
      rw [mem_xBall_iff, xNorm_one, norm_sub_rev, norm_sub_le_iff_sq ht₁.le] at hp0_not
      exact lt_of_not_ge hp0_not
    rcases hdom_cases x hx.1 with rfl | ⟨k, hk, rfl⟩
    · rcases hdom_cases u hu_dom with rfl | ⟨j, -, rfl⟩
      · rw [sub_self, xInner_zero_left]
      · exfalso
        rw [norm_sq_pt2_sub] at hu_ball
        nlinarith [sq_nonneg ((j : ℝ) * t₁ - (m : ℝ) * t₁)]
    · have hk_ge : 2 ≤ k := by
        rw [norm_sq_pt2_sub, Nat.cast_zero, zero_mul] at hx_far
        by_contra hlt
        have hk_le : k ≤ 1 := by omega
        interval_cases k <;> simp at hx_far
        linarith [sq_nonneg t₁]
      have hk1 : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
      rcases hdom_cases u hu_dom with rfl | ⟨j, hj, rfl⟩
      · exfalso
        rw [norm_sq_pt2_sub] at hu_ball
        nlinarith [sq_nonneg ((m : ℝ) * t₁ - (k : ℝ) * t₁)]
      · have hpkm_ball : p (k - 1) ∈ xBall 1 (p k) t₁ := by
          rw [mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₁.le, norm_sq_pt2_sub, hcast]
          nlinarith
        have hj_le : j ≤ k - 1 := by
          have hle := (mem_brox_iff.mp hu).2 (p (k - 1)) hpkm_ball
          rw [hfp j hj, hfp (k - 1) (by omega), EReal.coe_le_coe_iff] at hle
          exact Nat.cast_le.mp hle
        have hj_ge : k - 1 ≤ j := by
          rw [norm_sq_pt2_sub] at hu_ball
          have hdiff : ((j : ℝ) - k) ^ 2 ≤ 1 := by nlinarith [sq_pos_of_pos ht₁]
          have hjk : (k : ℝ) - 1 ≤ j := by nlinarith
          exact Nat.cast_le.mp (hcast.symm ▸ hjk)
        have hjeq : j = k - 1 := le_antisymm hj_le hj_ge
        subst hjeq
        rw [xInner_one, inner_pt2_sub, Nat.cast_zero, zero_mul, hcast]
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge
        nlinarith [sq_pos_of_pos ht₁]
  have hnot_F2 : ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₂ f := by
    intro h2
    obtain ⟨xStar, hxStar⟩ := satisfiesAs1_iff.mp (inF1_iff.mp h2).2
    rw [satisfiesAs1At_iff] at hxStar
    have hxStar_eq : xStar = p 0 := by have hm := hxStar.1; rwa [hmin, mem_singleton_iff] at hm
    have hpm_dom : p m ∈ effDom f :=
      mem_effDom_iff.mpr (by rw [hfp m le_rfl]; exact EReal.coe_ne_top _)
    have hpm_not : p m ∉ globalMinimizers f + xBall 1 0 t₂ := by
      rw [mem_globalMinimizers_add_xBall_iff]
      rintro ⟨z, hzMin, hzBall⟩
      rw [hmin, mem_singleton_iff] at hzMin
      rw [hzMin, mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₂.le, norm_sq_pt2_sub,
        Nat.cast_zero, zero_mul] at hzBall
      nlinarith
    have hq_brox : q ∈ brox 1 t₂ f (p m) := by
      rw [mem_brox_iff]
      refine ⟨by
          rw [mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₂.le, norm_sq_pt2_sub]; nlinarith,
        fun y hy ↦ ?_⟩
      by_cases hyd : y ∈ effDom f
      · rcases hdom_cases y hyd with rfl | ⟨k, hk, rfl⟩
        · exact le_rfl
        · have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hkz : k = 0 := by omega
            rw [hkz, mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₂.le, norm_sq_pt2_sub,
              Nat.cast_zero, zero_mul] at hy
            nlinarith
          rw [hfq, hfp k hk, EReal.coe_le_coe_iff]
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
          linarith
      · rw [mem_effDom_iff, not_not] at hyd; rw [hyd]; exact le_top
    have hineq := hxStar.2 (p m) ⟨hpm_dom, hpm_not⟩ q hq_brox
    rw [hxStar_eq, xInner_one, inner_pt2_sub, Nat.cast_zero, zero_mul] at hineq
    nlinarith
  exact ⟨hF1, lowerSemicontinuous_of_finite_effDom hdom_fin, hnot_F2⟩

private noncomputable def threePtFun (r δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if x = pt2 0 0 then 0
    else if x = pt2 r 0 then ((1 : ℝ) : EReal)
    else if x = pt2 r δ then ((1 / 10 : ℝ) : EReal)
    else ⊤

private lemma threePtFun_props {t₁ t₂ r δ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hr : t₁ < r) (hδ_pos : 0 < δ) (hδ_le : δ ≤ t₁) (hsq : r ^ 2 + δ ^ 2 ≤ t₂ ^ 2) :
    InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₂ (threePtFun r δ) ∧
      LowerSemicontinuous (threePtFun r δ) ∧
      ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₁ (threePtFun r δ) := by
  have hr_pos : 0 < r := lt_trans ht₁ hr
  let q0 := pt2 0 0
  let q1 := pt2 r 0
  let q2 := pt2 r δ
  let f := threePtFun r δ
  have hq1_ne_q0 : q1 ≠ q0 := pt2_ne_of_zero hr_pos.ne'
  have hq2_ne_q0 : q2 ≠ q0 := pt2_ne_of_zero hr_pos.ne'
  have hq2_ne_q1 : q2 ≠ q1 := pt2_ne_of_one hδ_pos.ne'
  have hq0 : f q0 = 0 := by classical simp [f, threePtFun, q0]
  have hq1 : f q1 = ((1 : ℝ) : EReal) := by
    classical simp [f, threePtFun, q1, pt2_ne_of_zero hr_pos.ne']
  have hq2 : f q2 = ((1 / 10 : ℝ) : EReal) := by
    classical simp [f, threePtFun, q2, pt2_ne_of_zero hr_pos.ne', pt2_ne_of_one hδ_pos.ne']
  have hdom_sub : effDom f ⊆ ({q0, q1, q2} : Set _) := by
    intro x hx
    rw [mem_effDom_iff] at hx
    classical
    by_cases h0 : x = q0
    · simp [h0]
    · by_cases h1 : x = q1
      · simp [h1]
      · by_cases h2 : x = q2
        · simp [h2]
        · exfalso; exact hx (by simp [f, threePtFun, q0, q1, q2, h0, h1, h2])
  have hprop : VariationalAnalysis.IsProperPotential f := by
    rw [VariationalAnalysis.isProperPotential_iff]
    refine ⟨fun z ↦ ?_, q0, by rw [hq0]; exact EReal.zero_ne_top⟩
    classical dsimp [f, threePtFun]
    split_ifs
    · exact EReal.zero_ne_bot
    · exact EReal.coe_ne_bot _
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  have hmin : globalMinimizers f = {q0} := by
    ext x
    rw [mem_globalMinimizers_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx_top, hx_min⟩
      have hle : f x ≤ 0 := by simpa [hq0] using hx_min q0
      rcases hdom_sub (mem_effDom_iff.mpr hx_top) with rfl | rfl | rfl
      · rfl
      · rw [hq1] at hle; exact absurd (EReal.coe_le_coe_iff.mp hle) (by norm_num)
      · rw [hq2] at hle; exact absurd (EReal.coe_le_coe_iff.mp hle) (by norm_num)
    · rintro rfl
      refine ⟨by rw [hq0]; exact EReal.zero_ne_top, fun y ↦ ?_⟩
      rw [hq0]
      by_cases hyd : y ∈ effDom f
      · rcases hdom_sub hyd with rfl | rfl | rfl
        · rw [hq0]
        · rw [hq1]; exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1)
        · rw [hq2]; exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 10)
      · rw [mem_effDom_iff, not_not] at hyd; rw [hyd]; exact le_top
  have hF2 : InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₂ f := by
    rw [inF1_iff]
    refine ⟨hprop, satisfiesAs1_iff.mpr ⟨q0, satisfiesAs1At_iff.mpr ⟨by rw [hmin]; rfl, ?_⟩⟩⟩
    intro x hx
    exfalso; apply hx.2
    rw [mem_globalMinimizers_add_xBall_iff]
    refine ⟨q0, by rw [hmin]; rfl, ?_⟩
    rw [mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₂.le]
    rcases hdom_sub hx.1 with rfl | rfl | rfl <;> rw [norm_sq_pt2_sub] <;> nlinarith
  have hnot_F1 : ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₁ f := by
    intro h1
    obtain ⟨xStar, hxStar⟩ := satisfiesAs1_iff.mp (inF1_iff.mp h1).2
    rw [satisfiesAs1At_iff] at hxStar
    have hxStar_eq : xStar = q0 := by
      have hm := hxStar.1; rwa [hmin, mem_singleton_iff] at hm
    have hq1_dom : q1 ∈ effDom f := by rw [mem_effDom_iff, hq1]; exact EReal.coe_ne_top _
    have hq1_not : q1 ∉ globalMinimizers f + xBall 1 0 t₁ := by
      rw [mem_globalMinimizers_add_xBall_iff]
      rintro ⟨z, hzMin, hzBall⟩
      rw [hmin, mem_singleton_iff] at hzMin
      rw [hzMin, mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₁.le, norm_sq_pt2_sub] at hzBall
      nlinarith
    have hq2_brox : q2 ∈ brox 1 t₁ f q1 := by
      rw [mem_brox_iff]
      refine ⟨by
          rw [mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₁.le, norm_sq_pt2_sub]; nlinarith,
        fun y hy ↦ ?_⟩
      by_cases hyd : y ∈ effDom f
      · rcases hdom_sub hyd with rfl | rfl | rfl
        · exfalso
          rw [mem_xBall_iff, xNorm_one, norm_sub_le_iff_sq ht₁.le, norm_sq_pt2_sub] at hy
          nlinarith
        · rw [hq2, hq1]; exact_mod_cast (by norm_num : (1 / 10 : ℝ) ≤ 1)
        · exact le_rfl
      · rw [mem_effDom_iff, not_not] at hyd; rw [hyd]; exact le_top
    have hineq := hxStar.2 q1 ⟨hq1_dom, hq1_not⟩ q2 hq2_brox
    rw [hxStar_eq, xInner_one, inner_pt2_sub] at hineq
    nlinarith
  exact ⟨hF2, lowerSemicontinuous_of_finite_effDom ((toFinite _).subset hdom_sub), hnot_F1⟩

/-- Explicit five-point function on $\mathbb{R}^2$ belonging to $\mathcal{F}_1(1)$ but not to
$\mathcal{F}_1(2)$. -/
noncomputable def nonmonotoneEx1Fun (x : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if x = WithLp.toLp 2 ![0, 0] then 0
    else if x = WithLp.toLp 2 ![1, 0] then ((1 : ℝ) : EReal)
    else if x = WithLp.toLp 2 ![2, 0] then ((2 : ℝ) : EReal)
    else if x = WithLp.toLp 2 ![3, 0] then ((3 : ℝ) : EReal)
    else if x = WithLp.toLp 2 ![3, 2] then ((1 / 2 : ℝ) : EReal)
    else ⊤

/-- Definitional evaluation of `nonmonotoneEx1Fun`. -/
theorem nonmonotoneEx1Fun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonmonotoneEx1Fun x = by
      classical
      exact if x = WithLp.toLp 2 ![0, 0] then 0
        else if x = WithLp.toLp 2 ![1, 0] then ((1 : ℝ) : EReal)
        else if x = WithLp.toLp 2 ![2, 0] then ((2 : ℝ) : EReal)
        else if x = WithLp.toLp 2 ![3, 0] then ((3 : ℝ) : EReal)
        else if x = WithLp.toLp 2 ![3, 2] then ((1 / 2 : ℝ) : EReal)
        else ⊤ := by rfl

/-- The five-point counterexample belongs to $\mathcal{F}_1(1)$ and is lower semicontinuous, yet
fails to belong to $\mathcal{F}_1(2)$. -/
theorem inF1_nonmonotone_example1 :
    InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 nonmonotoneEx1Fun ∧
      LowerSemicontinuous nonmonotoneEx1Fun ∧
      ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 nonmonotoneEx1Fun := by
  have heq : nonmonotoneEx1Fun = staircaseFun 1 2 3 := by
    ext x
    classical
    have hstair_p : ∀ k : ℕ, k ≤ 3 →
        staircaseFun 1 2 3 (pt2 (k : ℝ) 0) = ((k : ℝ) : EReal) := by
      intro k hk
      dsimp [staircaseFun]
      have hne : pt2 (k : ℝ) 0 ≠ pt2 (((3 : ℕ) : ℝ) * 1) 2 := pt2_ne_of_one (by norm_num)
      have hex : ∃ j : ℕ, j ≤ 3 ∧ pt2 (k : ℝ) 0 = pt2 ((j : ℝ) * 1) 0 := ⟨k, hk, by simp⟩
      split_ifs with hq
      · exact absurd hq hne
      · have h0 : (k : ℝ) = (hex.choose : ℝ) := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hex.choose_spec.2
          simpa [pt2_zero] using this
        have hkeq : k = hex.choose := Nat.cast_injective h0
        rw [← hkeq]
    have hstair_q : staircaseFun 1 2 3 (pt2 3 2) = ((1 / 2 : ℝ) : EReal) := by
      dsimp [staircaseFun]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by simp : pt2 3 2 = pt2 (((3 : ℕ) : ℝ) * 1) 2) h
    have hs0 : staircaseFun 1 2 3 (pt2 0 0) = 0 := by simpa using hstair_p 0 (by norm_num)
    have hs1 : staircaseFun 1 2 3 (pt2 1 0) = ((1 : ℝ) : EReal) := by
      simpa using hstair_p 1 (by norm_num)
    have hs2 : staircaseFun 1 2 3 (pt2 2 0) = ((2 : ℝ) : EReal) := by
      simpa using hstair_p 2 (by norm_num)
    have hs3 : staircaseFun 1 2 3 (pt2 3 0) = ((3 : ℝ) : EReal) := by
      simpa using hstair_p 3 (by norm_num)
    rw [nonmonotoneEx1Fun_apply]
    change (if x = pt2 0 0 then 0
      else if x = pt2 1 0 then ((1 : ℝ) : EReal)
      else if x = pt2 2 0 then ((2 : ℝ) : EReal)
      else if x = pt2 3 0 then ((3 : ℝ) : EReal)
      else if x = pt2 3 2 then ((1 / 2 : ℝ) : EReal)
      else ⊤) = _
    by_cases hx0 : x = pt2 0 0
    · rw [hx0, hs0]; simp
    · by_cases hx1 : x = pt2 1 0
      · rw [hx1, hs1]; simp [pt2_ne_of_zero (by norm_num : (1 : ℝ) ≠ 0)]
      · by_cases hx2 : x = pt2 2 0
        · rw [hx2, hs2]
          simp [pt2_ne_of_zero (by norm_num : (2 : ℝ) ≠ 0),
            pt2_ne_of_zero (by norm_num : (2 : ℝ) ≠ 1)]
        · by_cases hx3 : x = pt2 3 0
          · rw [hx3, hs3]
            simp [pt2_ne_of_zero (by norm_num : (3 : ℝ) ≠ 0),
              pt2_ne_of_zero (by norm_num : (3 : ℝ) ≠ 1),
              pt2_ne_of_zero (by norm_num : (3 : ℝ) ≠ 2)]
          · by_cases hx4 : x = pt2 3 2
            · rw [hx4, hstair_q]; simp [pt2_ne_of_one (by norm_num : (2 : ℝ) ≠ 0)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hx2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hx3),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hx4)]
              dsimp [staircaseFun]
              split_ifs with hq
              · exact absurd (by simpa using hq) hx4
              · rename_i hd
                exfalso
                obtain ⟨hk_le, hxk⟩ := hd.choose_spec
                interval_cases hd.choose
                · exact hx0 (by simpa using hxk)
                · exact hx1 (by simpa using hxk)
                · exact hx2 (by simpa using hxk)
                · exact hx3 (by simpa using hxk)
              · rfl
  rw [heq]
  exact staircaseFun_props zero_lt_one one_lt_two (by norm_num)

/-- Explicit three-point function on $\mathbb{R}^2$ belonging to $\mathcal{F}_1(3)$ but not to
$\mathcal{F}_1(1)$. -/
noncomputable def nonmonotoneEx2Fun (x : EuclideanSpace ℝ (Fin 2)) : EReal := by
  classical
  exact if x = WithLp.toLp 2 ![0, 0] then 0
    else if x = WithLp.toLp 2 ![2, 0] then ((1 : ℝ) : EReal)
    else if x = WithLp.toLp 2 ![2, 1] then ((1 / 10 : ℝ) : EReal)
    else ⊤

/-- Definitional evaluation of `nonmonotoneEx2Fun`. -/
theorem nonmonotoneEx2Fun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    nonmonotoneEx2Fun x = by
      classical
      exact if x = WithLp.toLp 2 ![0, 0] then 0
        else if x = WithLp.toLp 2 ![2, 0] then ((1 : ℝ) : EReal)
        else if x = WithLp.toLp 2 ![2, 1] then ((1 / 10 : ℝ) : EReal)
        else ⊤ := by rfl

/-- The three-point counterexample belongs to $\mathcal{F}_1(3)$ and is lower semicontinuous, yet
fails to belong to $\mathcal{F}_1(1)$. -/
theorem inF1_nonmonotone_example2 :
    InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 nonmonotoneEx2Fun ∧
      LowerSemicontinuous nonmonotoneEx2Fun ∧
      ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 nonmonotoneEx2Fun := by
  have heq : nonmonotoneEx2Fun = threePtFun 2 1 := rfl
  rw [heq]
  exact threePtFun_props zero_lt_one (by norm_num) one_lt_two zero_lt_one le_rfl (by norm_num)

/-- For any pair of positive radii $0 < t_1 < t_2$, neither $\mathcal{F}_1(t_1) \subseteq
\mathcal{F}_1(t_2)$ nor $\mathcal{F}_1(t_2) \subseteq \mathcal{F}_1(t_1)$ holds in general. -/
theorem inF1_not_monotone_forall {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    (∃ f : EuclideanSpace ℝ (Fin 2) → EReal,
        InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₁ f ∧
          LowerSemicontinuous f ∧
          ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₂ f) ∧
      (∃ f : EuclideanSpace ℝ (Fin 2) → EReal,
        InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₂ f ∧
          LowerSemicontinuous f ∧
          ¬ InF1 (1 : Matrix (Fin 2) (Fin 2) ℝ) t₁ f) := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ ht
  constructor
  · let m : ℕ := Nat.floor (t₂ / t₁) + 1
    have hm_gt : t₂ < (m : ℝ) * t₁ := (div_lt_iff₀ ht₁).mp
      (by dsimp [m]; push_cast; exact Nat.lt_floor_add_one (t₂ / t₁))
    obtain ⟨h1, hlsc, h2⟩ := staircaseFun_props ht₁ ht hm_gt
    exact ⟨staircaseFun t₁ t₂ m, h1, hlsc, h2⟩
  · let r : ℝ := (t₁ + t₂) / 2
    have hr_gt : t₁ < r := by dsimp [r]; linarith
    have hr_lt : r < t₂ := by dsimp [r]; linarith
    have hdiff_pos : 0 < t₂ ^ 2 - r ^ 2 := by nlinarith
    let δ : ℝ := min t₁ (Real.sqrt (t₂ ^ 2 - r ^ 2))
    have hδ_pos : 0 < δ := lt_min ht₁ (Real.sqrt_pos.mpr hdiff_pos)
    have hδ_sq : r ^ 2 + δ ^ 2 ≤ t₂ ^ 2 := by
      have h1 : δ ^ 2 ≤ Real.sqrt (t₂ ^ 2 - r ^ 2) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2
      rw [Real.sq_sqrt hdiff_pos.le] at h1; linarith
    obtain ⟨h1, hlsc, h2⟩ := threePtFun_props ht₁ ht₂ hr_gt hδ_pos (min_le_left _ _) hδ_sq
    exact ⟨threePtFun r δ, h1, hlsc, h2⟩

/-- Monotonicity of Uniform Broximal Alignment: if $t \le t'$, then
$\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t) \subseteq
\mathcal{F}_{\mathbf{X}}^{\mathrm{UBA}}(t')$. -/
theorem inUniformBroximalAligned_mono {X : Matrix (Fin d) (Fin d) ℝ} {t t' : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (ht : t ≤ t') (h : InUniformBroximalAligned X t f) :
    InUniformBroximalAligned X t' f := by
  rw [inUniformBroximalAligned_iff] at h ⊢
  obtain ⟨hprop, hlsc, xStar, hxStar, halign⟩ := h
  refine ⟨hprop, hlsc, xStar, hxStar, fun x hx z hz hfz ↦ ?_⟩
  refine halign x ⟨hx.1, fun hx_in ↦ hx.2 ?_⟩ z hz hfz
  rw [mem_globalMinimizers_add_xBall_iff] at hx_in ⊢
  obtain ⟨w, hwMin, hwBall⟩ := hx_in
  exact ⟨w, hwMin, xBall_subset_xBall X x ht hwBall⟩

/-- Uniform Broximal Alignment at radius $t \ge 0$ implies the broximal alignment inequality
`SatisfiesAs1 X t f`. -/
theorem inUniformBroximalAligned_implies_as1 {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (ht : 0 ≤ t) (h : InUniformBroximalAligned X t f) :
    SatisfiesAs1 X t f := by
  obtain ⟨-, -, xStar, hxStar, halign⟩ := inUniformBroximalAligned_iff.mp h
  rw [satisfiesAs1_iff]
  refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar, fun x hx u hu ↦ ?_⟩⟩
  exact halign x hx u (mem_effDom_of_mem_brox ht hx.1 hu) (apply_le_of_mem_brox ht hu)

/-- Uniform Broximal Alignment at radius $t \ge 0$ implies membership in $\mathcal{F}_1(t)$. -/
theorem inUniformBroximalAligned_implies_inF1 {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (ht : 0 ≤ t) (h : InUniformBroximalAligned X t f) :
    InF1 X t f :=
  inF1_iff.mpr ⟨(inUniformBroximalAligned_iff.mp h).1, inUniformBroximalAligned_implies_as1 ht h⟩

end Monotonicity

end Papers.arxiv_2604_13483
