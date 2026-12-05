module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21872.AnchorExistence
public import Papers.arxiv_2610_21872.ExponentialFamily

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Three-Fiber Reduction and Perturbed Linear System Solver

Preliminary three-fiber reduction and perturbative $d \times d$ linear system solver for the proof
of Theorem 1 in Section 4 (`\label{s:Proof}`, lines 1008–1083) of Justin Bec,
Thomas Le Corre, and Aurélien Garivier, *On Minimum Divergence for Distribution Reconstruction*
(`arXiv:2610.21872`).

## Main declarations

* `deriv_fLegendreDualAux_eq_of_fiber_three`: preliminary 3-fiber reduction showing that if some
  value $V \in \mathbb{R}^k$ is attained at least three times by $(T^1, \dots, T^k)$, then $h'$
  is constant on $(0, \infty)$.
* `exists_pos_solution_perturbed_linear_system`: perturbative $d \times d$ linear system solver
  yielding $1 + y_q > 0$ for small $\varepsilon > 0$.

## Source correspondence

* `preprint.tex`: `\label{s:Proof}` (lines 1008–1035, 1073–1083).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2610_21872

/-! ### 1. Preliminary 3-fiber reduction -/

section FiberThree

private lemma sum_four_eq {X : Finset ℝ} {z₁ z₂ z₃ z₄ : ↥X}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h14 : z₁ ≠ z₄)
    (h23 : z₂ ≠ z₃) (h24 : z₂ ≠ z₄) (h34 : z₃ ≠ z₄)
    (hmem : ∀ z : ↥X, z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄) (φ : ↥X → ℝ) :
    (∑ z : ↥X, φ z) = φ z₁ + φ z₂ + φ z₃ + φ z₄ := by
  have huniv : (Finset.univ : Finset ↥X) = {z₁, z₂, z₃, z₄} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hmem z
  rw [huniv, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
  ring

private lemma apply_eq_of_mem_finiteMomentSpan_of_nonconstMoments_eq {k : ℕ}
    {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) {X : Finset ℝ}
    {x y : ↥X} (hxy : nonconstMoments T x.1 = nonconstMoments T y.1)
    {g : ↥X → ℝ} (hg : g ∈ finiteMomentSpan T X) :
    g x = g y := by
  obtain ⟨θ, rfl⟩ := mem_finiteMomentSpan_iff.mp hg
  dsimp only
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hT0 x.1, hT0 y.1, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := congr_fun hxy j
  simp only [nonconstMoments_apply] at hj
  rw [hj]

private lemma exists_anchoredConfig_fiber_three {k : ℕ}
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    {V : Fin k → ℝ} {x₁ x₂ x₃ x₄ : ℝ}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hV1 : nonconstMoments T x₁ = V) (hV2 : nonconstMoments T x₂ = V)
    (hV3 : nonconstMoments T x₃ = V) {j : Fin k} (hx₄V : T j.succ x₄ ≠ V j)
    {s u : ℝ} :
    let X : Finset ℝ := {x₁, x₂, x₃, x₄}
    ∃ c : AnchoredConfig f T, c.X = X ∧
      ∀ (y₁ y₂ y₃ : ↥c.X), y₁.1 = x₁ → y₂.1 = x₂ → y₃.1 = x₃ →
        c.nuStar y₁ * |s - 1| + c.nuStar y₂ * |u - 1| < c.nuStar y₃ := by
  intro X
  have hTj1 : T j.succ x₁ = V j := by simpa using congr_fun hV1 j
  have hTj2 : T j.succ x₂ = V j := by simpa using congr_fun hV2 j
  have hTj3 : T j.succ x₃ = V j := by simpa using congr_fun hV3 j
  have h14 : x₁ ≠ x₄ := fun h ↦ hx₄V (h ▸ hTj1)
  have h24 : x₂ ≠ x₄ := fun h ↦ hx₄V (h ▸ hTj2)
  have h34 : x₃ ≠ x₄ := fun h ↦ hx₄V (h ▸ hTj3)
  let z₁ : ↥X := ⟨x₁, by simp [X]⟩
  let z₂ : ↥X := ⟨x₂, by simp [X]⟩
  let z₃ : ↥X := ⟨x₃, by simp [X]⟩
  let z₄ : ↥X := ⟨x₄, by simp [X]⟩
  have hz12 : z₁ ≠ z₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have hz13 : z₁ ≠ z₃ := fun h ↦ h13 (congrArg Subtype.val h)
  have hz14 : z₁ ≠ z₄ := fun h ↦ h14 (congrArg Subtype.val h)
  have hz23 : z₂ ≠ z₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have hz24 : z₂ ≠ z₄ := fun h ↦ h24 (congrArg Subtype.val h)
  have hz34 : z₃ ≠ z₄ := fun h ↦ h34 (congrArg Subtype.val h)
  have hz_mem : ∀ z : ↥X, z = z₁ ∨ z = z₂ ∨ z = z₃ ∨ z = z₄ := fun z ↦ by
    have hz := z.2
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Subtype.ext_iff, z₁, z₂, z₃, z₄]
    exact hz
  by_cases hf2 : deriv (deriv f) 1 = 0
  · let y : Fin 4 → ℝ := ![x₁, x₂, x₃, x₄]
    have hy0 : y 0 = x₁ := rfl
    have hy1 : y 1 = x₂ := rfl
    have hy2 : y 2 = x₃ := rfl
    have hy3 : y 3 = x₄ := rfl
    have hT34 : T j.succ x₃ ≠ T j.succ x₄ := fun h ↦ hx₄V (h.symm.trans hTj3)
    let κ : Fin 4 := if T j.succ x₃ < T j.succ x₄ then 2 else 3
    let Λ : Fin 4 := if T j.succ x₃ < T j.succ x₄ then 3 else 2
    have hT_lt : T j.succ (y κ) < T j.succ (y Λ) := by
      by_cases hlt : T j.succ x₃ < T j.succ x₄
      · simp [κ, Λ, hlt, hy2, hy3]
      · have hgt : T j.succ x₄ < T j.succ x₃ := lt_of_le_of_ne (not_lt.mp hlt) hT34.symm
        simp [κ, Λ, hlt, hy2, hy3, hgt]
    obtain ⟨θ₀, θ₁, _, hm_all, _, hanch⟩ := exists_nondegenerate_anchor hf hf1 y j κ Λ hT_lt
    let θ : Fin (k + 1) → ℝ := Fin.cons θ₀ (Pi.single j θ₁)
    have hdot (x : ℝ) : ∑ l : Fin (k + 1), θ l * T l x = θ₀ + θ₁ * T j.succ x := by
      rw [Fin.sum_univ_succ]
      simp only [θ, Fin.cons_zero, Fin.cons_succ, hT.apply_zero x, mul_one]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [hm]
      · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
    have hy_mem_X : ∀ i : Fin 4, y i ∈ X := fun i ↦ by
      fin_cases i <;> simp [y, X]
    have hyκ : y κ ∈ X := hy_mem_X κ
    have hyΛ : y Λ ∈ X := hy_mem_X Λ
    have hy_ne : y κ ≠ y Λ := fun h ↦ hT_lt.ne (congrArg (T j.succ) h)
    have hX_range : ∀ x ∈ X, x ∈ Set.range y := fun x hx ↦ by
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, hy0⟩
      · exact ⟨1, hy1⟩
      · exact ⟨2, hy2⟩
      · exact ⟨3, hy3⟩
    let A : Finset ↥X := {z₁, z₂}
    let B : Finset ↥X := ∅
    have hAB_disj : Disjoint A B := Finset.disjoint_empty_right A
    have hAB_union : A ∪ B = (Finset.univ.erase ⟨y κ, hyκ⟩).erase ⟨y Λ, hyΛ⟩ := by
      ext z
      simp only [A, B, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hlt : T j.succ x₃ < T j.succ x₄
      · have hκ' : (⟨y κ, hyκ⟩ : ↥X) = z₃ := Subtype.ext (by dsimp [z₃]; simp [κ, hlt, hy2])
        have hΛ' : (⟨y Λ, hyΛ⟩ : ↥X) = z₄ := Subtype.ext (by dsimp [z₄]; simp [Λ, hlt, hy3])
        rw [hκ', hΛ']
        rcases hz_mem z with rfl | rfl | rfl | rfl <;>
          simp [z₁, z₂, z₃, z₄, h13, h14, h23, h24, h13.symm, h14.symm, h23.symm, h24.symm]
      · have hκ' : (⟨y κ, hyκ⟩ : ↥X) = z₄ := Subtype.ext (by dsimp [z₄]; simp [κ, hlt, hy3])
        have hΛ' : (⟨y Λ, hyΛ⟩ : ↥X) = z₃ := Subtype.ext (by dsimp [z₃]; simp [Λ, hlt, hy2])
        rw [hκ', hΛ']
        rcases hz_mem z with rfl | rfl | rfl | rfl <;>
          simp [z₁, z₂, z₃, z₄, h13, h14, h23, h24, h13.symm, h14.symm, h23.symm, h24.symm]
    obtain ⟨δ, lamK, lamL, hδ_pos, hcontK, hcontL, hsol⟩ :=
      hanch X hX_range hyκ hyΛ A B hAB_disj hAB_union
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc 0 δ ×ˢ Set.Icc 0 δ :=
      ⟨⟨le_rfl, hδ_pos.le⟩, ⟨le_rfl, hδ_pos.le⟩⟩
    obtain ⟨hK0, hL0, _, _⟩ := hsol (0, 0) h0_mem
    let lam3 : ℝ → ℝ := fun ε ↦
      if T j.succ x₃ < T j.succ x₄ then lamK (ε, ε) else lamL (ε, ε)
    have hcont3 : Continuous lam3 := by
      by_cases hlt : T j.succ x₃ < T j.succ x₄
      · simp only [lam3, hlt, ↓reduceIte]
        exact hcontK.comp (continuous_id.prodMk continuous_id)
      · simp only [lam3, hlt, ↓reduceIte]
        exact hcontL.comp (continuous_id.prodMk continuous_id)
    have h30 : 0 < lam3 0 := by
      by_cases hlt : T j.succ x₃ < T j.succ x₄ <;> simp [lam3, hlt, hK0, hL0]
    have hm_X : ∀ x : ↥X,
        ∑ l : Fin (k + 1), θ l * T l x.1 ∈ fDerivRange f \ (deriv f '' fCriticalSet f) := by
      intro x
      obtain ⟨i, hi⟩ := hX_range x.1 x.2
      rw [← hi, hdot]
      exact hm_all i
    let p1 : ℝ := invFDeriv f (∑ l, θ l * T l x₁)
    let p2 : ℝ := invFDeriv f (∑ l, θ l * T l x₂)
    let p3 : ℝ := invFDeriv f (∑ l, θ l * T l x₃)
    have hp3_pos : 0 < p3 := invFDeriv_pos (hm_X z₃).1
    let C : ℝ := (p1 * |s - 1| + p2 * |u - 1|) / p3 + 1
    have hC_pos : 0 < C := by
      have hp1_nn : 0 ≤ p1 := (invFDeriv_pos (hm_X z₁).1).le
      have hp2_nn : 0 ≤ p2 := (invFDeriv_pos (hm_X z₂).1).le
      have hnum_nn : 0 ≤ p1 * |s - 1| + p2 * |u - 1| := by positivity
      have hdiv_nn : 0 ≤ (p1 * |s - 1| + p2 * |u - 1|) / p3 := div_nonneg hnum_nn hp3_pos.le
      dsimp [C]; linarith
    have hev3 : ∀ᶠ ε in 𝓝 (0 : ℝ), lam3 0 / 2 < lam3 ε :=
      (hcont3.tendsto 0).eventually (Ioi_mem_nhds (half_lt_self h30))
    obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.mem_nhds_iff.mp hev3
    set ε : ℝ := min δ (min (δ' / 2) ((lam3 0 / 2) / (2 * C)))
    have hε_pos : 0 < ε :=
      lt_min hδ_pos (lt_min (half_pos hδ'_pos) (div_pos (half_pos h30) (by linarith)))
    have hε_le_δ : ε ≤ δ := min_le_left _ _
    have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ' := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ'_pos))
    have hlam3_gt : lam3 0 / 2 < lam3 ε := hδ'_ball hε_ball
    have hε_mem : (ε, ε) ∈ Set.Icc 0 δ ×ˢ Set.Icc 0 δ :=
      ⟨⟨hε_pos.le, hε_le_δ⟩, ⟨hε_pos.le, hε_le_δ⟩⟩
    obtain ⟨hK_pos, hL_pos, hsum1, hsump⟩ := hsol (ε, ε) hε_mem
    have hsum1' : lamK (ε, ε) + lamL (ε, ε) + ε * A.card + ε * B.card = 1 := hsum1
    have hsump' :
        lamK (ε, ε) * invFDeriv f (∑ l, θ l * T l (y κ)) +
        lamL (ε, ε) * invFDeriv f (∑ l, θ l * T l (y Λ)) +
        ε * ∑ x ∈ A, invFDeriv f (∑ l, θ l * T l x.1) +
        ε * ∑ x ∈ B, invFDeriv f (∑ l, θ l * T l x.1) = 1 := by
      simpa only [θ, ← hdot] using hsump
    let c₀ := AnchoredConfig.ofNondegenerateAnchor θ X y κ Λ hyκ hyΛ hy_ne A B
      hAB_disj hAB_union hm_X lamK lamL ε ε hε_pos hε_pos hK_pos hL_pos hsum1' hsump'
    refine ⟨c₀, rfl, ?_⟩
    intro y₁ y₂ y₃ hy₁ hy₂ hy₃
    have hnu1 : c₀.nuStar y₁ = ε * p1 := by
      rw [AnchoredConfig.nuStar_def, AnchoredConfig.p_def]
      change c₀.lam ⟨y₁.1, y₁.2⟩ * invFDeriv f (∑ l, c₀.theta l * T l y₁.1) = ε * p1
      dsimp only [c₀]
      erw [AnchoredConfig.ofNondegenerateAnchor_lam, AnchoredConfig.ofNondegenerateAnchor_theta]
      have hneκ : x₁ ≠ y κ := by
        by_cases hlt : T j.succ x₃ < T j.succ x₄ <;> simp [κ, hlt, hy2, hy3, h13, h14]
      have hneΛ : x₁ ≠ y Λ := by
        by_cases hlt : T j.succ x₃ < T j.succ x₄ <;> simp [Λ, hlt, hy2, hy3, h13, h14]
      dsimp only [p1]
      simp [hy₁, hneκ, hneΛ]
    have hnu2 : c₀.nuStar y₂ = ε * p2 := by
      rw [AnchoredConfig.nuStar_def, AnchoredConfig.p_def]
      change c₀.lam ⟨y₂.1, y₂.2⟩ * invFDeriv f (∑ l, c₀.theta l * T l y₂.1) = ε * p2
      dsimp only [c₀]
      erw [AnchoredConfig.ofNondegenerateAnchor_lam, AnchoredConfig.ofNondegenerateAnchor_theta]
      have hneκ : x₂ ≠ y κ := by
        by_cases hlt : T j.succ x₃ < T j.succ x₄ <;> simp [κ, hlt, hy2, hy3, h23, h24]
      have hneΛ : x₂ ≠ y Λ := by
        by_cases hlt : T j.succ x₃ < T j.succ x₄ <;> simp [Λ, hlt, hy2, hy3, h23, h24]
      dsimp only [p2]
      simp [hy₂, hneκ, hneΛ]
    have hnu3 : c₀.nuStar y₃ = lam3 ε * p3 := by
      rw [AnchoredConfig.nuStar_def, AnchoredConfig.p_def]
      change c₀.lam ⟨y₃.1, y₃.2⟩ * invFDeriv f (∑ l, c₀.theta l * T l y₃.1) = lam3 ε * p3
      dsimp only [c₀]
      erw [AnchoredConfig.ofNondegenerateAnchor_lam, AnchoredConfig.ofNondegenerateAnchor_theta]
      dsimp only [p3, lam3]
      by_cases hlt : T j.succ x₃ < T j.succ x₄
      · have hκ3 : y κ = x₃ := by simp [κ, hlt, hy2]
        simp [hy₃, hκ3, hlt]
      · have hΛ3 : y Λ = x₃ := by simp [Λ, hlt, hy2]
        have hκ4 : y κ = x₄ := by simp [κ, hlt, hy3]
        simp [hy₃, hΛ3, hκ4, hlt, h34]
    rw [hnu1, hnu2, hnu3]
    have hεC : ε * C ≤ (lam3 0 / 2) / 2 := by
      have hle : ε ≤ (lam3 0 / 2) / (2 * C) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hle hC_pos.le
      calc ε * C ≤ ((lam3 0 / 2) / (2 * C)) * C := hmul
        _ = (lam3 0 / 2) / 2 := by field_simp [hC_pos.ne']
    have hlt_C : p1 * |s - 1| + p2 * |u - 1| < C * p3 := by
      have hlt1 : (p1 * |s - 1| + p2 * |u - 1|) / p3 < C := by dsimp [C]; linarith
      exact (div_lt_iff₀ hp3_pos).mp hlt1
    have hmul_lt : ε * (p1 * |s - 1| + p2 * |u - 1|) < ε * (C * p3) :=
      mul_lt_mul_of_pos_left hlt_C hε_pos
    have hhalf_lt : (lam3 0 / 2) / 2 < lam3 ε := by linarith
    have hmul_p3 : ((lam3 0 / 2) / 2) * p3 < lam3 ε * p3 :=
      mul_lt_mul_of_pos_right hhalf_lt hp3_pos
    linarith [show ε * p1 * |s - 1| + ε * p2 * |u - 1| =
      ε * (p1 * |s - 1| + p2 * |u - 1|) by ring,
      show ε * (C * p3) = (ε * C) * p3 by ring,
      mul_le_mul_of_nonneg_right hεC hp3_pos.le]
  · let M : ℝ := |s - 1| + |u - 1| + 1
    have hM_ge : 1 ≤ M := by
      have ha : 0 ≤ |s - 1| := abs_nonneg _
      have hb : 0 ≤ |u - 1| := abs_nonneg _
      dsimp [M]; linarith
    set ε : ℝ := 1 / (8 * M)
    have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith)
    have hε_lt : ε < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    let lam : ↥X → ℝ := fun z ↦ if z = z₁ ∨ z = z₂ then ε else 1 / 2 - ε
    have hlam_pos : ∀ z : ↥X, 0 < lam z := fun z ↦ by
      dsimp [lam]; split_ifs <;> linarith
    have hlam_sum : ∑ z : ↥X, lam z = 1 := by
      rw [sum_four_eq hz12 hz13 hz14 hz23 hz24 hz34 hz_mem]
      simp [lam, hz13.symm, hz23.symm, hz14.symm, hz24.symm]; ring
    refine ⟨AnchoredConfig.trivial T hf hf1 hf2 X lam hlam_pos hlam_sum, rfl, ?_⟩
    intro y₁ y₂ y₃ hy₁ hy₂ hy₃
    have hy1_eq : y₁ = z₁ := Subtype.ext hy₁
    have hy2_eq : y₂ = z₂ := Subtype.ext hy₂
    have hy3_eq : y₃ = z₃ := Subtype.ext hy₃
    simp only [AnchoredConfig.trivial_nuStar, hy1_eq, hy2_eq, hy3_eq,
      lam, true_or, or_true, ↓reduceIte, hz13.symm, hz23.symm, or_self]
    have hεM : ε * M = 1 / 8 := by dsimp [ε]; field_simp [(zero_lt_one.trans_le hM_ge).ne']
    have hlt_M : |s - 1| + |u - 1| < M := by dsimp [M]; linarith
    have hmul := mul_lt_mul_of_pos_left hlt_M hε_pos
    linarith

/-- **Preliminary 3-fiber reduction**: if some value $V \in \mathbb{R}^k$ of
the non-constant moment vector $(T^1, \dots, T^k)$ is attained at least three times on $\mathbb{R}$,
then `deriv (fLegendreDualAux f)` is constant on $(0, \infty)$. -/
theorem deriv_fLegendreDualAux_eq_of_fiber_three {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) (hf1 : deriv f 1 = 0)
    (hadapt : IsEntropyAdapted f T)
    (hfiber : ∃ V : Fin k → ℝ, ∃ x₁ x₂ x₃ : ℝ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      nonconstMoments T x₁ = V ∧ nonconstMoments T x₂ = V ∧ nonconstMoments T x₃ = V) :
    ∀ s > 0, ∀ u > 0, deriv (fLegendreDualAux f) s = deriv (fLegendreDualAux f) u := by
  intro s hs u hu
  obtain ⟨V, x₁, x₂, x₃, h12, h13, h23, hV1, hV2, hV3⟩ := hfiber
  obtain ⟨x₄, j, hx₄V⟩ := exists_ne_nonconstMoments hk hT V
  have hTj1 : T j.succ x₁ = V j := by simpa using congr_fun hV1 j
  have hTj2 : T j.succ x₂ = V j := by simpa using congr_fun hV2 j
  have hTj3 : T j.succ x₃ = V j := by simpa using congr_fun hV3 j
  have h14 : x₁ ≠ x₄ := fun h ↦ hx₄V (h ▸ hTj1)
  have h24 : x₂ ≠ x₄ := fun h ↦ hx₄V (h ▸ hTj2)
  have h34 : x₃ ≠ x₄ := fun h ↦ hx₄V (h ▸ hTj3)
  obtain ⟨c, hcX, hsmall⟩ :=
    exists_anchoredConfig_fiber_three hT hf hf1 h12 h13 h23 hV1 hV2 hV3 hx₄V (s := s) (u := u)
  let c' := c.center hT.apply_zero
  let T' := translateMomentFamily T c.barycenter
  have hadapt' : IsEntropyAdapted f T' :=
    (isEntropyAdapted_translateMomentFamily hT.apply_zero c.barycenter).mpr hadapt
  have hc'_center : c'.barycenter = 0 := c.center_barycenter hf hT.apply_zero
  have hc'X : c'.X = {x₁, x₂, x₃, x₄} := hcX
  let w₁ : ↥c'.X := ⟨x₁, hc'X.symm ▸ by simp⟩
  let w₂ : ↥c'.X := ⟨x₂, hc'X.symm ▸ by simp⟩
  let w₃ : ↥c'.X := ⟨x₃, hc'X.symm ▸ by simp⟩
  let w₄ : ↥c'.X := ⟨x₄, hc'X.symm ▸ by simp⟩
  have hw12 : w₁ ≠ w₂ := fun h ↦ h12 (congrArg Subtype.val h)
  have hw13 : w₁ ≠ w₃ := fun h ↦ h13 (congrArg Subtype.val h)
  have hw14 : w₁ ≠ w₄ := fun h ↦ h14 (congrArg Subtype.val h)
  have hw23 : w₂ ≠ w₃ := fun h ↦ h23 (congrArg Subtype.val h)
  have hw24 : w₂ ≠ w₄ := fun h ↦ h24 (congrArg Subtype.val h)
  have hw34 : w₃ ≠ w₄ := fun h ↦ h34 (congrArg Subtype.val h)
  have hw_mem : ∀ z : ↥c'.X, z = w₁ ∨ z = w₂ ∨ z = w₃ ∨ z = w₄ := fun z ↦ by
    have hz : z.1 ∈ ({x₁, x₂, x₃, x₄} : Finset ℝ) := hc'X ▸ z.2
    simp only [Subtype.ext_iff, w₁, w₂, w₃, w₄]
    simpa using hz
  let r : ↥c'.X → ℝ := fun z ↦
    if z = w₁ then s
    else if z = w₂ then u
    else if z = w₃ then
      1 - (c'.nuStar w₁ * (s - 1) + c'.nuStar w₂ * (u - 1)) / c'.nuStar w₃
    else 1
  have hr1 : r w₁ = s := by simp [r]
  have hr2 : r w₂ = u := by simp [r, hw12.symm]
  have hr3 : r w₃ = 1 - (c'.nuStar w₁ * (s - 1) + c'.nuStar w₂ * (u - 1)) / c'.nuStar w₃ := by
    simp [r, hw13.symm, hw23.symm]
  have hr4 : r w₄ = 1 := by simp [r, hw14.symm, hw24.symm, hw34.symm]
  have hr3_pos : 0 < r w₃ := by
    rw [hr3, sub_pos, div_lt_one (c'.nuStar_pos w₃)]
    have hsm := hsmall w₁ w₂ w₃ rfl rfl rfl
    have hnu1 : c'.nuStar w₁ = c.nuStar w₁ := c.center_nuStar hT.apply_zero w₁
    have hnu2 : c'.nuStar w₂ = c.nuStar w₂ := c.center_nuStar hT.apply_zero w₂
    have hnu3 : c'.nuStar w₃ = c.nuStar w₃ := c.center_nuStar hT.apply_zero w₃
    rw [hnu1, hnu2, hnu3]
    have hle1 : c.nuStar w₁ * (s - 1) ≤ c.nuStar w₁ * |s - 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (c.nuStar_pos w₁).le
    have hle2 : c.nuStar w₂ * (u - 1) ≤ c.nuStar w₂ * |u - 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (c.nuStar_pos w₂).le
    linarith
  have hr_pos : ∀ z : ↥c'.X, 0 < r z := fun z ↦ by
    rcases hw_mem z with rfl | rfl | rfl | rfl
    · rwa [hr1]
    · rwa [hr2]
    · exact hr3_pos
    · rw [hr4]; exact zero_lt_one
  have hr_aff : c'.inAffineMomentSet r := by
    rw [AnchoredConfig.inAffineMomentSet_iff]
    intro g hg
    have hV1' : nonconstMoments T' w₁.1 = nonconstMoments T' w₃.1 := by
      simp [T', w₁, w₃, hV1, hV3]
    have hV2' : nonconstMoments T' w₂.1 = nonconstMoments T' w₃.1 := by
      simp [T', w₂, w₃, hV2, hV3]
    have hg13 : g w₁ = g w₃ :=
      apply_eq_of_mem_finiteMomentSpan_of_nonconstMoments_eq (T := T') hT.apply_zero hV1' hg
    have hg23 : g w₂ = g w₃ :=
      apply_eq_of_mem_finiteMomentSpan_of_nonconstMoments_eq (T := T') hT.apply_zero hV2' hg
    have hdiff : ∑ z : ↥c'.X, c'.nuStar z * (r z - 1) * g z = 0 := by
      rw [sum_four_eq hw12 hw13 hw14 hw23 hw24 hw34 hw_mem, hr1, hr2, hr3, hr4, hg13, hg23]
      have hnu3_ne : c'.nuStar w₃ ≠ 0 := (c'.nuStar_pos w₃).ne'
      field_simp [hnu3_ne]
      ring
    have hsplit : (∑ z : ↥c'.X, c'.nuStar z * (r z - 1) * g z) =
        (∑ z : ↥c'.X, c'.nuStar z * r z * g z) - ∑ z : ↥c'.X, c'.nuStar z * g z := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    linarith
  have hrel := anchored_affine_relation (T := T') hf hf1 hT.apply_zero hadapt' c'
    hc'_center ((AnchoredConfig.inPosMomentSet_iff c').mpr ⟨hr_aff, hr_pos⟩) j
  have hzeta12 :=
    apply_eq_of_mem_finiteMomentSpan_of_nonconstMoments_eq (T := T') (x := w₁) (y := w₂)
      hT.apply_zero (by simp [T', w₁, w₂, hV1, hV2]) hrel
  rw [hr1, hr2] at hzeta12
  have hw12_eq : c'.w w₁ = c'.w w₂ := by
    have hp12 : c'.p w₁ = c'.p w₂ := by
      rw [AnchoredConfig.p_def, AnchoredConfig.p_def]
      congr 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [translateMomentFamily_zero, hT.apply_zero w₁.1, hT.apply_zero w₂.1, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 := congr_fun hV1 m
      have hm2 := congr_fun hV2 m
      simp only [nonconstMoments_apply] at hm1 hm2
      simp [w₁, w₂, hm1, hm2]
    simp only [AnchoredConfig.w_def, hp12]
  have hT'_eq12 : T' j.succ w₁.1 = T' j.succ w₂.1 := by simp [T', w₁, w₂, hTj1, hTj2]
  have hT'_ne : T' j.succ w₁.1 ≠ 0 := by
    intro h0
    have hbar0 := (c'.barycenter_eq_zero_iff hf j).mp (congr_fun hc'_center j)
    rw [sum_four_eq hw12 hw13 hw14 hw23 hw24 hw34 hw_mem] at hbar0
    have hT'2 : T' j.succ w₂.1 = 0 := hT'_eq12.symm.trans h0
    have hT'3 : T' j.succ w₃.1 = 0 := by
      have : T' j.succ w₃.1 = T' j.succ w₁.1 := by simp [T', w₃, w₁, hTj3, hTj1]
      exact this.trans h0
    dsimp only [T'] at h0 hT'2 hT'3
    rw [h0, hT'2, hT'3] at hbar0
    simp only [mul_zero, zero_add] at hbar0
    have hT'4 : T' j.succ w₄.1 = 0 :=
      (mul_eq_zero.mp hbar0).resolve_left
        (mul_pos (c'.nuStar_pos w₄) (c'.w_pos hf w₄)).ne'
    have h41 : T' j.succ w₄.1 = T' j.succ w₁.1 := hT'4.trans h0.symm
    simp only [T', translateMomentFamily_succ, sub_left_inj, w₄, w₁] at h41
    exact hx₄V (h41.trans hTj1)
  rw [← hw12_eq, ← hT'_eq12] at hzeta12
  exact mul_left_cancel₀ (mul_ne_zero (c'.w_pos hf w₁).ne' hT'_ne) hzeta12

end FiberThree

/-! ### 2. Perturbed `d × d` linear system solver -/

section PerturbedLinearSystem

/-- For a continuous family of $d \times d$ matrices
$M(\varepsilon)_{m, q} = \nu_q(\varepsilon) G_{m, q}$ with $\det G \in \mathbb{R}^\times$,
$\nu_q(0) > 0$, and continuous right-hand side $\mathrm{rhs}(\varepsilon)$ vanishing at
$\varepsilon = 0$, the linear system $M(\varepsilon) y = \mathrm{rhs}(\varepsilon)$ admits for all
sufficiently small $\varepsilon > 0$ a solution $y \in \mathbb{R}^d$ with $1 + y_q > 0$. -/
theorem exists_pos_solution_perturbed_linear_system (d : ℕ)
    (nu rhs : ℝ → Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (hG : IsUnit G.det) (hnu_cont : ∀ q : Fin d, Continuous fun ε ↦ nu ε q)
    (hrhs_cont : ∀ m : Fin d, Continuous fun ε ↦ rhs ε m)
    (hnu0 : ∀ q : Fin d, 0 < nu 0 q) (hrhs0 : ∀ m : Fin d, rhs 0 m = 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∃ y : Fin d → ℝ,
      (∀ m : Fin d, ∑ q : Fin d, (nu ε q * G m q) * y q = rhs ε m) ∧
      (∀ q : Fin d, 0 < 1 + y q) := by
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun ε ↦ Matrix.of fun m q ↦ nu ε q * G m q
  have hM_cont : Continuous M :=
    continuous_pi fun m ↦ continuous_pi fun q ↦ (hnu_cont q).mul continuous_const
  have hdet_cont : Continuous fun ε ↦ (M ε).det := hM_cont.matrix_det
  have hadj_cont : Continuous fun ε ↦ (M ε).adjugate := hM_cont.matrix_adjugate
  have hM0_eq : M 0 = G * Matrix.diagonal (nu 0) := by
    ext m q
    simp [M, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  have hdet0 : (M 0).det ≠ 0 := by
    rw [hM0_eq, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hG.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ (hnu0 q).ne')
  let y : ℝ → Fin d → ℝ := fun ε q ↦
    ((M ε).det)⁻¹ * ∑ m : Fin d, (M ε).adjugate q m * rhs ε m
  have hy_cont : ∀ q : Fin d, ContinuousAt (fun ε ↦ y ε q) 0 := fun q ↦ by
    have hsum : Continuous fun ε ↦ ∑ m : Fin d, (M ε).adjugate q m * rhs ε m := by
      have hterm : ∀ m : Fin d, Continuous fun ε ↦ (M ε).adjugate q m * rhs ε m := fun m ↦
        ((continuous_apply m).comp ((continuous_apply q).comp hadj_cont)).mul (hrhs_cont m)
      fun_prop
    exact (hdet_cont.continuousAt.inv₀ hdet0).mul hsum.continuousAt
  have hy0 : ∀ q : Fin d, y 0 q = 0 := fun q ↦ by
    simp [y, hrhs0]
  have hev_det : ∀ᶠ ε in 𝓝 (0 : ℝ), (M ε).det ≠ 0 :=
    hdet_cont.continuousAt (isOpen_ne.mem_nhds hdet0)
  have hev_pos : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q : Fin d, 0 < 1 + y ε q := by
    rw [Filter.eventually_all]
    intro q
    have hcont1 : ContinuousAt (fun ε ↦ 1 + y ε q) 0 := continuousAt_const.add (hy_cont q)
    have hval1 : 1 + y 0 q = 1 := by simp [hy0 q]
    exact hcont1 (Ioi_mem_nhds (by linarith))
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhds_iff.mp (hev_det.and hev_pos)
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    exact hε.2
  obtain ⟨hdet_ne, hy_pos⟩ := hε₀_ball hball
  refine ⟨y ε, fun m ↦ ?_, hy_pos⟩
  have hmul_adj := congr_fun (congr_fun (Matrix.mul_adjugate (M ε)) m)
  have hterm (q : Fin d) : (nu ε q * G m q) * y ε q =
      ((M ε).det)⁻¹ * ∑ j : Fin d, (M ε m q * (M ε).adjugate q j) * rhs ε j := by
    dsimp [y, M]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ q : Fin d, (nu ε q * G m q) * y ε q
      = ((M ε).det)⁻¹ * ∑ q : Fin d, ∑ j : Fin d, (M ε m q * (M ε).adjugate q j) * rhs ε j := by
        simp_rw [hterm, ← Finset.mul_sum]
    _ = ((M ε).det)⁻¹ * ∑ j : Fin d, (∑ q : Fin d, M ε m q * (M ε).adjugate q j) * rhs ε j := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ((M ε).det)⁻¹ * ((M ε).det * rhs ε m) := by
        congr 1
        rw [Finset.sum_eq_single m]
        · have hm := hmul_adj m
          rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hm
          rw [hm]
        · intro j _ hjm
          have hj := hmul_adj j
          rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hjm),
            smul_zero] at hj
          rw [hj, zero_mul]
        · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ m))
    _ = rhs ε m := inv_mul_cancel_left₀ hdet_ne (rhs ε m)

end PerturbedLinearSystem

end Papers.arxiv_2610_21872
