module

/- Source paper attribution (adapted work):
   Adapted from Ao Xiao (https://arxiv.org/abs/2608.05711v1); copyright (c) 2026 the author(s), CC
   BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2608_05711/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to semipositone
problems with mean curvature operator in Minkowski space", arXiv:2608.05711 (v1),
https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2608_05711/README.md.
-/

public import Papers.arxiv_2608_05711.ConeOperator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Existence Theorems for Semipositone Minkowski Mixed BVPs

This module formalizes the main positive-solution existence results of Section 3 in Ao Xiao,
*Positive solutions to semipositone problems with mean curvature operator in Minkowski space*
(`arXiv:2608.05711v1`, https://arxiv.org/abs/2608.05711v1), proved under standard Lean axioms via
the Guo–Lakshmikantham fixed-point index theorems in cones (`ConeOmittedDirection`).

## Main declarations

* Compact-box offset constants: `unitSublinearOffset`, `unitSuperlinearOffset_nonneg`,
  `unitSublinearOffset_nonneg`, `le_unitSublinearOffset_add`, `unitSuperlinearOffset`,
  `unitSuperlinearOffset_sub_le`.
* Theorem 1.1 (superlinear at `0`, sublinear at `1` relative to `φ`):
  `exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear` and its specialization
  `exists_positiveMinkowskiMixedSol_of_unitSublinearOffset`.
* Repaired Theorem 1.2 (sublinear at `0`, superlinear at `1` relative to `φ`):
  `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear` and its concrete
  bounded-nonlinearity corollary
  `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded`.

## Source correspondence

* Section 1, `(1.5)`–`(1.6)`, and Section 3, `(3.1)`–`(3.26)`:
  `unitSublinearOffset`, `unitSuperlinearOffset`,
  `exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear`,
  `exists_positiveMinkowskiMixedSol_of_unitSublinearOffset`,
  `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear`,
  `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded`.

## Formalization Notes

* In Theorem 1.2 (`Section 1` and `Section 3`, `(3.20)`–`(3.22)`), the paper applies the
  slope bound `(u₃')² ≤ 1 - ρ²` on the outer sphere `‖u₃‖ = R` without assuming or deducing a
  uniform bound on `‖u₃'‖_∞` along the homotopy `u₃ - A u₃ = τ φ₁(b₃)` (`τ ≥ 0`). Accordingly,
  `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear` includes the explicit
  outer-sphere slope hypothesis, while
  `exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded` supplies
  explicit sufficient conditions on `f`, `β`, and `R`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_05711

open Filter Interval MeasureTheory Metric Set Topology

/-! ### 1. Compact-Box Offset Constants -/

private lemma abs_sub_mul_minkowskiPhi_le_sSup {f : ℝ → ℝ → ℝ} {β b : ℝ → ℝ} {γ : ℝ}
    (hf : IsSemipositoneNonlinearity f β) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hb : ContinuousOn b I01)
    {t u : ℝ} (ht : t ∈ I01) (hu0 : 0 ≤ u) (huγ : u ≤ γ) :
    |f t u - b t * minkowskiPhi u| ≤
      sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2 - b p.1 * minkowskiPhi p.2|) '' (I01 ×ˢ Icc 0 γ)) := by
  let K : Set (ℝ × ℝ) := I01 ×ˢ Icc 0 γ
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub1 : K ⊆ I01 ×ˢ Ico 0 1 := prod_mono Subset.rfl fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hγ.2⟩
  have hK_sub2 : K ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 :=
    prod_mono (subset_univ _) fun _ hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hγ.2⟩
  have hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) K := hf.1.mono hK_sub1
  have hcont_b : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) K := hb.comp continuousOn_fst fun _ hp ↦ hp.1
  have hcont_phi : ContinuousOn (fun p : ℝ × ℝ ↦ minkowskiPhi p.2) K :=
    continuousOn_minkowskiPhi.comp continuousOn_snd fun _ hp ↦ (hK_sub2 hp).2
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ |f p.1 p.2 - b p.1 * minkowskiPhi p.2|) K :=
    (hcont_f.sub (hcont_b.mul hcont_phi)).abs
  exact le_csSup (hK_comp.image_of_continuousOn hcont).bddAbove ⟨(t, u), ⟨ht, hu0, huγ⟩, rfl⟩

/-- Compact-box offset `C₀ = sup_{[0, 1] × [0, γ]} |f(t, u) - b₁(t) φ(u)|` extending `(H3)`
globally to `[0, 1] × [0, 1)`. -/
@[expose] noncomputable def unitSublinearOffset (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₁ : ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2 - b₁ p.1 * minkowskiPhi p.2|) '' (I01 ×ˢ Icc 0 γ))

/-- Definitional unfolding of `unitSublinearOffset`. -/
theorem unitSublinearOffset_def (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₁ : ℝ → ℝ) :
    unitSublinearOffset f γ b₁ =
      sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2 - b₁ p.1 * minkowskiPhi p.2|) '' (I01 ×ˢ Icc 0 γ)) := rfl

/-- Nonnegativity `0 ≤ unitSublinearOffset f γ b₁`. -/
theorem unitSublinearOffset_nonneg (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₁ : ℝ → ℝ) :
    0 ≤ unitSublinearOffset f γ b₁ :=
  Real.sSup_nonneg fun _ ⟨_, _, hp⟩ ↦ hp ▸ abs_nonneg _

/-- Global upper comparison `f(t, u) ≤ b₁(t) φ(u) + unitSublinearOffset f γ b₁` on
`[0, 1] × [0, 1)` under `(H1)` and `(H3)`. -/
theorem le_unitSublinearOffset_add {f : ℝ → ℝ → ℝ} {β b₁ : ℝ → ℝ} {γ : ℝ}
    (hf : IsSemipositoneNonlinearity f β) (hb₁ : HasUnitSublinearBound f γ b₁)
    {t : ℝ} (ht : t ∈ I01) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    f t u ≤ b₁ t * minkowskiPhi u + unitSublinearOffset f γ b₁ := by
  rcases le_or_gt u γ with huγ | huγ
  · have hle := abs_sub_mul_minkowskiPhi_le_sSup hf hb₁.1 hb₁.2.1.1 ht hu.1 huγ
    have hsub : f t u - b₁ t * minkowskiPhi u ≤ |f t u - b₁ t * minkowskiPhi u| := le_abs_self _
    rw [unitSublinearOffset_def]; linarith
  · linarith [hb₁.2.2 t ht u ⟨huγ.le, hu.2⟩, unitSublinearOffset_nonneg f γ b₁]

/-- Compact-box offset `C₁ = sup_{[0, 1] × [0, γ]} |f(t, u) - b₃(t) φ(u)|` extending `(H5)`
globally to `[0, 1] × [0, 1)`. -/
@[expose] noncomputable def unitSuperlinearOffset (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₃ : ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2 - b₃ p.1 * minkowskiPhi p.2|) '' (I01 ×ˢ Icc 0 γ))

/-- Definitional unfolding of `unitSuperlinearOffset`. -/
theorem unitSuperlinearOffset_def (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₃ : ℝ → ℝ) :
    unitSuperlinearOffset f γ b₃ =
      sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2 - b₃ p.1 * minkowskiPhi p.2|) '' (I01 ×ˢ Icc 0 γ)) := rfl

/-- Nonnegativity `0 ≤ unitSuperlinearOffset f γ b₃`. -/
theorem unitSuperlinearOffset_nonneg (f : ℝ → ℝ → ℝ) (γ : ℝ) (b₃ : ℝ → ℝ) :
    0 ≤ unitSuperlinearOffset f γ b₃ :=
  Real.sSup_nonneg fun _ ⟨_, _, hp⟩ ↦ hp ▸ abs_nonneg _

/-- Global lower comparison `b₃(t) φ(u) - unitSuperlinearOffset f γ b₃ ≤ f(t, u)` on
`[0, 1] × [0, 1)` under `(H1)` and `(H5)`. -/
theorem unitSuperlinearOffset_sub_le {f : ℝ → ℝ → ℝ} {β b₃ : ℝ → ℝ} {γ : ℝ}
    (hf : IsSemipositoneNonlinearity f β) (hb₃ : HasUnitSuperlinearBound f γ b₃)
    {t : ℝ} (ht : t ∈ I01) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    b₃ t * minkowskiPhi u - unitSuperlinearOffset f γ b₃ ≤ f t u := by
  rcases le_or_gt u γ with huγ | huγ
  · have hle := abs_sub_mul_minkowskiPhi_le_sSup hf hb₃.1 hb₃.2.1.1 ht hu.1 huγ
    have hsub : b₃ t * minkowskiPhi u - f t u ≤ |f t u - b₃ t * minkowskiPhi u| := by
      rw [abs_sub_comm]; exact le_abs_self _
    rw [unitSuperlinearOffset_def]
    linarith
  · linarith [hb₃.2.2 t ht u ⟨huγ.le, hu.2⟩, unitSuperlinearOffset_nonneg f γ b₃]

/-! ### 2. Auxiliary Eigenfunction Pairings and Homotopy Ray Bounds -/

private lemma continuous_c1DerivFun {ε : ℝ} {hε : 0 < ε} (p : ScaledC1 ε hε) :
    Continuous (c1DerivFun p) := by
  rw [show c1DerivFun p = fun t ↦ ε⁻¹ * extendC0 (c1ScaledDeriv p) t from
    funext (c1DerivFun_apply p)]
  exact continuous_const.mul (continuous_extendC0 (c1ScaledDeriv p))

private lemma c1DerivFun_add_smul_of_mem {ε : ℝ} {hε : 0 < ε} (p q : ScaledC1 ε hε) (τ : ℝ)
    {t : ℝ} (ht : t ∈ I01) :
    c1DerivFun (p + τ • q) t = c1DerivFun p t + τ * c1DerivFun q t := by
  rw [c1DerivFun_of_mem _ ht, c1DerivFun_of_mem p ht, c1DerivFun_of_mem q ht,
    c1ScaledDeriv_add, c1ScaledDeriv_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

private lemma norm_c1Val_pos_of_norm_pos {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp_pos : 0 < ‖p‖) : 0 < ‖c1Val p‖ := by
  by_contra! hle
  have hval0 : c1Val p = 0 := norm_le_zero_iff.1 hle
  have hfun0 : EqOn (c1Fun p) (fun _ ↦ 0) I01 := fun t ht ↦ by rw [c1Fun_of_mem p ht, hval0]; rfl
  have hp0 : p = 0 := by
    apply Subtype.ext; apply Prod.ext
    · rw [← c1Val_apply p, hval0]; rfl
    · ext t
      have hd : derivWithin (c1Fun p) I01 t.1 = 0 := by
        rw [derivWithin_congr hfun0 (hfun0 t.2)]
        exact (hasDerivWithinAt_const t.1 I01 (0 : ℝ)).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t.1 t.2)
      have hd' := derivWithin_c1Fun_eq p t.2
      rw [hd, c1DerivFun_of_mem p t.2] at hd'
      have h := congrArg (fun x ↦ ε * x) hd'.symm
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_zero, c1ScaledDeriv_apply p] at h
      exact h
  rw [hp0, norm_zero] at hp_pos
  exact lt_irrefl 0 hp_pos

private lemma firstEigFun_nonneg_on_I01 {b : ℝ → ℝ} (hb : IsNonzeroContinuousWeight b)
    {t : ℝ} (ht : t ∈ I01) : 0 ≤ ODE.mixedBvpFirstEigFun b t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [(ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2).2.2.2.2]
  · exact (ODE.mixedBvpFirstEigFun_pos_on_Ico hb.1 hb.2.1 hb.2.2 ⟨ht.1, hlt⟩).le

private lemma integral_pos_of_continuousOn_nonneg_of_pos {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g I01) (hg_nonneg : ∀ t ∈ I01, 0 ≤ g t)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₁_pos : 0 < g t₁) :
    0 < ∫ t in (0 : ℝ)..1, g t := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.1 hg_cont t₁ (Ioo_subset_Icc_self ht₁)
    (g t₁ / 2) (half_pos ht₁_pos)
  let a : ℝ := max 0 (t₁ - δ / 2)
  let b : ℝ := min 1 (t₁ + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    dsimp only [a, b]
    exact lt_min (max_lt zero_lt_one (by linarith [ht₁.2]))
      (max_lt (by linarith [ht₁.1]) (by linarith))
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hsub_I01 : Icc a b ⊆ I01 := fun _ hx ↦ ⟨ha0.trans hx.1, hx.2.trans hb1⟩
  have hg_ge : ∀ t ∈ Icc a b, g t₁ / 2 ≤ g t := by
    intro t ht
    have hdist : dist t t₁ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t₁ - δ / 2 ≤ t := (le_max_right _ _).trans ht.1
      have h2 : t ≤ t₁ + δ / 2 := ht.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hgt := hδ t (hsub_I01 ht) hdist
    rw [Real.dist_eq, abs_lt] at hgt
    linarith
  have hle1 : ∫ t in a..b, g t ≤ ∫ t in (0 : ℝ)..1, g t := by
    have ha_mem : a ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨ha0, hab.le.trans hb1⟩
    have hg_a1 : IntervalIntegrable g volume a 1 := hg_int.mono_set (uIcc_subset_uIcc_right ha_mem)
    have hb_mem : b ∈ uIcc a 1 := by
      rw [uIcc_of_le (hab.le.trans hb1)]; exact ⟨hab.le, hb1⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_subset_uIcc_left ha_mem)) hg_a1
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_a1.mono_set (uIcc_subset_uIcc_left hb_mem))
      (hg_a1.mono_set (uIcc_subset_uIcc_right hb_mem))
    have hleft_nonneg : 0 ≤ ∫ t in (0 : ℝ)..a, g t := intervalIntegral.integral_nonneg ha0
      fun t ht ↦ hg_nonneg t ⟨ht.1, ht.2.trans (hab.le.trans hb1)⟩
    have hright_nonneg : 0 ≤ ∫ t in b..1, g t := intervalIntegral.integral_nonneg hb1
      fun t ht ↦ hg_nonneg t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
    linarith
  have hle2 : (g t₁ / 2) * (b - a) ≤ ∫ t in a..b, g t := by
    have h := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hg_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hab.le]; exact hsub_I01)) hg_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hpos_prod : 0 < (g t₁ / 2) * (b - a) := mul_pos (half_pos ht₁_pos) (sub_pos.2 hab)
  linarith

private lemma exists_Ioo_pos_of_isNonzeroContinuousWeight {b : ℝ → ℝ}
    (hb : IsNonzeroContinuousWeight b) :
    ∃ t₁ ∈ Ioo (0 : ℝ) 1, 0 < b t₁ := by
  obtain ⟨t₀, ht₀, hb_ne⟩ := hb.2.2
  have hb_pos : 0 < b t₀ := lt_of_le_of_ne (hb.2.1 t₀ ht₀) hb_ne.symm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.1 hb.1 t₀ ht₀ (b t₀ / 2) (half_pos hb_pos)
  by_cases ht₀_0 : t₀ = 0
  · subst ht₀_0
    let t₁ : ℝ := min (1 / 2) (δ / 2)
    have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hdist : dist t₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁.1]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hgt := hδ t₁ (Ioo_subset_Icc_self ht₁) hdist
    rw [Real.dist_eq, abs_lt] at hgt
    exact ⟨t₁, ht₁, by linarith⟩
  · by_cases ht₀_1 : t₀ = 1
    · subst ht₀_1
      let t₁ : ℝ := max (1 / 2) (1 - δ / 2)
      have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 :=
        ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _),
          max_lt (by norm_num) (by linarith)⟩
      have hdist : dist t₁ 1 < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht₁.2)]
        have : 1 - δ / 2 ≤ t₁ := le_max_right _ _
        linarith
      have hgt := hδ t₁ (Ioo_subset_Icc_self ht₁) hdist
      rw [Real.dist_eq, abs_lt] at hgt
      exact ⟨t₁, ht₁, by linarith⟩
    · have ht₁ : t₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht₀_0), lt_of_le_of_ne ht₀.2 ht₀_1⟩
      exact ⟨t₀, ht₁, hb_pos⟩

private lemma integral_b_mul_c1Fun_mul_firstEigFun_pos {β b : ℝ → ℝ}
    (hβ : ContinuousOn β I01) (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t)
    (hb : IsNonzeroContinuousWeight b) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp : p ∈ positiveCone β ε hε) (hp_val : 0 < ‖c1Val p‖) :
    0 < ∫ t in (0 : ℝ)..1, b t * c1Fun p t * ODE.mixedBvpFirstEigFun b t := by
  obtain ⟨t₁, ht₁, hb_pos⟩ := exists_Ioo_pos_of_isNonzeroContinuousWeight hb
  have hspec := ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2
  have hcont : ContinuousOn (fun t ↦ b t * c1Fun p t * ODE.mixedBvpFirstEigFun b t) I01 :=
    (hb.1.mul (contDiffOn_one_c1Fun p).continuousOn).mul hspec.1.continuousOn
  have hnonneg : ∀ t ∈ I01, 0 ≤ b t * c1Fun p t * ODE.mixedBvpFirstEigFun b t := fun t ht ↦
    mul_nonneg (mul_nonneg (hb.2.1 t ht) (c1Fun_nonneg_of_mem_positiveCone hβ hβ_nonneg hp ht))
      (firstEigFun_nonneg_on_I01 hb ht)
  have hu_pos : 0 < c1Fun p t₁ := c1Fun_pos_of_mem_positiveCone hβ hβ_nonneg hp hp_val ht₁
  have hφ_pos : 0 < ODE.mixedBvpFirstEigFun b t₁ :=
    ODE.mixedBvpFirstEigFun_pos_on_Ico hb.1 hb.2.1 hb.2.2 ⟨ht₁.1.le, ht₁.2⟩
  exact integral_pos_of_continuousOn_nonneg_of_pos hcont hnonneg ht₁
    (mul_pos (mul_pos hb_pos hu_pos) hφ_pos)

private lemma integral_b_mul_green_diag_sq_pos {β b : ℝ → ℝ}
    (hβ : ContinuousOn β I01) (hβ_nonneg : ∀ t ∈ I01, 0 ≤ β t)
    (hb : IsNonzeroContinuousWeight b) :
    0 < ∫ t in (0 : ℝ)..1, b t * ODE.mixedBvpGreen β t t ^ 2 := by
  obtain ⟨t₁, ht₁, hb_pos⟩ := exists_Ioo_pos_of_isNonzeroContinuousWeight hb
  have hG_cont : ContinuousOn (fun t ↦ ODE.mixedBvpGreen β t t) I01 :=
    ((ODE.continuous_mixedBvpGreen hβ).comp (continuous_id.prodMk continuous_id)).continuousOn
  have hcont : ContinuousOn (fun t ↦ b t * ODE.mixedBvpGreen β t t ^ 2) I01 :=
    hb.1.mul (hG_cont.pow 2)
  have hnonneg : ∀ t ∈ I01, 0 ≤ b t * ODE.mixedBvpGreen β t t ^ 2 := fun t ht ↦
    mul_nonneg (hb.2.1 t ht) (sq_nonneg _)
  have hG_pos : 0 < ODE.mixedBvpGreen β t₁ t₁ :=
    ODE.mixedBvpGreen_pos hβ hβ_nonneg ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₁.1.le, ht₁.2⟩
  exact integral_pos_of_continuousOn_nonneg_of_pos hcont hnonneg ht₁
    (mul_pos hb_pos (sq_pos_of_pos hG_pos))

private lemma derivWithin_firstEigFun_zero {b : ℝ → ℝ} (hb : IsNonzeroContinuousWeight b) :
    derivWithin (ODE.mixedBvpFirstEigFun b) I01 0 = 0 := by
  have hβ_eig : ContinuousOn (fun s ↦ -ODE.mixedBvpFirstEig b * b s) I01 :=
    continuousOn_const.mul hb.1
  rw [ODE.mixedBvpFirstEigFun_def,
    ((ODE.hasDerivAt_mixedBvpEta hβ_eig 0).hasDerivWithinAt (s := I01)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)),
    ← ODE.deriv_mixedBvpEta_eq hβ_eig 0, ODE.deriv_mixedBvpEta_zero hβ_eig]

private lemma eventuallyEq_derivWithin_I01 {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    derivWithin g I01 =ᶠ[𝓝 t] deriv g :=
  Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)

private lemma differentiableAt_deriv_of_contDiffOn_two {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g I01) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv g) t :=
  ((hg.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero |>.differentiableAt (isOpen_Ioo.mem_nhds ht)

private lemma integral_neg_deriv2_add_mul_firstEigFun {β b : ℝ → ℝ}
    (hβ : ContinuousOn β I01) (hb : IsNonzeroContinuousWeight b) {ε : ℝ} {hε : 0 < ε}
    {p : ScaledC1 ε hε} (hu_c2 : ContDiffOn ℝ 2 (c1Fun p) I01)
    (hu0 : derivWithin (c1Fun p) I01 0 = 0) (hu1 : c1Fun p 1 = 0) :
    ∫ t in (0 : ℝ)..1,
        (-deriv (deriv (c1Fun p)) t + β t * c1Fun p t) * ODE.mixedBvpFirstEigFun b t =
      ODE.mixedBvpFirstEig b *
          (∫ t in (0 : ℝ)..1, b t * c1Fun p t * ODE.mixedBvpFirstEigFun b t) +
        ∫ t in (0 : ℝ)..1, β t * c1Fun p t * ODE.mixedBvpFirstEigFun b t := by
  let φ := ODE.mixedBvpFirstEigFun b
  let lam := ODE.mixedBvpFirstEig b
  have hspec := ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2
  have hibp := ODE.integral_mixedBvpOp_mul_eq hβ hu_c2 hspec.1 hu0 hu1
    (derivWithin_firstEigFun_zero hb) hspec.2.2.2.2
  have hlhs_eq :
      (∫ t in (0 : ℝ)..1,
        (-derivWithin (derivWithin (c1Fun p) I01) I01 t + β t * c1Fun p t) * φ t) =
      ∫ t in (0 : ℝ)..1, (-deriv (deriv (c1Fun p)) t + β t * c1Fun p t) * φ t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [φ, hspec.2.2.2.2]
    · have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, hlt⟩
      have hev2 := (eventuallyEq_derivWithin_I01 (g := derivWithin (c1Fun p) I01) ht_ioo).trans
        (Filter.EventuallyEq.deriv (eventuallyEq_derivWithin_I01 ht_ioo))
      rw [hev2.self_of_nhds]
  have hrhs_eq :
      (∫ t in (0 : ℝ)..1, (-derivWithin (derivWithin φ I01) I01 t + β t * φ t) * c1Fun p t) =
      ∫ t in (0 : ℝ)..1,
        (lam * (b t * c1Fun p t * φ t) + β t * c1Fun p t * φ t) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [hu1]; ring
    · have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, hlt⟩
      have hev2 := (eventuallyEq_derivWithin_I01 (g := derivWithin φ I01) ht_ioo).trans
        (Filter.EventuallyEq.deriv (eventuallyEq_derivWithin_I01 ht_ioo))
      rw [hev2.self_of_nhds, hspec.2.1 t (Ioo_subset_Icc_self ht_ioo)]
      dsimp only [lam, φ]
      ring
  have hint1 : IntervalIntegrable (fun t ↦ b t * c1Fun p t * φ t) volume 0 1 :=
    ((hb.1.mul (contDiffOn_one_c1Fun p).continuousOn).mul
      hspec.1.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t ↦ β t * c1Fun p t * φ t) volume 0 1 :=
    ((hβ.mul (contDiffOn_one_c1Fun p).continuousOn).mul
      hspec.1.continuousOn).intervalIntegrable_of_Icc zero_le_one
  rw [← hlhs_eq, hibp, hrhs_eq, intervalIntegral.integral_add (hint1.const_mul lam) hint2,
    intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun {w b : ℝ → ℝ}
    (hw : ContinuousOn w I01) (hb : IsNonzeroContinuousWeight b) {ε : ℝ} {hε : 0 < ε}
    (p : ScaledC1 ε hε) :
    IntervalIntegrable (fun t ↦ w t * c1Fun p t * ODE.mixedBvpFirstEigFun b t) volume 0 1 :=
  ((hw.mul (contDiffOn_one_c1Fun p).continuousOn).mul
    (ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2).1.continuousOn).intervalIntegrable_of_Icc
    zero_le_one

private lemma sub_nonlinearOp_eq_smul_firstEig_pairing {f : ℝ → ℝ → ℝ} {β b : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) (hb : IsNonzeroContinuousWeight b)
    {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1) {τ : ℝ}
    (heq : p - nonlinearOp f β ε hε p = τ • firstEigScaledC1 b hb ε hε) :
    (∀ t ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv (c1Fun p)) t + β t * c1Fun p t =
        nonlinearityTerm f β ε hε p t +
          τ * (ODE.mixedBvpFirstEig b * b t * ODE.mixedBvpFirstEigFun b t +
            β t * ODE.mixedBvpFirstEigFun b t)) ∧
    ∫ t in (0 : ℝ)..1,
        (nonlinearityTerm f β ε hε p t +
          τ * (ODE.mixedBvpFirstEig b * b t * ODE.mixedBvpFirstEigFun b t +
            β t * ODE.mixedBvpFirstEigFun b t)) * ODE.mixedBvpFirstEigFun b t =
      ODE.mixedBvpFirstEig b *
          (∫ t in (0 : ℝ)..1, b t * c1Fun p t * ODE.mixedBvpFirstEigFun b t) +
        ∫ t in (0 : ℝ)..1, β t * c1Fun p t * ODE.mixedBvpFirstEigFun b t := by
  let φ := ODE.mixedBvpFirstEigFun b
  have hspec := ODE.mixedBvpFirstEigFun_spec hb.1 hb.2.1 hb.2.2
  have hp_eq : p = nonlinearOp f β ε hε p + τ • firstEigScaledC1 b hb ε hε := by
    rw [← heq, add_sub_cancel]
  have hfun_eq : EqOn (c1Fun p) (fun t ↦ c1Fun (nonlinearOp f β ε hε p) t + τ * φ t) I01 := by
    intro t ht
    conv_lhs => rw [hp_eq]
    rw [c1Fun_add, c1Fun_smul, c1Fun_firstEigScaledC1 hb ε hε ht]
  have hA_c2 := contDiffOn_two_c1Fun_nonlinearOp_of_mem_Ico hf hp_ico
  have hc2 : ContDiffOn ℝ 2 (c1Fun p) I01 :=
    (hA_c2.add (contDiffOn_const.mul hspec.1)).congr hfun_eq
  have hbc0 : derivWithin (c1Fun p) I01 0 = 0 := by
    have h0 : (0 : ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
    have hdA0 := ((hA_c2.of_le one_le_two).differentiableOn one_ne_zero 0 h0).hasDerivWithinAt
    have hdφ0 := ((hspec.1.of_le one_le_two).differentiableOn one_ne_zero 0 h0).hasDerivWithinAt
    rw [derivWithin_congr hfun_eq (hfun_eq h0),
      (hdA0.fun_add (hdφ0.const_mul τ)).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0),
      hdA0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0),
      hdφ0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0),
      derivWithin_c1Fun_nonlinearOp_zero_of_mem_Ico hf hp_ico, derivWithin_firstEigFun_zero hb]
    ring
  have hbc1 : c1Fun p 1 = 0 := by
    have h1 := hfun_eq (right_mem_Icc.2 zero_le_one)
    dsimp only [φ] at h1
    rw [h1, c1Fun_nonlinearOp_one_of_mem_Ico hf hp_ico, hspec.2.2.2.2]
    ring
  have hode : ∀ t ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv (c1Fun p)) t + β t * c1Fun p t =
        nonlinearityTerm f β ε hε p t +
          τ * (ODE.mixedBvpFirstEig b * b t * φ t + β t * φ t) := by
    intro t ht
    have ht_icc := Ioo_subset_Icc_self ht
    have hdiff_A := differentiableAt_deriv_of_contDiffOn_two hA_c2 ht
    have hdiff_φ := differentiableAt_deriv_of_contDiffOn_two hspec.1 ht
    have hd1 : deriv (c1Fun p) =ᶠ[𝓝 t] fun s ↦
        deriv (c1Fun (nonlinearOp f β ε hε p)) s + τ * deriv φ s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2,
        ((hA_c2.of_le one_le_two).differentiableOn one_ne_zero).eventually_differentiableAt
          (Icc_mem_nhds ht.1 ht.2),
        ((hspec.1.of_le one_le_two).differentiableOn one_ne_zero).eventually_differentiableAt
          (Icc_mem_nhds ht.1 ht.2)] with s hs hdA hdφ
      have hev_s : c1Fun p =ᶠ[𝓝 s] fun r ↦ c1Fun (nonlinearOp f β ε hε p) r + τ * φ r :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦
          hfun_eq (Ioo_subset_Icc_self hr)
      rw [hev_s.deriv_eq, (hdA.hasDerivAt.fun_add (hdφ.hasDerivAt.const_mul τ)).deriv]
    have hft := hfun_eq ht_icc
    dsimp only at hft
    rw [hd1.deriv_eq, (hdiff_A.hasDerivAt.fun_add (hdiff_φ.hasDerivAt.const_mul τ)).deriv, hft]
    have h1 := c1Fun_nonlinearOp_ode_Ioo_of_mem_Ico hf hp_ico ht
    have h2' := congrArg (fun x ↦ τ * x) (hspec.2.1 t ht_icc)
    dsimp only [φ] at h2' ⊢
    linarith [h1, h2',
      show -(deriv (deriv (c1Fun (nonlinearOp f β ε hε p))) t +
          τ * deriv (deriv (ODE.mixedBvpFirstEigFun b)) t) +
        β t * (c1Fun (nonlinearOp f β ε hε p) t + τ * ODE.mixedBvpFirstEigFun b t) =
        (-deriv (deriv (c1Fun (nonlinearOp f β ε hε p))) t +
          β t * c1Fun (nonlinearOp f β ε hε p) t) +
        τ * (-deriv (deriv (ODE.mixedBvpFirstEigFun b)) t) +
        τ * (β t * ODE.mixedBvpFirstEigFun b t) by ring]
  refine ⟨hode, ?_⟩
  have hibp := integral_neg_deriv2_add_mul_firstEigFun hf.2.2.1 hb hc2 hbc0 hbc1
  have hcongr :
      (∫ t in (0 : ℝ)..1,
        (nonlinearityTerm f β ε hε p t +
          τ * (ODE.mixedBvpFirstEig b * b t * φ t + β t * φ t)) * φ t) =
      ∫ t in (0 : ℝ)..1, (-deriv (deriv (c1Fun p)) t + β t * c1Fun p t) * φ t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [φ, hspec.2.2.2.2]
    · rw [hode t ⟨ht.1, hlt⟩]
  rw [hcongr, hibp]

private lemma smul_nonlinearOp_ode_and_bounds {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp_cone : p ∈ positiveCone β ε hε) (hp_val_lt : ‖c1Val p‖ < 1)
    {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) (hfix : μ • nonlinearOp f β ε hε p = p) :
    ContDiffOn ℝ 2 (c1Fun p) I01 ∧
      derivWithin (c1Fun p) I01 0 = 0 ∧
      c1Fun p 1 = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        -deriv (deriv (c1Fun p)) t + β t * c1Fun p t = μ * nonlinearityTerm f β ε hε p t) ∧
      (∀ t ∈ I01, |c1DerivFun p t| ≤ 1) := by
  have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
    ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
      (c1Fun_le_norm_c1Val p s).trans_lt hp_val_lt⟩
  have hfun_eq : c1Fun p = fun t ↦ μ * c1Fun (nonlinearOp f β ε hε p) t := by
    ext t; conv_lhs => rw [← hfix]
    rw [c1Fun_smul]
  have hA_c2 := contDiffOn_two_c1Fun_nonlinearOp_of_mem_Ico hf hp_ico
  have hc2 : ContDiffOn ℝ 2 (c1Fun p) I01 := by
    rw [hfun_eq]; exact contDiffOn_const.mul hA_c2
  have hbc0 : derivWithin (c1Fun p) I01 0 = 0 := by
    have h0 : (0 : ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
    rw [hfun_eq, derivWithin_const_mul _
      ((hA_c2.of_le one_le_two).differentiableOn one_ne_zero 0 h0),
      derivWithin_c1Fun_nonlinearOp_zero_of_mem_Ico hf hp_ico, mul_zero]
  have hbc1 : c1Fun p 1 = 0 := by
    rw [← hfix, c1Fun_smul, c1Fun_nonlinearOp_one_of_mem_Ico hf hp_ico, mul_zero]
  have hode : ∀ t ∈ Ioo (0 : ℝ) 1,
      -deriv (deriv (c1Fun p)) t + β t * c1Fun p t = μ * nonlinearityTerm f β ε hε p t := by
    intro t ht
    have hdiff2 : DifferentiableAt ℝ (deriv (c1Fun (nonlinearOp f β ε hε p))) t :=
      ((hA_c2.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
        (by norm_num)).differentiableOn one_ne_zero |>.differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hd1 : deriv (c1Fun p) =ᶠ[𝓝 t] fun s ↦ μ * deriv (c1Fun (nonlinearOp f β ε hε p)) s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2,
        ((hA_c2.of_le one_le_two).differentiableOn one_ne_zero).eventually_differentiableAt
          (Icc_mem_nhds ht.1 ht.2)] with s hs hds
      have hev_s : c1Fun p =ᶠ[𝓝 s] fun r ↦ μ * c1Fun (nonlinearOp f β ε hε p) r :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r _ ↦ congrFun hfun_eq r
      rw [hev_s.deriv_eq, deriv_const_mul μ hds]
    rw [hd1.deriv_eq, deriv_const_mul μ hdiff2, congrFun hfun_eq t]
    have hmul := congrArg (fun x ↦ μ * x) (c1Fun_nonlinearOp_ode_Ioo_of_mem_Ico hf hp_ico ht)
    linarith
  have hv_global : Continuous (c1DerivFun p) := continuous_c1DerivFun p
  have hv_cont : ContinuousOn (c1DerivFun p) I01 := hv_global.continuousOn
  have hv0 : c1DerivFun p 0 = 0 := by
    rw [← derivWithin_c1Fun_eq p (left_mem_Icc.2 zero_le_one)]; exact hbc0
  have hv_ge_one_deriv2_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 1 ≤ |c1DerivFun p t| →
      0 ≤ deriv (c1DerivFun p) t := by
    intro t ht habs
    have hsq : 1 ≤ c1DerivFun p t ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ zero_le_one habs 2
    have haux0 : minkowskiAuxH (c1DerivFun p t) = 0 := by
      rw [minkowskiAuxH_def]
      split_ifs with hle
      · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]; norm_num
      · rfl
    have hev : c1DerivFun p =ᶠ[𝓝 t] deriv (c1Fun p) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
        (derivWithin_c1Fun_eq p (Ioo_subset_Icc_self hs)).symm.trans
          (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))
    rw [hev.deriv_eq]
    have hode_t := hode t ht
    rw [nonlinearityTerm_apply, haux0, mul_zero, zero_add] at hode_t
    have hnonpos : (μ - 1) * β t * c1Fun p t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hμ.2])
        (hf.2.2.2.1 t (Ioo_subset_Icc_self ht))) (hp_ico t (Ioo_subset_Icc_self ht)).1
    linarith
  have hv_diff_ioo : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (c1DerivFun p) t := by
    intro t ht
    have hev : c1DerivFun p =ᶠ[𝓝 t] deriv (c1Fun p) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
        (derivWithin_c1Fun_eq p (Ioo_subset_Icc_self hs)).symm.trans
          (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))
    have hd2 : DifferentiableAt ℝ (deriv (c1Fun p)) t :=
      ((hc2.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
        (by norm_num)).differentiableOn one_ne_zero |>.differentiableAt (isOpen_Ioo.mem_nhds ht)
    exact hd2.congr_of_eventuallyEq hev
  have hv_lower : ∀ t ∈ I01, -1 ≤ c1DerivFun p t := by
    intro t ht
    by_contra! hlt
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | -1 ≤ c1DerivFun p s}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, by linarith [hv0]⟩
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hv_global)
    let s₀ : ℝ := sSup S
    have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
      have h := hs₀_mem.2; rw [heq] at h; linarith
    have hmono : MonotoneOn (c1DerivFun p) (Icc s₀ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ t)
        (hv_cont.mono (fun _ hs ↦ ⟨hs₀_mem.1.1.trans hs.1, hs.2.trans ht.2⟩))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (hv_diff_ioo s
          ⟨lt_of_le_of_lt hs₀_mem.1.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩).differentiableWithinAt
      · rw [interior_Icc] at hs
        have hs_not : s ∉ S := fun hsS ↦ hs.1.not_ge (le_csSup hS_bdd hsS)
        have hs_lt : c1DerivFun p s < -1 := by
          by_contra! hge
          exact hs_not ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hge⟩
        have habs : 1 ≤ |c1DerivFun p s| := by
          rw [abs_of_neg (by linarith)]; linarith
        exact hv_ge_one_deriv2_nonneg s
          ⟨lt_of_le_of_lt hs₀_mem.1.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩ habs
    have hle := hmono ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
    linarith [hs₀_mem.2]
  have hv_upper_ioo : ∀ t₁ ∈ Ioo (0 : ℝ) 1, c1DerivFun p t₁ ≤ 1 := by
    intro t₁ ht₁
    by_contra! hgt
    have hall_ge : ∀ s ∈ Icc t₁ 1, 1 ≤ c1DerivFun p s := by
      intro s hs
      by_contra! hs_lt
      let S : Set ℝ := {r ∈ Icc t₁ 1 | c1DerivFun p r ≤ 1}
      have hS_ne : S.Nonempty := ⟨s, hs, hs_lt.le⟩
      have hS_bdd : BddBelow S := ⟨t₁, fun _ hr ↦ hr.1.1⟩
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hv_global continuous_const)
      let s₁ : ℝ := sInf S
      have hs₁_mem : s₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₁_lt_s₁ : t₁ < s₁ := lt_of_le_of_ne hs₁_mem.1.1 fun heq ↦ by
        have h := hs₁_mem.2; rw [← heq] at h; linarith
      have hmono : MonotoneOn (c1DerivFun p) (Icc t₁ s₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ s₁)
          (hv_cont.mono (fun _ hr ↦ ⟨ht₁.1.le.trans hr.1, hr.2.trans hs₁_mem.1.2⟩))
          (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · rw [interior_Icc] at hr
          exact (hv_diff_ioo r
            ⟨lt_trans ht₁.1 hr.1, lt_of_lt_of_le hr.2 hs₁_mem.1.2⟩).differentiableWithinAt
        · rw [interior_Icc] at hr
          have hr_not : r ∉ S := fun hrS ↦ hr.2.not_ge (csInf_le hS_bdd hrS)
          have hr_gt : 1 < c1DerivFun p r := by
            by_contra! hle
            exact hr_not ⟨⟨hr.1.le, hr.2.le.trans hs₁_mem.1.2⟩, hle⟩
          have habs : 1 ≤ |c1DerivFun p r| := by
            rw [abs_of_pos (by linarith)]; linarith
          exact hv_ge_one_deriv2_nonneg r
            ⟨lt_trans ht₁.1 hr.1, lt_of_lt_of_le hr.2 hs₁_mem.1.2⟩ habs
      have hle := hmono ⟨le_rfl, ht₁_lt_s₁.le⟩ ⟨ht₁_lt_s₁.le, le_rfl⟩ ht₁_lt_s₁.le
      linarith [hs₁_mem.2]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (c1Fun p) ht₁.2
      ((contDiffOn_one_c1Fun p).continuousOn.mono (Icc_subset_Icc_left ht₁.1.le))
      (((contDiffOn_one_c1Fun p).differentiableOn one_ne_zero).mono
        (fun _ hs ↦ ⟨ht₁.1.le.trans hs.1.le, hs.2.le⟩))
    have hc_ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨ht₁.1.trans hc.1, hc.2⟩
    have hc_ge : 1 ≤ c1DerivFun p c := hall_ge c ⟨hc.1.le, hc.2.le⟩
    rw [deriv_c1Fun_eq p hc_ioo, hbc1, zero_sub, eq_div_iff (sub_pos.2 ht₁.2).ne'] at hslope
    have hprod : 1 * (1 - t₁) ≤ c1DerivFun p c * (1 - t₁) :=
      mul_le_mul_of_nonneg_right hc_ge (sub_pos.2 ht₁.2).le
    have hu_nonneg := (hp_ico t₁ (Ioo_subset_Icc_self ht₁)).1
    linarith [ht₁.2]
  have hv_upper : ∀ t ∈ I01, c1DerivFun p t ≤ 1 := by
    intro t ht
    have hcl_sub : closure (Ioo (0 : ℝ) 1) ⊆ {s | c1DerivFun p s ≤ 1} :=
      closure_minimal hv_upper_ioo (isClosed_le hv_global continuous_const)
    rw [closure_Ioo zero_ne_one] at hcl_sub
    exact hcl_sub ht
  exact ⟨hc2, hbc0, hbc1, hode, fun t ht ↦ abs_le.2 ⟨hv_lower t ht, hv_upper t ht⟩⟩

private lemma norm_c1Val_le_energy_bound_of_smul_nonlinearOp_eq {f : ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    (hf : IsSemipositoneNonlinearity f β) {ε : ℝ} {hε : 0 < ε} {p : ScaledC1 ε hε}
    (hp_cone : p ∈ positiveCone β ε hε) (hp_val_lt : ‖c1Val p‖ < 1)
    {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) (hfix : μ • nonlinearOp f β ε hε p = p)
    {B₁ C₀ : ℝ} (hB₁ : 0 ≤ B₁) (hC₀ : 0 ≤ C₀)
    (hf_upper : ∀ t ∈ I01, ∀ u ∈ Ico (0 : ℝ) 1, f t u ≤ B₁ * minkowskiPhi u + C₀) :
    ‖c1Val p‖ ≤ √(1 - 1 / (1 + B₁ + C₀) ^ 2) := by
  obtain ⟨hc2, hbc0, hbc1, hode, hv_abs_le⟩ :=
    smul_nonlinearOp_ode_and_bounds hf hp_cone hp_val_lt hμ hfix
  have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
    ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
      (c1Fun_le_norm_c1Val p s).trans_lt hp_val_lt⟩
  have hv_global : Continuous (c1DerivFun p) := continuous_c1DerivFun p
  have hv_cont : ContinuousOn (c1DerivFun p) I01 := hv_global.continuousOn
  have hv0 : c1DerivFun p 0 = 0 := by
    rw [← derivWithin_c1Fun_eq p (left_mem_Icc.2 zero_le_one)]; exact hbc0
  have hv_diff_ioo : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (c1DerivFun p) s := by
    intro s hs
    have hev : c1DerivFun p =ᶠ[𝓝 s] deriv (c1Fun p) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun _ hr ↦
        (derivWithin_c1Fun_eq p (Ioo_subset_Icc_self hr)).symm.trans
          (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2))
    exact (differentiableAt_deriv_of_contDiffOn_two hc2 hs).congr_of_eventuallyEq hev
  let K₀ : ℝ := 1 + B₁ + C₀
  have hK₀_ge1 : 1 ≤ K₀ := by dsimp [K₀]; linarith
  have hK₀_pos : 0 < K₀ := by linarith
  let α₀ : ℝ := √(1 - 1 / K₀ ^ 2)
  have hK₀_sq_ge1 : 1 ≤ K₀ ^ 2 := by nlinarith
  have hα₀_nonneg : 0 ≤ α₀ := Real.sqrt_nonneg _
  have hα₀_lt_one : α₀ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    linarith [div_pos zero_lt_one (sq_pos_of_pos hK₀_pos)]
  have hneg_deriv_le : ∀ t ∈ I01, -c1DerivFun p t ≤ α₀ := by
    intro t ht
    by_contra! hlt_neg
    let m : ℝ := (α₀ - c1DerivFun p t) / 2
    have hm_gt_α₀ : α₀ < m := by dsimp [m]; linarith
    have hm_pos : 0 < m := lt_of_le_of_lt hα₀_nonneg hm_gt_α₀
    have hm_lt1 : m < 1 := by
      have h1 := (abs_le.1 (hv_abs_le t ht)).1
      dsimp [m]; linarith [neg_add_cancel (1 : ℝ)]
    let T : Set ℝ := {r ∈ Icc (0 : ℝ) t | c1DerivFun p r ≤ -m}
    have hT_ne : T.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, by dsimp [m]; linarith⟩
    have hT_bdd : BddBelow T := ⟨0, fun _ hr ↦ hr.1.1⟩
    have hT_closed : IsClosed T := isClosed_Icc.inter (isClosed_le hv_global continuous_const)
    let t₁ : ℝ := sInf T
    have ht₁_mem : t₁ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have ht₁_I01 : t₁ ∈ I01 := ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht.2⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ by
      have h := ht₁_mem.2; rw [← heq, hv0] at h; linarith
    have hv_ge_neg_m : ∀ r ∈ Icc (0 : ℝ) t₁, -m ≤ c1DerivFun p r := by
      intro r hr
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · have hcl : t₁ ∈ closure (Ioo (0 : ℝ) t₁) := by
          rw [closure_Ioo ht₁_pos.ne]; exact ⟨ht₁_pos.le, le_rfl⟩
        have hsub_cl : closure (Ioo (0 : ℝ) t₁) ⊆ {s | -m ≤ c1DerivFun p s} :=
          closure_minimal (fun s hs ↦ by_contra fun hlt_s ↦
            hs.2.not_ge (csInf_le hT_bdd
              ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, le_of_not_ge hlt_s⟩))
            (isClosed_le continuous_const hv_global)
        exact hsub_cl hcl
      · by_contra! hlt_r
        exact hlt.not_ge (csInf_le hT_bdd ⟨⟨hr.1, hlt.le.trans ht₁_mem.1.2⟩, hlt_r.le⟩)
    have hvt₁_eq : c1DerivFun p t₁ = -m :=
      le_antisymm ht₁_mem.2 (hv_ge_neg_m t₁ ⟨ht₁_pos.le, le_rfl⟩)
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) t₁ | 0 ≤ c1DerivFun p s}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁_pos.le⟩, by linarith [hv0]⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hv_global)
    let a : ℝ := sSup S
    have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ by
      have h := ha_mem.2; rw [heq, hvt₁_eq] at h; linarith
    have hv_neg_on : ∀ s ∈ Ioc a t₁, c1DerivFun p s < 0 := by
      intro s hs
      by_contra! hge
      exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨ha_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩)
    have hva0 : c1DerivFun p a = 0 := by
      refine le_antisymm ?_ ha_mem.2
      have hcl : a ∈ closure (Ioc a t₁) := by
        rw [closure_Ioc ha_lt_t₁.ne]; exact ⟨le_rfl, ha_lt_t₁.le⟩
      have hcl_sub : closure (Ioc a t₁) ⊆ {s | c1DerivFun p s ≤ 0} :=
        closure_minimal (fun _ hs ↦ (hv_neg_on _ hs).le) (isClosed_le hv_global continuous_const)
      exact hcl_sub hcl
    have hv_sq_lt_on : ∀ s ∈ Ioc a t₁, c1DerivFun p s ^ 2 < 1 := by
      intro s hs
      have hv_neg := hv_neg_on s hs
      have hv_low := hv_ge_neg_m s ⟨ha_mem.1.1.trans hs.1.le, hs.2⟩
      have h1_add : 0 < 1 + c1DerivFun p s := by linarith [hm_lt1, neg_add_cancel (1 : ℝ)]
      have h1_sub : 0 < 1 - c1DerivFun p s := by linarith
      have hprod : 0 < (1 + c1DerivFun p s) * (1 - c1DerivFun p s) := mul_pos h1_add h1_sub
      linarith [show (1 + c1DerivFun p s) * (1 - c1DerivFun p s) = 1 - c1DerivFun p s ^ 2 by ring]
    have hsub_I01 : Icc a t₁ ⊆ I01 := fun _ hs ↦ ⟨ha_mem.1.1.trans hs.1, hs.2.trans ht₁_I01.2⟩
    let E : ℝ → ℝ := fun s ↦
      (√(1 - c1DerivFun p s ^ 2))⁻¹ - B₁ * √(1 - c1Fun p s ^ 2) + C₀ * c1Fun p s
    have hE_cont : ContinuousOn E (Icc a t₁) := by
      refine (((Continuous.sqrt (continuous_const.sub (continuous_pow 2))).comp_continuousOn
        (hv_cont.mono hsub_I01)).inv₀ ?_).sub
        (continuousOn_const.mul
          ((Continuous.sqrt (continuous_const.sub (continuous_pow 2))).comp_continuousOn
            ((contDiffOn_one_c1Fun p).continuousOn.mono hsub_I01))) |>.add
        (continuousOn_const.mul ((contDiffOn_one_c1Fun p).continuousOn.mono hsub_I01))
      intro s hs
      dsimp only [Function.comp_apply]
      rcases eq_or_lt_of_le hs.1 with rfl | hgt_a
      · rw [hva0]; norm_num
      · exact (Real.sqrt_pos.2 (sub_pos.2 (hv_sq_lt_on s ⟨hgt_a, hs.2⟩))).ne'
    have hE_hasDeriv : ∀ s ∈ Ioo a t₁, HasDerivAt E
        (c1DerivFun p s * (deriv (c1DerivFun p) s / √(1 - c1DerivFun p s ^ 2) ^ 3 +
          B₁ * minkowskiPhi (c1Fun p s) + C₀)) s := by
      intro s hs
      have hs_01 : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt ha_mem.1.1 hs.1, lt_of_lt_of_le hs.2 ht₁_I01.2⟩
      have hv_sq_lt := hv_sq_lt_on s ⟨hs.1, hs.2.le⟩
      have hu_mem := hp_ico s (Ioo_subset_Icc_self hs_01)
      have hu_sq_lt : c1Fun p s ^ 2 < 1 := by nlinarith [hu_mem.1, hu_mem.2]
      have hdu : HasDerivAt (c1Fun p) (c1DerivFun p s) s :=
        (hasDerivWithinAt_c1Fun p (Ioo_subset_Icc_self hs_01)).hasDerivAt
          (Icc_mem_nhds hs_01.1 hs_01.2)
      have hdv : HasDerivAt (c1DerivFun p) (deriv (c1DerivFun p) s) s :=
        (hv_diff_ioo s hs_01).hasDerivAt
      have hdv_sub : HasDerivAt (fun r ↦ 1 - c1DerivFun p r ^ 2)
          (-(2 * c1DerivFun p s * deriv (c1DerivFun p) s)) s := by
        simpa using (hdv.pow 2).const_sub (1 : ℝ)
      have hdu_sub : HasDerivAt (fun r ↦ 1 - c1Fun p r ^ 2)
          (-(2 * c1Fun p s * c1DerivFun p s)) s := by
        simpa using (hdu.pow 2).const_sub (1 : ℝ)
      have h1 : HasDerivAt (fun r ↦ (√(1 - c1DerivFun p r ^ 2))⁻¹)
          (c1DerivFun p s * (deriv (c1DerivFun p) s / √(1 - c1DerivFun p s ^ 2) ^ 3)) s := by
        refine (HasDerivAt.inv (HasDerivAt.sqrt hdv_sub (sub_pos.2 hv_sq_lt).ne')
          (Real.sqrt_pos.2 (sub_pos.2 hv_sq_lt)).ne').congr_deriv ?_
        have hsr : √(1 - c1DerivFun p s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hv_sq_lt)).ne'
        field_simp [hsr]
      have h2 : HasDerivAt (fun r ↦ B₁ * √(1 - c1Fun p r ^ 2))
          (-(B₁ * minkowskiPhi (c1Fun p s) * c1DerivFun p s)) s := by
        refine (HasDerivAt.const_mul B₁
          (HasDerivAt.sqrt hdu_sub (sub_pos.2 hu_sq_lt).ne')).congr_deriv ?_
        have hsr : √(1 - c1Fun p s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hu_sq_lt)).ne'
        rw [minkowskiPhi_def]; field_simp [hsr]
      refine ((h1.sub h2).add (hdu.const_mul C₀)).congr_deriv ?_
      ring
    have hE_anti : AntitoneOn E (Icc a t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a t₁) hE_cont (fun s hs ↦
        (hE_hasDeriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_01 : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt ha_mem.1.1 hs.1, lt_of_lt_of_le hs.2 ht₁_I01.2⟩
      have hv_neg := hv_neg_on s ⟨hs.1, hs.2.le⟩
      have hv_sq_lt := hv_sq_lt_on s ⟨hs.1, hs.2.le⟩
      have hu_mem := hp_ico s (Ioo_subset_Icc_self hs_01)
      rw [(hE_hasDeriv s hs).deriv]
      have hev : c1DerivFun p =ᶠ[𝓝 s] deriv (c1Fun p) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs_01.1 hs_01.2) fun _ hr ↦
          (derivWithin_c1Fun_eq p (Ioo_subset_Icc_self hr)).symm.trans
            (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2))
      have hode_s := hode s hs_01
      rw [← hev.deriv_eq, nonlinearityTerm_apply] at hode_s
      have hnonpos : (μ - 1) * β s * c1Fun p s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [hμ.2])
          (hf.2.2.2.1 s (Ioo_subset_Icc_self hs_01))) hu_mem.1
      have haux_eq : minkowskiAuxH (c1DerivFun p s) = √(1 - c1DerivFun p s ^ 2) ^ 3 :=
        minkowskiAuxH_of_abs_le (hv_abs_le s (Ioo_subset_Icc_self hs_01))
      have haux_pos : 0 < √(1 - c1DerivFun p s ^ 2) ^ 3 :=
        pow_pos (Real.sqrt_pos.2 (sub_pos.2 hv_sq_lt)) 3
      have hf_pos_bound : 0 ≤ B₁ * minkowskiPhi (c1Fun p s) + C₀ :=
        add_nonneg (mul_nonneg hB₁ (minkowskiPhi_nonneg hu_mem.1)) hC₀
      have h_neg_v' : -deriv (c1DerivFun p) s ≤
          (B₁ * minkowskiPhi (c1Fun p s) + C₀) * √(1 - c1DerivFun p s ^ 2) ^ 3 := by
        have h1 := hf_upper s (Ioo_subset_Icc_self hs_01) (c1Fun p s) hu_mem
        have h2 : f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) ≤
            (B₁ * minkowskiPhi (c1Fun p s) + C₀) * minkowskiAuxH (c1DerivFun p s) :=
          mul_le_mul_of_nonneg_right h1 (minkowskiAuxH_nonneg _)
        have h3 : μ * (f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s)) ≤
            (B₁ * minkowskiPhi (c1Fun p s) + C₀) * minkowskiAuxH (c1DerivFun p s) :=
          (mul_le_mul_of_nonneg_left h2 hμ.1.le).trans
            (mul_le_of_le_one_left (mul_nonneg hf_pos_bound (minkowskiAuxH_nonneg _)) hμ.2)
        rw [haux_eq] at h3 hode_s
        linarith [hode_s, h3, hnonpos,
          show μ * (f s (c1Fun p s) * √(1 - c1DerivFun p s ^ 2) ^ 3 + β s * c1Fun p s) -
            β s * c1Fun p s = μ * (f s (c1Fun p s) * √(1 - c1DerivFun p s ^ 2) ^ 3) +
            (μ - 1) * β s * c1Fun p s by ring]
      have hbrack : 0 ≤ deriv (c1DerivFun p) s / √(1 - c1DerivFun p s ^ 2) ^ 3 +
          B₁ * minkowskiPhi (c1Fun p s) + C₀ := by
        have hdiv : -(B₁ * minkowskiPhi (c1Fun p s) + C₀) ≤
            deriv (c1DerivFun p) s / √(1 - c1DerivFun p s ^ 2) ^ 3 := by
          rw [le_div_iff₀ haux_pos]; linarith
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hv_neg.le hbrack
    have hEt₁_le_Ea := hE_anti ⟨le_rfl, ha_lt_t₁.le⟩ ⟨ha_lt_t₁.le, le_rfl⟩ ha_lt_t₁.le
    dsimp only [E] at hEt₁_le_Ea
    have h0_one : (√(1 - (0 : ℝ) ^ 2))⁻¹ = 1 := by norm_num
    rw [hva0, h0_one] at hEt₁_le_Ea
    have hsqrt_u_le1 : √(1 - c1Fun p t₁ ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg _))
    have hsqrt_ua_nonneg : 0 ≤ √(1 - c1Fun p a ^ 2) := Real.sqrt_nonneg _
    have hua_le1 : c1Fun p a ≤ 1 := (hp_ico a (hsub_I01 ⟨le_rfl, ha_lt_t₁.le⟩)).2.le
    have hut_nonneg : 0 ≤ c1Fun p t₁ := (hp_ico t₁ ht₁_I01).1
    have hinv_le : (√(1 - c1DerivFun p t₁ ^ 2))⁻¹ ≤ K₀ := by dsimp [K₀]; nlinarith
    have hvt₁_sq_lt := hv_sq_lt_on t₁ ⟨ha_lt_t₁, le_rfl⟩
    have hsqrt_vt_pos : 0 < √(1 - c1DerivFun p t₁ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hvt₁_sq_lt)
    have h1_le_K₀_sqrt : 1 ≤ K₀ * √(1 - c1DerivFun p t₁ ^ 2) := by
      rw [inv_le_comm₀ hsqrt_vt_pos hK₀_pos] at hinv_le
      have hmul := mul_le_mul_of_nonneg_left hinv_le hK₀_pos.le
      rwa [mul_inv_cancel₀ hK₀_pos.ne'] at hmul
    have hsq_bound : 1 ≤ K₀ ^ 2 * (1 - c1DerivFun p t₁ ^ 2) := by
      have hsq := pow_le_pow_left₀ zero_le_one h1_le_K₀_sqrt 2
      rwa [one_pow, mul_pow, Real.sq_sqrt (sub_pos.2 hvt₁_sq_lt).le] at hsq
    have hvt₁_sq_le : m ^ 2 ≤ 1 - 1 / K₀ ^ 2 := by
      rw [hvt₁_eq, neg_sq] at hsq_bound
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos hK₀_pos)]
      nlinarith
    have hα₀_sq : α₀ ^ 2 = 1 - 1 / K₀ ^ 2 := Real.sq_sqrt (by
      have : 1 / K₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hK₀_pos)).2 hK₀_sq_ge1
      linarith)
    nlinarith
  rw [ContinuousMap.norm_le (c1Val p) (Real.sqrt_nonneg _)]
  intro t
  rw [Real.norm_eq_abs, ← c1Fun_of_mem p t.2, abs_of_nonneg (hp_ico t.1 t.2).1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.2
    ((contDiffOn_one_c1Fun p).continuousOn.mono (Icc_subset_Icc_left t.2.1))
    (fun s hs ↦ (hasDerivWithinAt_c1Fun p ⟨t.2.1.trans hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds (t.2.1.trans_lt hs.1) hs.2))
    (hv_cont.mono (Icc_subset_Icc_left t.2.1) |>.intervalIntegrable_of_Icc t.2.2)
  rw [hbc1, zero_sub] at hftc
  have hmono_int : ∫ s in t.1..1, (-c1DerivFun p s) ≤ ∫ _ in t.1..1, α₀ :=
    intervalIntegral.integral_mono_on t.2.2
      ((hv_cont.neg.mono (Icc_subset_Icc_left t.2.1)).intervalIntegrable_of_Icc t.2.2)
      intervalIntegrable_const fun s hs ↦ hneg_deriv_le s ⟨t.2.1.trans hs.1, hs.2⟩
  rw [intervalIntegral.integral_neg, hftc, neg_neg, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm] at hmono_int
  have h1_sub_le1 : 1 - t.1 ≤ 1 := by linarith [t.2.1]
  exact hmono_int.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) h1_sub_le1)

/-! ### 3. Theorem 1.1: Superlinear at `0`, Sublinear at `1` -/

/-- **Theorem 1.1** (`arXiv:2608.05711`, Section 1 & Section 3): existence of at least one
positive classical solution to the Minkowski mixed boundary value problem when `f` is semipositone
`(H1)`, superlinear at `0` relative to `b₀` `(H2)` with `λ₁(b₀) < ρ³`, and sublinear at `1`
relative to `b₁ φ` `(H3)` with `λ₁(b₁) > 1 / ρ` and smallness condition `(1.5)`. -/
theorem exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear
    {f : ℝ → ℝ → ℝ} {β b₀ b₁ : ℝ → ℝ} {σ γ ρ C₀ : ℝ}
    (hf : IsSemipositoneNonlinearity f β)
    (hb₀ : HasOriginSuperlinearBound f σ b₀)
    (hb₁ : HasUnitSublinearBound f γ b₁)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlam₀ : ODE.mixedBvpFirstEig b₀ < ρ ^ 3)
    (hlam₁ : 1 / ρ < ODE.mixedBvpFirstEig b₁)
    (hC₀_nonneg : 0 ≤ C₀)
    (hC₀_bound : ∀ t ∈ I01, ∀ u ∈ Ico (0 : ℝ) 1, f t u ≤ b₁ t * minkowskiPhi u + C₀)
    (h15 : C₀ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₁ t) <
      (ODE.mixedBvpFirstEig b₁ - 1 / ρ) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₁ t * ODE.mixedBvpGreen β t t ^ 2) :
    ∃ u : ℝ → ℝ, IsPositiveMinkowskiMixedSol f u := by
  let D₁ : ℝ := (ODE.mixedBvpFirstEig b₁ - 1 / ρ) * ODE.mixedBvpDelta β ^ 2 *
    ∫ t in (0 : ℝ)..1, b₁ t * ODE.mixedBvpGreen β t t ^ 2
  have hD₁_pos : 0 < D₁ :=
    mul_pos (mul_pos (sub_pos.2 hlam₁)
      (sq_pos_of_pos (ODE.mixedBvpDelta_pos hf.2.2.1 hf.2.2.2.1)))
      (integral_b_mul_green_diag_sq_pos hf.2.2.1 hf.2.2.2.1 hb₁.2.1)
  let R₀ : ℝ := (C₀ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₁ t)) / D₁
  have hR₀_lt1 : R₀ < 1 := (div_lt_one hD₁_pos).2 h15
  obtain ⟨t_b₁, ht_b₁, hb₁_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)) hb₁.2.1.1
  let B₁ : ℝ := b₁ t_b₁
  have hB₁_nonneg : 0 ≤ B₁ := hb₁.2.1.2.1 t_b₁ ht_b₁
  let K₀ : ℝ := 1 + B₁ + C₀
  have hK₀_ge1 : 1 ≤ K₀ := by dsimp [K₀]; linarith
  have hK₀_pos : 0 < K₀ := by linarith
  let R_crit : ℝ := √(1 - 1 / K₀ ^ 2)
  have hR_crit_lt1 : R_crit < 1 := by
    have h1 : 1 - 1 / K₀ ^ 2 < 1 := sub_lt_self 1 (div_pos zero_lt_one (sq_pos_of_pos hK₀_pos))
    simpa [R_crit] using Real.sqrt_lt_sqrt (by
      have : 1 / K₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hK₀_pos)).2 (by nlinarith)
      linarith) h1
  let R_low : ℝ := max (max R₀ γ) R_crit
  have hR_low_lt1 : R_low < 1 := max_lt (max_lt hR₀_lt1 hb₁.1.2) hR_crit_lt1
  let R : ℝ := (R_low + 1) / 2
  have hR_gt : R_low < R := by dsimp [R]; linarith
  have hR_lt1 : R < 1 := by dsimp [R]; linarith
  have hR_pos : 0 < R :=
    lt_trans hb₁.1.1 ((le_max_right R₀ γ).trans_lt ((le_max_left _ R_crit).trans_lt hR_gt))
  let ε : ℝ := R / 2
  have hε : 0 < ε := half_pos hR_pos
  have h1_sub_ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  let r : ℝ := min (σ / 2) (min (ε * √(1 - ρ ^ 2) / 2) (R / 2))
  have hr_pos : 0 < r := lt_min (half_pos hb₀.1)
    (lt_min (half_pos (mul_pos hε (Real.sqrt_pos.2 h1_sub_ρ_pos))) (half_pos hR_pos))
  have hr_lt_R : r < R :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR_pos))
  have hr_lt_σ : r < σ := (min_le_left _ _).trans_lt (half_lt_self hb₀.1)
  have hK := isProperConvexCone_positiveCone hf.2.2.1 hf.2.2.2.1 ε hε
  have hA_cont := continuousOn_nonlinearOp hf ε hε hR_pos.le hR_lt1
  have hA_maps := mapsTo_nonlinearOp_positiveCone hf ε hε hR_pos.le hR_lt1
  have hA_comp := isCompact_closure_image_nonlinearOp hf ε hε hR_pos.le hR_lt1
  let e₀ := firstEigScaledC1 b₀ hb₀.2.1 ε hε
  have he₀K := firstEigScaledC1_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hb₀.2.1 ε hε
  have he₀_ne := firstEigScaledC1_ne_zero hb₀.2.1 ε hε
  have homit_inner : ∀ p ∈ positiveCone β ε hε, ‖p‖ = r → ∀ τ : ℝ, 0 ≤ τ →
      p - nonlinearOp f β ε hε p ≠ τ • e₀ := by
    intro p hp_cone hp_norm τ hτ heq
    have hp_val_le_r : ‖c1Val p‖ ≤ r := (norm_c1Val_le_norm p).trans hp_norm.le
    have hp_val_lt1 : ‖c1Val p‖ < 1 := hp_val_le_r.trans_lt (hr_lt_R.trans hR_lt1)
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
      ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
        (c1Fun_le_norm_c1Val p s).trans_lt hp_val_lt1⟩
    have hval_pos : 0 < ‖c1Val p‖ := norm_c1Val_pos_of_norm_pos (hp_norm ▸ hr_pos)
    obtain ⟨-, hibp_rhs⟩ := sub_nonlinearOp_eq_smul_firstEig_pairing hf hb₀.2.1 hp_ico heq
    let φ₀ := ODE.mixedBvpFirstEigFun b₀
    have hspec₀ := ODE.mixedBvpFirstEigFun_spec hb₀.2.1.1 hb₀.2.1.2.1 hb₀.2.1.2.2
    have h1_cont : ContinuousOn (fun t ↦ (ρ ^ 3 * b₀ t + β t) * c1Fun p t * φ₀ t) I01 :=
      (((continuousOn_const.mul hb₀.2.1.1).add hf.2.2.1).mul
        (contDiffOn_one_c1Fun p).continuousOn).mul hspec₀.1.continuousOn
    have h2_cont : ContinuousOn (fun t ↦ (nonlinearityTerm f β ε hε p t +
        τ * (ODE.mixedBvpFirstEig b₀ * b₀ t * φ₀ t + β t * φ₀ t)) * φ₀ t) I01 :=
      ((continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico).add
        (continuousOn_const.mul (((continuousOn_const.mul hb₀.2.1.1).mul hspec₀.1.continuousOn).add
          (hf.2.2.1.mul hspec₀.1.continuousOn)))).mul hspec₀.1.continuousOn
    have hint_le : ∫ t in (0 : ℝ)..1, (ρ ^ 3 * b₀ t + β t) * c1Fun p t * φ₀ t ≤
        ∫ t in (0 : ℝ)..1, (nonlinearityTerm f β ε hε p t +
          τ * (ODE.mixedBvpFirstEig b₀ * b₀ t * φ₀ t + β t * φ₀ t)) * φ₀ t := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (h1_cont.intervalIntegrable_of_Icc zero_le_one)
        (h2_cont.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
      have hφ_nonneg := firstEigFun_nonneg_on_I01 hb₀.2.1 ht
      have hderiv_le_r : |c1DerivFun p t| ≤ r / ε := by
        have h := abs_c1DerivFun_le p t
        rw [hp_norm, inv_mul_eq_div] at h
        exact h
      have hderiv_sq : c1DerivFun p t ^ 2 ≤ 1 - ρ ^ 2 := by
        have hr_div_le : r / ε ≤ √(1 - ρ ^ 2) / 2 := by
          rw [div_le_iff₀ hε]
          have : r ≤ ε * √(1 - ρ ^ 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        have habs_le : |c1DerivFun p t| ≤ √(1 - ρ ^ 2) :=
          hderiv_le_r.trans (hr_div_le.trans (half_le_self (Real.sqrt_nonneg _)))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        rwa [sq_abs, Real.sq_sqrt h1_sub_ρ_pos.le] at hsq
      have haux_ge : ρ ^ 3 ≤ minkowskiAuxH (c1DerivFun p t) :=
        pow_three_le_minkowskiAuxH hρ.1.le hderiv_sq
      have hu_le_σ : c1Fun p t ≤ σ :=
        ((c1Fun_le_norm_c1Val p t).trans hp_val_le_r).trans hr_lt_σ.le
      have hf_ge : b₀ t * c1Fun p t ≤ f t (c1Fun p t) :=
        hb₀.2.2 t ht (c1Fun p t) (hp_ico t ht) hu_le_σ
      have hprod_ge : ρ ^ 3 * (b₀ t * c1Fun p t) ≤
          f t (c1Fun p t) * minkowskiAuxH (c1DerivFun p t) :=
        calc ρ ^ 3 * (b₀ t * c1Fun p t)
            = (b₀ t * c1Fun p t) * ρ ^ 3 := mul_comm _ _
          _ ≤ (b₀ t * c1Fun p t) * minkowskiAuxH (c1DerivFun p t) :=
              mul_le_mul_of_nonneg_left haux_ge (mul_nonneg (hb₀.2.1.2.1 t ht) (hp_ico t ht).1)
          _ ≤ f t (c1Fun p t) * minkowskiAuxH (c1DerivFun p t) :=
              mul_le_mul_of_nonneg_right hf_ge (minkowskiAuxH_nonneg (c1DerivFun p t))
      have hτ_nonneg : 0 ≤ τ * (ODE.mixedBvpFirstEig b₀ * b₀ t * φ₀ t + β t * φ₀ t) :=
        mul_nonneg hτ (add_nonneg (mul_nonneg (mul_nonneg
          (ODE.mixedBvpFirstEig_pos hb₀.2.1.1 hb₀.2.1.2.1 hb₀.2.1.2.2).le (hb₀.2.1.2.1 t ht))
          hφ_nonneg) (mul_nonneg (hf.2.2.2.1 t ht) hφ_nonneg))
      refine mul_le_mul_of_nonneg_right ?_ hφ_nonneg
      rw [nonlinearityTerm_apply]
      linarith
    have hint_lhs_expand :
        (∫ t in (0 : ℝ)..1, (ρ ^ 3 * b₀ t + β t) * c1Fun p t * φ₀ t) =
          ρ ^ 3 * (∫ t in (0 : ℝ)..1, b₀ t * c1Fun p t * φ₀ t) +
            ∫ t in (0 : ℝ)..1, β t * c1Fun p t * φ₀ t := by
      have hi1 := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hb₀.2.1.1 hb₀.2.1 p
      have hi2 := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hf.2.2.1 hb₀.2.1 p
      have hfun : (fun t ↦ (ρ ^ 3 * b₀ t + β t) * c1Fun p t * φ₀ t) =
          fun t ↦ ρ ^ 3 * (b₀ t * c1Fun p t * φ₀ t) + β t * c1Fun p t * φ₀ t := by ext t; ring
      rw [hfun, intervalIntegral.integral_add (hi1.const_mul (ρ ^ 3)) hi2,
        intervalIntegral.integral_const_mul]
    rw [hint_lhs_expand, hibp_rhs] at hint_le
    have hI_pos :=
      integral_b_mul_c1Fun_mul_firstEigFun_pos hf.2.2.1 hf.2.2.2.1 hb₀.2.1 hp_cone hval_pos
    have hlam_ge : ρ ^ 3 ≤ ODE.mixedBvpFirstEig b₀ :=
      (mul_le_mul_iff_of_pos_right hI_pos).1 (by linarith)
    linarith
  have hray_outer : ∀ p ∈ positiveCone β ε hε, ‖p‖ = R → ∀ μ ∈ Ioc (0 : ℝ) 1,
      μ • nonlinearOp f β ε hε p ≠ p := by
    intro p hp_cone hp_norm μ hμ hfix
    have hp_val_lt1 : ‖c1Val p‖ < 1 := (norm_c1Val_le_norm p).trans_lt (hp_norm.trans_lt hR_lt1)
    obtain ⟨-, -, -, -, hv_abs_le⟩ :=
      smul_nonlinearOp_ode_and_bounds hf hp_cone hp_val_lt1 hμ hfix
    have hscaled_le : ‖c1ScaledDeriv p‖ ≤ ε := by
      rw [ContinuousMap.norm_le (c1ScaledDeriv p) hε.le]
      intro t
      have h := hv_abs_le t.1 t.2
      rw [c1DerivFun_of_mem p t.2, abs_mul, abs_of_pos (inv_pos.2 hε)] at h
      rw [Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_left h hε.le
      rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at hmul
    have hval_eq_R : ‖c1Val p‖ = R := by
      have hmax : max ‖c1Val p‖ ‖c1ScaledDeriv p‖ = R := by
        rwa [← norm_scaledC1_eq p]
      have hne_right : ‖c1ScaledDeriv p‖ ≠ R := by
        have : ε < R := half_lt_self hR_pos
        linarith
      rcases max_choice ‖c1Val p‖ ‖c1ScaledDeriv p‖ with h1 | h2
      · linarith
      · exact absurd (h2.symm.trans hmax) hne_right
    have hval_le_crit := norm_c1Val_le_energy_bound_of_smul_nonlinearOp_eq hf hp_cone hp_val_lt1
      hμ hfix hB₁_nonneg hC₀_nonneg fun t ht u hu ↦
        (hC₀_bound t ht u hu).trans (add_le_add_left
          (mul_le_mul_of_nonneg_right (hb₁_max ht) (minkowskiPhi_nonneg hu.1)) C₀)
    have hcrit_lt_R : R_crit < R := (le_max_right _ R_crit).trans_lt hR_gt
    linarith
  obtain ⟨p, hp_cone, hr_lt, hp_lt_R, hp_fix⟩ :=
    hK.exists_strict_fixedPoint_coneAnnulus_of_sub_ne_smul_and_smul_ne hr_pos hr_lt_R
      hA_cont hA_maps hA_comp he₀K he₀_ne homit_inner hray_outer
  exact ⟨c1Fun p, isPositiveMinkowskiMixedSol_of_fixedPoint_nonlinearOp hf hp_cone
    (hr_pos.trans hr_lt) ((norm_c1Val_le_norm p).trans_lt (hp_lt_R.trans hR_lt1)) hp_fix⟩

/-- Specialization of Theorem 1.1 using the compact-box offset `C₀ = unitSublinearOffset f γ b₁`. -/
theorem exists_positiveMinkowskiMixedSol_of_unitSublinearOffset
    {f : ℝ → ℝ → ℝ} {β b₀ b₁ : ℝ → ℝ} {σ γ ρ : ℝ}
    (hf : IsSemipositoneNonlinearity f β)
    (hb₀ : HasOriginSuperlinearBound f σ b₀)
    (hb₁ : HasUnitSublinearBound f γ b₁)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlam₀ : ODE.mixedBvpFirstEig b₀ < ρ ^ 3)
    (hlam₁ : 1 / ρ < ODE.mixedBvpFirstEig b₁)
    (h15 : unitSublinearOffset f γ b₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₁ t) <
      (ODE.mixedBvpFirstEig b₁ - 1 / ρ) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₁ t * ODE.mixedBvpGreen β t t ^ 2) :
    ∃ u : ℝ → ℝ, IsPositiveMinkowskiMixedSol f u :=
  exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear hf hb₀ hb₁ hρ hlam₀ hlam₁
    (unitSublinearOffset_nonneg f γ b₁)
    (fun _ ht _ hu ↦ le_unitSublinearOffset_add hf hb₁ ht hu) h15

/-! ### 4. Repaired Theorem 1.2: Sublinear at `0`, Superlinear at `1` -/

/-- **Repaired Theorem 1.2** (`arXiv:2608.05711`, Section 1 & Section 3): existence of at least one
positive classical solution to the Minkowski mixed boundary value problem when `f` is semipositone
`(H1)`, sublinear at `0` relative to `b₂` `(H4)` with `λ₁(b₂) > 1`, superlinear at `1` relative to
`b₃ φ` `(H5)` with `λ₁(b₃) < ρ³` and smallness condition `(1.6)`, together with the explicit
outer-sphere slope bound along `p - A p = τ φ₁(b₃)`. -/
theorem exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear
    {f : ℝ → ℝ → ℝ} {β b₂ b₃ : ℝ → ℝ} {σ γ ρ C₁ : ℝ}
    (hf : IsSemipositoneNonlinearity f β)
    (hb₂ : HasOriginSublinearBound f σ b₂)
    (hb₃ : HasUnitSuperlinearBound f γ b₃)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlam₂ : 1 < ODE.mixedBvpFirstEig b₂)
    (hlam₃ : ODE.mixedBvpFirstEig b₃ < ρ ^ 3)
    (hC₁_nonneg : 0 ≤ C₁)
    (hC₁_bound : ∀ t ∈ I01, ∀ u ∈ Ico (0 : ℝ) 1, b₃ t * minkowskiPhi u - C₁ ≤ f t u)
    (h16 : C₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t) <
      (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2)
    (hslope_outer : ∃ (ε : ℝ) (hε : 0 < ε) (R : ℝ),
      max ((C₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t)) /
        ((ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
          ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2)) γ < R ∧
      R < 1 ∧
      ∀ p ∈ positiveCone β ε hε, ‖p‖ = R → ∀ τ : ℝ, 0 ≤ τ →
        p - nonlinearOp f β ε hε p = τ • firstEigScaledC1 b₃ hb₃.2.1 ε hε →
        ε * ‖c1Deriv p‖ < R ∧ ∀ t ∈ I01, c1DerivFun p t ^ 2 ≤ 1 - ρ ^ 2) :
    ∃ u : ℝ → ℝ, IsPositiveMinkowskiMixedSol f u := by
  let D₃ : ℝ := (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
    ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2
  have hD₃_pos : 0 < D₃ :=
    mul_pos (mul_pos (sub_pos.2 hlam₃)
      (sq_pos_of_pos (ODE.mixedBvpDelta_pos hf.2.2.1 hf.2.2.2.1)))
      (integral_b_mul_green_diag_sq_pos hf.2.2.1 hf.2.2.2.1 hb₃.2.1)
  obtain ⟨ε, hε, R, hR_gt, hR_lt1, houter⟩ := hslope_outer
  let R₀_bar : ℝ := (C₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t)) / D₃
  have hR₀_lt1 : R₀_bar < 1 := (div_lt_one hD₃_pos).2 h16
  have hR₀_lt_R : R₀_bar < R := (le_max_left R₀_bar γ).trans_lt hR_gt
  have hR_pos : 0 < R := hb₃.1.1.trans ((le_max_right R₀_bar γ).trans_lt hR_gt)
  let r : ℝ := min (σ / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (half_pos hb₂.1) (half_pos hR_pos)
  have hr_lt_R : r < R := (min_le_right _ _).trans_lt (half_lt_self hR_pos)
  have hr_lt_σ : r < σ := (min_le_left _ _).trans_lt (half_lt_self hb₂.1)
  have hK := isProperConvexCone_positiveCone hf.2.2.1 hf.2.2.2.1 ε hε
  have hA_cont := continuousOn_nonlinearOp hf ε hε hR_pos.le hR_lt1
  have hA_maps := mapsTo_nonlinearOp_positiveCone hf ε hε hR_pos.le hR_lt1
  have hA_comp := isCompact_closure_image_nonlinearOp hf ε hε hR_pos.le hR_lt1
  let e₃ := firstEigScaledC1 b₃ hb₃.2.1 ε hε
  have he₃K := firstEigScaledC1_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hb₃.2.1 ε hε
  have he₃_ne := firstEigScaledC1_ne_zero hb₃.2.1 ε hε
  have hray_inner : ∀ p ∈ positiveCone β ε hε, ‖p‖ = r → ∀ μ ∈ Ioc (0 : ℝ) 1,
      μ • nonlinearOp f β ε hε p ≠ p := by
    intro p hp_cone hp_norm μ hμ hfix
    have hp_val_le_r : ‖c1Val p‖ ≤ r := (norm_c1Val_le_norm p).trans hp_norm.le
    have hp_val_lt1 : ‖c1Val p‖ < 1 := hp_val_le_r.trans_lt (hr_lt_R.trans hR_lt1)
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
      ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
        (c1Fun_le_norm_c1Val p s).trans_lt hp_val_lt1⟩
    have hval_pos : 0 < ‖c1Val p‖ := norm_c1Val_pos_of_norm_pos (hp_norm ▸ hr_pos)
    obtain ⟨hc2, hbc0, hbc1, hode, -⟩ :=
      smul_nonlinearOp_ode_and_bounds hf hp_cone hp_val_lt1 hμ hfix
    have hibp := integral_neg_deriv2_add_mul_firstEigFun hf.2.2.1 hb₂.2.1 hc2 hbc0 hbc1
    let φ₂ := ODE.mixedBvpFirstEigFun b₂
    have hspec₂ := ODE.mixedBvpFirstEigFun_spec hb₂.2.1.1 hb₂.2.1.2.1 hb₂.2.1.2.2
    have h1_cont : ContinuousOn (fun t ↦ μ * nonlinearityTerm f β ε hε p t * φ₂ t) I01 :=
      (continuousOn_const.mul (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)).mul
        hspec₂.1.continuousOn
    have h2_cont : ContinuousOn (fun t ↦ (b₂ t + β t) * c1Fun p t * φ₂ t) I01 :=
      ((hb₂.2.1.1.add hf.2.2.1).mul (contDiffOn_one_c1Fun p).continuousOn).mul hspec₂.1.continuousOn
    have hcongr :
        (∫ t in (0 : ℝ)..1, (-deriv (deriv (c1Fun p)) t + β t * c1Fun p t) * φ₂ t) =
        ∫ t in (0 : ℝ)..1, μ * nonlinearityTerm f β ε hε p t * φ₂ t := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [φ₂, hspec₂.2.2.2.2]
      · rw [hode t ⟨ht.1, hlt⟩]
    have hint_le : ∫ t in (0 : ℝ)..1, (-deriv (deriv (c1Fun p)) t + β t * c1Fun p t) * φ₂ t ≤
        ∫ t in (0 : ℝ)..1, (b₂ t + β t) * c1Fun p t * φ₂ t := by
      rw [hcongr]
      refine intervalIntegral.integral_mono_on zero_le_one
        (h1_cont.intervalIntegrable_of_Icc zero_le_one)
        (h2_cont.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
      have hφ_nonneg := firstEigFun_nonneg_on_I01 hb₂.2.1 ht
      have hu_mem := hp_ico t ht
      have hu_le_σ : c1Fun p t ≤ σ :=
        ((c1Fun_le_norm_c1Val p t).trans hp_val_le_r).trans hr_lt_σ.le
      have hf_le : f t (c1Fun p t) ≤ b₂ t * c1Fun p t := hb₂.2.2 t ht (c1Fun p t) hu_mem hu_le_σ
      have hfh_le : f t (c1Fun p t) * minkowskiAuxH (c1DerivFun p t) ≤ b₂ t * c1Fun p t :=
        (mul_le_mul_of_nonneg_right hf_le (minkowskiAuxH_nonneg (c1DerivFun p t))).trans
          (mul_le_of_le_one_right (mul_nonneg (hb₂.2.1.2.1 t ht) hu_mem.1)
            (minkowskiAuxH_le_one (c1DerivFun p t)))
      have hterm_nonneg : 0 ≤ nonlinearityTerm f β ε hε p t := nonlinearityTerm_nonneg hf hp_ico ht
      have hterm_le : nonlinearityTerm f β ε hε p t ≤ (b₂ t + β t) * c1Fun p t := by
        rw [nonlinearityTerm_apply]; linarith
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hterm_nonneg hμ.2).trans hterm_le)
        hφ_nonneg
    have hint_rhs_expand :
        (∫ t in (0 : ℝ)..1, (b₂ t + β t) * c1Fun p t * φ₂ t) =
          (∫ t in (0 : ℝ)..1, b₂ t * c1Fun p t * φ₂ t) +
            ∫ t in (0 : ℝ)..1, β t * c1Fun p t * φ₂ t := by
      have hi1 := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hb₂.2.1.1 hb₂.2.1 p
      have hi2 := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hf.2.2.1 hb₂.2.1 p
      have hfun : (fun t ↦ (b₂ t + β t) * c1Fun p t * φ₂ t) =
          fun t ↦ b₂ t * c1Fun p t * φ₂ t + β t * c1Fun p t * φ₂ t := by ext t; ring
      rw [hfun, intervalIntegral.integral_add hi1 hi2]
    rw [hibp, hint_rhs_expand] at hint_le
    have hI_pos :=
      integral_b_mul_c1Fun_mul_firstEigFun_pos hf.2.2.1 hf.2.2.2.1 hb₂.2.1 hp_cone hval_pos
    have hlam_le : ODE.mixedBvpFirstEig b₂ ≤ 1 := by
      have hmul : ODE.mixedBvpFirstEig b₂ * (∫ t in (0 : ℝ)..1, b₂ t * c1Fun p t * φ₂ t) ≤
          1 * (∫ t in (0 : ℝ)..1, b₂ t * c1Fun p t * φ₂ t) := by linarith
      exact (mul_le_mul_iff_of_pos_right hI_pos).1 hmul
    linarith
  have homit_outer : ∀ p ∈ positiveCone β ε hε, ‖p‖ = R → ∀ τ : ℝ, 0 ≤ τ →
      p - nonlinearOp f β ε hε p ≠ τ • e₃ := by
    intro p hp_cone hp_norm τ hτ heq
    obtain ⟨hderiv_lt, hslope_sq⟩ := houter p hp_cone hp_norm τ hτ heq
    have hval_eq_R : ‖c1Val p‖ = R := by
      have hmax : max ‖c1Val p‖ (ε * ‖c1Deriv p‖) = R := by
        rw [← hp_norm, norm_scaledC1_eq p, c1Deriv_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hε.le), ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      rcases max_choice ‖c1Val p‖ (ε * ‖c1Deriv p‖) with h1 | h2
      · linarith
      · exact absurd (h2.symm.trans hmax) hderiv_lt.ne
    have hp_val_lt1 : ‖c1Val p‖ < 1 := hval_eq_R.trans_lt hR_lt1
    have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
      ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
        (c1Fun_le_norm_c1Val p s).trans_lt hp_val_lt1⟩
    obtain ⟨-, hibp_rhs⟩ := sub_nonlinearOp_eq_smul_firstEig_pairing hf hb₃.2.1 hp_ico heq
    let φ₃ := ODE.mixedBvpFirstEigFun b₃
    have hspec₃ := ODE.mixedBvpFirstEigFun_spec hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2
    have h1_cont :
        ContinuousOn (fun t ↦ (ρ ^ 3 * b₃ t * c1Fun p t - C₁ + β t * c1Fun p t) * φ₃ t) I01 :=
      ((((continuousOn_const.mul hb₃.2.1.1).mul (contDiffOn_one_c1Fun p).continuousOn).sub
        continuousOn_const).add (hf.2.2.1.mul (contDiffOn_one_c1Fun p).continuousOn)).mul
        hspec₃.1.continuousOn
    have h2_cont : ContinuousOn (fun t ↦ (nonlinearityTerm f β ε hε p t +
        τ * (ODE.mixedBvpFirstEig b₃ * b₃ t * φ₃ t + β t * φ₃ t)) * φ₃ t) I01 :=
      ((continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico).add
        (continuousOn_const.mul (((continuousOn_const.mul hb₃.2.1.1).mul hspec₃.1.continuousOn).add
          (hf.2.2.1.mul hspec₃.1.continuousOn)))).mul hspec₃.1.continuousOn
    have hint_le : ∫ t in (0 : ℝ)..1, (ρ ^ 3 * b₃ t * c1Fun p t - C₁ + β t * c1Fun p t) * φ₃ t ≤
        ∫ t in (0 : ℝ)..1, (nonlinearityTerm f β ε hε p t +
          τ * (ODE.mixedBvpFirstEig b₃ * b₃ t * φ₃ t + β t * φ₃ t)) * φ₃ t := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (h1_cont.intervalIntegrable_of_Icc zero_le_one)
        (h2_cont.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
      have hφ_nonneg := firstEigFun_nonneg_on_I01 hb₃.2.1 ht
      have haux_ge : ρ ^ 3 ≤ minkowskiAuxH (c1DerivFun p t) :=
        pow_three_le_minkowskiAuxH hρ.1.le (hslope_sq t ht)
      have hf_ge := hC₁_bound t ht (c1Fun p t) (hp_ico t ht)
      have hprod_ge : ρ ^ 3 * b₃ t * c1Fun p t - C₁ ≤
          f t (c1Fun p t) * minkowskiAuxH (c1DerivFun p t) := by
        have h1 := mul_le_mul_of_nonneg_right hf_ge (minkowskiAuxH_nonneg (c1DerivFun p t))
        rw [sub_mul] at h1
        have h2 : C₁ * minkowskiAuxH (c1DerivFun p t) ≤ C₁ :=
          mul_le_of_le_one_right hC₁_nonneg (minkowskiAuxH_le_one _)
        have h3 : ρ ^ 3 * (b₃ t * c1Fun p t) ≤
            (b₃ t * minkowskiPhi (c1Fun p t)) * minkowskiAuxH (c1DerivFun p t) :=
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (self_le_minkowskiPhi (hp_ico t ht))
              (hb₃.2.1.2.1 t ht))
            (pow_nonneg hρ.1.le 3)).trans
            (mul_comm (ρ ^ 3) _ ▸ mul_le_mul_of_nonneg_left haux_ge
              (mul_nonneg (hb₃.2.1.2.1 t ht) (minkowskiPhi_nonneg (hp_ico t ht).1)))
        linarith
      have hτ_nonneg : 0 ≤ τ * (ODE.mixedBvpFirstEig b₃ * b₃ t * φ₃ t + β t * φ₃ t) :=
        mul_nonneg hτ (add_nonneg (mul_nonneg (mul_nonneg
          (ODE.mixedBvpFirstEig_pos hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2).le (hb₃.2.1.2.1 t ht))
          hφ_nonneg) (mul_nonneg (hf.2.2.2.1 t ht) hφ_nonneg))
      refine mul_le_mul_of_nonneg_right ?_ hφ_nonneg
      rw [nonlinearityTerm_apply]
      linarith
    have hint_lhs_expand :
        (∫ t in (0 : ℝ)..1, (ρ ^ 3 * b₃ t * c1Fun p t - C₁ + β t * c1Fun p t) * φ₃ t) =
          ρ ^ 3 * (∫ t in (0 : ℝ)..1, b₃ t * c1Fun p t * φ₃ t) -
            C₁ * (∫ t in (0 : ℝ)..1, φ₃ t) +
            ∫ t in (0 : ℝ)..1, β t * c1Fun p t * φ₃ t := by
      have hi1 := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hb₃.2.1.1 hb₃.2.1 p
      have hi2 : IntervalIntegrable (fun t ↦ φ₃ t) volume 0 1 :=
        hspec₃.1.continuousOn.intervalIntegrable_of_Icc zero_le_one
      have hi3 := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hf.2.2.1 hb₃.2.1 p
      have hfun : (fun t ↦ (ρ ^ 3 * b₃ t * c1Fun p t - C₁ + β t * c1Fun p t) * φ₃ t) =
          fun t ↦ (ρ ^ 3 * (b₃ t * c1Fun p t * φ₃ t) - C₁ * φ₃ t) + β t * c1Fun p t * φ₃ t := by
        ext t; ring
      rw [hfun, intervalIntegral.integral_add ((hi1.const_mul (ρ ^ 3)).sub (hi2.const_mul C₁)) hi3,
        intervalIntegral.integral_sub (hi1.const_mul (ρ ^ 3)) (hi2.const_mul C₁),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_lhs_expand, hibp_rhs] at hint_le
    have hcone_lower : ODE.mixedBvpDelta β ^ 2 * R *
        (∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2) ≤
        ∫ t in (0 : ℝ)..1, b₃ t * c1Fun p t * φ₃ t := by
      have hi_l : IntervalIntegrable (fun t ↦ b₃ t * ODE.mixedBvpGreen β t t ^ 2) volume 0 1 :=
        (hb₃.2.1.1.mul (((ODE.continuous_mixedBvpGreen hf.2.2.1).comp
          (continuous_id.prodMk continuous_id)).continuousOn.pow 2)).intervalIntegrable_of_Icc
          zero_le_one
      have hi_r := intervalIntegrable_weight_mul_c1Fun_mul_firstEigFun hb₃.2.1.1 hb₃.2.1 p
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one (hi_l.const_mul _) hi_r fun t ht ↦ ?_
      have hp_t : ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t t * R ≤ c1Fun p t := by
        have h := (mem_positiveCone_iff.1 hp_cone) ⟨t, ht⟩
        rw [← c1Fun_of_mem p ht, hval_eq_R] at h
        exact h
      have hφ_t : ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t t ≤ φ₃ t := by
        have h := (mem_positiveCone_iff.1 he₃K) ⟨t, ht⟩
        rw [← c1Fun_of_mem e₃ ht, c1Fun_firstEigScaledC1 hb₃.2.1 ε hε ht,
          norm_c1Val_firstEigScaledC1 hb₃.2.1 ε hε, mul_one] at h
        exact h
      have hδ_nonneg : 0 ≤ ODE.mixedBvpDelta β := (ODE.mixedBvpDelta_pos hf.2.2.1 hf.2.2.2.1).le
      have hG_nonneg : 0 ≤ ODE.mixedBvpGreen β t t :=
        ODE.mixedBvpGreen_nonneg hf.2.2.1 hf.2.2.2.1 ht ht
      have hprod := mul_le_mul hp_t hφ_t (mul_nonneg hδ_nonneg hG_nonneg)
        (c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone ht)
      calc ODE.mixedBvpDelta β ^ 2 * R * (b₃ t * ODE.mixedBvpGreen β t t ^ 2)
          = b₃ t * ((ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t t * R) *
              (ODE.mixedBvpDelta β * ODE.mixedBvpGreen β t t)) := by ring
        _ ≤ b₃ t * (c1Fun p t * φ₃ t) := mul_le_mul_of_nonneg_left hprod (hb₃.2.1.2.1 t ht)
        _ = b₃ t * c1Fun p t * φ₃ t := by ring
    have hmul_pos := mul_le_mul_of_nonneg_left hcone_lower (sub_pos.2 hlam₃).le
    have hD₃_R_le : D₃ * R ≤ C₁ * (∫ t in (0 : ℝ)..1, φ₃ t) := by
      calc D₃ * R = (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) *
            (ODE.mixedBvpDelta β ^ 2 * R *
              ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2) := by
            dsimp [D₃]; ring
        _ ≤ (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) *
              ∫ t in (0 : ℝ)..1, b₃ t * c1Fun p t * φ₃ t := hmul_pos
        _ ≤ C₁ * (∫ t in (0 : ℝ)..1, φ₃ t) := by linarith
    have hR_le : R ≤ R₀_bar := by
      dsimp [R₀_bar]
      rw [le_div_iff₀ hD₃_pos, mul_comm]
      exact hD₃_R_le
    linarith
  obtain ⟨p, hp_cone, hr_lt, hp_lt_R, hp_fix⟩ :=
    hK.exists_strict_fixedPoint_coneAnnulus_of_smul_ne_and_sub_ne_smul hr_pos hr_lt_R
      hA_cont hA_maps hA_comp he₃K he₃_ne hray_inner homit_outer
  exact ⟨c1Fun p, isPositiveMinkowskiMixedSol_of_fixedPoint_nonlinearOp hf hp_cone
    (hr_pos.trans hr_lt) ((norm_c1Val_le_norm p).trans_lt (hp_lt_R.trans hR_lt1)) hp_fix⟩

/-- Concrete sufficient-condition corollary of Repaired Theorem 1.2 when `f(t, u) ≤ M_f` on
`[0, 1] × [0, R]` and `β(t) ≤ M_β` with explicit smallness ensuring the outer-sphere slope bound. -/
theorem exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear_bounded
    {f : ℝ → ℝ → ℝ} {β b₂ b₃ : ℝ → ℝ} {σ γ ρ C₁ M_f M_β R : ℝ}
    (hf : IsSemipositoneNonlinearity f β)
    (hb₂ : HasOriginSublinearBound f σ b₂)
    (hb₃ : HasUnitSuperlinearBound f γ b₃)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlam₂ : 1 < ODE.mixedBvpFirstEig b₂)
    (hlam₃ : ODE.mixedBvpFirstEig b₃ < ρ ^ 3)
    (hC₁_nonneg : 0 ≤ C₁)
    (hC₁_bound : ∀ t ∈ I01, ∀ u ∈ Ico (0 : ℝ) 1, b₃ t * minkowskiPhi u - C₁ ≤ f t u)
    (h16 : C₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t) <
      (ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2)
    (hMf_nonneg : 0 ≤ M_f)
    (hMf_bound : ∀ t ∈ I01, ∀ u ∈ Icc (0 : ℝ) R, f t u ≤ M_f)
    (hMβ_nonneg : 0 ≤ M_β)
    (hMβ_bound : ∀ t ∈ I01, β t ≤ M_β)
    (hR_gt : max ((C₁ * (∫ t in (0 : ℝ)..1, ODE.mixedBvpFirstEigFun b₃ t)) /
      ((ρ ^ 3 - ODE.mixedBvpFirstEig b₃) * ODE.mixedBvpDelta β ^ 2 *
        ∫ t in (0 : ℝ)..1, b₃ t * ODE.mixedBvpGreen β t t ^ 2)) γ < R)
    (hR_lt1 : R < 1)
    (hslope_small :
      (M_f + M_β * R + R * (ODE.mixedBvpFirstEig b₃ * ∫ t in (0 : ℝ)..1, b₃ t)) ^ 2 ≤
        1 - ρ ^ 2) :
    ∃ u : ℝ → ℝ, IsPositiveMinkowskiMixedSol f u := by
  have hR_pos : 0 < R := hb₃.1.1.trans ((le_max_right _ γ).trans_lt hR_gt)
  let I_b₃ : ℝ := ODE.mixedBvpFirstEig b₃ * ∫ t in (0 : ℝ)..1, b₃ t
  have hI_b₃_nonneg : 0 ≤ I_b₃ :=
    mul_nonneg (ODE.mixedBvpFirstEig_pos hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2).le
      (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ hb₃.2.1.2.1 t ht)
  let S_bound : ℝ := M_f + M_β * R + R * I_b₃
  have hS_nonneg : 0 ≤ S_bound := by dsimp [S_bound]; positivity
  let ε : ℝ := R / (S_bound + 1)
  have hε : 0 < ε := div_pos hR_pos (by linarith)
  refine exists_positiveMinkowskiMixedSol_of_originSublinear_unitSuperlinear hf hb₂ hb₃ hρ
    hlam₂ hlam₃ hC₁_nonneg hC₁_bound h16
    ⟨ε, hε, R, hR_gt, hR_lt1, fun p hp_cone hp_norm τ hτ heq ↦ ?_⟩
  have hp_val_le_R : ‖c1Val p‖ ≤ R := (norm_c1Val_le_norm p).trans hp_norm.le
  have hp_ico : ∀ s ∈ I01, c1Fun p s ∈ Ico 0 1 := fun s hs ↦
    ⟨c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hp_cone hs,
      (c1Fun_le_norm_c1Val p s).trans_lt (hp_val_le_R.trans_lt hR_lt1)⟩
  have hA_cone := mapsTo_nonlinearOp_positiveCone hf ε hε hR_pos.le
    hR_lt1 ⟨hp_cone, hp_norm.le⟩
  have hp_eq : p = nonlinearOp f β ε hε p + τ • firstEigScaledC1 b₃ hb₃.2.1 ε hε :=
    (sub_eq_iff_eq_add.1 heq).trans (add_comm _ _)
  have hτ_le_R : τ ≤ R := by
    have h0 : (0 : ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
    have heval := congrArg (fun q : ScaledC1 ε hε ↦ c1Fun q 0) hp_eq
    rw [c1Fun_add, c1Fun_smul, c1Fun_firstEigScaledC1 hb₃.2.1 ε hε h0,
      (ODE.mixedBvpFirstEigFun_spec hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2).2.2.1, mul_one] at heval
    have hA0 := c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hA_cone h0
    have hp0 := (c1Fun_le_norm_c1Val p 0).trans hp_val_le_R
    linarith
  have hspec₃ := ODE.mixedBvpFirstEigFun_spec hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2
  have hφ₃_deriv_le : ∀ t ∈ I01, |c1DerivFun (firstEigScaledC1 b₃ hb₃.2.1 ε hε) t| ≤ I_b₃ := by
    intro t ht
    rw [← derivWithin_c1Fun_eq _ ht,
      derivWithin_congr (fun _ hs ↦ c1Fun_firstEigScaledC1 hb₃.2.1 ε hε hs)
        (c1Fun_firstEigScaledC1 hb₃.2.1 ε hε ht)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hspec₃.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) one_le_two).mono
        (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hode_s := hspec₃.2.1 s (Ioo_subset_Icc_self hs_ioo)
        have hd_s := differentiableAt_deriv_of_contDiffOn_two hspec₃.1 hs_ioo
        refine (hd_s.hasDerivAt.congr_of_eventuallyEq
          (eventuallyEq_derivWithin_I01 hs_ioo)).congr_deriv ?_
        calc deriv (deriv (ODE.mixedBvpFirstEigFun b₃)) s
            = -(ODE.mixedBvpFirstEig b₃ * b₃ s * ODE.mixedBvpFirstEigFun b₃ s) := by linarith)
      (((continuousOn_const.mul hb₃.2.1.1).mul hspec₃.1.continuousOn |>.neg.mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    simp only [Pi.neg_apply, Pi.mul_apply] at hftc
    rw [derivWithin_firstEigFun_zero hb₃.2.1, sub_zero, intervalIntegral.integral_neg] at hftc
    have hlam₃_pos := ODE.mixedBvpFirstEig_pos hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2
    rw [← hftc, abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (mul_nonneg hlam₃_pos.le (hb₃.2.1.2.1 s ⟨hs.1, hs.2.trans ht.2⟩))
        (firstEigFun_nonneg_on_I01 hb₃.2.1 ⟨hs.1, hs.2.trans ht.2⟩))]
    refine (intervalIntegral.integral_mono_on ht.1
      (((continuousOn_const.mul hb₃.2.1.1).mul hspec₃.1.continuousOn |>.mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul hb₃.2.1.1 |>.mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) fun s hs ↦
      mul_le_of_le_one_right (mul_nonneg hlam₃_pos.le (hb₃.2.1.2.1 s ⟨hs.1, hs.2.trans ht.2⟩))
        (ODE.mixedBvpFirstEigFun_le_one hb₃.2.1.1 hb₃.2.1.2.1 hb₃.2.1.2.2
          ⟨hs.1, hs.2.trans ht.2⟩)).trans ?_
    dsimp only [I_b₃]; simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hlam₃_pos.le
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hb₃.2.1.1.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((hb₃.2.1.1.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2),
      intervalIntegral.integral_nonneg (μ := volume) ht.2 fun s hs ↦
        hb₃.2.1.2.1 s ⟨ht.1.trans hs.1, hs.2⟩]
  have hA_deriv_le : ∀ t ∈ I01, |c1DerivFun (nonlinearOp f β ε hε p) t| ≤ M_f + M_β * R := by
    intro t ht
    rw [c1DerivFun_nonlinearOp_eq_of_mem_Ico hf hp_ico ht]
    let U := ODE.mixedBvpGreenOp β (nonlinearityTerm f β ε hε p)
    have hU_c2 := ODE.contDiffOn_mixedBvpGreenOp hf.2.2.1 hf.2.2.2.1
      (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)
    have hU_le_R : ∀ s ∈ I01, 0 ≤ U s ∧ U s ≤ R := by
      intro s hs
      have h1 := c1Fun_nonneg_of_mem_positiveCone hf.2.2.1 hf.2.2.2.1 hA_cone hs
      rw [c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico hs] at h1
      have hev := congrArg (fun q : ScaledC1 ε hε ↦ c1Fun q s) hp_eq
      rw [c1Fun_add, c1Fun_smul, c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico hs,
        c1Fun_firstEigScaledC1 hb₃.2.1 ε hε hs] at hev
      have hτφ : 0 ≤ τ * ODE.mixedBvpFirstEigFun b₃ s :=
        mul_nonneg hτ (firstEigFun_nonneg_on_I01 hb₃.2.1 hs)
      have hps : c1Fun p s ≤ R := (c1Fun_le_norm_c1Val p s).trans hp_val_le_R
      exact ⟨h1, by linarith⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hU_c2.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) one_le_two).mono
        (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hode_s := ODE.mixedBvpGreenOp_ode_Ioo hf.2.2.1 hf.2.2.2.1
          (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico) hs_ioo
        have hd_s := differentiableAt_deriv_of_contDiffOn_two hU_c2 hs_ioo
        refine (hd_s.hasDerivAt.congr_of_eventuallyEq
          (eventuallyEq_derivWithin_I01 hs_ioo)).congr_deriv ?_
        dsimp only [U, Pi.sub_apply, Pi.mul_apply]; linarith)
      ((((hf.2.2.1.mul hU_c2.continuousOn).sub
        (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico)).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    rw [ODE.derivWithin_mixedBvpGreenOp_zero hf.2.2.1
      (continuousOn_nonlinearityTerm hf.1 hf.2.2.1 hp_ico), sub_zero] at hftc
    have hftc' : derivWithin U I01 t =
        ∫ s in (0 : ℝ)..t, (β s * U s - nonlinearityTerm f β ε hε p s) := by
      simpa only [Pi.sub_apply, Pi.mul_apply] using hftc.symm
    rw [hftc', ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := 0) (b := t)
      (C := M_f + M_β * R) fun s hs ↦ ?_).trans
      (mul_le_of_le_one_right (by positivity) (by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2))
    rw [uIoc_of_le ht.1] at hs
    have hs_icc : s ∈ I01 := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hu_icc : c1Fun p s ∈ Icc (0 : ℝ) R :=
      ⟨(hp_ico s hs_icc).1, (c1Fun_le_norm_c1Val p s).trans hp_val_le_R⟩
    have hterm_nonneg : 0 ≤ nonlinearityTerm f β ε hε p s :=
      nonlinearityTerm_nonneg hf hp_ico hs_icc
    have hfh_le : f s (c1Fun p s) * minkowskiAuxH (c1DerivFun p s) ≤ M_f :=
      (mul_le_mul_of_nonneg_right (hMf_bound s hs_icc (c1Fun p s) hu_icc)
        (minkowskiAuxH_nonneg _)).trans (mul_le_of_le_one_right hMf_nonneg (minkowskiAuxH_le_one _))
    have hβ_diff : β s * (c1Fun p s - U s) ≤ M_β * R := by
      have hev := congrArg (fun q : ScaledC1 ε hε ↦ c1Fun q s) hp_eq
      rw [c1Fun_add, c1Fun_smul, c1Fun_nonlinearOp_eq_of_mem_Ico hf hp_ico hs_icc,
        c1Fun_firstEigScaledC1 hb₃.2.1 ε hε hs_icc] at hev
      have hτφ : 0 ≤ τ * ODE.mixedBvpFirstEigFun b₃ s :=
        mul_nonneg hτ (firstEigFun_nonneg_on_I01 hb₃.2.1 hs_icc)
      exact mul_le_mul (hMβ_bound s hs_icc) (by linarith [hu_icc.2, (hU_le_R s hs_icc).1])
        (by linarith) hMβ_nonneg
    have hβU_le : β s * U s ≤ M_β * R :=
      mul_le_mul (hMβ_bound s hs_icc) (hU_le_R s hs_icc).2 (hU_le_R s hs_icc).1 hMβ_nonneg
    have hβ_split : β s * c1Fun p s = β s * (c1Fun p s - U s) + β s * U s := by ring
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨by rw [nonlinearityTerm_apply] at *; linarith,
      by rw [nonlinearityTerm_apply] at *; linarith⟩
  have hp_deriv_le : ∀ t ∈ I01, |c1DerivFun p t| ≤ S_bound := by
    intro t ht
    rw [hp_eq, c1DerivFun_add_smul_of_mem _ _ τ ht]
    calc |c1DerivFun (nonlinearOp f β ε hε p) t +
            τ * c1DerivFun (firstEigScaledC1 b₃ hb₃.2.1 ε hε) t|
        ≤ |c1DerivFun (nonlinearOp f β ε hε p) t| +
            |τ * c1DerivFun (firstEigScaledC1 b₃ hb₃.2.1 ε hε) t| := abs_add_le _ _
      _ ≤ (M_f + M_β * R) + R * I_b₃ := by
          rw [abs_mul, abs_of_nonneg hτ]
          exact add_le_add (hA_deriv_le t ht)
            (mul_le_mul hτ_le_R (hφ₃_deriv_le t ht) (abs_nonneg _) hR_pos.le)
      _ = S_bound := rfl
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hscaled_le : ‖c1ScaledDeriv p‖ ≤ ε * S_bound := by
      rw [ContinuousMap.norm_le (c1ScaledDeriv p) (mul_nonneg hε.le hS_nonneg)]
      intro t
      have h := hp_deriv_le t.1 t.2
      rw [c1DerivFun_of_mem p t.2, abs_mul, abs_of_pos (inv_pos.2 hε)] at h
      rw [Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_left h hε.le
      rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hmul
    rw [c1Deriv_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le),
      ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    refine hscaled_le.trans_lt ?_
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  · rw [← sq_abs (c1DerivFun p t)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hp_deriv_le t ht) 2).trans hslope_small

end Papers.arxiv_2608_05711

end
