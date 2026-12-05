module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Zong, Yige Wang, Jiashuo Jiang,
   "Cross-Epoch Adaptive Rollout Optimization for RL Post-Training", arXiv:2606.05606 (v1),
   https://arxiv.org/abs/2606.05606v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05606.BetaInformativeness
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Fenchel-Dual Reformulation and Offline Allocation Benchmark

Formalizes Section 2, Section 2.1, and
Appendix A Step 1 of `arXiv:2606.05606v1`:

- Concave Fenchel conjugate `concaveConj` on `[0, ∞)`, its bridge to
  `TauCeti.fenchelConjugate (innerₗ ℝ)`, and the closed-form conjugate `ceroConj c θ` of
  `s ↦ 1 - exp(-c s)` (`c > 0`), with continuity, concavity, differentiability, Fenchel--Young
  inequality, supergradient inequality, and exact biconjugate representation on `[0, c]`.
- Offline budgeted integer allocation benchmark `optValue` (`\OPT(\mathcal{X})`), attainment by an
  optimal feasible integer allocation, Fenchel-dual objective `dualObj` (`L_{\mathcal{X}}`),
  per-epoch dual objective `epochDualObj` (`L`), weak duality (`optValue ≤ dualObj`), and
  epoch decomposition (`dualObj = K * epochDualObj`).

## Main declarations

- `Papers.arxiv_2606_05606.concaveConj`, `Papers.arxiv_2606_05606.ceroConj`,
  `Papers.arxiv_2606_05606.negExpUtilExt`.
- `Papers.arxiv_2606_05606.coe_neg_ceroConj_eq_fenchelConjugate`,
  `Papers.arxiv_2606_05606.fenchelConjugate_negExpUtilExt_biconj`,
  `Papers.arxiv_2606_05606.concaveConj_expUtil_eq_ceroConj`,
  `Papers.arxiv_2606_05606.expUtil_eq_sInf_ceroConj`.
- `Papers.arxiv_2606_05606.hasDerivAt_ceroConj`,
  `Papers.arxiv_2606_05606.continuousOn_ceroConj`,
  `Papers.arxiv_2606_05606.concaveOn_ceroConj`,
  `Papers.arxiv_2606_05606.ceroConj_le_add_log_mul`.
- `Papers.arxiv_2606_05606.IsFeasibleAlloc`, `Papers.arxiv_2606_05606.optValue`,
  `Papers.arxiv_2606_05606.exists_isFeasibleAlloc_max`,
  `Papers.arxiv_2606_05606.dualObj`, `Papers.arxiv_2606_05606.epochDualObj`,
  `Papers.arxiv_2606_05606.optValue_le_dualObj`,
  `Papers.arxiv_2606_05606.dualObj_eq_mul_epochDualObj`.

## Source correspondence

- `paper.tex`: Section 2 & 2.1 (lines 222--322), Eq. (2)
  (lines 360--372), and Appendix A Step 1 (lines 780--853).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_05606

open Set BigOperators Filter
open scoped Topology InnerProductSpace

/-! ### Concave conjugate, closed form, and Fenchel-Moreau bridge -/

/-- Concave Fenchel conjugate `U^*(θ) = inf_{s ≥ 0} { s * θ - U s }`. -/
noncomputable def concaveConj (U : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sInf ((fun s : ℝ ↦ s * θ - U s) '' Ici 0)

/-- Definitional unfolding of `concaveConj`. -/
theorem concaveConj_def (U : ℝ → ℝ) (θ : ℝ) :
    concaveConj U θ = sInf ((fun s : ℝ ↦ s * θ - U s) '' Ici 0) := rfl

/-- Closed-form concave conjugate of `s ↦ 1 - exp(-c s)` (`c > 0`) extended to `ℝ`:
`-1` for `θ ≤ 0`, `(θ / c) * log (c / θ) + θ / c - 1` on `(0, c]`, and `0` for `θ > c`. -/
noncomputable def ceroConj (c θ : ℝ) : ℝ :=
  if θ ≤ 0 then -1
  else if θ ≤ c then (θ / c) * Real.log (c / θ) + θ / c - 1
  else 0

/-- Definitional unfolding of `ceroConj`. -/
theorem ceroConj_def (c θ : ℝ) :
    ceroConj c θ =
      if θ ≤ 0 then -1
      else if θ ≤ c then (θ / c) * Real.log (c / θ) + θ / c - 1
      else 0 := rfl

@[simp, grind =]
theorem ceroConj_zero (c : ℝ) : ceroConj c 0 = -1 := by simp [ceroConj]

@[simp, grind =]
theorem ceroConj_self {c : ℝ} (hc : 0 < c) : ceroConj c c = 0 := by
  rw [ceroConj_def, ite_eq_right (not_le.mpr hc), ite_eq_left le_rfl, div_self hc.ne', Real.log_one]
  ring

/-- Value of `ceroConj c θ` for `θ ∈ (0, c]`. -/
theorem ceroConj_of_mem_Ioc {c θ : ℝ} (h0 : 0 < θ) (hc : θ ≤ c) :
    ceroConj c θ = (θ / c) * Real.log (c / θ) + θ / c - 1 := by
  rw [ceroConj_def, ite_eq_right (not_le.mpr h0), ite_eq_left hc]

/-- Value of `ceroConj c θ` for `θ > c`. -/
theorem ceroConj_of_gt {c θ : ℝ} (h0 : 0 < θ) (hc : c < θ) :
    ceroConj c θ = 0 := by
  rw [ceroConj_def, ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr hc)]

/-- On `[0, c]` with `0 < c`, `ceroConj c θ = -(θ / c) * Real.log (θ / c) + θ / c - 1`. -/
theorem ceroConj_eq_neg_mul_log {c θ : ℝ} (hc : 0 < c) (h0 : 0 ≤ θ) (hθ : θ ≤ c) :
    ceroConj c θ = -(θ / c) * Real.log (θ / c) + θ / c - 1 := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp [ceroConj_zero]
  · rw [ceroConj_of_mem_Ioc hpos hθ, show c / θ = (θ / c)⁻¹ by field_simp, Real.log_inv]
    ring

/-- Range bounds: for `0 < c` and `0 ≤ θ`, `-1 ≤ ceroConj c θ ≤ 0`. -/
theorem ceroConj_mem_Icc {c θ : ℝ} (hc : 0 < c) (h0 : 0 ≤ θ) :
    ceroConj c θ ∈ Icc (-1 : ℝ) 0 := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · simp
  · rcases le_or_gt θ c with hθ | hθ
    · rw [ceroConj_of_mem_Ioc hpos hθ]
      have hdiv_pos : 0 < θ / c := div_pos hpos hc
      have hlog_nn : 0 ≤ Real.log (c / θ) := Real.log_nonneg ((one_le_div hpos).mpr hθ)
      have hup : (θ / c) * Real.log (c / θ) + θ / c - 1 ≤ 0 := by
        rw [show c / θ = (θ / c)⁻¹ by field_simp, Real.log_inv]
        have h1 : θ / c - 1 ≤ (θ / c) * Real.log (θ / c) :=
          Real.self_sub_one_le_mul_log hdiv_pos.le
        linarith
      exact ⟨by nlinarith, hup⟩
    · rw [ceroConj_of_gt hpos hθ]; norm_num

/-- **Fenchel--Young inequality** for `s ↦ 1 - exp(-c s)` and `ceroConj c`: for `c > 0`, `s ≥ 0`,
and `θ ≥ 0`, `ceroConj c θ ≤ s * θ - (1 - exp(-c s))`. -/
theorem ceroConj_le_mul_sub_expUtil {c s θ : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hθ : 0 ≤ θ) :
    ceroConj c θ ≤ s * θ - (1 - Real.exp (-c * s)) := by
  rcases eq_or_lt_of_le hθ with rfl | hpos
  · rw [ceroConj_zero, mul_zero, zero_sub]
    linarith [Real.exp_pos (-c * s)]
  · rcases le_or_gt θ c with hθc | hθc
    · rw [ceroConj_of_mem_Ioc hpos hθc]
      set x : ℝ := c * Real.exp (-c * s) / θ
      have hx : 0 < x := div_pos (mul_pos hc (Real.exp_pos _)) hpos
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
      have hx_log : Real.log x = Real.log (c / θ) - c * s := by
        rw [show x = (c / θ) * Real.exp (-c * s) by dsimp [x]; ring,
          Real.log_mul (div_pos hc hpos).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      rw [hx_log] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hpos hc).le
      have hsimp1 : (θ / c) * (x - 1) = Real.exp (-c * s) - θ / c := by
        dsimp [x]; field_simp [hc.ne', hpos.ne']
      have hsimp2 : (θ / c) * (Real.log (c / θ) - c * s) =
          (θ / c) * Real.log (c / θ) - s * θ := by
        field_simp [hc.ne']
      linarith
    · rw [ceroConj_of_gt hpos hθc]
      have hexp : 1 - c * s ≤ Real.exp (-c * s) := by
        linarith [Real.add_one_le_exp (-c * s)]
      have hcs : s * c ≤ s * θ := mul_le_mul_of_nonneg_left hθc.le hs
      linarith

/-- **Fenchel inequality** in utility form: `1 - exp(-c s) ≤ s * θ - ceroConj c θ`. -/
theorem expUtil_le_mul_sub_ceroConj {c s θ : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hθ : 0 ≤ θ) :
    1 - Real.exp (-c * s) ≤ s * θ - ceroConj c θ := by
  linarith [ceroConj_le_mul_sub_expUtil hc hs hθ]

/-- Exact attainment in Fenchel--Young at `θ = c * exp(-c s) ∈ (0, c]`. -/
theorem mul_sub_ceroConj_eq_expUtil {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    s * (c * Real.exp (-c * s)) - ceroConj c (c * Real.exp (-c * s)) =
      1 - Real.exp (-c * s) := by
  have hpos : 0 < c * Real.exp (-c * s) := mul_pos hc (Real.exp_pos _)
  have hle : c * Real.exp (-c * s) ≤ c := by
    have : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  rw [ceroConj_of_mem_Ioc hpos hle]
  have hdiv : c / (c * Real.exp (-c * s)) = Real.exp (c * s) := by
    rw [show -c * s = -(c * s) by ring, Real.exp_neg]; field_simp [hc.ne']
  have hdiv2 : c * Real.exp (-c * s) / c = Real.exp (-c * s) := by field_simp [hc.ne']
  rw [hdiv, hdiv2, Real.log_exp]
  ring

/-- Exact closed form of the concave conjugate of `s ↦ 1 - exp(-c s)` (`c > 0, θ ≥ 0`). -/
theorem concaveConj_expUtil_eq_ceroConj {c θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ) :
    concaveConj (fun s : ℝ ↦ 1 - Real.exp (-c * s)) θ = ceroConj c θ := by
  rw [concaveConj_def]
  set S : Set ℝ := (fun s : ℝ ↦ s * θ - (1 - Real.exp (-c * s))) '' Ici 0
  have hne : S.Nonempty := ⟨0, 0, le_rfl, by simp⟩
  have hbdd : BddBelow S := ⟨ceroConj c θ, by
    rintro _ ⟨s, hs, rfl⟩; exact ceroConj_le_mul_sub_expUtil hc hs hθ⟩
  refine le_antisymm ?_ (le_csInf hne ?_)
  · rcases eq_or_lt_of_le hθ with rfl | hpos
    · rw [ceroConj_zero]
      have hle_n : ∀ n : ℕ, sInf S ≤ Real.exp (-c * (n : ℝ)) - 1 := fun n ↦ by
        refine (csInf_le hbdd ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩).trans_eq ?_
        dsimp only; ring
      have htend : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ)) - 1) atTop (𝓝 (-1 : ℝ)) := by
        have hcn : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp hcn).sub_const (1 : ℝ)
      exact ge_of_tendsto htend (Eventually.of_forall hle_n)
    · rcases le_or_gt θ c with hθc | hθc
      · set s₀ : ℝ := Real.log (c / θ) / c
        have hs₀ : 0 ≤ s₀ := div_nonneg (Real.log_nonneg ((one_le_div hpos).mpr hθc)) hc.le
        refine (csInf_le hbdd ⟨s₀, hs₀, rfl⟩).trans_eq ?_
        have hcs : -c * s₀ = Real.log (θ / c) := by
          dsimp [s₀]; rw [neg_mul, mul_div_cancel₀ _ hc.ne', ← Real.log_inv]; congr 1; field_simp
        dsimp only
        rw [hcs, Real.exp_log (div_pos hpos hc), ceroConj_of_mem_Ioc hpos hθc]
        dsimp [s₀]; field_simp [hc.ne']; ring
      · rw [ceroConj_of_gt hpos hθc]
        exact (csInf_le hbdd ⟨0, le_rfl, rfl⟩).trans_eq (by simp)
  · rintro _ ⟨s, hs, rfl⟩
    exact ceroConj_le_mul_sub_expUtil hc hs hθ

/-- Biconjugate representation of `s ↦ 1 - exp(-c s)` on `[0, ∞)` over `[0, c]`. -/
theorem expUtil_eq_sInf_ceroConj {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    1 - Real.exp (-c * s) = sInf ((fun θ : ℝ ↦ s * θ - ceroConj c θ) '' Icc 0 c) := by
  set θ₀ : ℝ := c * Real.exp (-c * s)
  have hθ₀ : θ₀ ∈ Icc 0 c := by
    refine ⟨mul_nonneg hc.le (Real.exp_pos _).le, ?_⟩
    have : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hmem : 1 - Real.exp (-c * s) ∈ (fun θ : ℝ ↦ s * θ - ceroConj c θ) '' Icc 0 c :=
    ⟨θ₀, hθ₀, mul_sub_ceroConj_eq_expUtil hc hs⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le ⟨1 - Real.exp (-c * s), ?_⟩ hmem)
  · rintro _ ⟨θ, hθ, rfl⟩; exact expUtil_le_mul_sub_ceroConj hc hs hθ.1
  · rintro _ ⟨θ, hθ, rfl⟩; exact expUtil_le_mul_sub_ceroConj hc hs hθ.1

/-- Extended-real convex negative utility `s ↦ -(1 - exp(-c s))` on `[0, ∞)`, `⊤` on `(-∞, 0)`. -/
noncomputable def negExpUtilExt (c s : ℝ) : EReal :=
  if 0 ≤ s then ((-(1 - Real.exp (-c * s)) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `negExpUtilExt`. -/
theorem negExpUtilExt_def (c s : ℝ) :
    negExpUtilExt c s = if 0 ≤ s then ((-(1 - Real.exp (-c * s)) : ℝ) : EReal) else ⊤ := rfl

private lemma inner_real_eq_mul (s y : ℝ) : innerₗ ℝ s y = s * y := by
  simp [innerₗ_apply_apply, mul_comm]

/-- Bridge to `TauCeti.fenchelConjugate`: for `c > 0` and `θ ≥ 0`,
`(-ceroConj c θ : EReal) = TauCeti.fenchelConjugate (innerₗ ℝ) (negExpUtilExt c) (-θ)`. -/
theorem coe_neg_ceroConj_eq_fenchelConjugate {c θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ) :
    ((-ceroConj c θ : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ ℝ) (negExpUtilExt c) (-θ) := by
  have hconj := concaveConj_expUtil_eq_ceroConj hc hθ
  refine le_antisymm ?_ (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun s ↦ ?_)
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    induction a with
    | bot => exact bot_le
    | top => simp at ha
    | coe r =>
      rw [EReal.coe_lt_coe_iff] at ha
      have hlt : concaveConj (fun s ↦ 1 - Real.exp (-c * s)) θ < -r := by
        rw [hconj]; linarith
      set S : Set ℝ := (fun s : ℝ ↦ s * θ - (1 - Real.exp (-c * s))) '' Ici 0
      have hbddS : BddBelow S := ⟨ceroConj c θ, by
        rintro _ ⟨s, hs, rfl⟩; exact ceroConj_le_mul_sub_expUtil hc hs hθ⟩
      have hneS : S.Nonempty := ⟨0, 0, le_rfl, by simp⟩
      obtain ⟨_, ⟨s, hs, rfl⟩, hsr⟩ := (csInf_lt_iff hbddS hneS).mp hlt
      have hs0 : 0 ≤ s := hs
      refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (negExpUtilExt c) s (-θ))
      rw [inner_real_eq_mul, negExpUtilExt_def, ite_eq_left hs0, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
  · by_cases hs : 0 ≤ s
    · rw [inner_real_eq_mul, negExpUtilExt_def, ite_eq_left hs, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith [ceroConj_le_mul_sub_expUtil hc hs hθ]
    · rw [negExpUtilExt_def, ite_eq_right hs, EReal.sub_top]; exact bot_le

/-- Fenchel--Moreau biconjugate identity for `negExpUtilExt c` (`c > 0`). -/
theorem fenchelConjugate_negExpUtilExt_biconj {c : ℝ} (hc : 0 < c) :
    TauCeti.fenchelConjugate (innerₗ ℝ)
      (TauCeti.fenchelConjugate (innerₗ ℝ) (negExpUtilExt c)) = negExpUtilExt c := by
  refine TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ ?_ ?_ fun s ↦ ?_
  · intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, negExpUtilExt_def, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      at hx₁ hx₂ ⊢
    by_cases hx1 : 0 ≤ x₁ <;> by_cases hx2 : 0 ≤ x₂
    · simp only [hx1, hx2, ↓reduceIte, EReal.coe_le_coe_iff] at hx₁ hx₂
      have hx12 : 0 ≤ a * x₁ + b * x₂ := add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hx2)
      simp only [hx12, ↓reduceIte, EReal.coe_le_coe_iff]
      have hcc := (concaveOn_ceroUtility (show 0 ≤ 1 * c by linarith)).2
        (mem_univ x₁) (mem_univ x₂) ha hb hab
      simp only [ceroUtility_def, one_mul, smul_eq_mul] at hcc
      simp only [neg_mul] at hcc hx₁ hx₂ ⊢
      linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]
    · simp [hx2] at hx₂
    · simp [hx1] at hx₁
    · simp [hx1] at hx₁
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    induction r with
    | bot =>
      have hempty : negExpUtilExt c ⁻¹' Iic ⊥ = ∅ := by
        ext s; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        rw [negExpUtilExt_def]; split_ifs
        · exact EReal.bot_lt_coe _
        · exact bot_lt_top
      rw [hempty]; exact isClosed_empty
    | top =>
      have huniv : negExpUtilExt c ⁻¹' Iic ⊤ = univ := by ext s; simp
      rw [huniv]; exact isClosed_univ
    | coe r =>
      have hset : negExpUtilExt c ⁻¹' Iic (r : EReal) =
          Ici (0 : ℝ) ∩ {s : ℝ | -(1 - Real.exp (-c * s)) ≤ r} := by
        ext s
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Ici, mem_ofPred_eq, negExpUtilExt_def]
        by_cases hs : 0 ≤ s
        · simp only [hs, ↓reduceIte, true_and, EReal.coe_le_coe_iff]
        · simp only [hs, ↓reduceIte, top_le_iff, EReal.coe_ne_top, false_and]
      rw [hset]
      exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)
  · rw [negExpUtilExt_def]; split_ifs
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot

/-! ### Calculus, concavity, and supergradient bounds of `ceroConj` -/

/-- Derivative of `ceroConj c` at `θ ∈ (0, c)` is `log (c / θ) / c`. -/
theorem hasDerivAt_ceroConj {c θ : ℝ} (hc : 0 < c) (h0 : 0 < θ) (hθ : θ < c) :
    HasDerivAt (ceroConj c) (Real.log (c / θ) / c) θ := by
  have hmem : Ioo 0 c ∈ 𝓝 θ := Ioo_mem_nhds h0 hθ
  have heq : (fun t : ℝ ↦ -(t / c) * Real.log (t / c) + t / c - 1) =ᶠ[𝓝 θ] ceroConj c := by
    filter_upwards [hmem] with t ht
    rw [ceroConj_eq_neg_mul_log hc ht.1.le ht.2.le]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / c) (1 / c) θ :=
    (hasDerivAt_id θ).div_const c
  have hml := (Real.hasDerivAt_mul_log (div_pos h0 hc).ne').comp θ hdiv
  have hcomb : HasDerivAt (fun t : ℝ ↦ -(t / c * Real.log (t / c)) + t / c - 1)
      (-((Real.log (θ / c) + 1) * (1 / c)) + 1 / c) θ :=
    ((hml.neg).add hdiv).sub_const 1
  have hderiv : -((Real.log (θ / c) + 1) * (1 / c)) + 1 / c = Real.log (c / θ) / c := by
    rw [show c / θ = (θ / c)⁻¹ by field_simp, Real.log_inv]
    ring
  rw [hderiv] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [heq] with t ht
  rw [← ht]; ring

/-- Supergradient inequality for `ceroConj c`: for `c > 0`, `θ ∈ (0, c]`, and `θ' ≥ 0`,
`ceroConj c θ' ≤ ceroConj c θ + (Real.log (c / θ) / c) * (θ' - θ)`. -/
theorem ceroConj_le_add_log_mul {c θ θ' : ℝ} (hc : 0 < c) (h0 : 0 < θ) (hθ : θ ≤ c)
    (hθ' : 0 ≤ θ') :
    ceroConj c θ' ≤ ceroConj c θ + (Real.log (c / θ) / c) * (θ' - θ) := by
  set s : ℝ := Real.log (c / θ) / c
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg ((one_le_div h0).mpr hθ)) hc.le
  have heq : s * θ - (1 - Real.exp (-c * s)) = ceroConj c θ := by
    have hcs : -c * s = Real.log (θ / c) := by
      dsimp [s]; rw [neg_mul, mul_div_cancel₀ _ hc.ne', ← Real.log_inv]; congr 1; field_simp
    rw [hcs, Real.exp_log (div_pos h0 hc), ceroConj_of_mem_Ioc h0 hθ]
    dsimp [s]; field_simp [hc.ne']; ring
  have hfy := ceroConj_le_mul_sub_expUtil hc hs hθ'
  linarith

/-- Continuity of `ceroConj c` on `[0, ∞)` when `c > 0`. -/
theorem continuousOn_ceroConj {c : ℝ} (hc : 0 < c) : ContinuousOn (ceroConj c) (Ici 0) := by
  have h1 : ContinuousOn (fun θ : ℝ ↦ -(θ / c) * Real.log (θ / c) + θ / c - 1) (Icc 0 c) := by
    have hm : Continuous (fun θ : ℝ ↦ (θ / c) * Real.log (θ / c) - θ / c + 1) :=
      ((Real.continuous_mul_log.comp (continuous_id.div_const c)).sub
        (continuous_id.div_const c)).add continuous_const
    exact (hm.neg.congr fun θ ↦ by
      change -(θ / c * Real.log (θ / c) - θ / c + 1) = -(θ / c) * Real.log (θ / c) + θ / c - 1
      ring).continuousOn
  have hIcc : ContinuousOn (ceroConj c) (Icc 0 c) :=
    h1.congr fun θ hθ ↦ ceroConj_eq_neg_mul_log hc hθ.1 hθ.2
  have hIci : ContinuousOn (ceroConj c) (Ici c) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun θ hθ ↦ ?_
    rcases eq_or_lt_of_le hθ with rfl | hgt
    · exact ceroConj_self hc
    · exact ceroConj_of_gt (hc.trans hgt) hgt
  have hunion : Ici (0 : ℝ) = Icc 0 c ∪ Ici c := by
    ext θ; simp only [mem_Ici, mem_union, mem_Icc]
    constructor
    · intro h0
      rcases le_or_gt θ c with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr h.le
    · rintro (⟨h0, _⟩ | hcθ)
      · exact h0
      · exact hc.le.trans hcθ
  rw [hunion]
  exact hIcc.union_of_isClosed hIci isClosed_Icc isClosed_Ici

/-- Concavity of `ceroConj c` on `[0, ∞)` when `c > 0`. -/
theorem concaveOn_ceroConj {c : ℝ} (hc : 0 < c) : ConcaveOn ℝ (Ici 0) (ceroConj c) := by
  refine ⟨convex_Ici 0, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h12 : 0 ≤ a * θ₁ + b * θ₂ := add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)
  rw [← concaveConj_expUtil_eq_ceroConj hc h12, concaveConj_def]
  refine le_csInf ⟨0, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  have hcomb : s * (a * θ₁ + b * θ₂) - (1 - Real.exp (-c * s)) =
      a * (s * θ₁ - (1 - Real.exp (-c * s))) + b * (s * θ₂ - (1 - Real.exp (-c * s))) := by
    linear_combination (1 - Real.exp (-c * s)) * hab
  rw [hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left (ceroConj_le_mul_sub_expUtil hc hs h₁) ha)
    (mul_le_mul_of_nonneg_left (ceroConj_le_mul_sub_expUtil hc hs h₂) hb)

/-- Monotonicity of `ceroConj c` on `[0, ∞)` when `c > 0`. -/
theorem monotoneOn_ceroConj {c : ℝ} (hc : 0 < c) : MonotoneOn (ceroConj c) (Ici 0) := by
  intro θ₁ h₁ θ₂ h₂ hle
  rcases eq_or_lt_of_le h₁ with rfl | h1pos
  · rw [ceroConj_zero]; exact (ceroConj_mem_Icc hc h₂).1
  · rcases le_or_gt θ₁ c with h1c | h1c
    · rcases le_or_gt θ₂ c with h2c | h2c
      · have h2pos : 0 < θ₂ := h1pos.trans_le hle
        have hsup2 := ceroConj_le_add_log_mul hc h2pos h2c h₁
        have hlog : 0 ≤ Real.log (c / θ₂) / c :=
          div_nonneg (Real.log_nonneg ((one_le_div h2pos).mpr h2c)) hc.le
        have hmul : (Real.log (c / θ₂) / c) * (θ₁ - θ₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlog (sub_nonpos.mpr hle)
        linarith
      · rw [ceroConj_of_gt (h1pos.trans_le hle) h2c]
        exact (ceroConj_mem_Icc hc h₁).2
    · rw [ceroConj_of_gt h1pos h1c, ceroConj_of_gt (h1pos.trans_le hle) (h1c.trans_le hle)]

/-! ### Offline benchmark, Fenchel-dual objective, and weak duality -/

/-- Feasibility predicate for offline integer rollout allocations `N : Fin M → Fin K → ℕ`:
each entry lies in `{0, ..., Nmax}` and total rollouts do not exceed `B`. -/
def IsFeasibleAlloc {M K : ℕ} (Nmax : ℕ) (B : ℝ) (N : Fin M → Fin K → ℕ) : Prop :=
  (∀ i k, N i k ≤ Nmax) ∧ (∑ i : Fin M, ∑ k : Fin K, (N i k : ℝ)) ≤ B

/-- Definitional unfolding of `IsFeasibleAlloc`. -/
theorem isFeasibleAlloc_def {M K : ℕ} (Nmax : ℕ) (B : ℝ) (N : Fin M → Fin K → ℕ) :
    IsFeasibleAlloc Nmax B N ↔
      (∀ i k, N i k ≤ Nmax) ∧ (∑ i : Fin M, ∑ k : Fin K, (N i k : ℝ)) ≤ B := Iff.rfl

/-- Total utility achieved by rollout allocation `N` under temperature `η` and scores `q`. -/
noncomputable def allocUtility {M K : ℕ} (η : ℝ) (q : Fin M → ℝ)
    (N : Fin M → Fin K → ℕ) : ℝ :=
  ∑ i : Fin M, ceroUtility η (q i) (∑ k : Fin K, (N i k : ℝ))

/-- Definitional unfolding of `allocUtility`. -/
theorem allocUtility_def {M K : ℕ} (η : ℝ) (q : Fin M → ℝ) (N : Fin M → Fin K → ℕ) :
    allocUtility η q N = ∑ i : Fin M, ceroUtility η (q i) (∑ k : Fin K, (N i k : ℝ)) := rfl

/-- Offline optimal rollout utility `\OPT(\mathcal{X})`. -/
noncomputable def optValue (M K Nmax : ℕ) (B η : ℝ) (q : Fin M → ℝ) : ℝ :=
  sSup (allocUtility η q '' {N : Fin M → Fin K → ℕ | IsFeasibleAlloc Nmax B N})

/-- Definitional unfolding of `optValue`. -/
theorem optValue_def (M K Nmax : ℕ) (B η : ℝ) (q : Fin M → ℝ) :
    optValue M K Nmax B η q =
      sSup (allocUtility η q '' {N : Fin M → Fin K → ℕ | IsFeasibleAlloc Nmax B N}) := rfl

/-- The all-zero allocation is feasible whenever `0 ≤ B`. -/
theorem isFeasibleAlloc_zero {M K : ℕ} (Nmax : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    IsFeasibleAlloc Nmax B (fun (_ : Fin M) (_ : Fin K) ↦ 0) :=
  ⟨fun _ _ ↦ Nat.zero_le _, by simpa using hB⟩

/-- Every feasible allocation has utility bounded above by `optValue`. -/
theorem allocUtility_le_optValue {M K Nmax : ℕ} {B η : ℝ} {q : Fin M → ℝ}
    {N : Fin M → Fin K → ℕ} (hN : IsFeasibleAlloc Nmax B N) :
    allocUtility η q N ≤ optValue M K Nmax B η q := by
  refine le_csSup ⟨(M : ℝ), ?_⟩ ⟨N, hN, rfl⟩
  rintro _ ⟨N', _, rfl⟩
  rw [allocUtility_def]
  calc ∑ i : Fin M, ceroUtility η (q i) (∑ k : Fin K, (N' i k : ℝ))
      ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (ceroUtility_lt_one _ _ _).le
    _ = M := by simp

/-- Attainment of the offline integer optimum `\OPT(\mathcal{X})` whenever `0 ≤ B`. -/
theorem exists_isFeasibleAlloc_max (M K Nmax : ℕ) {B : ℝ} (hB : 0 ≤ B) (η : ℝ) (q : Fin M → ℝ) :
    ∃ Nstar : Fin M → Fin K → ℕ, IsFeasibleAlloc Nmax B Nstar ∧
      allocUtility η q Nstar = optValue M K Nmax B η q := by
  classical
  let box : Finset (Fin M → Fin K → Fin (Nmax + 1)) := Finset.univ
  let lift : (Fin M → Fin K → Fin (Nmax + 1)) → (Fin M → Fin K → ℕ) :=
    fun f i k ↦ (f i k).val
  let S : Finset (Fin M → Fin K → ℕ) := box.image lift |>.filter (IsFeasibleAlloc Nmax B)
  have hS_eq : (S : Set (Fin M → Fin K → ℕ)) = {N | IsFeasibleAlloc Nmax B N} := by
    ext N
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_ofPred_eq, S, box, lift]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro hN
      refine ⟨⟨fun i k ↦ ⟨N i k, Nat.lt_succ_of_le (hN.1 i k)⟩, funext fun i ↦ funext fun k ↦ rfl⟩,
        hN⟩
  have hS_ne : S.Nonempty := by
    rw [← Finset.coe_nonempty, hS_eq]
    exact ⟨_, isFeasibleAlloc_zero Nmax hB⟩
  obtain ⟨Nstar, hNstar, hmax⟩ := S.exists_max_image (allocUtility η q) hS_ne
  have hNstar' : IsFeasibleAlloc Nmax B Nstar := (Finset.mem_filter.mp hNstar).2
  refine ⟨Nstar, hNstar', le_antisymm (allocUtility_le_optValue hNstar') ?_⟩
  rw [optValue_def]
  refine csSup_le ⟨_, _, hNstar', rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  have hmem : N ∈ S := by rw [← Finset.mem_coe, hS_eq]; exact hN
  exact hmax N hmem

/-- Fenchel-dual objective `L_{\mathcal{X}}(θ, μ)` across all `K` epochs. -/
noncomputable def dualObj (M K Nmax : ℕ) (B η : ℝ) (q θ : Fin M → ℝ) (μ : ℝ) : ℝ :=
  B * μ +
    sSup ((fun N : Fin M → Fin K → ℕ ↦
      ∑ i : Fin M, (θ i - μ) * ∑ k : Fin K, (N i k : ℝ)) '' {N | ∀ i k, N i k ≤ Nmax}) -
    ∑ i : Fin M, ceroConj (η * q i) (θ i)

/-- Per-epoch Fenchel-dual objective `L(θ, μ)`. -/
noncomputable def epochDualObj (M K Nmax : ℕ) (B η : ℝ) (q θ : Fin M → ℝ) (μ : ℝ) : ℝ :=
  (B / K) * μ +
    sSup ((fun n : Fin M → ℕ ↦
      ∑ i : Fin M, (θ i - μ) * (n i : ℝ)) '' {n | ∀ i, n i ≤ Nmax}) -
    (1 / K) * ∑ i : Fin M, ceroConj (η * q i) (θ i)

/-- Closed-form evaluation of the per-epoch allocation supremum over `n i ∈ {0, ..., Nmax}`. -/
theorem sSup_epoch_linear_eq (M Nmax : ℕ) (θ : Fin M → ℝ) (μ : ℝ) :
    sSup ((fun n : Fin M → ℕ ↦ ∑ i : Fin M, (θ i - μ) * (n i : ℝ)) '' {n | ∀ i, n i ≤ Nmax}) =
      ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) := by
  let nOpt : Fin M → ℕ := fun i ↦ if θ i > μ then Nmax else 0
  have hnOpt : ∀ i, nOpt i ≤ Nmax := fun i ↦ by
    dsimp [nOpt]; split_ifs <;> simp
  have hval : ∑ i : Fin M, (θ i - μ) * (nOpt i : ℝ) =
      ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [nOpt]; split_ifs with h
    · rw [max_eq_left (sub_nonneg.mpr h.le)]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h))]; simp
  have hmem : (∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ)) ∈
      (fun n : Fin M → ℕ ↦ ∑ i : Fin M, (θ i - μ) * (n i : ℝ)) '' {n | ∀ i, n i ≤ Nmax} :=
    ⟨nOpt, hnOpt, hval⟩
  have hup : ∀ v ∈ (fun n : Fin M → ℕ ↦ ∑ i : Fin M, (θ i - μ) * (n i : ℝ)) ''
      {n | ∀ i, n i ≤ Nmax}, v ≤ ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) := by
    rintro _ ⟨n, hn, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : θ i - μ ≤ max (θ i - μ) 0 := le_max_left _ _
    have h2 : (n i : ℝ) ≤ (Nmax : ℝ) := Nat.cast_le.mpr (hn i)
    calc (θ i - μ) * (n i : ℝ) ≤ max (θ i - μ) 0 * (n i : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ max (θ i - μ) 0 * (Nmax : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

/-- Closed-form evaluation of `dualObj`. -/
theorem dualObj_eq (M K Nmax : ℕ) (B η : ℝ) (q θ : Fin M → ℝ) (μ : ℝ) :
    dualObj M K Nmax B η q θ μ =
      B * μ + (K : ℝ) * ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) -
        ∑ i : Fin M, ceroConj (η * q i) (θ i) := by
  rw [dualObj]
  congr 1; congr 1
  let NOpt : Fin M → Fin K → ℕ := fun i _ ↦ if θ i > μ then Nmax else 0
  have hNOpt : ∀ i k, NOpt i k ≤ Nmax := fun i k ↦ by dsimp [NOpt]; split_ifs <;> simp
  have hval : (∑ i : Fin M, (θ i - μ) * ∑ k : Fin K, (NOpt i k : ℝ)) =
      (K : ℝ) * ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [NOpt]; split_ifs with h
    · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        max_eq_left (sub_nonneg.mpr h.le)]
      ring
    · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_zero, mul_zero,
        max_eq_right (sub_nonpos.mpr (not_lt.mp h)), zero_mul]
  have hmem : (K : ℝ) * ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) ∈
      (fun N : Fin M → Fin K → ℕ ↦ ∑ i : Fin M, (θ i - μ) * ∑ k : Fin K, (N i k : ℝ)) ''
        {N | ∀ i k, N i k ≤ Nmax} := ⟨NOpt, hNOpt, hval⟩
  have hup : ∀ v ∈ (fun N : Fin M → Fin K → ℕ ↦
        ∑ i : Fin M, (θ i - μ) * ∑ k : Fin K, (N i k : ℝ)) '' {N | ∀ i k, N i k ≤ Nmax},
      v ≤ (K : ℝ) * ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) := by
    rintro _ ⟨N, hN, rfl⟩
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsum : ∑ k : Fin K, (N i k : ℝ) ≤ (K : ℝ) * (Nmax : ℝ) := by
      calc ∑ k : Fin K, (N i k : ℝ) ≤ ∑ _k : Fin K, (Nmax : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (hN i k)
        _ = (K : ℝ) * (Nmax : ℝ) := by simp
    calc (θ i - μ) * ∑ k : Fin K, (N i k : ℝ)
        ≤ max (θ i - μ) 0 * ∑ k : Fin K, (N i k : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _)
      _ ≤ max (θ i - μ) 0 * ((K : ℝ) * (Nmax : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
      _ = (K : ℝ) * (max (θ i - μ) 0 * (Nmax : ℝ)) := by ring
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

/-- Epoch decomposition of the Fenchel-dual objective (`L_{\mathcal{X}}(θ, μ) = K * L(θ, μ)`). -/
theorem dualObj_eq_mul_epochDualObj {M K Nmax : ℕ} (hK : 0 < K) (B η : ℝ) (q θ : Fin M → ℝ)
    (μ : ℝ) :
    dualObj M K Nmax B η q θ μ = (K : ℝ) * epochDualObj M K Nmax B η q θ μ := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [dualObj_eq, epochDualObj, sSup_epoch_linear_eq]
  field_simp [hKr]
  simp_rw [mul_comm (max _ (0 : ℝ)) (Nmax : ℝ)]

/-- **Weak duality**: for `0 ≤ B`, `0 < η * q i`, `0 ≤ θ i`, and `0 ≤ μ`,
`\OPT(\mathcal{X}) ≤ L_{\mathcal{X}}(θ, μ)`. -/
theorem optValue_le_dualObj {M K Nmax : ℕ} {B η : ℝ} (hB : 0 ≤ B) {q θ : Fin M → ℝ}
    (hc : ∀ i, 0 < η * q i) (hθ : ∀ i, 0 ≤ θ i) {μ : ℝ} (hμ : 0 ≤ μ) :
    optValue M K Nmax B η q ≤ dualObj M K Nmax B η q θ μ := by
  obtain ⟨Nstar, hNstar, hopt⟩ := exists_isFeasibleAlloc_max M K Nmax hB η q
  rw [← hopt, allocUtility_def, dualObj_eq]
  have h1 : ∀ i : Fin M, ceroUtility η (q i) (∑ k : Fin K, (Nstar i k : ℝ)) ≤
      (∑ k : Fin K, (Nstar i k : ℝ)) * θ i - ceroConj (η * q i) (θ i) := fun i ↦ by
    rw [ceroUtility_def]
    exact expUtil_le_mul_sub_ceroConj (hc i)
      (Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _) (hθ i)
  have hsum1 : ∑ i : Fin M, ceroUtility η (q i) (∑ k : Fin K, (Nstar i k : ℝ)) ≤
      ∑ i : Fin M, ((∑ k : Fin K, (Nstar i k : ℝ)) * θ i - ceroConj (η * q i) (θ i)) :=
    Finset.sum_le_sum fun i _ ↦ h1 i
  have hbud : 0 ≤ μ * (B - ∑ i : Fin M, ∑ k : Fin K, (Nstar i k : ℝ)) :=
    mul_nonneg hμ (sub_nonneg.mpr hNstar.2)
  have hmax : ∑ i : Fin M, (θ i - μ) * ∑ k : Fin K, (Nstar i k : ℝ) ≤
      (K : ℝ) * ∑ i : Fin M, max (θ i - μ) 0 * (Nmax : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hk : ∑ k : Fin K, (Nstar i k : ℝ) ≤ (K : ℝ) * (Nmax : ℝ) := by
      calc ∑ k : Fin K, (Nstar i k : ℝ) ≤ ∑ _k : Fin K, (Nmax : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (hNstar.1 i k)
        _ = (K : ℝ) * (Nmax : ℝ) := by simp
    calc (θ i - μ) * ∑ k : Fin K, (Nstar i k : ℝ)
        ≤ max (θ i - μ) 0 * ∑ k : Fin K, (Nstar i k : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _)
      _ ≤ max (θ i - μ) 0 * ((K : ℝ) * (Nmax : ℝ)) :=
          mul_le_mul_of_nonneg_left hk (le_max_right _ _)
      _ = (K : ℝ) * (max (θ i - μ) 0 * (Nmax : ℝ)) := by ring
  have halg : ∑ i : Fin M, ((∑ k : Fin K, (Nstar i k : ℝ)) * θ i - ceroConj (η * q i) (θ i)) +
      μ * (B - ∑ i : Fin M, ∑ k : Fin K, (Nstar i k : ℝ)) =
      B * μ + ∑ i : Fin M, (θ i - μ) * ∑ k : Fin K, (Nstar i k : ℝ) -
        ∑ i : Fin M, ceroConj (η * q i) (θ i) := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm (∑ k : Fin K, (Nstar _ k : ℝ)) (θ _)]
    ring
  linarith

end Papers.arxiv_2606_05606
