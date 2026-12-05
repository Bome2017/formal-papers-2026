module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04733.Constants
public import Papers.arxiv_2602_04733.MaximumPrinciple
public import Papers.arxiv_2602_04733.Regions
public import Papers.arxiv_2602_04733.SquareGeometry
public import Papers.arxiv_2602_04733.SquareMap

import Papers.arxiv_2602_04733.HomothetyContraction
import Papers.arxiv_2602_04733.MainEstimates
import Papers.arxiv_2602_04733.RegionSeparation
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

/-!
# Sharp Hyperbolic vs. Triangular Ratio Metric Comparison on the Square (Theorem 1)

This module assembles the full proof of Theorem 1 and Lemma 4
of `arXiv:2602.04733v2` on `openSquare = (-1, 1)^2` under standard Lean axioms:

1. **Continuous-extension Lemma `t4` and strict off-diagonal bound**: using the compact-core
   reduction (`exists_compactCore_or_lt_Clambda0`), compactness of `compactCore ×ˢ compactCore`,
   rotational symmetry into `triangleAOD`, maximum-principle reduction to `sigmaUnion`, corner
   homothety expansion off `segSigma5`, and the opposite-segment estimate
   `strict_2C_of_opposite_sides`, we prove `ratioExt x y < Clambda0` for all distinct
   `x, y ∈ openSquare`, `lemma_t4_continuousExt`, and `lemma_t4_iSup_offdiag`.
2. **Theorem 1 (`theorem_square`, `theorem_square_strict`)**: for all `x, y ∈ openSquare`,
   `s_K(x, y) ≤ tanh (ρ_K(x, y) / 2) ≤ Clambda0 * s_K(x, y)`, with strict inequalities for
   `x ≠ y`, where `Clambda0 = 2 * Cconst = TauCeti.Real.legendreK (√2 / 2)`.
3. **Sharpness and Landen identity**: `theorem_square_sharp_lower`, `theorem_square_sharp_upper`,
   and `lambda0_landen_identity` connecting `λ₀ = 3 - 2 * √2` to `Clambda0`.

## Main declarations

* `ratioExt_zero_zero`, `ratioExt_lt_Clambda0_of_ne`, `ratioExt_le_Clambda0`,
  `ratioExt_eq_Clambda0_iff`.
* `lemma_t4_continuousExt`, `lemma_t4_iSup_offdiag`.
* `theorem_square_strict`, `theorem_square`, `theorem_square_legendreK`,
  `theorem_square_sharp_lower`, `theorem_square_sharp_upper`, `lambda0_landen_identity`.

## Source correspondence

Formalizes Lemma 4 (lines 345–417), Theorem 1 (lines 155–161), and the
sharpness claims in eqs. (1) and (3) (lines 90–96, 136–154) of `arXiv:2602.04733v2`
(`Kushaeva_Nasyrov_25_05_2026arx.tex`). Under the continuous
extension `ratioExt`, the global maximum `Clambda0` is uniquely attained at `(0, 0)` (with
`0 ∈ triangleAOD` and `0 ∈ segSigma5 0`), while no off-diagonal pair attains the supremum
(formalized separately in `ErrataCounterexamples.lean`).
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. Opposite-Segment Bounds on `segSigma5` and Global Lemma `t4` -/

private lemma segSigma5_params {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ segSigma5 x)
    (hne : x ≠ y) :
    let a : ℝ := -x.im
    let u1 : ℝ := x.re
    let u2 : ℝ := y.re
    0 < a ∧ a < 1 ∧ |u1| ≤ a ∧ |u2| ≤ a ∧ |u1 + u2| ≤ a ^ 2 + u1 * u2 ∧
      x = (u1 : ℂ) - I * (a : ℂ) ∧ y = (u2 : ℂ) + I * (a : ℂ) := by
  intro a u1 u2
  have ha_mem := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hy_mem := (mem_segSigma5_iff hx).mp hy
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha_mem.1 fun h0 ↦ ?_
    have h0' : -x.im = 0 := h0.symm
    have hx_re : x.re = 0 := abs_nonpos_iff.mp (hx.2.trans_eq h0')
    have hx_im : x.im = 0 := by linarith
    have hx0 : x = 0 := Complex.ext hx_re hx_im
    have hp0 : pPoint 0 = 0 := Complex.ext (by simp) (by simp)
    have hq0 : qPoint 0 = 0 := Complex.ext (by simp) (by simp)
    rw [hx0, segSigma5_def, hp0, hq0, segment_same, mem_singleton_iff] at hy
    exact hne (hx0.trans hy.symm)
  have hu1 : |u1| ≤ a := hx.2
  have h1u1 : 0 < 1 + u1 := one_add_re_pos_of_mem_triangleAOD hx
  have h1su1 : 0 < 1 - u1 := one_sub_re_pos_of_mem_triangleAOD hx
  have hcr := corollary_cr1 hx
  have h13_1 : 1 - a ^ 2 ≤ (1 + u1) * (1 + u2) := by
    have hmul : (1 + u1) * (1 + (pPoint x).re) ≤ (1 + u1) * (1 + u2) :=
      mul_le_mul_of_nonneg_left (by linarith [hy_mem.1]) h1u1.le
    have hp : (1 + u1) * (1 + (pPoint x).re) = 1 - a ^ 2 := hcr.1
    linarith
  have h13_2 : 1 - a ^ 2 ≤ (1 - u1) * (1 - u2) := by
    have hmul : (1 - u1) * (1 - (qPoint x).re) ≤ (1 - u1) * (1 - u2) :=
      mul_le_mul_of_nonneg_left (by linarith [hy_mem.2.1]) h1su1.le
    have hq : (1 - u1) * (1 - (qPoint x).re) = 1 - a ^ 2 := hcr.2
    linarith
  have h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2 := (eq_13d_iff a u1 u2).mpr ⟨h13_1, h13_2⟩
  have hp_ge : -a ≤ (pPoint x).re := by
    rw [← sub_nonneg, sub_neg_eq_add, pPoint_re]
    have h1x : 1 + x.re ≠ 0 := h1u1.ne'
    have halg : -((-x.im) ^ 2 + x.re) / (1 + x.re) + a = (1 - a) * (a - u1) / (1 + u1) := by
      dsimp only [a, u1]; field_simp [h1x]; ring
    rw [halg]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha_mem.2.le) (by linarith [abs_le.mp hu1]))
      h1u1.le
  have hq_le : (qPoint x).re ≤ a := by
    rw [← sub_nonneg, qPoint_re]
    have h1sx : 1 - x.re ≠ 0 := h1su1.ne'
    have halg : a - ((-x.im) ^ 2 - x.re) / (1 - x.re) = (1 - a) * (a + u1) / (1 - u1) := by
      dsimp only [a, u1]; field_simp [h1sx]; ring
    rw [halg]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha_mem.2.le) (by linarith [abs_le.mp hu1]))
      h1su1.le
  have hu2 : |u2| ≤ a := abs_le.mpr ⟨hp_ge.trans hy_mem.1, hy_mem.2.1.trans hq_le⟩
  exact ⟨ha0, ha_mem.2, hu1, hu2, h13,
    Complex.ext (by simp [u1]) (by simp [a]),
    Complex.ext (by simp [u2]) (by simp [a, hy_mem.2.2])⟩

private lemma ratioExt_lt_Clambda0_of_mem_segSigma5 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ segSigma5 x) (hne : x ≠ y) : ratioExt x y < Clambda0 := by
  obtain ⟨ha0, ha1, hu1, hu2, h13, hx_eq, hy_eq⟩ := segSigma5_params hx hy hne
  have hs_pos : 0 < Metric.triangularRatioDist openSquare x y := by
    rw [hx_eq, hy_eq]; exact triangularRatioDist_opposite_sides_pos ha0 ha1 hu1 hu2 h13
  have hstrict : Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
      Clambda0 * Metric.triangularRatioDist openSquare x y := by
    rw [hx_eq, hy_eq]; exact strict_2C_of_opposite_sides ha0 ha1 hu1 hu2 h13
  rw [ratioExt_of_ne hne]
  exact (div_lt_iff₀ hs_pos).mpr hstrict

/-- At the center `(0, 0)`, the continuous extension `ratioExt` equals `Clambda0`. -/
theorem ratioExt_zero_zero : ratioExt (0 : ℂ) 0 = Clambda0 := by
  rw [ratioExt_self, two_mul_infDist_div_conformalRadius_zero]

/-- **Strict off-diagonal upper bound (Lemma `t4`)**: for all distinct `x, y ∈ openSquare`,
`ratioExt x y < Clambda0`. -/
theorem ratioExt_lt_Clambda0_of_ne {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hne : x ≠ y) : ratioExt x y < Clambda0 := by
  have hS_comp : IsCompact (compactCore ×ˢ compactCore) :=
    isCompact_compactCore.prod isCompact_compactCore
  have hS_ne : (compactCore ×ˢ compactCore).Nonempty :=
    ⟨(0, 0), zero_mem_compactCore, zero_mem_compactCore⟩
  have hS_sub : compactCore ×ˢ compactCore ⊆ openSquare ×ˢ openSquare :=
    Set.prod_mono compactCore_subset_openSquare compactCore_subset_openSquare
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hS_comp.exists_isMaxOn hS_ne
    (continuousOn_ratioExt.mono hS_sub)
  set M : ℝ := ratioExt p₀.1 p₀.2
  have hC_le_M : Clambda0 ≤ M := by
    rw [← ratioExt_zero_zero]
    exact hp₀_max (a := (0, 0)) ⟨zero_mem_compactCore, zero_mem_compactCore⟩
  have h_no_offdiag_M : ∀ u ∈ compactCore, ∀ v ∈ compactCore, u ≠ v → ratioExt u v < M := by
    intro u hu v hv huv
    refine lt_of_le_of_ne (hp₀_max (a := (u, v)) ⟨hu, hv⟩) fun heq ↦ ?_
    have hglobal : ∀ a ∈ openSquare, ∀ b ∈ openSquare, ratioExt a b ≤ M := by
      intro a ha b hb
      by_cases hab : a = b
      · subst hab; rw [ratioExt_self]
        exact (two_mul_infDist_div_conformalRadius_le_Clambda0 ha).trans hC_le_M
      · rcases exists_compactCore_or_lt_Clambda0 ha hb hab with hlt | ⟨a', ha', b', hb', hne', hle⟩
        · rw [ratioExt_of_ne hab]
          exact hlt.le.trans hC_le_M
        · rw [← ratioExt_of_ne hab, ← ratioExt_of_ne hne'] at hle
          exact hle.trans (hp₀_max (a := (a', b')) ⟨ha', hb'⟩)
    obtain ⟨f, hf_cases, hfx, hfy, hreq⟩ := symm_orbit_triangleAOD_ratioExt
      (compactCore_subset_openSquare hu) v
    have hy₁_open : f v ∈ openSquare := hfy (compactCore_subset_openSquare hv)
    have hne₁ : f u ≠ f v := by
      rcases hf_cases with rfl | rfl | rfl | rfl
      · exact huv
      · exact neg_injective.ne huv
      · exact (mul_right_injective₀ I_ne_zero).ne huv
      · exact (mul_right_injective₀ (neg_ne_zero.mpr I_ne_zero)).ne huv
    have hmax₁ : ∀ w ∈ openSquare, ratioExt (f u) w ≤ M := fun w hw ↦
      hglobal (f u) hfx.1 w hw
    have hy₁_sig : f v ∈ sigmaUnion (f u) := by
      by_contra hnot
      obtain ⟨w, hw, hlt⟩ := ratioExt_lt_max_of_notMem_sigmaUnion hfx hy₁_open hnot
      have hw_le : ratioExt (f u) w ≤ M := hmax₁ w hw.2
      linarith [hreq.trans heq]
    have hy₁_seg5 : f v ∈ segSigma5 (f u) := by
      by_contra hnot5
      obtain ⟨x', hx', y', hy', hne', _, hlt⟩ :=
        lemma_t4_homothety_strict_increase hfx hy₁_sig hy₁_open hnot5 hne₁
      rw [← ratioExt_of_ne hne₁, ← ratioExt_of_ne hne', hreq, heq] at hlt
      linarith [hglobal x' hx' y' hy']
    have hlt_C := ratioExt_lt_Clambda0_of_mem_segSigma5 hfx hy₁_seg5 hne₁
    linarith [hreq.trans heq]
  have hp₀_eq : p₀.1 = p₀.2 := by
    by_contra hne₀
    exact (h_no_offdiag_M p₀.1 hp₀_mem.1 p₀.2 hp₀_mem.2 hne₀).ne rfl
  have hM_eq : M = Clambda0 := by
    refine le_antisymm ?_ hC_le_M
    dsimp only [M]
    rw [← hp₀_eq, ratioExt_self]
    exact two_mul_infDist_div_conformalRadius_le_Clambda0
      (compactCore_subset_openSquare hp₀_mem.1)
  rcases exists_compactCore_or_lt_Clambda0 hx hy hne with hlt | ⟨x', hx', y', hy', hne', hle⟩
  · rwa [ratioExt_of_ne hne]
  · rw [← ratioExt_of_ne hne, ← ratioExt_of_ne hne'] at hle
    exact hle.trans_lt (hM_eq ▸ h_no_offdiag_M x' hx' y' hy' hne')

/-- Global upper bound `ratioExt x y ≤ Clambda0` for all `x, y ∈ openSquare`. -/
theorem ratioExt_le_Clambda0 {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    ratioExt x y ≤ Clambda0 := by
  by_cases hxy : x = y
  · subst hxy; rw [ratioExt_self]; exact two_mul_infDist_div_conformalRadius_le_Clambda0 hx
  · exact (ratioExt_lt_Clambda0_of_ne hx hy hxy).le

/-- Exact equality characterization: on `openSquare ×ˢ openSquare`, `ratioExt x y = Clambda0`
if and only if `x = 0 ∧ y = 0`. -/
theorem ratioExt_eq_Clambda0_iff {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    ratioExt x y = Clambda0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro heq
    by_cases hxy : x = y
    · subst hxy
      by_cases hx0 : x = 0
      · exact ⟨hx0, hx0⟩
      · rw [ratioExt_self] at heq
        linarith [two_mul_infDist_div_conformalRadius_lt_Clambda0 hx hx0]
    · linarith [ratioExt_lt_Clambda0_of_ne hx hy hxy]
  · rintro ⟨rfl, rfl⟩
    exact ratioExt_zero_zero

/-- **Lemma `t4` (continuous extension)**: the continuous extension `ratioExt` attains its global
maximum on `openSquare ×ˢ openSquare` at a point `(x, y)` with `x ∈ triangleAOD` and
`y ∈ segSigma5 x ∩ openSquare` (namely `(0, 0)`). -/
theorem lemma_t4_continuousExt :
    ∃ x ∈ triangleAOD, ∃ y ∈ segSigma5 x ∩ openSquare,
      ∀ u ∈ openSquare, ∀ v ∈ openSquare, ratioExt u v ≤ ratioExt x y := by
  refine ⟨0, ⟨zero_mem_openSquare, by simp⟩, 0, ⟨?_, zero_mem_openSquare⟩, fun u hu v hv ↦ ?_⟩
  · have hp0 : pPoint 0 = 0 := Complex.ext (by simp) (by simp)
    rw [segSigma5_def, hp0]
    exact left_mem_segment ℝ 0 (qPoint 0)
  · rw [ratioExt_zero_zero]
    exact ratioExt_le_Clambda0 hu hv

private lemma symm_opposite_segSigma5_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let x : ℂ := -((a : ℝ) : ℂ) * I
    let y : ℂ := (a : ℂ) * I
    x ∈ triangleAOD ∧ y ∈ segSigma5 x ∩ openSquare ∧ x ≠ y := by
  intro x y
  have hx_sq : x ∈ openSquare := by
    rw [mem_openSquare_iff_abs]
    simp [x, abs_of_pos ha0, ha1]
  have hx_tri : x ∈ triangleAOD := ⟨hx_sq, by simp [x, ha0.le]⟩
  have hy_sq : y ∈ openSquare := by
    rw [mem_openSquare_iff_abs]
    simp [y, abs_of_pos ha0, ha1]
  have hy_seg5 : y ∈ segSigma5 x := by
    rw [mem_segSigma5_iff hx_tri, pPoint_re, qPoint_re]
    have hx_re : x.re = 0 := by simp [x]
    have hx_im : x.im = -a := by simp [x]
    have hy_re : y.re = 0 := by simp [y]
    have hy_im : y.im = a := by simp [y]
    simp only [hx_re, hx_im, hy_re, hy_im, add_zero, sub_zero, div_one]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  have hne : x ≠ y := by
    intro h
    have him := congrArg Complex.im h
    simp [x, y] at him
    linarith
  exact ⟨hx_tri, ⟨hy_seg5, hy_sq⟩, hne⟩

private lemma tendsto_ratio_symm_opposite :
    Tendsto
      (fun a : ℝ ↦
        Real.tanh ((Complex.domainHyperbolicDist openSquare
          (-((a : ℝ) : ℂ) * I) ((a : ℂ) * I)).toReal / 2) /
          Metric.triangularRatioDist openSquare (-((a : ℝ) : ℂ) * I) ((a : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 Clambda0) := by
  let γ : ℝ → ℂ × ℂ := fun a ↦ (-((a : ℝ) : ℂ) * I, (a : ℂ) * I)
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.neg).mul continuous_const).prodMk
      (Complex.continuous_ofReal.mul continuous_const)
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (0, 0)) := by
    have h0 : γ 0 = (0, 0) := by simp [γ]
    rw [← h0]
    exact hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_ext : Tendsto (fun a : ℝ ↦ ratioExt (γ a).1 (γ a).2) (𝓝[>] (0 : ℝ)) (𝓝 Clambda0) := by
    rw [← ratioExt_zero_zero]
    exact ((continuousOn_ratioExt.continuousAt
      ((isOpen_openSquare.prod isOpen_openSquare).mem_nhds
        ⟨zero_mem_openSquare, zero_mem_openSquare⟩)).tendsto).comp hγ_tend
  refine h_ext.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  have hne : -((a : ℝ) : ℂ) * I ≠ (a : ℂ) * I := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  exact ratioExt_of_ne hne

/-- **Off-diagonal supremum version of Lemma `t4`**: both the global off-diagonal supremum over
`openSquare` and the restricted off-diagonal supremum over `x ∈ triangleAOD, y ∈ segSigma5 x ∩ K`
equal `Clambda0`. -/
theorem lemma_t4_iSup_offdiag :
    (⨆ p : {p : ℂ × ℂ // p.1 ∈ openSquare ∧ p.2 ∈ openSquare ∧ p.1 ≠ p.2},
      Real.tanh ((Complex.domainHyperbolicDist openSquare p.1.1 p.1.2).toReal / 2) /
        Metric.triangularRatioDist openSquare p.1.1 p.1.2) = Clambda0 ∧
    (⨆ p : {p : ℂ × ℂ // p.1 ∈ triangleAOD ∧ p.2 ∈ segSigma5 p.1 ∩ openSquare ∧ p.1 ≠ p.2},
      Real.tanh ((Complex.domainHyperbolicDist openSquare p.1.1 p.1.2).toReal / 2) /
        Metric.triangularRatioDist openSquare p.1.1 p.1.2) = Clambda0 := by
  let S_all := {p : ℂ × ℂ // p.1 ∈ openSquare ∧ p.2 ∈ openSquare ∧ p.1 ≠ p.2}
  let S_seg := {p : ℂ × ℂ // p.1 ∈ triangleAOD ∧ p.2 ∈ segSigma5 p.1 ∩ openSquare ∧ p.1 ≠ p.2}
  let g : ℂ × ℂ → ℝ := fun p ↦
    Real.tanh ((Complex.domainHyperbolicDist openSquare p.1 p.2).toReal / 2) /
      Metric.triangularRatioDist openSquare p.1 p.2
  have hbdd_all : BddAbove (Set.range fun p : S_all ↦ g p.1) := by
    refine ⟨Clambda0, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [show g p.1 = ratioExt p.1.1 p.1.2 from (ratioExt_of_ne p.2.2.2).symm]
    exact (ratioExt_lt_Clambda0_of_ne p.2.1 p.2.2.1 p.2.2.2).le
  have hbdd_seg : BddAbove (Set.range fun p : S_seg ↦ g p.1) := by
    refine ⟨Clambda0, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [show g p.1 = ratioExt p.1.1 p.1.2 from (ratioExt_of_ne p.2.2.2).symm]
    exact (ratioExt_lt_Clambda0_of_ne p.2.1.1 p.2.2.1.2 p.2.2.2).le
  have hne_seg : Nonempty S_seg := by
    obtain ⟨hx, hy, hne⟩ := symm_opposite_segSigma5_mem (a := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨⟨(-((1 / 2 : ℝ) : ℂ) * I, ((1 / 2 : ℝ) : ℂ) * I), hx, hy, hne⟩⟩
  have h_le_seg : Clambda0 ≤ ⨆ p : S_seg, g p.1 := by
    refine le_of_tendsto tendsto_ratio_symm_opposite ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ⟨ha0, ha1⟩
    exact le_ciSup hbdd_seg ⟨(-((a : ℝ) : ℂ) * I, (a : ℂ) * I),
      symm_opposite_segSigma5_mem ha0 ha1⟩
  have h_seg_le_all : (⨆ p : S_seg, g p.1) ≤ ⨆ p : S_all, g p.1 :=
    ciSup_le fun p ↦ le_ciSup hbdd_all ⟨p.1, p.2.1.1, p.2.2.1.2, p.2.2.2⟩
  have h_all_le : (⨆ p : S_all, g p.1) ≤ Clambda0 := by
    have : Nonempty S_all := ⟨⟨(0, (1 / 2 : ℂ)), zero_mem_openSquare,
      by rw [mem_openSquare]; norm_num, by norm_num⟩⟩
    refine ciSup_le fun p ↦ ?_
    rw [show g p.1 = ratioExt p.1.1 p.1.2 from (ratioExt_of_ne p.2.2.2).symm]
    exact (ratioExt_lt_Clambda0_of_ne p.2.1 p.2.2.1 p.2.2.2).le
  exact ⟨le_antisymm h_all_le (h_le_seg.trans h_seg_le_all),
    le_antisymm (h_seg_le_all.trans h_all_le) h_le_seg⟩

/-! ### 2. Theorem 1 (`theorem_square`), Sharpness, and Landen Identity -/

/-- **Strict form of Theorem 1**: for all distinct `x, y ∈ openSquare`,
`s_K(x, y) < tanh (ρ_K(x, y) / 2) < Clambda0 * s_K(x, y)`. -/
theorem theorem_square_strict {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare)
    (hne : x ≠ y) :
    Metric.triangularRatioDist openSquare x y <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
        Clambda0 * Metric.triangularRatioDist openSquare x y := by
  have hs_pos : 0 < Metric.triangularRatioDist openSquare x y := by
    rw [Metric.triangularRatioDist_def]
    exact div_pos (dist_pos.mpr hne) (Metric.triangularBoundarySum_pos_of_mem_isOpen
      isOpen_openSquare frontier_openSquare_nonempty hx y)
  have hlt_C := ratioExt_lt_Clambda0_of_ne hx hy hne
  rw [ratioExt_of_ne hne, div_lt_iff₀ hs_pos] at hlt_C
  exact ⟨triangularRatioDist_lt_tanh_hyperbolic_openSquare hx hy hne, hlt_C⟩

/-- **Theorem 1 (`\label{square}`)**: for arbitrary points `x, y ∈ openSquare`,
`s_K(x, y) ≤ tanh (ρ_K(x, y) / 2) ≤ Clambda0 * s_K(x, y)`. -/
theorem theorem_square {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    Metric.triangularRatioDist openSquare x y ≤
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) ≤
        Clambda0 * Metric.triangularRatioDist openSquare x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [Metric.triangularRatioDist_self,
      Complex.domainHyperbolicDist_self isHyperbolicOpen_openSquare hx]
    simp
  · obtain ⟨h1, h2⟩ := theorem_square_strict hx hy hxy
    exact ⟨h1.le, h2.le⟩

/-- **Theorem 1** stated directly with Legendre's complete elliptic integral
`TauCeti.Real.legendreK (√2 / 2)`. -/
theorem theorem_square_legendreK {x y : ℂ} (hx : x ∈ openSquare) (hy : y ∈ openSquare) :
    Metric.triangularRatioDist openSquare x y ≤
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) ≤
        TauCeti.Real.legendreK (Real.sqrt 2 / 2) * Metric.triangularRatioDist openSquare x y := by
  rw [← Clambda0_eq_legendreK_sqrt_two_div_two]
  exact theorem_square hx hy

/-- **Sharpness of the lower constant `1` in Theorem 1**: for every `ε > 0` there exist distinct
`x, y ∈ openSquare` with `tanh (ρ_K(x, y) / 2) < (1 + ε) * s_K(x, y)`, and any constant `C₁`
satisfying `C₁ * s_K(x, y) ≤ tanh (ρ_K(x, y) / 2)` on `openSquare` satisfies `C₁ ≤ 1`. -/
theorem theorem_square_sharp_lower :
    (∀ ε > (0 : ℝ), ∃ x ∈ openSquare, ∃ y ∈ openSquare, x ≠ y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
        (1 + ε) * Metric.triangularRatioDist openSquare x y) ∧
    (∀ C₁ : ℝ,
      (∀ x ∈ openSquare, ∀ y ∈ openSquare,
        C₁ * Metric.triangularRatioDist openSquare x y ≤
          Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2)) →
      C₁ ≤ 1) := by
  have hex : ∀ ε > (0 : ℝ), ∃ x ∈ openSquare, ∃ y ∈ openSquare, x ≠ y ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
        (1 + ε) * Metric.triangularRatioDist openSquare x y := by
    intro ε hε
    have hz_fr : (-I : ℂ) ∈ frontier openSquare :=
      sideAD_subset_frontier_openSquare (mem_sideAD.mpr ⟨by simp, by simp⟩)
    have htend := tendsto_ratioExt_frontier zero_mem_openSquare hz_fr
    have hev_lt : ∀ᶠ y in 𝓝[openSquare] (-I : ℂ), ratioExt 0 y < 1 + ε :=
      htend.eventually (Iio_mem_nhds (by linarith))
    have hnebot : (𝓝[openSquare] (-I : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hz_fr.1
    have hev_ne : ∀ᶠ y in 𝓝[openSquare] (-I : ℂ), y ≠ (0 : ℂ) :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (neg_ne_zero.mpr I_ne_zero))
    have h_all : ∀ᶠ y in 𝓝[openSquare] (-I : ℂ),
        y ∈ openSquare ∧ y ≠ (0 : ℂ) ∧ ratioExt 0 y < 1 + ε :=
      Filter.Eventually.and self_mem_nhdsWithin (hev_ne.and hev_lt)
    obtain ⟨y, hy_open, hy_ne, hy_lt⟩ := h_all.exists
    have hs_pos : 0 < Metric.triangularRatioDist openSquare 0 y := by
      rw [Metric.triangularRatioDist_def]
      exact div_pos (dist_pos.mpr hy_ne.symm) (Metric.triangularBoundarySum_pos_of_mem_isOpen
        isOpen_openSquare frontier_openSquare_nonempty zero_mem_openSquare y)
    rw [ratioExt_of_ne hy_ne.symm, div_lt_iff₀ hs_pos] at hy_lt
    exact ⟨0, zero_mem_openSquare, y, hy_open, hy_ne.symm, hy_lt⟩
  refine ⟨hex, fun C₁ hC₁ ↦ ?_⟩
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hne, hlt⟩ := hex (C₁ - 1) (sub_pos.mpr hgt)
  have hle := hC₁ x hx y hy
  rw [show 1 + (C₁ - 1) = C₁ by ring] at hlt
  linarith

/-- **Sharpness of the upper constant `Clambda0` in Theorem 1**: for every `ε > 0` there exist
distinct `x, y ∈ openSquare` with `(Clambda0 - ε) * s_K(x, y) < tanh (ρ_K(x, y) / 2)`, and any
constant `C₂` satisfying `tanh (ρ_K(x, y) / 2) ≤ C₂ * s_K(x, y)` on `openSquare` satisfies
`Clambda0 ≤ C₂`. -/
theorem theorem_square_sharp_upper :
    (∀ ε > (0 : ℝ), ∃ x ∈ openSquare, ∃ y ∈ openSquare, x ≠ y ∧
      (Clambda0 - ε) * Metric.triangularRatioDist openSquare x y <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2)) ∧
    (∀ C₂ : ℝ,
      (∀ x ∈ openSquare, ∀ y ∈ openSquare,
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) ≤
          C₂ * Metric.triangularRatioDist openSquare x y) →
      Clambda0 ≤ C₂) := by
  have hex : ∀ ε > (0 : ℝ), ∃ x ∈ openSquare, ∃ y ∈ openSquare, x ≠ y ∧
      (Clambda0 - ε) * Metric.triangularRatioDist openSquare x y <
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) := by
    intro ε hε
    have hev : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        Clambda0 - ε <
          Real.tanh ((Complex.domainHyperbolicDist openSquare
            (-((a : ℝ) : ℂ) * I) ((a : ℂ) * I)).toReal / 2) /
            Metric.triangularRatioDist openSquare (-((a : ℝ) : ℂ) * I) ((a : ℂ) * I) :=
      tendsto_ratio_symm_opposite.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨a, ha_lt, ha_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨hx_tri, ⟨_, hy_sq⟩, hne⟩ := symm_opposite_segSigma5_mem ha_mem.1 ha_mem.2
    have hs_pos : 0 < Metric.triangularRatioDist openSquare (-((a : ℝ) : ℂ) * I) ((a : ℂ) * I) := by
      rw [Metric.triangularRatioDist_def]
      exact div_pos (dist_pos.mpr hne) (Metric.triangularBoundarySum_pos_of_mem_isOpen
        isOpen_openSquare frontier_openSquare_nonempty hx_tri.1 _)
    rw [lt_div_iff₀ hs_pos] at ha_lt
    exact ⟨-((a : ℝ) : ℂ) * I, hx_tri.1, (a : ℂ) * I, hy_sq, hne, ha_lt⟩
  refine ⟨hex, fun C₂ hC₂ ↦ ?_⟩
  by_contra! hlt_C₂
  obtain ⟨x, hx, y, hy, hne, hlt⟩ := hex (Clambda0 - C₂) (sub_pos.mpr hlt_C₂)
  have hle := hC₂ x hx y hy
  rw [show Clambda0 - (Clambda0 - C₂) = C₂ by ring] at hlt
  linarith

/-- Landen transformation identity relating `λ₀ = 3 - 2 * √2` and `Clambda0 = K(√2 / 2)`. -/
theorem lambda0_landen_identity :
    let lambda0 : ℝ := 3 - 2 * Real.sqrt 2
    (1 + lambda0) * TauCeti.Real.legendreK lambda0 = Clambda0 := by
  intro lambda0
  have hk_sq : (Real.sqrt 2 / 2) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hsqrt : √(1 - (Real.sqrt 2 / 2) ^ 2) = Real.sqrt 2 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    have h12 : (1 : ℝ) - 2 / 2 ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    rw [h12, Real.sqrt_sq (by positivity)]
  have hfrac : (1 - √(1 - (Real.sqrt 2 / 2) ^ 2)) / (1 + √(1 - (Real.sqrt 2 / 2) ^ 2)) =
      lambda0 := by
    rw [hsqrt]
    have hden : 1 + Real.sqrt 2 / 2 ≠ 0 := by positivity
    rw [div_eq_iff hden]
    dsimp only [lambda0]
    nlinarith [Real.sq_sqrt zero_le_two]
  have hlanden := TauCeti.Real.legendreK_eq_one_add_mul_legendreK hk_sq
  rw [hfrac] at hlanden
  rw [Clambda0_eq_legendreK_sqrt_two_div_two, hlanden]

end Papers.arxiv_2602_04733
