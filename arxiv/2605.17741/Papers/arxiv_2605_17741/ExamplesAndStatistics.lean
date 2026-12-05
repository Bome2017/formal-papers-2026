module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.ROEquivalence
public import Papers.arxiv_2605_17741.DiscretePostedPricing
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Sion

/-!
# Examples, Minimax Lemma, and Randomized-Price Statistics

Formalizes Appendix Lemma A-1 (`Lm_minimax`, von Neumann–Fan minimax theorem), Examples 1–3 and 5
(`exap-uniform-RS-opt`, `exap-empirical-RS-opt`, `Exap_2`, `Exap_5`), and Propositions 7 and 9
(`prop-statistics-optRS`, `Prop_ComparisonStatistics`) of Ma, Long, and Lu (`arXiv:2605.17741`),
under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_17741

/-! ### 1. von Neumann–Fan minimax theorem (Appendix Lemma A-1 `Lm_minimax`) -/

private lemma lowerSemicontinuousOn_finset_sum_mul {E ι : Type*} [TopologicalSpace E]
    {X : Set E} (t : Finset ι) {c : ι → ℝ} {h : ι → E → ℝ}
    (hc : ∀ i ∈ t, 0 ≤ c i) (hh : ∀ i ∈ t, LowerSemicontinuousOn (h i) X) :
    LowerSemicontinuousOn (fun x ↦ ∑ i ∈ t, c i * h i x) X := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ))).lowerSemicontinuousOn
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      ((continuous_const.mul continuous_id).comp_lowerSemicontinuousOn
        (hh a (Finset.mem_insert_self a s))
        (fun _ _ hle ↦ mul_le_mul_of_nonneg_left hle (hc a (Finset.mem_insert_self a s)))).add
        (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)))

private lemma convexOn_finset_sum_mul {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (cX : Convex ℝ X) (t : Finset ι) {c : ι → ℝ} {h : ι → E → ℝ}
    (hc : ∀ i ∈ t, 0 ≤ c i) (hh : ∀ i ∈ t, ConvexOn ℝ X (h i)) :
    ConvexOn ℝ X (fun x ↦ ∑ i ∈ t, c i * h i x) :=
  ⟨cX, fun x hx y hy a b ha hb hab ↦ by
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ by
      have hle := (hh i hi).2 hx hy ha hb hab; simp only [smul_eq_mul] at hle
      linarith [mul_le_mul_of_nonneg_left hle (hc i hi)]⟩

private lemma coe_sInf_image_eq_iInf {α : Type*} {S : Set α} {h : α → ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow (h '' S)) :
    ((sInf (h '' S) : ℝ) : EReal) = ⨅ y ∈ S, (h y : EReal) := by
  refine le_antisymm
    (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨y, hy, rfl⟩)) ?_
  set m : EReal := ⨅ y ∈ S, (h y : EReal)
  have ⟨c, hc⟩ := hbdd; have ⟨y₀, hy₀⟩ := hne
  have htop : m < ⊤ := (iInf₂_le y₀ hy₀).trans_lt (EReal.coe_lt_top _)
  have hbot : ⊥ < m := (EReal.bot_lt_coe c).trans_le
    (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr (hc ⟨y, hy, rfl⟩))
  rw [← EReal.coe_toReal htop.ne hbot.ne', EReal.coe_le_coe_iff]
  refine le_csInf (hne.image h) ?_; rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal htop.ne hbot.ne').symm ▸ iInf₂_le y hy)

/-- **Appendix Lemma A-1 (`Lm_minimax`, von Neumann–Fan minimax theorem, `EReal` form)**:
for nonempty compact convex `X` in a real topological vector space `E`, convex `Y` in a real vector
space `F`, and `g : E → F → ℝ` concave and upper semicontinuous in `x ∈ X` and convex in `y ∈ Y`,
the outer and inner suprema are attained and
$\max_{x \in X} \inf_{y \in Y} g(x, y) = \inf_{y \in Y} \max_{x \in X} g(x, y)$ in `EReal`. -/
theorem lm_minimax_ereal {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} {g : E → F → ℝ}
    (ne_X : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X) (cY : Convex ℝ Y)
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ X (fun x ↦ g x y))
    (husc : ∀ y ∈ Y, UpperSemicontinuousOn (fun x ↦ g x y) X)
    (hconv : ∀ x ∈ X, ConvexOn ℝ Y (fun y ↦ g x y)) :
    (∃ x₀ ∈ X, IsMaxOn (fun x ↦ ⨅ y ∈ Y, (g x y : EReal)) X x₀) ∧
    (∀ y ∈ Y, ∃ x_y ∈ X, IsMaxOn (fun x ↦ g x y) X x_y) ∧
    (⨆ x ∈ X, ⨅ y ∈ Y, (g x y : EReal)) = ⨅ y ∈ Y, ⨆ x ∈ X, (g x y : EReal) := by
  have husc_inf : UpperSemicontinuousOn (fun x ↦ ⨅ y ∈ Y, (g x y : EReal)) X := fun x hx ↦
    upperSemicontinuousWithinAt_iInf fun y ↦ upperSemicontinuousWithinAt_iInf fun hy ↦
      continuous_coe_real_ereal.comp_upperSemicontinuousOn (husc y hy)
        EReal.coe_strictMono.monotone x hx
  have hmax_in : ∀ y ∈ Y, ∃ x_y ∈ X, IsMaxOn (fun x ↦ g x y) X x_y := fun y hy ↦
    (husc y hy).exists_isMaxOn ne_X kX
  refine ⟨husc_inf.exists_isMaxOn ne_X kX, hmax_in, le_antisymm
    (iSup₂_le fun x hx ↦ le_iInf₂ fun y hy ↦
      (iInf₂_le y hy).trans (le_iSup₂ (f := fun x (_ : x ∈ X) ↦ (g x y : EReal)) x hx)) ?_⟩
  by_contra hnot
  obtain ⟨t, ht_α, ht_β⟩ := EReal.exists_between_coe_real (not_le.mp hnot)
  have hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ -g x y) X := fun y hy ↦ (husc y hy).neg
  have hfin : ∃ s : Finset Y, ∀ x ∈ X, ∃ i ∈ s, -t < -g x i.1 := by
    rw [← LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset kX hlsc,
      Set.disjoint_iff_inter_eq_empty]
    refine Set.eq_empty_of_forall_notMem fun x ⟨hxX, hxI⟩ ↦ ht_α.not_ge <|
      (le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_).trans
        (le_iSup₂ (f := fun x (_ : x ∈ X) ↦ ⨅ y ∈ Y, (g x y : EReal)) x hxX)
    simpa [mem_preimage, mem_Iic, neg_le_neg_iff] using mem_iInter₂.mp hxI y hy
  obtain ⟨s, hs⟩ := hfin; have ⟨x₀, hx₀⟩ := ne_X; obtain ⟨i₁, hi₁, _⟩ := hs x₀ hx₀
  let Δ : Set (s → ℝ) := {lam | (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1}
  let f : E → (s → ℝ) → ℝ := fun x lam ↦ ∑ i : s, lam i * (-g x i.1.1)
  have hne_Δ : Δ.Nonempty := by
    classical exact ⟨fun i ↦ if i = ⟨i₁, hi₁⟩ then 1 else 0,
      fun i ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  have hcΔ : Convex ℝ Δ := fun l₁ hl₁ l₂ hl₂ a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hl₁.1 i)) (mul_nonneg hb (hl₂.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hl₁.2, hl₂.2, mul_one, hab]⟩
  have hkΔ : IsCompact Δ :=
    (isCompact_univ_pi fun _ : s ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      (by rw [show Δ = (⋂ i : s, {lam : s → ℝ | 0 ≤ lam i}) ∩ {lam : s → ℝ | ∑ i, lam i = 1} by
            ext lam; simp [Δ]]
          exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
            (isClosed_eq (by fun_prop) continuous_const))
      (fun lam hlam i _ ↦ ⟨hlam.1 i,
        (Finset.single_le_sum (fun j _ ↦ hlam.1 j) (Finset.mem_univ i)).trans_eq hlam.2⟩)
  obtain ⟨a, haX, lam, hlamΔ, hsaddle⟩ := Sion.exists_isSaddlePointOn (f := f) (Y := Δ) ne_X cX kX
    (fun lam hlam ↦ lowerSemicontinuousOn_finset_sum_mul Finset.univ (fun i _ ↦ hlam.1 i)
      (fun i _ ↦ hlsc i.1.1 i.1.2))
    (fun lam hlam ↦ (convexOn_finset_sum_mul cX Finset.univ (fun i _ ↦ hlam.1 i)
      (fun i _ ↦ (hconc i.1.1 i.1.2).neg)).quasiconvexOn)
    hcΔ hne_Δ hkΔ
    (fun x _ ↦ (Continuous.continuousOn (by dsimp [f]; fun_prop)).upperSemicontinuousOn)
    (fun x _ ↦ ConcaveOn.quasiconcaveOn ⟨hcΔ, fun _ _ _ _ _ _ _ _ _ ↦ by
      dsimp only [f]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]; exact le_rfl⟩)
  obtain ⟨i₀, hi₀, hlt_a⟩ := hs a haX
  let ystar : F := ∑ i : s, lam i • i.1.1
  have hystar : ystar ∈ Y := cY.sum_mem (fun i _ ↦ hlamΔ.1 i) hlamΔ.2 (fun i _ ↦ i.1.2)
  obtain ⟨xstar, hxstarX, hmax_y⟩ := hmax_in ystar hystar
  have hlt_xstar : ∑ i : s, lam i * g xstar i.1.1 < t := by
    classical
    let e : s → ℝ := fun i ↦ if i = ⟨i₀, hi₀⟩ then 1 else 0
    have hle := hsaddle xstar hxstarX e ⟨fun i ↦ by dsimp [e]; split_ifs <;> norm_num, by simp [e]⟩
    have hfe : f a e = -g a i₀.1 := by simp [f, e]
    have hfx : f xstar lam = -∑ i : s, lam i * g xstar i.1.1 := by
      simp [f, mul_neg, Finset.sum_neg_distrib]
    rw [hfe, hfx] at hle; linarith
  have hgy_lt : g xstar ystar < t :=
    ((hconv xstar hxstarX).map_sum_le (fun i _ ↦ hlamΔ.1 i) hlamΔ.2 (fun i _ ↦ i.1.2)).trans_lt
      hlt_xstar
  exact (ht_β.trans_le ((iInf₂_le ystar hystar).trans
    (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hmax_y hx)))).not_ge
    (EReal.coe_le_coe_iff.mpr hgy_lt.le)

/-- **Appendix Lemma A-1 (`Lm_minimax`, von Neumann–Fan minimax theorem, real-valued form)**:
under the hypotheses of `lm_minimax_ereal` together with `Y.Nonempty` and pointwise
lower-boundedness `∀ x ∈ X, BddBelow (g x '' Y)`, both outer and inner maxima over `X` are
attained and $\sup_{x \in X} \inf_{y \in Y} g(x, y) = \inf_{y \in Y} \sup_{x \in X} g(x, y)$. -/
theorem lm_minimax {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} {g : E → F → ℝ}
    (ne_X : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X)
    (ne_Y : Y.Nonempty) (cY : Convex ℝ Y)
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ X (fun x ↦ g x y))
    (husc : ∀ y ∈ Y, UpperSemicontinuousOn (fun x ↦ g x y) X)
    (hconv : ∀ x ∈ X, ConvexOn ℝ Y (fun y ↦ g x y))
    (hbdd : ∀ x ∈ X, BddBelow (g x '' Y)) :
    (∃ x₀ ∈ X, IsMaxOn (fun x ↦ sInf (g x '' Y)) X x₀) ∧
    (∀ y ∈ Y, ∃ x_y ∈ X, IsMaxOn (fun x ↦ g x y) X x_y) ∧
    sSup ((fun x ↦ sInf (g x '' Y)) '' X) =
      sInf ((fun y ↦ sSup ((fun x ↦ g x y) '' X)) '' Y) := by
  obtain ⟨⟨x₀, hx₀, hmax₀⟩, hmax_in, heq_er⟩ := lm_minimax_ereal ne_X cX kX cY hconc husc hconv
  have hcoe_inf : ∀ x ∈ X, ((sInf (g x '' Y) : ℝ) : EReal) = ⨅ y ∈ Y, (g x y : EReal) :=
    fun x hx ↦ coe_sInf_image_eq_iInf ne_Y (hbdd x hx)
  have hmax_r : IsMaxOn (fun x ↦ sInf (g x '' Y)) X x₀ := fun x hx ↦ by
    change sInf (g x '' Y) ≤ sInf (g x₀ '' Y)
    rw [← EReal.coe_le_coe_iff, hcoe_inf x hx, hcoe_inf x₀ hx₀]; exact hmax₀ hx
  have hgr_out : IsGreatest ((fun x ↦ sInf (g x '' Y)) '' X) (sInf (g x₀ '' Y)) :=
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax_r hx⟩
  have hgr_y : ∀ y ∈ Y, ∃ xy ∈ X, IsGreatest ((fun x ↦ g x y) '' X) (g xy y) ∧
      IsMaxOn (fun x ↦ g x y) X xy := fun y hy ↦ by
    obtain ⟨xy, hxyX, hm⟩ := hmax_in y hy
    exact ⟨xy, hxyX, ⟨⟨xy, hxyX, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hm hx⟩, hm⟩
  have hbdd_sup : BddBelow ((fun y ↦ sSup ((fun x ↦ g x y) '' X)) '' Y) := by
    obtain ⟨c, hc⟩ := hbdd x₀ hx₀; refine ⟨c, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, _, hgr, hm⟩ := hgr_y y hy; dsimp only; rw [hgr.csSup_eq]
    exact (hc ⟨y, hy, rfl⟩).trans (hm hx₀)
  refine ⟨⟨x₀, hx₀, hmax_r⟩, hmax_in, EReal.coe_injective ?_⟩
  rw [hgr_out.csSup_eq, hcoe_inf x₀ hx₀,
    le_antisymm (le_iSup₂ (f := fun x (_ : x ∈ X) ↦ ⨅ y ∈ Y, (g x y : EReal)) x₀ hx₀)
      (iSup₂_le fun x hx ↦ hmax₀ hx), heq_er, coe_sInf_image_eq_iInf ne_Y hbdd_sup]
  refine iInf_congr fun y ↦ iInf_congr fun hy ↦ ?_
  obtain ⟨xy, hxyX, hgr, hm⟩ := hgr_y y hy; rw [hgr.csSup_eq]
  exact le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hm hx))
    (le_iSup₂ (f := fun x (_ : x ∈ X) ↦ (g x y : EReal)) xy hxyX)

/-! ### 2. Example 1: Uniform reference distribution (`exap-uniform-RS-opt`) -/

private noncomputable def unifIntervals {pi : ℝ} (hpi : pi ∈ Ioo (0 : ℝ) (1 / 4)) :
    DisjointIsoIntervals uniformUnitDist pi where
  J := 1
  u _ := (1 - Real.sqrt (1 - 4 * pi)) / 2
  w _ := (1 + Real.sqrt (1 - 4 * pi)) / 2
  u_pos _ := by
    linarith [(Real.sqrt_lt' zero_lt_one).mpr (by linarith [hpi.1] : 1 - 4 * pi < 1 ^ 2)]
  u_lt_w _ := by linarith [Real.sqrt_pos.mpr (show 0 < 1 - 4 * pi by linarith [hpi.2])]
  w_le_one _ := by
    linarith [(Real.sqrt_le_left zero_le_one).mpr (by linarith [hpi.1] : 1 - 4 * pi ≤ 1 ^ 2)]
  w_lt_next_u _ h := by omega
  strict_on_Ioo _ x hx := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * pi by linarith [hpi.2])
    have hlt : Real.sqrt (1 - 4 * pi) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith [hpi.1]
    rw [ccdf_uniformUnitDist_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      div_lt_iff₀ (by linarith [hx.1])]; nlinarith [hx.1, hx.2, hsq]
  le_outside x hx hout := by
    have hnot := hout ⟨0, Nat.zero_lt_one⟩
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 4 * pi by linarith [hpi.2])
    have hnn := Real.sqrt_nonneg (1 - 4 * pi)
    rw [ccdf_uniformUnitDist_of_mem_Icc ⟨hx.1.le, hx.2.le⟩, lt_div_iff₀ hx.1]
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · nlinarith [sq_pos_of_pos (show 0 < (1 - Real.sqrt (1 - 4 * pi)) / 2 - x by linarith)]
    · nlinarith [sq_pos_of_pos (show 0 < x - (1 + Real.sqrt (1 - 4 * pi)) / 2 by linarith)]

private lemma unif_param_props {k : ℝ} (hk : 0 < k) :
    let E := Real.exp (1 / k); let s := (E - 1) / (E + 1); let pi := (1 / 4 : ℝ) * (1 - s ^ 2)
    0 < s ∧ s < 1 ∧ pi ∈ Ioo (0 : ℝ) (1 / 4) ∧
      Real.sqrt (1 - 4 * pi) = s ∧ (1 + s) / (1 - s) = E := by
  have hE1 : 1 < Real.exp (1 / k) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hk)
  set E := Real.exp (1 / k); set s := (E - 1) / (E + 1)
  have hs0 : 0 < s := div_pos (by linarith) (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨hs0, hs1, ⟨by nlinarith, by nlinarith [sq_pos_of_pos hs0]⟩, ?_, ?_⟩
  · rw [show 1 - 4 * ((1 / 4 : ℝ) * (1 - s ^ 2)) = s ^ 2 by ring, Real.sqrt_sq hs0.le]
  · field_simp [show E + 1 ≠ 0 by linarith]; ring

/-- **Example 1 (`exap-uniform-RS-opt`) — Closed-form $\pi^*(k)$ for `uniformUnitDist`**:
for every `k > 0`,
$\pi^*(k) = \frac{1}{4}\bigl[1 - \bigl(\frac{e^{1/k} - 1}{e^{1/k} + 1}\bigr)^2\bigr]$. -/
theorem piStar_uniformUnitDist {k : ℝ} (hk : 0 < k) :
    piStar uniformUnitDist k =
      (1 / 4) * (1 - ((Real.exp (1 / k) - 1) / (Real.exp (1 / k) + 1)) ^ 2) := by
  obtain ⟨_, _, hpi_mem, hsqrt, hratio⟩ := unif_param_props hk
  have hsum : ∑ j : Fin (unifIntervals hpi_mem).J,
      Real.log ((unifIntervals hpi_mem).w j / (unifIntervals hpi_mem).u j) = 1 / k := by
    change ∑ _ : Fin 1, Real.log (((1 + Real.sqrt _) / 2) / ((1 - Real.sqrt _) / 2)) = 1 / k
    rw [Fin.sum_univ_one, hsqrt, div_div_div_cancel_right₀ two_ne_zero, hratio, Real.log_exp]
  exact (eq_piStar_of_disjointIsoIntervals_log_sum isUnitDist_uniformUnitDist hk hpi_mem.1
    (by rw [maxPostedRevenue_uniformUnitDist]; exact hpi_mem.2.le)
    (unifIntervals hpi_mem) hsum).symm

/-- **Example 1 (`exap-uniform-RS-opt`) — Closed-form $\rho^*(k)$ for `uniformUnitDist`**:
for every `k > 0`, $\rho^*(k) = k \frac{e^{1/k} - 1}{2(e^{1/k} + 1)}$. -/
theorem minFragilityAdjRev_uniformUnitDist {k : ℝ} (hk : 0 < k) :
    minFragilityAdjRev uniformUnitDist k =
      k * (Real.exp (1 / k) - 1) / (2 * (Real.exp (1 / k) + 1)) := by
  obtain ⟨_, _, hpi_mem, hsqrt, hratio⟩ := unif_param_props hk
  rw [← fragilityAdjRev_piStar isUnitDist_uniformUnitDist, fragilityAdjRev_def,
    piStar_uniformUnitDist hk, isoRevDist_uniformUnitDist hpi_mem, hsqrt, hratio, Real.log_exp]
  field_simp [hk.ne', show Real.exp (1 / k) + 1 ≠ 0 by linarith [Real.exp_pos (1 / k)]]; ring

/-- **Example 1 (`exap-uniform-RS-opt`)**: `minFragilityAdjRev uniformUnitDist` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_minFragilityAdjRev_uniformUnitDist :
    StrictMonoOn (minFragilityAdjRev uniformUnitDist) (Ioi (0 : ℝ)) := fun _ _ k₂ hk₂ hlt ↦
  minFragilityAdjRev_lt_of_isoRevDist_pos isUnitDist_uniformUnitDist hlt
    (isoRevDist_pos_of_lt_maxPostedRevenue isUnitDist_uniformUnitDist
      (piStar_mem_Icc isUnitDist_uniformUnitDist k₂).1
      (by rw [piStar_uniformUnitDist hk₂, maxPostedRevenue_uniformUnitDist]
          exact (unif_param_props hk₂).2.2.1.2))

/-- **Example 1 (`exap-uniform-RS-opt`)**: as `k → ∞`,
`minFragilityAdjRev uniformUnitDist k → 1 / 4`. -/
theorem tendsto_minFragilityAdjRev_uniformUnitDist_atTop :
    Tendsto (minFragilityAdjRev uniformUnitDist) atTop (𝓝 (1 / 4 : ℝ)) := by
  simpa [maxPostedRevenue_uniformUnitDist] using
    tendsto_minFragilityAdjRev_atTop isUnitDist_uniformUnitDist

/-- Endpoint identities for the optimal RS mechanism under `uniformUnitDist` at `τ ∈ (0, 1 / 4)`. -/
theorem uniformRS_endpoints_identities {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 4)) :
    let k := rsOptimalFragility uniformUnitDist τ
    let pi := piStar uniformUnitDist k
    let u := (1 - Real.sqrt (1 - 4 * pi)) / 2
    let w := (1 + Real.sqrt (1 - 4 * pi)) / 2
    0 < k ∧ pi ∈ Ioo (0 : ℝ) (1 / 4) ∧ u + w = 1 ∧ w - u = 2 * τ / k ∧
      u * w = 1 / 4 - (τ / k) ^ 2 ∧ Real.log (w / u) = 1 / k := by
  obtain ⟨hk_pos, hrho_eq, _⟩ := minFragilityAdjRev_rsOptimalFragility isUnitDist_uniformUnitDist
    hτ.1 (by rw [maxPostedRevenue_uniformUnitDist]; exact hτ.2)
  set k := rsOptimalFragility uniformUnitDist τ
  obtain ⟨_, _, hpi_mem, hsqrt, hratio⟩ := unif_param_props hk_pos
  have hpi_eq := piStar_uniformUnitDist hk_pos
  have hs_tau : (Real.exp (1 / k) - 1) / (Real.exp (1 / k) + 1) = 2 * τ / k := by
    rw [minFragilityAdjRev_uniformUnitDist hk_pos] at hrho_eq; rw [eq_div_iff hk_pos.ne']
    field_simp [show Real.exp (1 / k) + 1 ≠ 0 by linarith [Real.exp_pos (1 / k)]] at hrho_eq ⊢
    linarith
  refine ⟨hk_pos, hpi_eq.symm ▸ hpi_mem, by ring, by rw [hpi_eq, hsqrt]; linarith,
    by rw [hpi_eq, hsqrt, hs_tau]; ring,
    by rw [hpi_eq, hsqrt, div_div_div_cancel_right₀ two_ne_zero, hratio, Real.log_exp]⟩

/-! ### 3. Example 2: Two-point empirical distribution (`exap-empirical-RS-opt`) & erratum -/

/-- Two-point empirical reference distribution $\frac{1}{2}\delta_{0.3} + \frac{1}{2}\delta_{0.7}$
from Example 2 (`exap-empirical-RS-opt`). -/
noncomputable def empExDist : Measure ℝ := twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)

/-- Definitional unfolding of `empExDist`. -/
theorem empExDist_def : empExDist = twoPointUnitDist (3 / 10) (7 / 10) (1 / 2) := by rfl

/-- `empExDist` is supported on `[0, 1]` with mean `1 / 2` and monopoly revenue `7 / 20`. -/
theorem isUnitDist_mean_maxPostedRevenue_empExDist :
    IsUnitDist empExDist ∧ distMean empExDist = 1 / 2 ∧ maxPostedRevenue empExDist = 7 / 20 := by
  have h := isUnitDist_mean_maxPostedRevenue_twoPointUnitDist (v₁ := 3 / 10) (v₂ := 7 / 10)
    (α₁ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, by rw [empExDist_def, h.2.1]; norm_num, by rw [empExDist_def, h.2.2]; norm_num⟩

private lemma ccdf_empExDist (x : ℝ) :
    ccdf empExDist x = if x < 3 / 10 then 1 else if x < 7 / 10 then 1 / 2 else 0 := by
  have := isUnitDist_mean_maxPostedRevenue_empExDist.1.isProbabilityMeasure
  rw [ccdf_eq_measureReal_Ioi, measureReal_def, empExDist_def, twoPointUnitDist_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator, mem_Ioi, Pi.one_apply]
  by_cases h1 : x < 3 / 10
  · simp only [h1, show x < 7 / 10 by linarith, ↓reduceIte, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · by_cases h2 : x < 7 / 10
    · simp only [h1, h2, ↓reduceIte, mul_zero, zero_add, mul_one]
      rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
    · simp [h1, h2]

private lemma intervalIntegral_eq_of_eqOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = c) : ∫ x in a..b, f x = (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo h, setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma empEx_int_ccdf_high {a : ℝ} (ha1 : 3 / 10 ≤ a) (ha2 : a ≤ 7 / 10) :
    ∫ x in a..(7 / 10 : ℝ), ccdf empExDist x = (7 / 10 - a) / 2 := by
  rw [intervalIntegral_eq_of_eqOn_Ioo (1 / 2) ha2
    (fun x hx ↦ by simp [ccdf_empExDist, show ¬ x < 3 / 10 by linarith [hx.1], hx.2])]; ring

private lemma empEx_int_ccdf_low {a : ℝ} (ha : a ≤ 3 / 10) :
    ∫ x in a..(7 / 10 : ℝ), ccdf empExDist x = 1 / 2 - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((antitone_ccdf empExDist).intervalIntegrable (a := a) (b := 3 / 10))
      ((antitone_ccdf empExDist).intervalIntegrable (a := 3 / 10) (b := 7 / 10)),
    intervalIntegral_eq_of_eqOn_Ioo 1 ha (fun x hx ↦ by simp [ccdf_empExDist, hx.2]),
    empEx_int_ccdf_high le_rfl (by norm_num)]; ring

private lemma exp_neg_inv_lt_iff {k a : ℝ} (hk : 0 < k) (ha : 1 < a) :
    Real.exp (-1 / k) < a⁻¹ ↔ k < 1 / Real.log a := by
  rw [neg_div, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by linarith),
    ← Real.log_lt_iff_lt_exp (by linarith), lt_div_iff₀' hk, lt_div_iff₀ (Real.log_pos ha)]

private lemma exp_neg_inv_gt_iff {k a : ℝ} (hk : 0 < k) (ha : 1 < a) :
    a⁻¹ < Real.exp (-1 / k) ↔ 1 / Real.log a < k := by
  rw [neg_div, Real.exp_neg, inv_lt_inv₀ (by linarith) (Real.exp_pos _),
    ← Real.lt_log_iff_exp_lt (by linarith), div_lt_iff₀' hk, div_lt_iff₀ (Real.log_pos ha)]

private lemma eq_of_monotone_squeeze {f g₁ g₂ : ℝ → ℝ} {a b c y : ℝ}
    (hab : a < b) (hbc : b < c) (hf : MonotoneOn f (Ioi a))
    (h1 : ∀ t ∈ Ioo a b, f t = g₁ t) (h2 : ∀ t ∈ Ioo b c, f t = g₂ t)
    (hg₁ : Tendsto g₁ (𝓝[<] b) (𝓝 y)) (hg₂ : Tendsto g₂ (𝓝[>] b) (𝓝 y)) : f b = y :=
  le_antisymm
    (ge_of_tendsto hg₂ (eventually_of_mem (Ioo_mem_nhdsGT hbc) fun t ht ↦
      h2 t ht ▸ hf hab (hab.trans ht.1) ht.1.le))
    (le_of_tendsto hg₁ (eventually_of_mem (Ioo_mem_nhdsLT hab) fun t ht ↦
      h1 t ht ▸ hf ht.1 hab ht.2.le))

/-- `DisjointIsoIntervals` decomposition for `empExDist` when `pi ∈ (0, 3 / 20)`. -/
noncomputable def empExDisjointIsoIntervals_low {pi : ℝ} (hpi : pi ∈ Ioo (0 : ℝ) (3 / 20)) :
    DisjointIsoIntervals empExDist pi where
  J := 1
  u _ := pi
  w _ := 7 / 10
  u_pos _ := hpi.1
  u_lt_w _ := by linarith [hpi.2]
  w_le_one _ := by norm_num
  w_lt_next_u _ h := by omega
  strict_on_Ioo _ x hx := by
    rw [ccdf_empExDist, div_lt_iff₀ (hpi.1.trans hx.1)]; split_ifs <;> linarith [hx.1, hx.2, hpi.2]
  le_outside x hx hout := by
    have hnot := hout ⟨0, Nat.zero_lt_one⟩; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rw [ccdf_empExDist, lt_div_iff₀ hx.1]
    rcases hnot with hlt | hgt <;> (split_ifs <;> linarith [hpi.1, hpi.2, hx.1])

/-- `DisjointIsoIntervals` decomposition for `empExDist` when `pi ∈ (3 / 20, 3 / 10)`. -/
noncomputable def empExDisjointIsoIntervals_mid {pi : ℝ} (hpi : pi ∈ Ioo (3 / 20 : ℝ) (3 / 10)) :
    DisjointIsoIntervals empExDist pi where
  J := 2
  u := ![pi, 2 * pi]
  w := ![3 / 10, 7 / 10]
  u_pos j := by fin_cases j <;> dsimp <;> linarith [hpi.1]
  u_lt_w j := by fin_cases j <;> dsimp <;> linarith [hpi.1, hpi.2]
  w_le_one j := by fin_cases j <;> norm_num
  w_lt_next_u j h := by
    fin_cases j
    · dsimp; linarith [hpi.1]
    · dsimp at h; omega
  strict_on_Ioo j x hx := by
    fin_cases j <;> dsimp at hx <;> rw [ccdf_empExDist, div_lt_iff₀ (by linarith [hpi.1, hx.1])]
    · simp only [hx.2, ↓reduceIte]; linarith [hx.1]
    · simp only [show ¬ x < 3 / 10 by linarith [hpi.1, hx.1], hx.2, ↓reduceIte]; linarith [hx.1]
  le_outside x hx hout := by
    have h0 := hout ⟨0, by decide⟩; have h1 := hout ⟨1, by decide⟩
    dsimp at h0 h1; rw [mem_Icc, not_and_or, not_le, not_le] at h0 h1
    rw [ccdf_empExDist, lt_div_iff₀ hx.1]; split_ifs with h3 h7
    · rcases h0 with hlt | hgt <;> linarith
    · rcases h1 with hlt | hgt <;> linarith
    · linarith [hpi.1]

/-- `DisjointIsoIntervals` decomposition for `empExDist` when `pi ∈ [3 / 10, 7 / 20)`. -/
noncomputable def empExDisjointIsoIntervals_high {pi : ℝ} (hpi : pi ∈ Ico (3 / 10 : ℝ) (7 / 20)) :
    DisjointIsoIntervals empExDist pi where
  J := 1
  u _ := 2 * pi
  w _ := 7 / 10
  u_pos _ := by linarith [hpi.1]
  u_lt_w _ := by linarith [hpi.2]
  w_le_one _ := by norm_num
  w_lt_next_u _ h := by omega
  strict_on_Ioo _ x hx := by
    rw [ccdf_empExDist, div_lt_iff₀ (by linarith [hpi.1, hx.1])]
    simp only [show ¬ x < 3 / 10 by linarith [hpi.1, hx.1], hx.2, ↓reduceIte]; linarith [hx.1]
  le_outside x hx hout := by
    have hnot := hout ⟨0, Nat.zero_lt_one⟩; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rw [ccdf_empExDist, lt_div_iff₀ hx.1]; split_ifs with h3 h7
    · linarith [hpi.1]
    · rcases hnot with hlt | hgt <;> linarith
    · linarith [hpi.1]

private lemma empEx_of_D {k pi : ℝ} (hk : 0 < k) (hpi0 : 0 < pi) (hpi1 : pi ≤ 7 / 20)
    (D : DisjointIsoIntervals empExDist pi)
    (hlog : ∑ j : Fin D.J, Real.log (D.w j / D.u j) = 1 / k) :
    piStar empExDist k = pi ∧
    minFragilityAdjRev empExDist k = k * ∑ j : Fin D.J, ∫ x in D.u j..D.w j, ccdf empExDist x := by
  have hunit := isUnitDist_mean_maxPostedRevenue_empExDist.1
  have hmax := isUnitDist_mean_maxPostedRevenue_empExDist.2.2
  have hpi := eq_piStar_of_disjointIsoIntervals_log_sum hunit hk hpi0
    (by rw [hmax]; exact hpi1) D hlog
  subst hpi; exact ⟨rfl, (prop_optimalPi_closed_form hunit hk (by rw [hmax]; norm_num) D).2⟩

private lemma empEx_low {k : ℝ} (hk : 0 < k) (h1 : k < 1 / Real.log (14 / 3)) :
    piStar empExDist k = (7 / 10) * Real.exp (-1 / k) ∧
    minFragilityAdjRev empExDist k = k * (1 / 2 - (7 / 10) * Real.exp (-1 / k)) := by
  have hexp : Real.exp (-1 / k) < 3 / 14 := by
    simpa using (exp_neg_inv_lt_iff hk (by norm_num : (1 : ℝ) < 14 / 3)).mpr h1
  set pi := (7 / 10 : ℝ) * Real.exp (-1 / k)
  have hpi_mem : pi ∈ Ioo (0 : ℝ) (3 / 20) := ⟨by positivity, by dsimp [pi]; linarith⟩
  obtain ⟨hpi, hrho⟩ := empEx_of_D hk hpi_mem.1 (by linarith [hpi_mem.2])
    (empExDisjointIsoIntervals_low hpi_mem) (by
      change ∑ _ : Fin 1, Real.log ((7 / 10) / ((7 / 10) * Real.exp (-1 / k))) = 1 / k
      rw [Fin.sum_univ_one, show (7 / 10 : ℝ) / ((7 / 10) * Real.exp (-1 / k)) = Real.exp (1 / k)
        by rw [neg_div, Real.exp_neg]; field_simp [(Real.exp_pos _).ne'], Real.log_exp])
  refine ⟨hpi, ?_⟩
  rw [hrho]; change k * ∑ _ : Fin 1, ∫ x in pi..(7 / 10 : ℝ), ccdf empExDist x = _
  rw [Fin.sum_univ_one, empEx_int_ccdf_low (by linarith [hpi_mem.2])]

private lemma empEx_mid {k : ℝ} (h1 : 1 / Real.log (14 / 3) < k) (h2 : k < 1 / Real.log (7 / 6)) :
    piStar empExDist k = Real.sqrt ((21 / 200) * Real.exp (-1 / k)) ∧
    minFragilityAdjRev empExDist k =
      k * (13 / 20 - 2 * Real.sqrt ((21 / 200) * Real.exp (-1 / k))) := by
  have hk : 0 < k := (one_div_pos.mpr (Real.log_pos (by norm_num))).trans h1
  have hexp1 : 3 / 14 < Real.exp (-1 / k) := by
    simpa using (exp_neg_inv_gt_iff hk (by norm_num : (1 : ℝ) < 14 / 3)).mpr h1
  have hexp2 : Real.exp (-1 / k) < 6 / 7 := by
    simpa using (exp_neg_inv_lt_iff hk (by norm_num : (1 : ℝ) < 7 / 6)).mpr h2
  set pi := Real.sqrt ((21 / 200) * Real.exp (-1 / k))
  have hpi_mem : pi ∈ Ioo (3 / 20 : ℝ) (3 / 10) :=
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by nlinarith),
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)⟩
  obtain ⟨hpi, hrho⟩ := empEx_of_D hk (by linarith [hpi_mem.1]) (by linarith [hpi_mem.2])
    (empExDisjointIsoIntervals_mid hpi_mem) (by
      change ∑ j : Fin 2, Real.log ((![3 / 10, 7 / 10] : Fin 2 → ℝ) j /
        (![pi, 2 * pi] : Fin 2 → ℝ) j) = 1 / k
      rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Real.log_mul (div_pos (by norm_num) (by linarith [hpi_mem.1])).ne'
        (div_pos (by norm_num) (by linarith [hpi_mem.1])).ne',
        show ((3 / 10) / pi) * ((7 / 10) / (2 * pi)) = (21 / 200) / pi ^ 2 by ring,
        Real.sq_sqrt (by positivity), neg_div, Real.exp_neg,
        show (21 / 200 : ℝ) / ((21 / 200) * (Real.exp (1 / k))⁻¹) = Real.exp (1 / k) by
          field_simp [(Real.exp_pos _).ne'], Real.log_exp])
  refine ⟨hpi, ?_⟩
  rw [hrho]; change k * ∑ j : Fin 2, ∫ x in (![pi, 2 * pi] : Fin 2 → ℝ) j..
    (![3 / 10, 7 / 10] : Fin 2 → ℝ) j, ccdf empExDist x = _
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [intervalIntegral_eq_of_eqOn_Ioo 1 hpi_mem.2.le (fun x hx ↦ by simp [ccdf_empExDist, hx.2]),
    empEx_int_ccdf_high (by linarith [hpi_mem.1]) (by linarith [hpi_mem.2])]; ring

private lemma piStar_and_minFragilityAdjRev_empExDist {k : ℝ} (hk : 0 < k) :
    (piStar empExDist k =
      if k < 1 / Real.log (14 / 3) then (7 / 10) * Real.exp (-1 / k)
      else if k < 1 / Real.log (7 / 6) then Real.sqrt ((21 / 200) * Real.exp (-1 / k))
      else (7 / 20) * Real.exp (-1 / k)) ∧
    (minFragilityAdjRev empExDist k =
      if k < 1 / Real.log (14 / 3) then k * (1 / 2 - (7 / 10) * Real.exp (-1 / k))
      else if k < 1 / Real.log (7 / 6) then
        k * (13 / 20 - 2 * Real.sqrt ((21 / 200) * Real.exp (-1 / k)))
      else (7 / 20) * k * (1 - Real.exp (-1 / k))) := by
  have hunit := isUnitDist_mean_maxPostedRevenue_empExDist.1
  split_ifs with h1 h2
  · exact empEx_low hk h1
  · push Not at h1
    rcases eq_or_lt_of_le h1 with rfl | h1_lt
    · set k₀ := 1 / Real.log (14 / 3)
      have hk₀ : 0 < k₀ := one_div_pos.mpr (Real.log_pos (by norm_num))
      have hk₀1 : k₀ < 1 / Real.log (7 / 6) :=
        one_div_lt_one_div_of_lt (Real.log_pos (by norm_num))
          (Real.log_lt_log (by norm_num) (by norm_num))
      have hexp : Real.exp (-1 / k₀) = 3 / 14 := by
        dsimp [k₀]; rw [neg_div, one_div_one_div, Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have hsq : Real.sqrt ((21 / 200) * Real.exp (-1 / k₀)) = 3 / 20 := by
        rw [hexp, show (21 / 200 : ℝ) * (3 / 14) = (3 / 20) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      refine ⟨?_, ?_⟩
      · rw [hsq]; refine eq_of_monotone_squeeze hk₀ hk₀1 (monotoneOn_piStar hunit)
          (fun t ht ↦ (empEx_low ht.1 ht.2).1) (fun t ht ↦ (empEx_mid ht.1 ht.2).1) ?_ ?_
        · convert (by fun_prop (disch := exact hk₀.ne') :
              ContinuousAt (fun t : ℝ ↦ (7 / 10) * Real.exp (-1 / t)) k₀).tendsto.mono_left
            nhdsWithin_le_nhds using 2; rw [hexp]; ring
        · convert (by fun_prop (disch := exact hk₀.ne') :
              ContinuousAt (fun t : ℝ ↦ Real.sqrt ((21 / 200) * Real.exp (-1 / t))) k₀).tendsto
            |>.mono_left nhdsWithin_le_nhds using 2; exact hsq.symm
      · rw [hsq]; refine eq_of_monotone_squeeze hk₀ hk₀1
          ((monotoneOn_minFragilityAdjRev hunit).mono Ioi_subset_Ici_self)
          (fun t ht ↦ (empEx_low ht.1 ht.2).2) (fun t ht ↦ (empEx_mid ht.1 ht.2).2) ?_ ?_
        · convert (by fun_prop (disch := exact hk₀.ne') :
              ContinuousAt (fun t : ℝ ↦ t * (1 / 2 - (7 / 10) * Real.exp (-1 / t))) k₀).tendsto
            |>.mono_left nhdsWithin_le_nhds using 2; rw [hexp]; ring
        · convert (by fun_prop (disch := exact hk₀.ne') : ContinuousAt
              (fun t : ℝ ↦ t * (13 / 20 - 2 * Real.sqrt ((21 / 200) * Real.exp (-1 / t))))
              k₀).tendsto.mono_left nhdsWithin_le_nhds using 2; rw [hsq]
    · exact empEx_mid h1_lt h2
  · push Not at h2
    have hexp_ge : 6 / 7 ≤ Real.exp (-1 / k) := not_lt.mp fun h ↦ h2.not_gt <|
      (exp_neg_inv_lt_iff hk (by norm_num : (1 : ℝ) < 7 / 6)).mp (by simpa using h)
    have hexp_lt : Real.exp (-1 / k) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [one_div_pos.mpr hk])
    set pi := (7 / 20 : ℝ) * Real.exp (-1 / k)
    have hpi_mem : pi ∈ Ico (3 / 10 : ℝ) (7 / 20) :=
      ⟨by dsimp [pi]; linarith, by dsimp [pi]; linarith⟩
    obtain ⟨hpi, hrho⟩ := empEx_of_D hk (by linarith [hpi_mem.1]) hpi_mem.2.le
      (empExDisjointIsoIntervals_high hpi_mem) (by
        change ∑ _ : Fin 1, Real.log ((7 / 10) / (2 * ((7 / 20) * Real.exp (-1 / k)))) = 1 / k
        rw [Fin.sum_univ_one, show (7 / 10 : ℝ) / (2 * ((7 / 20) * Real.exp (-1 / k))) =
          Real.exp (1 / k) by rw [neg_div, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring,
          Real.log_exp])
    refine ⟨hpi, ?_⟩
    rw [hrho]; change k * ∑ _ : Fin 1, ∫ x in (2 * pi)..(7 / 10 : ℝ), ccdf empExDist x = _
    rw [Fin.sum_univ_one, empEx_int_ccdf_high (by linarith [hpi_mem.1]) (by linarith [hpi_mem.2])]
    dsimp [pi]; ring

/-- **Example 2 (`exap-empirical-RS-opt`) — Closed-form $\pi^*(k)$ for `empExDist`**. -/
theorem piStar_empExDist {k : ℝ} (hk : 0 < k) :
    piStar empExDist k =
      if k < 1 / Real.log (14 / 3) then (7 / 10) * Real.exp (-1 / k)
      else if k < 1 / Real.log (7 / 6) then Real.sqrt ((21 / 200) * Real.exp (-1 / k))
      else (7 / 20) * Real.exp (-1 / k) :=
  (piStar_and_minFragilityAdjRev_empExDist hk).1

/-- **Example 2 (`exap-empirical-RS-opt`) — Repaired closed-form $\rho^*(k)$ for `empExDist`**
(repairing the printed first branch `k * (0.65 - 1.4 * exp (-1 / k))` to
`k * (0.5 - 0.7 * exp (-1 / k))`). -/
theorem minFragilityAdjRev_empExDist {k : ℝ} (hk : 0 < k) :
    minFragilityAdjRev empExDist k =
      if k < 1 / Real.log (14 / 3) then k * (1 / 2 - (7 / 10) * Real.exp (-1 / k))
      else if k < 1 / Real.log (7 / 6) then
        k * (13 / 20 - 2 * Real.sqrt ((21 / 200) * Real.exp (-1 / k)))
      else (7 / 20) * k * (1 - Real.exp (-1 / k)) :=
  (piStar_and_minFragilityAdjRev_empExDist hk).2

/-- **Example 2 (`exap-empirical-RS-opt`)**: as `k → ∞`,
`minFragilityAdjRev empExDist k → 7 / 20`. -/
theorem tendsto_minFragilityAdjRev_empExDist_atTop :
    Tendsto (minFragilityAdjRev empExDist) atTop (𝓝 (7 / 20 : ℝ)) := by
  simpa [isUnitDist_mean_maxPostedRevenue_empExDist.2.2] using
    tendsto_minFragilityAdjRev_atTop isUnitDist_mean_maxPostedRevenue_empExDist.1

/-- **Erratum disproof for Example 2 (`exap-empirical-RS-opt`, L619)**:
the printed first branch $\rho^*(k) = k(0.65 - 1.4 e^{-1/k})$ strictly exceeds the true value
$k(0.5 - 0.7 e^{-1/k})$ at every `k ∈ (0, 1 / log (14 / 3))` (in particular at `k = 1 / 2`). -/
theorem empExDist_first_branch_erratum :
    (∀ k ∈ Ioo (0 : ℝ) (1 / Real.log (14 / 3)),
      minFragilityAdjRev empExDist k ≠ k * (13 / 20 - (7 / 5) * Real.exp (-1 / k))) ∧
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) (1 / Real.log (14 / 3)) ∧
    minFragilityAdjRev empExDist (1 / 2) ≠
      (1 / 2) * (13 / 20 - (7 / 5) * Real.exp (-1 / (1 / 2))) := by
  have hall : ∀ k ∈ Ioo (0 : ℝ) (1 / Real.log (14 / 3)),
      minFragilityAdjRev empExDist k ≠ k * (13 / 20 - (7 / 5) * Real.exp (-1 / k)) := fun k hk ↦ by
    rw [minFragilityAdjRev_empExDist hk.1]; simp only [hk.2, ↓reduceIte]
    have hexp : Real.exp (-1 / k) < 3 / 14 := by
      simpa using (exp_neg_inv_lt_iff hk.1 (by norm_num : (1 : ℝ) < 14 / 3)).mpr hk.2
    intro heq; linarith [mul_left_cancel₀ hk.1.ne' heq]
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) (1 / Real.log (14 / 3)) :=
    ⟨by norm_num, (lt_div_iff₀ (Real.log_pos (by norm_num))).mpr <| by
      have : Real.log (14 / 3) < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_gt_d9]
      linarith⟩
  exact ⟨hall, hhalf, hall (1 / 2) hhalf⟩

/-! ### 4. Proposition 7: Moments of optimal RS randomized prices (`prop-statistics-optRS`) -/

private lemma integral_optimalPriceMeasure_uniformUnitDist {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    let pi := piStar uniformUnitDist k
    let u := (1 - Real.sqrt (1 - 4 * pi)) / 2
    let w := (1 + Real.sqrt (1 - 4 * pi)) / 2
    ∫ p, f p ∂optimalPriceMeasure uniformUnitDist k = k * ∫ x in u..w, f x / x := by
  classical
  set pi := piStar uniformUnitDist k
  have hpi_mem : pi ∈ Ioo (0 : ℝ) (1 / 4) := by
    dsimp [pi]; rw [piStar_uniformUnitDist hk]; exact (unif_param_props hk).2.2.1
  let D := unifIntervals hpi_mem
  set u := (1 - Real.sqrt (1 - 4 * pi)) / 2; set w := (1 + Real.sqrt (1 - 4 * pi)) / 2
  have hu_pos : 0 < u := D.u_pos ⟨0, Nat.zero_lt_one⟩
  have huw : u < w := D.u_lt_w ⟨0, Nat.zero_lt_one⟩
  have hw_le : w ≤ 1 := D.w_le_one ⟨0, Nat.zero_lt_one⟩
  have hsub : Ioo u w ⊆ Ioc (0 : ℝ) 1 := fun _ hx ↦ ⟨hu_pos.trans hx.1, hx.2.le.trans hw_le⟩
  have hsub_oo : Ioo u w ⊆ isoRevStrictSet uniformUnitDist pi := fun x hx ↦
    ⟨⟨hu_pos.trans hx.1, hx.2.trans_le hw_le⟩, D.strict_on_Ioo ⟨0, Nat.zero_lt_one⟩ x hx⟩
  have hsub_cc : isoRevWeakSet uniformUnitDist pi ⊆ Icc u w := fun x hx ↦ by
    by_contra hnot; exact hx.2.not_gt (D.le_outside x hx.1 fun j ↦ by
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj; exact hnot)
  have hae_of : ∀ {S : Set ℝ}, Ioo u w ⊆ S → S ⊆ Icc u w → S =ᵐ[volume] Ioo u w := fun h1 h2 ↦
    MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (t := Icc u w \ Ioo u w) (fun _ hx ↦ ⟨h2 hx.1, hx.2⟩)
        (MeasureTheory.ae_eq_set.mp Ioo_ae_eq_Icc.symm).1,
       measure_mono_null (Set.sdiff_eq_empty.mpr h1).le (by simp)⟩
  have hae_s := hae_of hsub_oo ((isoRevStrictSet_subset_weak _ _).trans hsub_cc)
  have hae_w := hae_of (hsub_oo.trans (isoRevStrictSet_subset_weak _ _)) hsub_cc
  rw [optimalPriceMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
      (measurable_optimalPriceDensity uniformUnitDist pi k).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f]
  have h1 : ∫ x in Ioc (0 : ℝ) 1,
      (ENNReal.ofReal (optimalPriceDensity uniformUnitDist pi k x)).toReal • f x =
      ∫ x in Ioc (0 : ℝ) 1, (Ioo u w).indicator (fun y ↦ k * (f y / y)) x := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.ae_eq_set.mp (hae_w.trans hae_s.symm)).1,
      indicator_ae_eq_of_ae_eq_set (f := fun y ↦ k * (f y / y)) hae_s] with x hx_not hx_ind
    rw [ENNReal.toReal_ofReal (optimalPriceDensity_nonneg uniformUnitDist hk.le x), smul_eq_mul,
      ← hx_ind]
    by_cases h1 : x ∈ isoRevStrictSet uniformUnitDist pi
    · rw [optimalPriceDensity_of_mem_strict h1, Set.indicator_of_mem h1]; ring
    · rw [optimalPriceDensity_of_notMem_weak (fun hw ↦ hx_not ⟨hw, h1⟩),
        Set.indicator_of_notMem h1, zero_mul]
  rw [h1, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le huw.le,
    intervalIntegral.integral_const_mul]

private lemma integral_laurent2 {u w : ℝ} (hu : 0 < u) (huw : u < w) (a b c d : ℝ) :
    ∫ x in u..w, (a * x ^ 2 + b * x + c + d * x⁻¹) =
      a * ((w ^ 3 - u ^ 3) / 3) + b * ((w ^ 2 - u ^ 2) / 2) +
        c * (w - u) + d * Real.log (w / u) := by
  have h0 : ∀ x ∈ uIcc u w, x ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le huw.le] at hx; exact (hu.trans_le hx.1).ne'
  let F : ℝ → ℝ := fun x ↦ a * (x ^ 3 / 3) + b * (x ^ 2 / 2) + c * x + d * Real.log x
  have hd : ∀ x ∈ uIcc u w, HasDerivAt F (a * x ^ 2 + b * x + c + d * x⁻¹) x := fun x hx ↦ by
    have h := ((((((hasDerivAt_id' x).pow 3).div_const 3).const_mul a).add
      ((((hasDerivAt_id' x).pow 2).div_const 2).const_mul b)).add
      ((hasDerivAt_id' x).const_mul c)).add ((Real.hasDerivAt_log (h0 x hx)).const_mul d)
    exact h.congr_deriv (by ring)
  have hc : ContinuousOn (fun x ↦ a * x ^ 2 + b * x + c + d * x⁻¹) (uIcc u w) :=
    ContinuousOn.add (by fun_prop) (continuousOn_const.mul (continuousOn_id.inv₀ h0))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  dsimp only [F]; rw [Real.log_div (hu.trans huw).ne' hu.ne']; ring

/-- **Proposition 7 (`prop-statistics-optRS`) — Statistical properties of optimal RS randomized
prices under `uniformUnitDist`**:
mean `2 * τ`, variance `τ * (1 - 4 * τ)`, and skewness
`(1 / √(τ * (1 - 4 * τ) ^ 3)) * (2 * τ ^ 2 / (3 * k ^ 2) + 1 / 2 - 6 * τ + 16 * τ ^ 2)`. -/
theorem prop_statistics_optRS {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 4)) :
    let k := rsOptimalFragility uniformUnitDist τ
    let Q := optimalPriceMeasure uniformUnitDist k
    (∫ p, p ∂Q) = 2 * τ ∧
    (∫ p, (p - 2 * τ) ^ 2 ∂Q) = τ * (1 - 4 * τ) ∧
    (∫ p, ((p - 2 * τ) / Real.sqrt (τ * (1 - 4 * τ))) ^ 3 ∂Q) =
      (1 / Real.sqrt (τ * (1 - 4 * τ) ^ 3)) *
        (2 * τ ^ 2 / (3 * k ^ 2) + 1 / 2 - 6 * τ + 16 * τ ^ 2) := by
  obtain ⟨hk_pos, hpi_mem, huw_sum, huw_diff, huw_prod, hlog⟩ := uniformRS_endpoints_identities hτ
  set k := rsOptimalFragility uniformUnitDist τ; set pi := piStar uniformUnitDist k
  set u := (1 - Real.sqrt (1 - 4 * pi)) / 2; set w := (1 + Real.sqrt (1 - 4 * pi)) / 2
  have hu_pos : 0 < u := (unifIntervals hpi_mem).u_pos ⟨0, Nat.zero_lt_one⟩
  have huw : u < w := (unifIntervals hpi_mem).u_lt_w ⟨0, Nat.zero_lt_one⟩
  have h0_not : ∀ x ∈ uIcc u w, x ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le huw.le] at hx; exact (hu_pos.trans_le hx.1).ne'
  have hlog_k : k * Real.log (w / u) = 1 := by rw [hlog, mul_one_div_cancel hk_pos.ne']
  have hkwu : k * (w - u) = 2 * τ := by rw [huw_diff, mul_div_cancel₀ _ hk_pos.ne']
  have hsq_diff : w ^ 2 - u ^ 2 = w - u := by nlinarith [huw_sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_optimalPriceMeasure_uniformUnitDist hk_pos (fun p ↦ p),
      intervalIntegral.integral_congr (fun x hx ↦ div_self (h0_not x hx)),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, hkwu]
  · rw [integral_optimalPriceMeasure_uniformUnitDist hk_pos (fun p ↦ (p - 2 * τ) ^ 2),
      intervalIntegral.integral_congr (fun x hx ↦ by field_simp [h0_not x hx]; ring :
        EqOn _ (fun x ↦ 0 * x ^ 2 + 1 * x + (-4 * τ) + (4 * τ ^ 2) * x⁻¹) (uIcc u w)),
      integral_laurent2 hu_pos huw, hsq_diff]
    linear_combination (1 / 2 - 4 * τ) * hkwu + (4 * τ ^ 2) * hlog_k
  · set σ := Real.sqrt (τ * (1 - 4 * τ))
    have h1m4 : 0 < 1 - 4 * τ := by linarith [hτ.2]
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hτ.1 h1m4)
    rw [integral_optimalPriceMeasure_uniformUnitDist hk_pos (fun p ↦ ((p - 2 * τ) / σ) ^ 3),
      intervalIntegral.integral_congr (fun x hx ↦ by field_simp [h0_not x hx, hσ_pos.ne']; ring :
        EqOn _ (fun x ↦ (1 / σ ^ 3) * (1 * x ^ 2 + (-6 * τ) * x + 12 * τ ^ 2 + (-8 * τ ^ 3) * x⁻¹))
          (uIcc u w)),
      intervalIntegral.integral_const_mul, integral_laurent2 hu_pos huw,
      mul_left_comm k (1 / σ ^ 3)]
    have hcube : w ^ 3 - u ^ 3 = (w - u) * (3 / 4 + (τ / k) ^ 2) := by
      rw [show w ^ 3 - u ^ 3 = (w - u) * ((u + w) ^ 2 - u * w) by ring, huw_sum, huw_prod]; ring
    have hnum : k * (1 * ((w ^ 3 - u ^ 3) / 3) + -6 * τ * ((w ^ 2 - u ^ 2) / 2) +
        12 * τ ^ 2 * (w - u) + -8 * τ ^ 3 * Real.log (w / u)) =
        τ * (2 * τ ^ 2 / (3 * k ^ 2) + 1 / 2 - 6 * τ + 16 * τ ^ 2) := by
      rw [hcube, hsq_diff]
      calc _ = (k * (w - u)) * ((3 / 4 + (τ / k) ^ 2) / 3 - 3 * τ + 12 * τ ^ 2) -
              8 * τ ^ 3 * (k * Real.log (w / u)) := by ring
        _ = _ := by rw [hkwu, hlog_k]; field_simp [hk_pos.ne']; ring
    have hσ3 : σ ^ 3 = τ * Real.sqrt (τ * (1 - 4 * τ) ^ 3) := by
      rw [show τ * (1 - 4 * τ) ^ 3 = (1 - 4 * τ) ^ 2 * (τ * (1 - 4 * τ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1m4.le,
        show σ ^ 3 = σ ^ 2 * σ by ring, Real.sq_sqrt (mul_pos hτ.1 h1m4).le]; ring
    rw [hnum, hσ3]; field_simp [hτ.1.ne', (Real.sqrt_pos.mpr (mul_pos hτ.1 (pow_pos h1m4 3))).ne']

/-! ### 5. Proposition 9: Comparison of RS and RO price means (`Prop_ComparisonStatistics`) -/

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
  ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)

private lemma neg_of_zero_of_hasDerivAt_neg (f f' : ℝ → ℝ) (h0 : f 0 = 0)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t ∧ f' t < 0) :
    ∀ t > (0 : ℝ), f t < 0 := fun t ht ↦ by
  simpa [h0] using strictAntiOn_of_deriv_neg (convex_Ici 0) hc (fun s hs ↦ by
    rw [interior_Ici] at hs; rw [(hd s hs).1.deriv]; exact (hd s hs).2)
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht

private lemma strictAntiOn_tanh_div_id :
    StrictAntiOn (fun y : ℝ ↦ (Real.exp y - 1) / (y * (Real.exp y + 1))) (Ioi (0 : ℝ)) := by
  have hsinh : ∀ y > (0 : ℝ), 2 * y - (Real.exp y - Real.exp (-y)) < 0 :=
    neg_of_zero_of_hasDerivAt_neg _ (fun t ↦ 2 - (Real.exp t + Real.exp (-t))) (by norm_num)
      (by fun_prop) fun t ht ↦ by
        refine ⟨(((hasDerivAt_id' t).const_mul 2).sub
          ((Real.hasDerivAt_exp t).sub (hasDerivAt_exp_neg t))).congr_deriv (by ring), ?_⟩
        rw [show 2 - (Real.exp t + Real.exp (-t)) = -(Real.exp t - 1) ^ 2 * Real.exp (-t) by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring]
        exact mul_neg_of_neg_of_pos
          (neg_lt_zero.mpr (sq_pos_of_pos (by linarith [Real.one_lt_exp_iff.mpr ht])))
          (Real.exp_pos _)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
      mul_ne_zero (ne_of_gt hy) (by linarith [Real.exp_pos y])) fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp t - 1) / (t * (Real.exp t + 1)))
      ((Real.exp y * (y * (Real.exp y + 1)) -
          (Real.exp y - 1) * (1 * (Real.exp y + 1) + y * Real.exp y)) /
        (y * (Real.exp y + 1)) ^ 2) y :=
    ((Real.hasDerivAt_exp y).sub_const 1).div
      ((hasDerivAt_id' y).mul ((Real.hasDerivAt_exp y).add_const 1))
      (mul_ne_zero hy.ne' (by linarith [Real.exp_pos y]))
  rw [hd.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (mul_pos hy (by linarith [Real.exp_pos y])))
  rw [show Real.exp y * (y * (Real.exp y + 1)) -
      (Real.exp y - 1) * (1 * (Real.exp y + 1) + y * Real.exp y) =
      Real.exp y * (2 * y - (Real.exp y - Real.exp (-y))) by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos y).ne']; ring]
  exact mul_neg_of_pos_of_neg (Real.exp_pos y) (hsinh y hy)

private lemma prop9_aux_neg {y : ℝ} (hy : 0 < y) :
    2 * Real.exp y * (1 - y) + (y ^ 3 + y ^ 2 - 4) +
      Real.exp (-y) * (y ^ 2 + 2 * y + 2) < 0 := by
  have hK2 : ∀ t > (0 : ℝ), -2 * Real.exp t + (2 - t) * Real.exp (-t) < 0 :=
    neg_of_zero_of_hasDerivAt_neg _ (fun t ↦ -2 * Real.exp t + (t - 3) * Real.exp (-t))
      (by norm_num) (by fun_prop) fun t ht ↦ by
        refine ⟨(((Real.hasDerivAt_exp t).const_mul (-2)).add
          (((hasDerivAt_id' t).const_sub 2).mul (hasDerivAt_exp_neg t))).congr_deriv (by ring), ?_⟩
        rw [show -2 * Real.exp t + (t - 3) * Real.exp (-t) =
            Real.exp (-t) * (-2 * Real.exp (2 * t) + (t - 3)) by
          rw [show (2 * t : ℝ) = t + t by ring, Real.exp_add, Real.exp_neg]
          field_simp [(Real.exp_pos t).ne']]
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [Real.add_one_le_exp (2 * t)])
  have hK1 : ∀ t > (0 : ℝ), -2 * Real.exp t + 3 + (t - 1) * Real.exp (-t) < 0 :=
    neg_of_zero_of_hasDerivAt_neg _ (fun t ↦ -2 * Real.exp t + (2 - t) * Real.exp (-t))
      (by norm_num) (by fun_prop) fun t ht ↦
        ⟨((((Real.hasDerivAt_exp t).const_mul (-2)).add_const 3).add
          (((hasDerivAt_id' t).sub_const 1).mul (hasDerivAt_exp_neg t))).congr_deriv (by ring),
          hK2 t ht⟩
  have hK : ∀ t > (0 : ℝ), -2 * Real.exp t + 3 * t + 2 - t * Real.exp (-t) < 0 :=
    neg_of_zero_of_hasDerivAt_neg _ (fun t ↦ -2 * Real.exp t + 3 + (t - 1) * Real.exp (-t))
      (by norm_num) (by fun_prop) fun t ht ↦
        ⟨(((((Real.hasDerivAt_exp t).const_mul (-2)).add ((hasDerivAt_id' t).const_mul 3)).add_const
          2).sub ((hasDerivAt_id' t).mul (hasDerivAt_exp_neg t))).congr_deriv (by ring), hK1 t ht⟩
  exact neg_of_zero_of_hasDerivAt_neg
    (fun t ↦ 2 * Real.exp t * (1 - t) + (t ^ 3 + t ^ 2 - 4) + Real.exp (-t) * (t ^ 2 + 2 * t + 2))
    (fun t ↦ t * (-2 * Real.exp t + 3 * t + 2 - t * Real.exp (-t)))
    (by norm_num) (by fun_prop) (fun t ht ↦ by
      have d := hasDerivAt_id' t; have e := Real.hasDerivAt_exp t; have en := hasDerivAt_exp_neg t
      exact ⟨((((e.const_mul 2).mul (d.const_sub 1)).add (((d.pow 3).add (d.pow 2)).sub_const 4))
        |>.add (en.mul (((d.pow 2).add (d.const_mul 2)).add_const 2))).congr_deriv
        (by dsimp only [Pi.add_apply, Pi.pow_apply]; ring), mul_neg_of_pos_of_neg ht (hK t ht)⟩)
    y hy

private lemma two_mul_sub_one_lt_add_one_mul_log {y : ℝ} (hy : 0 < y) :
    2 * (Real.exp y - 1) < y * (Real.exp y + 1) := by
  have hq1 : ∀ t > (0 : ℝ), -1 - (t - 1) * Real.exp t < 0 :=
    neg_of_zero_of_hasDerivAt_neg _ (fun t ↦ -(t * Real.exp t)) (by norm_num) (by fun_prop)
      fun t ht ↦ ⟨((((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).const_sub
        (-1)).congr_deriv (by ring), neg_lt_zero.mpr (mul_pos ht (Real.exp_pos t))⟩
  linarith [neg_of_zero_of_hasDerivAt_neg (fun t ↦ 2 * (Real.exp t - 1) - t * (Real.exp t + 1))
    (fun t ↦ -1 - (t - 1) * Real.exp t) (by norm_num) (by fun_prop) (fun t ht ↦
      ⟨((((Real.hasDerivAt_exp t).sub_const 1).const_mul 2).sub
        ((hasDerivAt_id' t).mul ((Real.hasDerivAt_exp t).add_const 1))).congr_deriv (by ring),
        hq1 t ht⟩) y hy]

/-- **Proposition 9 (`Prop_ComparisonStatistics`) — Comparison of randomized and posted prices
under `uniformUnitDist`**:
for `0 < r < 1 / 2`, with `τ = roOptimalRev uniformUnitDist r`,
`kRS = rsOptimalFragility uniformUnitDist τ`, `Q_RS = optimalPriceMeasure uniformUnitDist kRS`,
and `Q_RO = optimalPriceMeasure uniformUnitDist (roOptimalAlpha uniformUnitDist r)`:
$\mathbb{E}_{Q_{RS}}[\tilde{p}] = 2\tau < \mathbb{E}_{Q_{RO}}[\tilde{p}]$ and
$p_{RO}^{PP} = \frac{1 - \sqrt{2r}}{2} < \mathbb{E}_{Q_{RO}}[\tilde{p}]$. -/
theorem prop_comparisonStatistics {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    let τ := roOptimalRev uniformUnitDist r
    let kRS := rsOptimalFragility uniformUnitDist τ
    let Q_RS := optimalPriceMeasure uniformUnitDist kRS
    let Q_RO := optimalPriceMeasure uniformUnitDist (roOptimalAlpha uniformUnitDist r)
    (∫ p, p ∂Q_RS) = 2 * τ ∧
    (∫ p, p ∂Q_RS) < (∫ p, p ∂Q_RO) ∧
    (1 - Real.sqrt (2 * r)) / 2 < (∫ p, p ∂Q_RO) := by
  have hrmu : r < distMean uniformUnitDist := by rw [distMean_uniformUnitDist]; exact hr1
  obtain ⟨hτ_mem, hr_eq, _, hα_eq⟩ := roOptimalRev_uniformUnitDist hr0 hr1
  set τ := roOptimalRev uniformUnitDist r; set α := roOptimalAlpha uniformUnitDist r
  set kRS := rsOptimalFragility uniformUnitDist τ
  have hα_pos : 0 < α := roOptimalAlpha_pos isUnitDist_uniformUnitDist hr0 hrmu
  have hpi_α : piStar uniformUnitDist α = τ := by
    change piStar uniformUnitDist α = roOptimalRev uniformUnitDist r
    rw [(roOptimalRev_eq_roMaxPostedRev isUnitDist_uniformUnitDist hr0 hrmu).2.2.1]
    exact piStar_roOptimalAlpha_eq isUnitDist_uniformUnitDist hr0 hrmu
  obtain ⟨hkRS_pos, _, _, _, _, _⟩ := uniformRS_endpoints_identities hτ_mem
  have hmean_RS : (∫ p, p ∂optimalPriceMeasure uniformUnitDist kRS) = 2 * τ :=
    (prop_statistics_optRS hτ_mem).1
  set sRO := Real.sqrt (1 - 4 * τ); set yRO := Real.log ((1 + sRO) / (1 - sRO))
  have hsRO0 : 0 < sRO := Real.sqrt_pos.mpr (by linarith [hτ_mem.2])
  have hsRO1 : sRO < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith [hτ_mem.1]
  have hyRO0 : 0 < yRO := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hE0 : Real.exp yRO + 1 ≠ 0 := by linarith [Real.exp_pos yRO]
  have hsRO_exp : sRO = (Real.exp yRO - 1) / (Real.exp yRO + 1) := by
    rw [show Real.exp yRO = (1 + sRO) / (1 - sRO) from
      Real.exp_log (div_pos (by linarith) (by linarith))]
    field_simp [show 1 - sRO ≠ 0 by linarith]; ring
  have hE_RO_y : (∫ p, p ∂optimalPriceMeasure uniformUnitDist α) =
      (Real.exp yRO - 1) / (yRO * (Real.exp yRO + 1)) := by
    have hmean_RO : (∫ p, p ∂optimalPriceMeasure uniformUnitDist α) = α * sRO := by
      rw [integral_optimalPriceMeasure_uniformUnitDist hα_pos (fun p ↦ p), hpi_α]
      change α * ∫ x in (1 - sRO) / 2..(1 + sRO) / 2, x / x = α * sRO
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx; exact div_self (by linarith [hx.1]),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    rw [hmean_RO, show α = 1 / yRO by rw [hα_eq, ← Real.log_div (by linarith) (by linarith)],
      hsRO_exp]; field_simp [hyRO0.ne', hE0]
  refine ⟨hmean_RS, ?_, ?_⟩
  · have hpi_lt := piStar_rsOptimalFragility_lt_roOptimalRev isUnitDist_uniformUnitDist hr0 hrmu
    set yRS := 1 / kRS
    have hyRS0 : 0 < yRS := one_div_pos.mpr hkRS_pos
    have hE_RS_y : (∫ p, p ∂optimalPriceMeasure uniformUnitDist kRS) =
        (Real.exp yRS - 1) / (yRS * (Real.exp yRS + 1)) := by
      have hrho := (minFragilityAdjRev_rsOptimalFragility isUnitDist_uniformUnitDist hτ_mem.1
        (by rw [maxPostedRevenue_uniformUnitDist]; exact hτ_mem.2)).2.1
      rw [minFragilityAdjRev_uniformUnitDist hkRS_pos] at hrho; rw [hmean_RS, ← hrho]; dsimp [yRS]
      field_simp [hkRS_pos.ne', show Real.exp (1 / kRS) + 1 ≠ 0 by
        linarith [Real.exp_pos (1 / kRS)]]; ring
    have hy_lt : yRO < yRS := by
      set sRS := (Real.exp yRS - 1) / (Real.exp yRS + 1)
      have hsRS0 : 0 < sRS := div_pos (by linarith [Real.one_lt_exp_iff.mpr hyRS0])
        (by linarith [Real.exp_pos yRS])
      have hs_lt : sRO < sRS := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 4 * τ by linarith [hτ_mem.2]),
          piStar_uniformUnitDist hkRS_pos, hpi_lt]
      rw [hsRO_exp, div_lt_div_iff₀ (by linarith [Real.exp_pos yRO])
        (by linarith [Real.exp_pos yRS])] at hs_lt
      exact Real.exp_lt_exp.mp (by linarith)
    rw [hE_RS_y, hE_RO_y]; exact strictAntiOn_tanh_div_id hyRO0 hyRS0 hy_lt
  · set ERO := ∫ p, p ∂optimalPriceMeasure uniformUnitDist α
    have hERO_lt : ERO < 1 / 2 := by
      rw [show ERO = (Real.exp yRO - 1) / (yRO * (Real.exp yRO + 1)) from hE_RO_y,
        div_lt_div_iff₀ (mul_pos hyRO0 (by linarith [Real.exp_pos yRO])) zero_lt_two]
      linarith [two_mul_sub_one_lt_add_one_mul_log hyRO0]
    have hτ_exp : τ = Real.exp yRO / (Real.exp yRO + 1) ^ 2 := by
      have hsq : sRO ^ 2 = 1 - 4 * τ := Real.sq_sqrt (by linarith [hτ_mem.2])
      rw [hsRO_exp] at hsq; field_simp [hE0] at hsq ⊢; linarith
    have hden_pos : 0 < yRO ^ 2 * (Real.exp yRO + 1) ^ 2 :=
      mul_pos (sq_pos_of_pos hyRO0) (sq_pos_of_pos (by linarith [Real.exp_pos yRO]))
    have hid : yRO ^ 2 * (Real.exp yRO + 1) ^ 2 * ((1 - 2 * ERO) ^ 2 - 2 * r) =
        2 * Real.exp yRO * (2 * Real.exp yRO * (1 - yRO) + (yRO ^ 3 + yRO ^ 2 - 4) +
          Real.exp (-yRO) * (yRO ^ 2 + 2 * yRO + 2)) := by
      rw [show ERO = (Real.exp yRO - 1) / (yRO * (Real.exp yRO + 1)) from hE_RO_y,
        hr_eq, hsRO_exp, hτ_exp, Real.exp_neg]
      field_simp [hyRO0.ne', (Real.exp_pos yRO).ne', hE0]; ring
    have hneg := mul_neg_of_pos_of_neg
      (mul_pos zero_lt_two (Real.exp_pos yRO)) (prop9_aux_neg hyRO0)
    have hsqrt_gt : 1 - 2 * ERO < Real.sqrt (2 * r) := by rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith

/-! ### 6. Examples 3 & 5: Low-valuation buyer comparison at `τ = 1 / 5` (`Exap_2`, `Exap_5`) -/

/-- Existence and uniqueness of the Wasserstein radius `r ∈ (0, 1 / 2)` for `uniformUnitDist`
achieving optimal RO revenue `roOptimalRev uniformUnitDist r = 1 / 5`. -/
theorem existsUnique_roOptimalRev_uniformUnitDist_one_fifth :
    ∃! r ∈ Ioo (0 : ℝ) (1 / 2), roOptimalRev uniformUnitDist r = 1 / 5 := by
  let r₀ := isoRevDist uniformUnitDist (1 / 5)
  have hmax : (1 / 5 : ℝ) < maxPostedRevenue uniformUnitDist := by
    rw [maxPostedRevenue_uniformUnitDist]; norm_num
  have hr₀_pos : 0 < r₀ :=
    isoRevDist_pos_of_lt_maxPostedRevenue isUnitDist_uniformUnitDist (by norm_num) hmax
  have hr₀_lt : r₀ < 1 / 2 := by
    rw [← distMean_uniformUnitDist, ← isoRevDist_zero isUnitDist_uniformUnitDist]
    exact strictAntiOn_isoRevDist isUnitDist_uniformUnitDist
      ⟨le_rfl, maxPostedRevenue_nonneg _⟩ ⟨by norm_num, hmax.le⟩ (by norm_num)
  have hrmu : r₀ < distMean uniformUnitDist := by rw [distMean_uniformUnitDist]; exact hr₀_lt
  refine ⟨r₀, ⟨⟨hr₀_pos, hr₀_lt⟩, ?_⟩, fun r ⟨⟨hr0, hr1⟩, hreq⟩ ↦ ?_⟩
  · rw [(roOptimalRev_eq_roMaxPostedRev isUnitDist_uniformUnitDist hr₀_pos hrmu).2.2.1]
    exact (eq_roMaxPostedRev_of_isoRevDist_eq isUnitDist_uniformUnitDist hr₀_pos.le hrmu
      ⟨by norm_num, hmax.le⟩ rfl).symm
  · have hrmu' : r < distMean uniformUnitDist := by rw [distMean_uniformUnitDist]; exact hr1
    have hd := isoRevDist_roMaxPostedRev_eq isUnitDist_uniformUnitDist hr0.le hrmu'.le
    rw [← (roOptimalRev_eq_roMaxPostedRev isUnitDist_uniformUnitDist hr0 hrmu').2.2.1, hreq] at hd
    exact hd.symm

/-- **Examples 3 & 5 (`Exap_2`, `Exap_5`) — Low-valuation buyer (`v = 1 / 4`) under uniform
distribution at target `τ = 1 / 5`**:
both the optimal RS-PP mechanism (price `2 / 5`, fragility `2`) and the optimal RO mechanism exclude
the `v = 1 / 4` buyer (zero winning probability, payment, and surplus), whereas the optimal RS
mechanism has fragility `kRS ∈ (1 / 2, 3 / 5)` and grants strictly positive winning probability
and buyer surplus at `v = 1 / 4`. -/
theorem exap_uniform_one_fifth_comparison {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (hro : roOptimalRev uniformUnitDist r = 1 / 5) :
    let kRS := rsOptimalFragility uniformUnitDist (1 / 5)
    let M_PP := postedPriceMech (2 / 5)
    let M_RO := roOptimalMech uniformUnitDist r
    let M_RS := optimalDirectMech uniformUnitDist kRS
    (rsPPOptimalFragility uniformUnitDist (1 / 5) = 2 ∧
      M_PP.q (1 / 4) = 0 ∧ M_PP.m (1 / 4) = 0 ∧ M_PP.buyerSurplus (1 / 4) = 0) ∧
    (1 / 4 < (1 - Real.sqrt (1 - 4 * (1 / 5))) / 2 ∧
      M_RO.q (1 / 4) = 0 ∧ M_RO.m (1 / 4) = 0 ∧ M_RO.buyerSurplus (1 / 4) = 0) ∧
    (1 / 2 < kRS ∧ kRS < 3 / 5 ∧
      0 < M_RS.q (1 / 4) ∧ 0 < M_RS.buyerSurplus (1 / 4)) := by
  have hτ_mem : (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) := by norm_num
  have hPP_part : rsPPOptimalFragility uniformUnitDist (1 / 5) = 2 ∧
      (postedPriceMech (2 / 5)).q (1 / 4) = 0 ∧ (postedPriceMech (2 / 5)).m (1 / 4) = 0 ∧
      (postedPriceMech (2 / 5)).buyerSurplus (1 / 4) = 0 :=
    ⟨by rw [rsPPOptimalFragility_uniformUnitDist hτ_mem]; norm_num,
      by simp [postedPriceMech_q]; norm_num, by simp [postedPriceMech_m]; norm_num,
      by rw [buyerSurplus_postedPriceMech]; norm_num⟩
  have hRO_part : 1 / 4 < (1 - Real.sqrt (1 - 4 * (1 / 5))) / 2 ∧
      (roOptimalMech uniformUnitDist r).q (1 / 4) = 0 ∧
      (roOptimalMech uniformUnitDist r).m (1 / 4) = 0 ∧
      (roOptimalMech uniformUnitDist r).buyerSurplus (1 / 4) = 0 := by
    have hu_gt : 1 / 4 < (1 - Real.sqrt (1 - 4 * (1 / 5))) / 2 := by
      linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : 1 - 4 * (1 / 5 : ℝ) < (1 / 2) ^ 2)]
    have hcl := (roOptimalMech_closed_form isUnitDist_uniformUnitDist hr0
      (by rw [distMean_uniformUnitDist]; exact hr1)
      (unifIntervals (hro.symm ▸ hτ_mem))).2.2.1 (1 / 4) (fun _ ↦ by
        change (1 / 4 : ℝ) ≤ (1 - Real.sqrt (1 - 4 * roOptimalRev uniformUnitDist r)) / 2
        rw [hro]; exact hu_gt.le)
    exact ⟨hu_gt, hcl.1, hcl.2, by rw [DirectMechanism.buyerSurplus_def, hcl.1, hcl.2]; ring⟩
  set kRS := rsOptimalFragility uniformUnitDist (1 / 5)
  obtain ⟨hkRS_pos, hpi_mem, huw_sum, huw_diff, _, _⟩ := uniformRS_endpoints_identities hτ_mem
  have hrho_kRS : minFragilityAdjRev uniformUnitDist kRS = 1 / 5 :=
    (minFragilityAdjRev_rsOptimalFragility isUnitDist_uniformUnitDist hτ_mem.1
      (by rw [maxPostedRevenue_uniformUnitDist]; exact hτ_mem.2)).2.1
  have hrho_half : minFragilityAdjRev uniformUnitDist (1 / 2) < 1 / 5 := by
    rw [minFragilityAdjRev_uniformUnitDist (by norm_num),
      div_lt_iff₀ (by linarith [Real.exp_pos (1 / (1 / 2 : ℝ))])]
    have : Real.exp (1 / (1 / 2 : ℝ)) < 9 := by
      rw [show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    linarith
  have hrho_35 : 1 / 5 < minFragilityAdjRev uniformUnitDist (3 / 5) := by
    rw [minFragilityAdjRev_uniformUnitDist (by norm_num),
      lt_div_iff₀ (by linarith [Real.exp_pos (1 / (3 / 5 : ℝ))])]
    have he5 : (125 : ℝ) < Real.exp 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (125 : ℝ) < (2.7 : ℝ) ^ 5).trans
        (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
    have : 5 < Real.exp (1 / (3 / 5 : ℝ)) := by
      have hcub : (5 : ℝ) ^ 3 < (Real.exp (1 / (3 / 5 : ℝ))) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (1 / (3 / 5 : ℝ)), sq_nonneg (Real.exp (1 / (3 / 5 : ℝ)) - 5)]
    linarith
  have hk_gt : 1 / 2 < kRS := not_le.mp fun hle ↦ by
    linarith [strictMonoOn_minFragilityAdjRev_uniformUnitDist.monotoneOn hkRS_pos (by norm_num) hle]
  have hk_lt : kRS < 3 / 5 := not_le.mp fun hge ↦ by
    linarith [strictMonoOn_minFragilityAdjRev_uniformUnitDist.monotoneOn (by norm_num) hkRS_pos hge]
  let D := unifIntervals hpi_mem
  set u := (1 - Real.sqrt (1 - 4 * piStar uniformUnitDist kRS)) / 2
  set w := (1 + Real.sqrt (1 - 4 * piStar uniformUnitDist kRS)) / 2
  have hu_pos : 0 < u := D.u_pos ⟨0, Nat.zero_lt_one⟩
  have hwu_gt : 2 / 3 < w - u := by rw [huw_diff, lt_div_iff₀ hkRS_pos]; linarith
  have hu_lt : u < 1 / 4 := by linarith
  have hcl := (thm_optimalRS_mechanism isUnitDist_uniformUnitDist hτ_mem.1
    (by rw [maxPostedRevenue_uniformUnitDist]; exact hτ_mem.2) D).2.2.1
    ⟨0, Nat.zero_lt_one⟩ (1 / 4) ⟨hu_lt.le, show (1 / 4 : ℝ) < w by linarith⟩
  have hflt : Finset.univ.filter (· < (⟨0, Nat.zero_lt_one⟩ : Fin D.J)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ Nat.not_lt_zero i.1
  have hq_eq : (optimalDirectMech uniformUnitDist kRS).q (1 / 4) =
      kRS * Real.log ((1 / 4) / u) := by
    have h1 := hcl.1; rw [hflt, Finset.sum_empty, zero_add] at h1; exact h1
  have hm_eq : (optimalDirectMech uniformUnitDist kRS).m (1 / 4) = kRS * (1 / 4 - u) := by
    have h2 := hcl.2; rw [hflt, Finset.sum_empty, zero_add] at h2; exact h2
  refine ⟨hPP_part, hRO_part, hk_gt, hk_lt,
    by rw [hq_eq]; exact mul_pos hkRS_pos (Real.log_pos ((one_lt_div hu_pos).mpr hu_lt)), ?_⟩
  rw [DirectMechanism.buyerSurplus_def, hq_eq, hm_eq,
    show (1 / 4 : ℝ) / u = (4 * u)⁻¹ by field_simp [hu_pos.ne'], Real.log_inv]
  nlinarith [Real.log_lt_sub_one_of_pos (show 0 < 4 * u by linarith) (by linarith)]

end Papers.arxiv_2605_17741
