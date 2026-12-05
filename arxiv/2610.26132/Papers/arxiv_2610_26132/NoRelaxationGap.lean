module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2610_26132.Defs
public import Papers.arxiv_2610_26132.PolynomialDensity
public import Papers.arxiv_2610_26132.SuperpositionCoords

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2610_26132.Integrability
import Papers.arxiv_2610_26132.Superposition

/-!
# Equivalence of Peak Problems and Absence of Relaxation Gap

This module proves the exact equivalence between the raw peak estimation value `p̄*`
(`rawPeakValue`) and the bounded peak value `p*` (`boundedPeakValue`, `eq:weight_exponent`),
establishes that every stopped compactified trajectory (`StoppedCompactifiedTrajectory`) has
terminal objective bounded by `p*`, and proves Theorem 1 (`thm:no_relaxation_gap`): `p_c^* = p*`
both in the general tail-growth regime and unconditionally for `deg f ≤ 2` (`C = T`).

## Main declarations

- `Papers.«arxiv-2610.26132».rawPeakValue_eq_of_boundedPeakValue_lt_one`
- `Papers.«arxiv-2610.26132».rawPeakValue_eq_top_iff_boundedPeakValue_eq_one`
- `Papers.«arxiv-2610.26132».stoppedTrajectory_terminal_pow_le_boundedPeakValue`
- `Papers.«arxiv-2610.26132».no_relaxation_gap`
- `Papers.«arxiv-2610.26132».no_relaxation_gap_of_deg_le_two`

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 2
`\label{eq:weight_exponent}` and Section 4 `\label{thm:no_relaxation_gap}`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Equivalence of Raw and Bounded Peak Estimation Problems (`eq:weight_exponent`) -/

private noncomputable def invBoundedCost (q : ℕ) (y : ℝ) : ℝ :=
  (y / (1 - y)) ^ ((1 : ℝ) / q)

private lemma invBoundedCost_boundedCost {q : ℕ} (hq : Even q) (hq0 : 0 < q) (x : ℝ) :
    invBoundedCost q (boundedCost q x) = |x| := by
  dsimp [invBoundedCost]
  rw [← boundedCost_abs hq x, boundedCost_def]
  have hden : 0 < 1 + |x| ^ q := by linarith [abs_nonneg x, pow_nonneg (abs_nonneg x) q]
  have hquot : (|x| ^ q / (1 + |x| ^ q)) / (1 - |x| ^ q / (1 + |x| ^ q)) = |x| ^ q := by
    field_simp [hden.ne']
    ring
  rw [hquot, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hq0.ne'), Real.rpow_one]

private lemma invBoundedCost_mono {q : ℕ} {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (h12 : y₁ ≤ y₂)
    (hy₂ : y₂ < 1) : invBoundedCost q y₁ ≤ invBoundedCost q y₂ := by
  dsimp [invBoundedCost]
  refine Real.rpow_le_rpow (div_nonneg hy₁ (by linarith)) ?_ (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Equation (5) (`eq:weight_exponent`, finite peak case)**: when `p* < 1`, the raw peak value
`p̄*` equals `(p* / (1 - p*)) ^ (1 / q)`. -/
theorem rawPeakValue_eq_of_boundedPeakValue_lt_one {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax : ℝ} (hT : 0 < T) (hx : xMin ≤ xMax)
    (hp : boundedPeakValue f q T xMin xMax < 1) :
    rawPeakValue f T xMin xMax =
      ENNReal.ofReal
        ((boundedPeakValue f q T xMin xMax / (1 - boundedPeakValue f q T xMin xMax)) ^
          ((1 : ℝ) / q)) := by
  set pStar := boundedPeakValue f q T xMin xMax
  have hp_mem := boundedPeakValue_mem_Icc (f := f) hq hT hx
  change pStar ∈ Icc 0 1 at hp_mem
  let S : Set ℝ := { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
    ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
    v = boundedCost q ((maximalScalarSolution f x₀).2 τ) }
  have hS_ne : S.Nonempty :=
    ⟨boundedCost q ((maximalScalarSolution f xMin).2 0), xMin, 0,
      ⟨le_rfl, hx⟩, le_rfl, hT.le,
      by rw [ENNReal.ofReal_zero]; exact (maximalScalarSolution_spec f xMin).1, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨1, by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact (boundedCost_lt_one hq _).le⟩
  have hle : rawPeakValue f T xMin xMax ≤ ENNReal.ofReal (invBoundedCost q pStar) := by
    rw [rawPeakValue_def]
    refine iSup_le fun x₀ ↦ iSup_le fun τ ↦ ?_
    set x := (maximalScalarSolution f x₀.1).2 τ.1
    have hmem : boundedCost q x ∈ S := ⟨x₀.1, τ.1, x₀.2, τ.2.1, τ.2.2.1, τ.2.2.2, rfl⟩
    have hv_le : boundedCost q x ≤ pStar := le_csSup hS_bdd hmem
    have habs_le : |x| ≤ invBoundedCost q pStar := by
      rw [← invBoundedCost_boundedCost hq hq0 x]
      exact invBoundedCost_mono (boundedCost_nonneg hq x) hv_le hp
    exact ENNReal.ofReal_le_ofReal habs_le
  have hne_top : rawPeakValue f T xMin xMax ≠ ⊤ :=
    (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  set r := (rawPeakValue f T xMin xMax).toReal
  have hr_eq : ENNReal.ofReal r = rawPeakValue f T xMin xMax := ENNReal.ofReal_toReal hne_top
  have hge : ENNReal.ofReal (invBoundedCost q pStar) ≤ rawPeakValue f T xMin xMax := by
    rw [← hr_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp_le_hr : pStar ≤ boundedCost q r := by
      dsimp [pStar]
      rw [boundedPeakValue_def]
      refine csSup_le hS_ne ?_
      rintro _ ⟨x₀, τ, hx₀, hτ0, hτT, hτm, rfl⟩
      have hterm_le : ENNReal.ofReal |(maximalScalarSolution f x₀).2 τ| ≤ ENNReal.ofReal r := by
        rw [hr_eq, rawPeakValue_def]
        exact le_iSup_of_le ⟨x₀, hx₀⟩
          (le_iSup (fun s : {t : ℝ // 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t <
            (maximalScalarSolution f x₀).1} ↦
              ENNReal.ofReal |(maximalScalarSolution f x₀).2 s.1|) ⟨τ, hτ0, hτT, hτm⟩)
      have habs_r : |(maximalScalarSolution f x₀).2 τ| ≤ r :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hterm_le
      rw [← boundedCost_abs hq r, ← boundedCost_abs hq ((maximalScalarSolution f x₀).2 τ),
        boundedCost_le_boundedCost_iff hq hq0, abs_abs, abs_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact habs_r
    calc invBoundedCost q pStar
        ≤ invBoundedCost q (boundedCost q r) :=
          invBoundedCost_mono hp_mem.1 hp_le_hr (boundedCost_lt_one hq r)
      _ = |r| := invBoundedCost_boundedCost hq hq0 r
      _ = r := abs_of_nonneg ENNReal.toReal_nonneg
  exact le_antisymm hle hge

/-- **Equation (5) (`eq:weight_exponent`, blow-up equivalence)**: `p̄* = ⊤` if and only if `p* = 1`.
-/
theorem rawPeakValue_eq_top_iff_boundedPeakValue_eq_one {f : ℝ[X]} {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax : ℝ} (hT : 0 < T) (hx : xMin ≤ xMax) :
    rawPeakValue f T xMin xMax = ⊤ ↔ boundedPeakValue f q T xMin xMax = 1 := by
  have hp_mem := boundedPeakValue_mem_Icc (f := f) hq hT hx
  constructor
  · intro htop
    by_contra hne
    have hlt : boundedPeakValue f q T xMin xMax < 1 := lt_of_le_of_ne hp_mem.2 hne
    rw [rawPeakValue_eq_of_boundedPeakValue_lt_one hq hq0 hT hx hlt] at htop
    exact ENNReal.ofReal_ne_top htop
  · intro hone
    by_contra hne_top
    set r := (rawPeakValue f T xMin xMax).toReal
    have hr_eq : ENNReal.ofReal r = rawPeakValue f T xMin xMax := ENNReal.ofReal_toReal hne_top
    let S : Set ℝ := { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
      ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
      v = boundedCost q ((maximalScalarSolution f x₀).2 τ) }
    have hS_ne : S.Nonempty :=
      ⟨boundedCost q ((maximalScalarSolution f xMin).2 0), xMin, 0,
        ⟨le_rfl, hx⟩, le_rfl, hT.le,
        by rw [ENNReal.ofReal_zero]; exact (maximalScalarSolution_spec f xMin).1, rfl⟩
    have hp_le : boundedPeakValue f q T xMin xMax ≤ boundedCost q r := by
      rw [boundedPeakValue_def]
      refine csSup_le hS_ne ?_
      rintro _ ⟨x₀, τ, hx₀, hτ0, hτT, hτm, rfl⟩
      have hterm_le : ENNReal.ofReal |(maximalScalarSolution f x₀).2 τ| ≤ ENNReal.ofReal r := by
        rw [hr_eq, rawPeakValue_def]
        exact le_iSup_of_le ⟨x₀, hx₀⟩
          (le_iSup (fun s : {t : ℝ // 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t <
            (maximalScalarSolution f x₀).1} ↦
              ENNReal.ofReal |(maximalScalarSolution f x₀).2 s.1|) ⟨τ, hτ0, hτT, hτm⟩)
      have habs_r : |(maximalScalarSolution f x₀).2 τ| ≤ r :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hterm_le
      rw [← boundedCost_abs hq r, ← boundedCost_abs hq ((maximalScalarSolution f x₀).2 τ),
        boundedCost_le_boundedCost_iff hq hq0, abs_abs, abs_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact habs_r
    linarith [boundedCost_lt_one hq r]

/-! ### Terminal Cost Bound Along Stopped Compactified Trajectories -/

private lemma ode_eqOn_Icc_of_hasDerivAt {f : ℝ[X]} {x y : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt x (f.eval (x t)) t)
    (hy_cont : ContinuousOn y (Icc 0 b))
    (hy_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt y (f.eval (y t)) t)
    (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 b, x t = y t := by
  have hf_cd : ContDiff ℝ 1 (fun u : ℝ ↦ f.eval u) := by
    have heq : (fun u : ℝ ↦ f.eval u) =
        fun u ↦ ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * u ^ i :=
      funext fun u ↦ f.eval_eq_sum_range u
    rw [heq]; fun_prop
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn hx_cont).bddAbove
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hy_cont).bddAbove
  obtain ⟨m₁, hm₁⟩ := (isCompact_Icc.image_of_continuousOn hx_cont).bddBelow
  obtain ⟨m₂, hm₂⟩ := (isCompact_Icc.image_of_continuousOn hy_cont).bddBelow
  let lo := min m₁ m₂
  let hi := max M₁ M₂
  have hlo_hi : lo ≤ hi := le_trans (min_le_left _ _)
    (le_trans (hm₁ ⟨0, ⟨le_rfl, hb⟩, rfl⟩)
      (le_trans (hM₁ ⟨0, ⟨le_rfl, hb⟩, rfl⟩) (le_max_left _ _)))
  have hderiv_cont : ContinuousOn (fun u : ℝ ↦ ‖f.derivative.eval u‖₊) (Icc lo hi) := by
    have heq : (fun u : ℝ ↦ ‖f.derivative.eval u‖₊) =
        fun u ↦ ‖∑ i ∈ Finset.range (f.derivative.natDegree + 1),
          f.derivative.coeff i * u ^ i‖₊ :=
      funext fun u ↦ by rw [f.derivative.eval_eq_sum_range]
    rw [heq]; fun_prop
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hderiv_cont).bddAbove
  have hlip : LipschitzOnWith K (fun u : ℝ ↦ f.eval u) (Icc lo hi) :=
    (convex_Icc lo hi).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ (hf_cd.differentiable one_ne_zero).differentiableAt)
      (fun u hu ↦ by rw [(Polynomial.hasDerivAt f u).deriv]; exact hK ⟨u, hu, rfl⟩)
  let v : ℝ → ℝ → ℝ := fun _ u ↦ f.eval (projIcc lo hi hlo_hi u)
  have hv_lip : ∀ s, LipschitzWith K (v s) := fun _ u₁ u₂ ↦ by
    have h1 := hlip (projIcc lo hi hlo_hi u₁).2 (projIcc lo hi hlo_hi u₂).2
    have hproj : dist (projIcc lo hi hlo_hi u₁ : ℝ) (projIcc lo hi hlo_hi u₂ : ℝ) ≤ dist u₁ u₂ := by
      have hstep (a c : ℝ) (hac : a ≤ c) :
          max lo (min hi c) - max lo (min hi a) ≤ c - a := by
        have h1' : min hi c ≤ min hi a + (c - a) := by
          rcases le_total hi a with h | h
          · rw [min_eq_left h, min_eq_left (h.trans hac)]; linarith
          · rw [min_eq_right h]; exact (min_le_right hi c).trans (by linarith)
        have h2' : max lo (min hi c) ≤ max lo (min hi a) + (c - a) :=
          max_le ((le_max_left lo (min hi a)).trans (by linarith))
            (h1'.trans (add_le_add_left (le_max_right lo (min hi a)) _))
        linarith
      simp only [Real.dist_eq, projIcc]
      rcases le_total u₁ u₂ with h12 | h12
      · have hm : max lo (min hi u₁) ≤ max lo (min hi u₂) :=
          max_le_max_left lo (min_le_min_left hi h12)
        rw [abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr h12)]
        linarith [hstep u₁ u₂ h12]
      · have hm : max lo (min hi u₂) ≤ max lo (min hi u₁) :=
          max_le_max_left lo (min_le_min_left hi h12)
        rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr h12)]
        exact hstep u₂ u₁ h12
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [edist_dist] using ENNReal.ofReal_le_ofReal hproj) (by positivity))
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0, h0]
  · have hbound : ∀ ε ∈ Ioo 0 t,
        dist (x t) (y t) ≤ dist (x ε) (y ε) * Real.exp ((K : ℝ) * b) := by
      intro ε hε
      have hdist := dist_le_of_trajectories_ODE hv_lip
        (hx_cont.mono (Icc_subset_Icc hε.1.le ht.2))
        (fun s hs ↦ by
          have hs_oo : s ∈ Ioo 0 b := ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
          have hs_mem : x s ∈ Icc lo hi :=
            ⟨le_trans (min_le_left _ _) (hm₁ ⟨s, ⟨hs_oo.1.le, hs_oo.2.le⟩, rfl⟩),
             le_trans (hM₁ ⟨s, ⟨hs_oo.1.le, hs_oo.2.le⟩, rfl⟩) (le_max_left _ _)⟩
          simpa [v, projIcc_of_mem hlo_hi hs_mem] using (hx_deriv s hs_oo).hasDerivWithinAt)
        (hy_cont.mono (Icc_subset_Icc hε.1.le ht.2))
        (fun s hs ↦ by
          have hs_oo : s ∈ Ioo 0 b := ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
          have hs_mem : y s ∈ Icc lo hi :=
            ⟨le_trans (min_le_right _ _) (hm₂ ⟨s, ⟨hs_oo.1.le, hs_oo.2.le⟩, rfl⟩),
             le_trans (hM₂ ⟨s, ⟨hs_oo.1.le, hs_oo.2.le⟩, rfl⟩) (le_max_right _ _)⟩
          simpa [v, projIcc_of_mem hlo_hi hs_mem] using (hy_deriv s hs_oo).hasDerivWithinAt)
        le_rfl t ⟨hε.2.le, le_rfl⟩
      have hexp : Real.exp ((K : ℝ) * (t - ε)) ≤ Real.exp ((K : ℝ) * b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, hε.1]) K.coe_nonneg)
      exact hdist.trans (mul_le_mul_of_nonneg_left hexp dist_nonneg)
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 b] 0 := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) fun ε hε ↦ ⟨hε.1.le, hε.2.le.trans ht.2⟩)
    have hx_lim : Tendsto x (𝓝[>] 0) (𝓝 (x 0)) :=
      (hx_cont 0 ⟨le_rfl, hb⟩).tendsto.mono_left hnhds
    have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) :=
      (hy_cont 0 ⟨le_rfl, hb⟩).tendsto.mono_left hnhds
    have hdist_lim : Tendsto (fun ε ↦ dist (x ε) (y ε) * Real.exp ((K : ℝ) * b))
        (𝓝[>] 0) (𝓝 (dist (x 0) (y 0) * Real.exp ((K : ℝ) * b))) :=
      (hx_lim.dist hy_lim).mul_const _
    rw [h0, dist_self, zero_mul] at hdist_lim
    exact dist_le_zero.mp (ge_of_tendsto hdist_lim
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht_pos) hbound))

/-- Every stopped compactified trajectory `s : StoppedCompactifiedTrajectory f q T xMin xMax`
attains terminal objective `(s.gamma s.tau).1 ^ q ≤ boundedPeakValue f q T xMin xMax`, including
trajectories stopping at finite blow-up time (`w(τ) = 0`). -/
theorem stoppedTrajectory_terminal_pow_le_boundedPeakValue
    {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T xMin xMax : ℝ}
    (s : StoppedCompactifiedTrajectory f q T xMin xMax) :
    (s.gamma s.tau).1 ^ q ≤ boundedPeakValue f q T xMin xMax := by
  have hinit_im := s.hinit
  rw [← compactifyPoint_image_Icc_eq_compactInitialSet hq hq0 xMin xMax] at hinit_im
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hinit_im
  set tmax := (maximalScalarSolution f x₀).1
  set sol := (maximalScalarSolution f x₀).2
  have hspec := (isMaximalScalarSolution_def f x₀ tmax sol).mp (maximalScalarSolution_spec f x₀)
  let S : Set ℝ := { v : ℝ | ∃ (x₁ : ℝ) (τ : ℝ), x₁ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
    ENNReal.ofReal τ < (maximalScalarSolution f x₁).1 ∧
    v = boundedCost q ((maximalScalarSolution f x₁).2 τ) }
  have hS_bdd : BddAbove S :=
    ⟨1, by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact (boundedCost_lt_one hq _).le⟩
  let xs : ℝ → ℝ := fun t ↦ (s.gamma t).1 / (s.gamma t).2
  have hxs0 : xs 0 = x₀ := by
    dsimp [xs]
    rw [← hx₀_eq, compactifyPoint_div hq x₀]
  have hxs_deriv : ∀ t ∈ Ioo 0 s.tau, HasDerivAt xs (f.eval (xs t)) t := by
    intro t ht
    have hw_pos : 0 < (s.gamma t).2 := s.hpos_w t ⟨ht.1.le, ht.2⟩
    have hsp := (mem_compactStateSpace_iff).mp (s.hmem t ⟨ht.1.le, ht.2.le⟩)
    have hgd := s.hderiv t ht
    have hzd : HasDerivAt (fun u ↦ (s.gamma u).1)
        ((s.gamma t).2 ^ (-(integrabilityExponent f.natDegree : ℤ)) *
          MvPolynomial.eval ![(s.gamma t).1, (s.gamma t).2] (compactVectorFieldZ f q)) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hgd).congr_deriv
        (smul_eq_mul _ _)
    have hwd : HasDerivAt (fun u ↦ (s.gamma u).2)
        ((s.gamma t).2 ^ (-(integrabilityExponent f.natDegree : ℤ)) *
          MvPolynomial.eval ![(s.gamma t).1, (s.gamma t).2] (compactVectorFieldW f q)) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hgd).congr_deriv
        (smul_eq_mul _ _)
    refine (hzd.div hwd hw_pos.ne').congr_deriv ?_
    set z := (s.gamma t).1
    set w := (s.gamma t).2
    let d := f.natDegree
    let ρ := integrabilityExponent d
    have hhom : MvPolynomial.eval ![z, w] (homogenizedPoly f d) = f.eval (z / w) * w ^ d := by
      rw [eval_homogenizedPoly, Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow]
      rw [show w ^ d = w ^ i * w ^ (d - i) by rw [← pow_add, Nat.add_sub_of_le hi]]
      field_simp [hw_pos.ne']
    have hFz : MvPolynomial.eval ![z, w] (compactVectorFieldZ f q) =
        w ^ (q + 1 + ρ - d) * (f.eval (z / w) * w ^ d) := by
      rw [compactVectorFieldZ_def]
      simp [hhom, d, ρ]
    have hFw : MvPolynomial.eval ![z, w] (compactVectorFieldW f q) =
        -(z ^ (q - 1) * w ^ (2 + ρ - d) * (f.eval (z / w) * w ^ d)) := by
      rw [compactVectorFieldW_def]
      simp [hhom, d, ρ]
    rw [hFz, hFw]
    have hzq : z * z ^ (q - 1) = z ^ q := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hq0]
    have hw_exp1 : w ^ (q + 1 + ρ - d) * w ^ d * w = w ^ (q + 2 + ρ) := by
      rw [← pow_add, ← pow_succ]
      congr 1
      have : d ≤ ρ + 2 := by dsimp [ρ]; rw [integrabilityExponent_def]; omega
      omega
    have hw_exp2 : w ^ (2 + ρ - d) * w ^ d = w ^ (2 + ρ) := by
      rw [← pow_add]
      congr 1
      have : d ≤ ρ + 2 := by dsimp [ρ]; rw [integrabilityExponent_def]; omega
      omega
    have hw_exp3 : w ^ (q + 2 + ρ) = w ^ q * w ^ (2 + ρ) := by
      rw [← pow_add]
      congr 1
      omega
    have hw_cancel : w ^ (-(ρ : ℤ)) * w ^ (2 + ρ) = w ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hw_pos.ne',
        show -(ρ : ℤ) + ((2 + ρ : ℕ) : ℤ) = (2 : ℤ) by push_cast; ring]
      norm_cast
    calc (w ^ (-(ρ : ℤ)) * (w ^ (q + 1 + ρ - d) * (f.eval (z / w) * w ^ d)) * w -
          z * (w ^ (-(ρ : ℤ)) *
            -(z ^ (q - 1) * w ^ (2 + ρ - d) * (f.eval (z / w) * w ^ d)))) / w ^ 2
        = (w ^ (-(ρ : ℤ)) * f.eval (z / w) *
            ((w ^ (q + 1 + ρ - d) * w ^ d * w) +
              (z * z ^ (q - 1)) * (w ^ (2 + ρ - d) * w ^ d))) / w ^ 2 := by ring
      _ = (w ^ (-(ρ : ℤ)) * f.eval (z / w) *
            (w ^ q * w ^ (2 + ρ) + z ^ q * w ^ (2 + ρ))) / w ^ 2 := by
          rw [hw_exp1, hzq, hw_exp2, hw_exp3]
      _ = (w ^ (-(ρ : ℤ)) * w ^ (2 + ρ) * (z ^ q + w ^ q) * f.eval (z / w)) / w ^ 2 := by ring
      _ = (w ^ 2 * 1 * f.eval (z / w)) / w ^ 2 := by rw [hw_cancel, hsp.1]
      _ = f.eval (z / w) := by field_simp [hw_pos.ne']
  have hagree_lt : ∀ b : ℝ, 0 ≤ b → b < s.tau → ENNReal.ofReal b < tmax →
      ∀ t ∈ Icc 0 b, xs t = sol t := by
    intro b hb0 hbtau hbmax
    have hxs_cont : ContinuousOn xs (Icc 0 b) := by
      refine ContinuousOn.div
        (continuous_fst.comp_continuousOn (s.hcont.mono (Icc_subset_Icc_right hbtau.le)))
        (continuous_snd.comp_continuousOn (s.hcont.mono (Icc_subset_Icc_right hbtau.le))) ?_
      intro t ht
      exact (s.hpos_w t ⟨ht.1, ht.2.trans_lt hbtau⟩).ne'
    have hsol_cont : ContinuousOn sol (Icc 0 b) := fun t ht ↦
      (hspec.2.2.1 t ht.1
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hbmax)).continuousAt.continuousWithinAt
    exact ode_eqOn_Icc_of_hasDerivAt hb0 hxs_cont
      (fun t ht ↦ hxs_deriv t ⟨ht.1, ht.2.trans hbtau⟩) hsol_cont
      (fun t ht ↦ hspec.2.2.1 t ht.1.le
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2.le) hbmax))
      (hxs0.trans hspec.2.1.symm)
  have htau_le : ENNReal.ofReal s.tau ≤ tmax := by
    by_contra! hgt
    have htm_lt_top : tmax < ⊤ := lt_of_lt_of_le hgt le_top
    have htm_pos : 0 < tmax.toReal := ENNReal.toReal_pos hspec.1.ne' htm_lt_top.ne
    have htm_lt_tau : tmax.toReal < s.tau := by
      rw [← ENNReal.ofReal_toReal htm_lt_top.ne] at hgt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hgt
    have hxs_cont_at : ContinuousAt xs tmax.toReal := by
      have hw_pos : 0 < (s.gamma tmax.toReal).2 := s.hpos_w tmax.toReal ⟨htm_pos.le, htm_lt_tau⟩
      have hga : ContinuousAt s.gamma tmax.toReal :=
        s.hcont.continuousAt (Icc_mem_nhds htm_pos htm_lt_tau)
      exact (continuous_fst.continuousAt.comp hga).div
        (continuous_snd.continuousAt.comp hga) hw_pos.ne'
    have hev : (fun t ↦ |xs t|) =ᶠ[𝓝[<] tmax.toReal] (fun t ↦ |sol t|) := by
      filter_upwards [Ioo_mem_nhdsLT htm_pos] with t ht
      have ht_max : ENNReal.ofReal t < tmax := by
        rw [← ENNReal.ofReal_toReal htm_lt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr ht.2
      rw [hagree_lt t ht.1.le (ht.2.trans htm_lt_tau) ht_max t ⟨ht.1.le, le_rfl⟩]
    have hlim1 : Tendsto (fun t ↦ |xs t|) (𝓝[<] tmax.toReal) (𝓝 |xs tmax.toReal|) :=
      (continuous_abs.continuousAt.comp hxs_cont_at).continuousWithinAt
    have hlim2 : Tendsto (fun t ↦ |xs t|) (𝓝[<] tmax.toReal) atTop :=
      (hspec.2.2.2 htm_lt_top).congr' hev.symm
    exact not_tendsto_nhds_of_tendsto_atTop hlim2 _ hlim1
  rcases eq_or_lt_of_le s.htau.1 with htau0 | htau_pos
  · rw [← htau0, ← hx₀_eq, compactifyPoint_fst_pow hq hq0 x₀, ← hspec.2.1, boundedPeakValue_def]
    refine le_csSup hS_bdd ⟨x₀, 0, hx₀, le_rfl, s.htau.2.trans' htau0.le, ?_, rfl⟩
    rw [ENNReal.ofReal_zero]
    exact hspec.1
  · have hlt_on : ∀ t ∈ Ioo 0 s.tau,
        (s.gamma t).1 ^ q ≤ boundedPeakValue f q T xMin xMax := by
      intro t ht
      have ht_max : ENNReal.ofReal t < tmax :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le).mpr ht.2) htau_le
      have hxt : xs t = sol t := hagree_lt t ht.1.le ht.2 ht_max t ⟨ht.1.le, le_rfl⟩
      have hw_pos : 0 < (s.gamma t).2 := s.hpos_w t ⟨ht.1.le, ht.2⟩
      have hsp := (mem_compactStateSpace_iff).mp (s.hmem t ⟨ht.1.le, ht.2.le⟩)
      have hz_eq : (s.gamma t).1 = sol t * (s.gamma t).2 := by
        rw [← hxt]
        dsimp [xs]
        field_simp [hw_pos.ne']
      have hwq_eq : (s.gamma t).2 ^ q = (1 + sol t ^ q)⁻¹ := by
        have h1 : (sol t ^ q + 1) * (s.gamma t).2 ^ q = 1 := by
          calc (sol t ^ q + 1) * (s.gamma t).2 ^ q
              = (sol t * (s.gamma t).2) ^ q + (s.gamma t).2 ^ q := by rw [mul_pow]; ring
            _ = (s.gamma t).1 ^ q + (s.gamma t).2 ^ q := by rw [hz_eq]
            _ = 1 := hsp.1
        have hden : 1 + sol t ^ q ≠ 0 := by linarith [hq.pow_nonneg (sol t)]
        field_simp [hden]
        linarith
      have hpow_eq : (s.gamma t).1 ^ q = boundedCost q (sol t) := by
        rw [hz_eq, mul_pow, hwq_eq, boundedCost_def, div_eq_mul_inv]
      rw [hpow_eq, boundedPeakValue_def]
      exact le_csSup hS_bdd ⟨x₀, t, hx₀, ht.1.le, ht.2.le.trans s.htau.2, ht_max, rfl⟩
    have hcont_pow : ContinuousWithinAt (fun t ↦ (s.gamma t).1 ^ q) (Icc 0 s.tau) s.tau :=
      ((continuous_fst.pow q).continuousOn.comp s.hcont (mapsTo_univ _ _))
        s.tau ⟨s.htau.1, le_rfl⟩
    have hlim : Tendsto (fun t ↦ (s.gamma t).1 ^ q) (𝓝[<] s.tau) (𝓝 ((s.gamma s.tau).1 ^ q)) :=
      hcont_pow.tendsto.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT htau_pos) Ioo_subset_Icc_self))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT htau_pos] with t ht using hlt_on t ht

/-! ### No Relaxation Gap (`thm:no_relaxation_gap`) -/

private lemma polynomialContinuity_terminal_le_boundedPeakValue
    {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T xMin xMax C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) {η₀ ν ηT : Measure (ℝ × ℝ × ℝ)}
    (hpoly : IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT) :
    ∫ Y, Y.2.1 ^ q ∂ηT ≤ boundedPeakValue f q T xMin xMax := by
  have hw := isWeightedContinuitySolution_of_isPolynomialContinuitySolution hq hq0 hT hpoly
  obtain ⟨η_path, _, _, rfl, _⟩ :=
    compactified_superposition_principle hq hq0 hT hC hw
  have hmeas_eT := measurable_stoppedTrajectory_term f q T xMin xMax
  have hpow_meas : AEStronglyMeasurable (fun Y : ℝ × ℝ × ℝ ↦ Y.2.1 ^ q)
      (η_path.map fun s ↦ (s.tau, s.gamma s.tau)) :=
    ((continuous_fst.comp continuous_snd).pow q).aestronglyMeasurable
  rw [integral_map hmeas_eT.aemeasurable hpow_meas]
  calc ∫ s, (s.gamma s.tau).1 ^ q ∂η_path
      ≤ ∫ _, boundedPeakValue f q T xMin xMax ∂η_path := by
        refine integral_mono_of_nonneg (ae_of_all _ fun s ↦ hq.pow_nonneg _)
          (integrable_const _) (ae_of_all _ fun s ↦ ?_)
        exact stoppedTrajectory_terminal_pow_le_boundedPeakValue hq hq0 s
    _ = boundedPeakValue f q T xMin xMax := by simp

private lemma compactifiedMeasureOpt_le_boundedPeakValue {f : ℝ[X]} {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) {T xMin xMax C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hne : { v : ℝ | ∃ (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)),
      IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT ∧
      v = ∫ Y, Y.2.1 ^ q ∂ηT }.Nonempty) :
    compactifiedMeasureOpt f q T xMin xMax C ≤ boundedPeakValue f q T xMin xMax := by
  rw [compactifiedMeasureOpt_def]
  refine csSup_le hne ?_
  rintro _ ⟨η₀, ν, ηT, hpoly, rfl⟩
  exact polynomialContinuity_terminal_le_boundedPeakValue hq hq0 hT hC hpoly

/-- **Theorem 1 (`thm:no_relaxation_gap`)**: there is no relaxation gap between the bounded
state-space peak estimation problem (`boundedPeakValue`) and the compactified polynomial-tested
measure problem (`compactifiedMeasureOpt`): `p_c^* = p^*`. -/
theorem no_relaxation_gap {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax R c : ℝ} (hT : 0 < T) (hx : xMin ≤ xMax)
    (hgrowth : IsPolynomialGrowthBound f xMin xMax R c) :
    compactifiedMeasureOpt f q T xMin xMax (weightedMassBound q f.natDegree T R c) =
      boundedPeakValue f q T xMin xMax := by
  set C := weightedMassBound q f.natDegree T R c
  have hC_pos : 0 < C := weightedMassBound_pos hT (by linarith [hgrowth.1]) hgrowth.2.1
  let S_meas : Set ℝ := { v : ℝ | ∃ (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)),
    IsPolynomialContinuitySolution f q T xMin xMax C η₀ ν ηT ∧
    v = ∫ Y, Y.2.1 ^ q ∂ηT }
  have h0_feas := trajectoryMeasures_feasible hq hq0 hT (fun _ ↦ hgrowth) ⟨le_rfl, hx⟩
    le_rfl hT.le (by rw [ENNReal.ofReal_zero]; exact (maximalScalarSolution_spec f xMin).1.le)
  have h0_poly : IsPolynomialContinuitySolution f q T xMin xMax C
      (trajectoryInitialMeasure q xMin) (trajectoryOccupationMeasure f q xMin 0)
      (trajectoryTerminalMeasure f q xMin 0) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0_feas.1
    rw [isPolynomialContinuitySolution_def]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun P ↦ h8 _ (contDiff_evalTrivariatePoly P)⟩
  have hS_ne : S_meas.Nonempty := ⟨_, _, _, _, h0_poly, rfl⟩
  have hle : compactifiedMeasureOpt f q T xMin xMax C ≤ boundedPeakValue f q T xMin xMax :=
    compactifiedMeasureOpt_le_boundedPeakValue hq hq0 hT hC_pos.le hS_ne
  have hge : boundedPeakValue f q T xMin xMax ≤ compactifiedMeasureOpt f q T xMin xMax C := by
    let S_traj : Set ℝ := { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
      ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
      v = boundedCost q ((maximalScalarSolution f x₀).2 τ) }
    have hSt_ne : S_traj.Nonempty :=
      ⟨boundedCost q ((maximalScalarSolution f xMin).2 0), xMin, 0,
        ⟨le_rfl, hx⟩, le_rfl, hT.le,
        by rw [ENNReal.ofReal_zero]; exact (maximalScalarSolution_spec f xMin).1, rfl⟩
    have hS_bdd : BddAbove S_meas :=
      ⟨boundedPeakValue f q T xMin xMax, by
        rintro _ ⟨η₀, ν, ηT, hpoly, rfl⟩
        exact polynomialContinuity_terminal_le_boundedPeakValue hq hq0 hT hC_pos.le hpoly⟩
    rw [boundedPeakValue_def]
    refine csSup_le hSt_ne ?_
    rintro _ ⟨x₀, τ, hx₀, hτ0, hτT, hτmax, rfl⟩
    have hfeas := trajectoryMeasures_feasible hq hq0 hT (fun _ ↦ hgrowth) hx₀ hτ0 hτT hτmax.le
    have hpoly : IsPolynomialContinuitySolution f q T xMin xMax C
        (trajectoryInitialMeasure q x₀) (trajectoryOccupationMeasure f q x₀ τ)
        (trajectoryTerminalMeasure f q x₀ τ) := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfeas.1
      rw [isPolynomialContinuitySolution_def]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, fun P ↦ h8 _ (contDiff_evalTrivariatePoly P)⟩
    have hint_eq := integral_terminal_pow_eq_boundedCost_of_lt hq hq0 hτ0 hτmax
    rw [compactifiedMeasureOpt_def]
    exact le_csSup hS_bdd ⟨_, _, _, hpoly, hint_eq.symm⟩
  exact le_antisymm hle hge

/-- **Theorem 1 (`thm:no_relaxation_gap`, degree `≤ 2`)**: when `f.natDegree ≤ 2` (including
`f = 0`), `p_c^* = p^*` holds with mass bound `C = T` and no tail-growth hypothesis. -/
theorem no_relaxation_gap_of_deg_le_two {f : ℝ[X]} (hd2 : f.natDegree ≤ 2) {q : ℕ}
    (hq : Even q) (hq0 : 0 < q) {T xMin xMax : ℝ} (hT : 0 < T) (hx : xMin ≤ xMax) :
    compactifiedMeasureOpt f q T xMin xMax T = boundedPeakValue f q T xMin xMax := by
  let S_meas : Set ℝ := { v : ℝ | ∃ (η₀ ν ηT : Measure (ℝ × ℝ × ℝ)),
    IsPolynomialContinuitySolution f q T xMin xMax T η₀ ν ηT ∧
    v = ∫ Y, Y.2.1 ^ q ∂ηT }
  have h0_feas := trajectoryMeasures_feasible_of_deg_le_two hd2 hq hq0 hT ⟨le_rfl, hx⟩
    le_rfl hT.le (by rw [ENNReal.ofReal_zero]; exact (maximalScalarSolution_spec f xMin).1.le)
  have h0_poly : IsPolynomialContinuitySolution f q T xMin xMax T
      (trajectoryInitialMeasure q xMin) (trajectoryOccupationMeasure f q xMin 0)
      (trajectoryTerminalMeasure f q xMin 0) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0_feas.1
    rw [isPolynomialContinuitySolution_def]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun P ↦ h8 _ (contDiff_evalTrivariatePoly P)⟩
  have hS_ne : S_meas.Nonempty := ⟨_, _, _, _, h0_poly, rfl⟩
  have hle : compactifiedMeasureOpt f q T xMin xMax T ≤ boundedPeakValue f q T xMin xMax :=
    compactifiedMeasureOpt_le_boundedPeakValue hq hq0 hT hT.le hS_ne
  have hge : boundedPeakValue f q T xMin xMax ≤ compactifiedMeasureOpt f q T xMin xMax T := by
    let S_traj : Set ℝ := { v : ℝ | ∃ (x₀ : ℝ) (τ : ℝ), x₀ ∈ Icc xMin xMax ∧ 0 ≤ τ ∧ τ ≤ T ∧
      ENNReal.ofReal τ < (maximalScalarSolution f x₀).1 ∧
      v = boundedCost q ((maximalScalarSolution f x₀).2 τ) }
    have hSt_ne : S_traj.Nonempty :=
      ⟨boundedCost q ((maximalScalarSolution f xMin).2 0), xMin, 0,
        ⟨le_rfl, hx⟩, le_rfl, hT.le,
        by rw [ENNReal.ofReal_zero]; exact (maximalScalarSolution_spec f xMin).1, rfl⟩
    have hS_bdd : BddAbove S_meas :=
      ⟨boundedPeakValue f q T xMin xMax, by
        rintro _ ⟨η₀, ν, ηT, hpoly, rfl⟩
        exact polynomialContinuity_terminal_le_boundedPeakValue hq hq0 hT hT.le hpoly⟩
    rw [boundedPeakValue_def]
    refine csSup_le hSt_ne ?_
    rintro _ ⟨x₀, τ, hx₀, hτ0, hτT, hτmax, rfl⟩
    have hfeas := trajectoryMeasures_feasible_of_deg_le_two hd2 hq hq0 hT hx₀ hτ0 hτT hτmax.le
    have hpoly : IsPolynomialContinuitySolution f q T xMin xMax T
        (trajectoryInitialMeasure q x₀) (trajectoryOccupationMeasure f q x₀ τ)
        (trajectoryTerminalMeasure f q x₀ τ) := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfeas.1
      rw [isPolynomialContinuitySolution_def]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, fun P ↦ h8 _ (contDiff_evalTrivariatePoly P)⟩
    have hint_eq := integral_terminal_pow_eq_boundedCost_of_lt hq hq0 hτ0 hτmax
    rw [compactifiedMeasureOpt_def]
    exact le_csSup hS_bdd ⟨_, _, _, hpoly, hint_eq.symm⟩
  exact le_antisymm hle hge

end Papers.arxiv_2610_26132
