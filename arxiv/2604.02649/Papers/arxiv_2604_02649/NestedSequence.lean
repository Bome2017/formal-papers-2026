module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2604_02649.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement

/-!
# Asymptotics of Nested Sequences and North–South Möbius Dynamics

Formalizes Property 5 of `arXiv:2604.02649` (Section 2) together with explicit coordinate
descriptions of hyperbolic axes and North–South Möbius transformations on
$\partial\mathbb{H}^2 = \mathbb{R} \cup \{\infty\}$:

* Explicit semicircle characterization of the geodesic axis $(\gamma^-, \gamma^+)$ and its two
  half-planes (`mem_range_axis_iff_im_sq_eq`, `mem_rightHalfPlane_axis_iff_im_sq_lt`,
  `mem_leftHalfPlane_axis_iff_lt_im_sq`).
* Property 5 (`tendsto_attractingReal_atTop`, `tendsto_repellingReal_atBot`,
  `tendsto_crossingTime_atTop`): for any nested sequence $(\gamma_n)_{n \ge 0}$,
  $\gamma_n^+ \to +\infty$, $\gamma_n^- \to -\infty$, and $t_n \to +\infty$.
* North–South Möbius action (`hyperbolic_smul_coe_of_nonneg`, `hyperbolic_smul_infty_eq`,
  `hyperbolic_inv_smul_infty_eq`, `hyperbolic_inv_smul_zero_eq`,
  `hyperbolic_smul_strictMono_nonneg`, `hyperbolic_smul_gt_attractingReal`)
  for hyperbolic isometries $\gamma$ with $\gamma^- < 0 < \gamma^+$.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_02649

open scoped MatrixGroups OnePoint UpperHalfPlane
open Filter Topology TauCeti TauCeti.UpperHalfPlane
open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup

/-! ### 1. Semicircle Equations for Hyperbolic Axes -/

section AxisGeometry

/-- For a hyperbolic element `g` with finite fixed points `a < b`, the `sideForm` of
`hyperbolicAxis hg` on `ℂ` is a positive multiple of `(z.re - a) * (b - z.re) - z.im ^ 2`. -/
theorem exists_sideForm_hyperbolicAxis_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ,
      sideForm (hyperbolicAxis hg) z =
        κ * (b - a) * ((z.re - a) * (b - z.re) - z.im ^ 2) := by
  have h0 : hyperbolicAxis hg • ((0 : ℝ) : OnePoint ℝ) = (a : OnePoint ℝ) :=
    (hyperbolicAxis_smul_zero hg).trans ha
  have h1 : hyperbolicAxis hg • (∞ : OnePoint ℝ) = (b : OnePoint ℝ) :=
    (hyperbolicAxis_smul_infty hg).trans hb
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h0 h1
  refine ⟨κ, hκ, fun z ↦ ?_⟩
  rw [hform z]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  ring

/-- A point `z : ℍ` lies on the axis of `g` (with `γ⁻ = a < b = γ⁺`) if and only if
`z.im ^ 2 = (z.re - a) * (b - z.re)`. -/
theorem mem_range_axis_iff_im_sq_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) (z : ℍ) :
    z ∈ Set.range (geodesicLine (hyperbolicAxis hg)) ↔
      z.im ^ 2 = (z.re - a) * (b - z.re) := by
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_hyperbolicAxis_eq hg ha hb
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hform z]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hpos : 0 < κ * (b - a) := mul_pos hκ (sub_pos.mpr hab)
  constructor
  · intro h
    have h0 : (z.re - a) * (b - z.re) - z.im ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hpos.ne'
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- A point `z : ℍ` lies in `rightHalfPlane (hyperbolicAxis hg)` if and only if
`z.im ^ 2 < (z.re - a) * (b - z.re)`. -/
theorem mem_rightHalfPlane_axis_iff_im_sq_lt {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) (z : ℍ) :
    z ∈ rightHalfPlane (hyperbolicAxis hg) ↔
      z.im ^ 2 < (z.re - a) * (b - z.re) := by
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_hyperbolicAxis_eq hg ha hb
  rw [mem_rightHalfPlane_iff_sideForm_pos, hform z,
    mul_pos_iff_of_pos_left (mul_pos hκ (sub_pos.mpr hab)), sub_pos]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]

/-- A point `z : ℍ` lies in `leftHalfPlane (hyperbolicAxis hg)` if and only if
`(z.re - a) * (b - z.re) < z.im ^ 2`. -/
theorem mem_leftHalfPlane_axis_iff_lt_im_sq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) (z : ℍ) :
    z ∈ leftHalfPlane (hyperbolicAxis hg) ↔
      (z.re - a) * (b - z.re) < z.im ^ 2 := by
  obtain ⟨κ, hκ, hform⟩ := exists_sideForm_hyperbolicAxis_eq hg ha hb
  rw [mem_leftHalfPlane_iff_sideForm_neg, hform z]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hpos : 0 < κ * (b - a) := mul_pos hκ (sub_pos.mpr hab)
  constructor
  · intro h
    by_contra hge
    push Not at hge
    nlinarith
  · intro h
    nlinarith

/-- Hyperbolic distance from `I` to any point `z : ℍ` on the semicircle
`z.im ^ 2 = (z.re - a) * (b - z.re)`. -/
theorem cosh_dist_I_of_im_sq_eq {a b : ℝ} {z : ℍ}
    (hz : z.im ^ 2 = (z.re - a) * (b - z.re)) :
    Real.cosh (dist UpperHalfPlane.I z) = ((a + b) * z.re + (1 - a * b)) / (2 * z.im) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have him : z.im ≠ 0 := z.im_pos.ne'
  have hsum : (0 - z.re) ^ 2 + 1 ^ 2 + z.im ^ 2 = (a + b) * z.re + (1 - a * b) := by
    nlinarith [hz]
  rw [hsum]
  field_simp [him]

end AxisGeometry

/-! ### 2. Property 5: Divergence of Endpoints and Crossing Times -/

section PropertyFive

/-- Explicit relation $e^{2 t_n} = -\gamma_n^- \gamma_n^+$ for a nested sequence. -/
theorem exp_two_mul_crossingTime {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) (n : ℕ) :
    Real.exp (2 * hγ.crossingTime n) = -hγ.repellingReal n * hγ.attractingReal n := by
  have hab : hγ.repellingReal n < hγ.attractingReal n :=
    (hγ.repellingReal_neg n).trans (hγ.attractingReal_pos n)
  have hmem := (mem_range_axis_iff_im_sq_eq (hγ.hyperbolic n) hab
    (hγ.repellingFixedPoint_eq n) (hγ.attractingFixedPoint_eq n)
    (geodesicLine tildeU0 (hγ.crossingTime n))).mp (hγ.crossingTime_mem_axis n)
  rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im] at hmem
  have hexp : Real.exp (hγ.crossingTime n) ^ 2 = Real.exp (2 * hγ.crossingTime n) := by
    rw [sq, ← Real.exp_add, two_mul]
  linarith

/-- The crossing times $(t_n)_{n \ge 0}$ of a nested sequence are strictly increasing. -/
theorem crossingTime_strictMono {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    StrictMono hγ.crossingTime := by
  intro m n hmn
  have hexp : Real.exp (2 * hγ.crossingTime m) < Real.exp (2 * hγ.crossingTime n) := by
    rw [exp_two_mul_crossingTime hγ m, exp_two_mul_crossingTime hγ n]
    have ha : 0 < -hγ.repellingReal m := neg_pos.mpr (hγ.repellingReal_neg m)
    have ha' : -hγ.repellingReal m < -hγ.repellingReal n :=
      neg_lt_neg (hγ.repellingReal_strictAnti hmn)
    have hb : 0 < hγ.attractingReal m := hγ.attractingReal_pos m
    have hb' : hγ.attractingReal m < hγ.attractingReal n := hγ.attractingReal_strictMono hmn
    nlinarith
  have hlt := Real.exp_lt_exp.mp hexp
  linarith

/-- If a semicircle `(a, b)` with `a ≤ -ε < 0 < δ ≤ b` has either `b ≤ M` or `-M ≤ a`, then its
axis passes within a uniform distance of `UpperHalfPlane.I`. -/
private lemma exists_axis_point_cosh_dist_I_le_of_side_bdd {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b ε δ M : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ha_le : a ≤ -ε) (hb_ge : δ ≤ b)
    (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ))
    (hbdd : b ≤ M ∨ -M ≤ a) :
    ∃ z ∈ Set.range (geodesicLine (hyperbolicAxis hg)),
      Real.cosh (dist UpperHalfPlane.I z) ≤ ((M + 1) ^ 2 + 2) /
        (2 * (min ε δ ^ 2 / (1 + min ε δ ^ 2))) := by
  have hab : a < b := by linarith
  set L := b - a
  set c := min ε δ
  have hc_pos : 0 < c := lt_min hε hδ
  have hL_ge : c ≤ L := by
    have : ε + δ ≤ b - a := by linarith
    have : c ≤ ε := min_le_left _ _
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le hc_pos hL_ge
  have hden_pos : 0 < 1 + L ^ 2 := by positivity
  set y : ℝ := L ^ 2 / (1 + L ^ 2)
  have hy_pos : 0 < y := div_pos (sq_pos_of_pos hL_pos) hden_pos
  have hy_le_one : y ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  have hc2_pos : 0 < 1 + c ^ 2 := by positivity
  have hy_ge : c ^ 2 / (1 + c ^ 2) ≤ y := by
    dsimp [y]
    rw [div_le_div_iff₀ hc2_pos hden_pos]
    have hsq : c ^ 2 ≤ L ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hc_pos, abs_of_pos hL_pos]; exact hL_ge)
    nlinarith
  set x : ℝ := if -M ≤ a then a + L / (1 + L ^ 2) else b - L / (1 + L ^ 2)
  have hx_mul : (x - a) * (b - x) = y ^ 2 := by
    dsimp [x, y, L]
    split_ifs <;> field_simp <;> ring
  have hx_abs : |x| ≤ M + 1 := by
    have hfrac_nonneg : 0 ≤ L / (1 + L ^ 2) := div_nonneg hL_pos.le hden_pos.le
    have hfrac_le_one : L / (1 + L ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith
    rcases hbdd with hbM | haM
    · dsimp [x]
      split_ifs with haM'
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · dsimp [x]
      rw [ite_eq_left haM]
      rw [abs_le]; constructor <;> linarith
  let z : ℍ := UpperHalfPlane.mk ⟨x, y⟩ hy_pos
  have hz_mem : z ∈ Set.range (geodesicLine (hyperbolicAxis hg)) :=
    (mem_range_axis_iff_im_sq_eq hg hab ha hb z).mpr hx_mul.symm
  refine ⟨z, hz_mem, ?_⟩
  rw [UpperHalfPlane.cosh_dist']
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, z, UpperHalfPlane.mk_re,
    UpperHalfPlane.mk_im]
  have hM_nonneg : 0 ≤ M := by
    rcases hbdd with hbM | haM <;> linarith
  have hx2 : x ^ 2 ≤ (M + 1) ^ 2 := by
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ (M + 1) ^ 2 := by gcongr
  have hnum : ((0 - x) ^ 2 + 1 ^ 2 + y ^ 2) / (2 * 1 * y) = (x ^ 2 + y ^ 2 + 1) / (2 * y) := by
    ring
  rw [hnum]
  have hnum_le : x ^ 2 + y ^ 2 + 1 ≤ (M + 1) ^ 2 + 2 := by nlinarith
  have hy_low : 0 < 2 * (c ^ 2 / (1 + c ^ 2)) := by positivity
  exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) hy_low (by linarith))

/-- **Property 5(1a)** (`arXiv:2604.02649`, Section 2): for any nested sequence
$(\gamma_n)_{n \ge 0}$, $\lim_{n \to +\infty} \gamma_n^+ = +\infty$ and
$\lim_{n \to +\infty} \gamma_n^- = -\infty$. -/
theorem tendsto_attractingReal_and_repellingReal_of_isNestedSequence
    {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    Tendsto hγ.attractingReal atTop atTop ∧ Tendsto hγ.repellingReal atTop atBot := by
  by_contra hnot
  have hbounded :
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, hγ.attractingReal n ≤ M ∨ -M ≤ hγ.repellingReal n := by
    by_cases h1 : Tendsto hγ.attractingReal atTop atTop
    · have h2 : ¬ Tendsto hγ.repellingReal atTop atBot := fun h2 ↦ hnot ⟨h1, h2⟩
      rw [tendsto_atBot] at h2
      push Not at h2
      obtain ⟨L, hL⟩ := h2
      rw [Filter.frequently_atTop] at hL
      refine ⟨max (-L) 1, by positivity, fun n ↦ Or.inr ?_⟩
      obtain ⟨k, hnk, hkL⟩ := hL n
      have hLn : L ≤ hγ.repellingReal n :=
        hkL.le.trans (hγ.repellingReal_strictAnti.antitone hnk)
      have : -L ≤ max (-L) 1 := le_max_left _ _
      linarith
    · rw [tendsto_atTop] at h1
      push Not at h1
      obtain ⟨U, hU⟩ := h1
      rw [Filter.frequently_atTop] at hU
      refine ⟨max U 1, by positivity, fun n ↦ Or.inl ?_⟩
      obtain ⟨k, hnk, hkU⟩ := hU n
      have hnU : hγ.attractingReal n ≤ U :=
        (hγ.attractingReal_strictMono.monotone hnk).trans hkU.le
      exact hnU.trans (le_max_left _ _)
  obtain ⟨M, hM, hMbdd⟩ := hbounded
  let ε : ℝ := -hγ.repellingReal 0
  let δ : ℝ := hγ.attractingReal 0
  have hε : 0 < ε := neg_pos.mpr (hγ.repellingReal_neg 0)
  have hδ : 0 < δ := hγ.attractingReal_pos 0
  set B := ((M + 1) ^ 2 + 2) / (2 * (min ε δ ^ 2 / (1 + min ε δ ^ 2)))
  have hB_ge : 1 ≤ B := by
    set c := min ε δ
    have hc_pos : 0 < c := lt_min hε hδ
    have hc2_pos : 0 < 1 + c ^ 2 := by positivity
    have h1 : 0 < c ^ 2 / (1 + c ^ 2) := div_pos (sq_pos_of_pos hc_pos) hc2_pos
    have h2 : c ^ 2 / (1 + c ^ 2) ≤ 1 := by rw [div_le_one hc2_pos]; linarith
    dsimp [B]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg M]
  set C := Real.arcosh B
  set R := 2 * C + translationLength (hγ.hyperbolic 0)
  let F := Subgroup.closure (Set.range γ)
  have : DiscreteTopology F := hγ.discrete_closure
  have hdisp (n : ℕ) : dist (((⟨γ n, Subgroup.subset_closure ⟨n, rfl⟩⟩ : F) : PSL(2, ℝ)) •
      UpperHalfPlane.I) UpperHalfPlane.I ≤ R := by
    have ha_le : hγ.repellingReal n ≤ -ε := by
      change hγ.repellingReal n ≤ -(-hγ.repellingReal 0)
      rw [neg_neg]
      exact hγ.repellingReal_strictAnti.antitone (Nat.zero_le n)
    have hb_ge : δ ≤ hγ.attractingReal n :=
      hγ.attractingReal_strictMono.monotone (Nat.zero_le n)
    obtain ⟨z, hz_mem, hz_cosh⟩ := exists_axis_point_cosh_dist_I_le_of_side_bdd (hγ.hyperbolic n)
      hε hδ ha_le hb_ge (hγ.repellingFixedPoint_eq n) (hγ.attractingFixedPoint_eq n) (hMbdd n)
    have hz_dist : dist UpperHalfPlane.I z ≤ C := by
      have hcosh_le : Real.cosh (dist UpperHalfPlane.I z) ≤ Real.cosh C := by
        dsimp [C]
        rwa [Real.cosh_arcosh hB_ge]
      have habs := Real.cosh_le_cosh.mp hcosh_le
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg hB_ge)] at habs
    have hlen : translationLength (hγ.hyperbolic n) ≤ translationLength (hγ.hyperbolic 0) :=
      hγ.translationLength_strictAnti.antitone (Nat.zero_le n)
    calc dist ((γ n) • UpperHalfPlane.I) UpperHalfPlane.I
        ≤ dist ((γ n) • UpperHalfPlane.I) ((γ n) • z) + dist ((γ n) • z) z +
            dist z UpperHalfPlane.I := by
          linarith [dist_triangle ((γ n) • UpperHalfPlane.I) ((γ n) • z) UpperHalfPlane.I,
            dist_triangle ((γ n) • z) z UpperHalfPlane.I]
      _ = dist UpperHalfPlane.I z + translationLength (hγ.hyperbolic n) +
            dist UpperHalfPlane.I z := by
          rw [(isometry_smul ℍ (γ n)).dist_eq,
            dist_smul_eq_translationLength_of_mem_axis (hγ.hyperbolic n) hz_mem,
            dist_comm z UpperHalfPlane.I]
      _ ≤ R := by dsimp [R]; linarith
  let S : Set F := {f : F | dist ((f : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ R}
  have hS_compact : IsCompact S := by
    have hpre : S = (fun f : F ↦ (f : PSL(2, ℝ)) • UpperHalfPlane.I) ⁻¹'
        Metric.closedBall UpperHalfPlane.I R := by
      ext f
      simp [S, Metric.mem_closedBall]
    rw [hpre]
    have hF_closed : IsClosed (F : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
    have hprop : IsProperMap (fun f : F ↦ (f : PSL(2, ℝ)) • UpperHalfPlane.I) :=
      isProperMap_psl_smul_I.comp hF_closed.isClosedEmbedding_subtypeVal.isProperMap
    exact hprop.isCompact_preimage (isCompact_closedBall UpperHalfPlane.I R)
  have hS_finite : S.Finite := hS_compact.finite_of_discrete
  let seq : ℕ → F := fun n ↦ ⟨γ n, Subgroup.subset_closure ⟨n, rfl⟩⟩
  have hinj : Function.Injective seq := by
    intro m n hmn
    have hγeq : γ m = γ n := congrArg Subtype.val hmn
    have hattr : hγ.attractingReal m = hγ.attractingReal n := by
      have h1 : (attractingFixedPoint (hγ.hyperbolic m) : OnePoint ℝ) =
          attractingFixedPoint (hγ.hyperbolic n) := by
        congr 1
      rw [hγ.attractingFixedPoint_eq m, hγ.attractingFixedPoint_eq n] at h1
      exact OnePoint.coe_eq_coe.mp h1
    exact hγ.attractingReal_strictMono.injective hattr
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hinj
  exact hinf (hS_finite.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hdisp n)

/-- **Property 5(1a)**: $\lim_{n \to +\infty} \gamma_n^+ = +\infty$. -/
theorem tendsto_attractingReal_atTop {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    Tendsto hγ.attractingReal atTop atTop :=
  (tendsto_attractingReal_and_repellingReal_of_isNestedSequence hγ).1

/-- **Property 5(1b)**: $\lim_{n \to +\infty} \gamma_n^- = -\infty$. -/
theorem tendsto_repellingReal_atBot {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    Tendsto hγ.repellingReal atTop atBot :=
  (tendsto_attractingReal_and_repellingReal_of_isNestedSequence hγ).2

/-- **Property 5(2)** (`arXiv:2604.02649`, Section 2): $\lim_{n \to +\infty} t_n = +\infty$. -/
theorem tendsto_crossingTime_atTop {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    Tendsto hγ.crossingTime atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ -hγ.repellingReal n) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_repellingReal_atBot hγ)
  have h2 : Tendsto hγ.attractingReal atTop atTop := tendsto_attractingReal_atTop hγ
  have hprod : Tendsto (fun n : ℕ ↦ Real.exp (2 * hγ.crossingTime n)) atTop atTop := by
    have hm := h1.atTop_mul_atTop₀ h2
    exact hm.congr fun n ↦ (exp_two_mul_crossingTime hγ n).symm
  have h2t : Tendsto (fun n : ℕ ↦ 2 * hγ.crossingTime n) atTop atTop := by
    have hlog := Real.tendsto_log_atTop.comp hprod
    exact hlog.congr fun n ↦ Real.log_exp (2 * hγ.crossingTime n)
  have hhalf : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ * (2 * hγ.crossingTime n)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) h2t
  exact hhalf.congr fun n ↦ by ring

end PropertyFive

/-! ### 3. North–South Möbius Dynamics for Hyperbolic Isometries with $\gamma^- < 0 < \gamma^+$ -/

section NorthSouthDynamics

/-- Explicit `SL(2, ℝ)` matrix sending `0 ↦ a` and `∞ ↦ b` for `a < b`. -/
noncomputable def axisMatrix {a b : ℝ} (hab : a < b) : SL(2, ℝ) :=
  let s := Real.sqrt (b - a)
  ⟨Matrix.of ![![b / s, a / s], ![1 / s, 1 / s]], by
    have hs : s ^ 2 = b - a := Real.sq_sqrt (sub_pos.mpr hab).le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne'
    simp only [Matrix.det_fin_two_of]
    field_simp [hs0]
    linarith⟩

/-- Matrix entries of `axisMatrix hab`. -/
@[simp]
theorem coe_axisMatrix {a b : ℝ} (hab : a < b) :
    (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) =
      !![b / Real.sqrt (b - a), a / Real.sqrt (b - a);
         1 / Real.sqrt (b - a), 1 / Real.sqrt (b - a)] := by
  unfold axisMatrix
  rfl

private lemma axisMatrix_psl_smul_zero {a b : ℝ} (hab : a < b) :
    ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = (a : OnePoint ℝ) := by
  rw [mk_smul_zero_eq_coe_iff]
  have hs0 : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne'
  dsimp [axisMatrix]
  refine ⟨by positivity, ?_⟩
  field_simp [hs0]

private lemma axisMatrix_psl_smul_infty {a b : ℝ} (hab : a < b) :
    ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (b : OnePoint ℝ) := by
  rw [mk_smul_infty_eq_coe_iff]
  have hs0 : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne'
  dsimp [axisMatrix]
  refine ⟨by positivity, ?_⟩
  field_simp [hs0]

private lemma axisMatrix_psl_smul_coe {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u + 1 ≠ 0) :
    ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ)) • (u : OnePoint ℝ) =
      (((b * u + a) / (u + 1) : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  have hs0 : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne'
  have hden :
      ((Matrix.SpecialLinearGroup.toGL (axisMatrix hab) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * u +
      ((Matrix.SpecialLinearGroup.toGL (axisMatrix hab) : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ≠ 0 := by
    change (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * u +
      (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0
    dsimp [axisMatrix]
    have : 1 / Real.sqrt (b - a) * u + 1 / Real.sqrt (b - a) = (u + 1) / Real.sqrt (b - a) := by
      ring
    rw [this]
    exact div_ne_zero hu hs0
  simp only [hden, ↓reduceIte]
  congr 1
  change ((axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * u +
      (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 0 1) /
      ((axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * u +
        (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = (b * u + a) / (u + 1)
  dsimp [axisMatrix]
  field_simp [hs0, hu]

private lemma axisMatrix_psl_inv_smul_coe {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ≠ b) :
    ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ • (x : OnePoint ℝ) =
      (((x - a) / (b - x) : ℝ) : OnePoint ℝ) := by
  rw [inv_smul_eq_iff]
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have hu : (x - a) / (b - x) + 1 ≠ 0 := by
    have : (x - a) / (b - x) + 1 = (b - a) / (b - x) := by
      field_simp [hbx]
      ring
    rw [this]
    exact div_ne_zero (sub_ne_zero.mpr hab.ne') hbx
  rw [axisMatrix_psl_smul_coe hab hu]
  congr 1
  rw [eq_comm, div_eq_iff hu]
  field_simp [hbx]
  ring

private lemma axisMatrix_psl_inv_smul_infty {a b : ℝ} (hab : a < b) :
    ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ • (∞ : OnePoint ℝ) =
      ((-1 : ℝ) : OnePoint ℝ) := by
  rw [inv_smul_eq_iff, eq_comm, OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]
  change (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (-1) +
    (axisMatrix hab : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0
  dsimp [axisMatrix]
  ring

/-- Explicit conjugate decomposition $\gamma = \sigma_0 \cdot \mathrm{dilation}(\ell(\gamma)) \cdot
\sigma_0^{-1}$ where $\sigma_0(0) = a$ and $\sigma_0(\infty) = b$. -/
theorem eq_axisMatrix_conj_dilation {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) :
    let σ₀ : PSL(2, ℝ) := ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))
    g = σ₀ * ((dilation (translationLength hg) : SL(2, ℝ)) : PSL(2, ℝ)) * σ₀⁻¹ := by
  intro σ₀
  have h0 : g • σ₀ • ((0 : ℝ) : OnePoint ℝ) = σ₀ • ((0 : ℝ) : OnePoint ℝ) := by
    dsimp [σ₀]
    rw [axisMatrix_psl_smul_zero hab, ← ha]
    exact smul_repellingFixedPoint hg
  have h1 : g • σ₀ • (∞ : OnePoint ℝ) = σ₀ • (∞ : OnePoint ℝ) := by
    dsimp [σ₀]
    rw [axisMatrix_psl_smul_infty hab, ← hb]
    exact smul_attractingFixedPoint hg
  obtain ⟨s, hs⟩ := exists_eq_conj_dilation_of_smul_eq_self h0 h1
  have h3' : dist (g • (hyperbolicAxis hg • UpperHalfPlane.I))
      (hyperbolicAxis hg • UpperHalfPlane.I) = translationLength hg := by
    conv_lhs => arg 1; arg 1; rw [eq_conj_dilation_translationLength hg]
    rw [dist_conj_dilation_smul_smul_I (hyperbolicAxis hg) (translationLength hg),
      abs_of_pos (translationLength_pos hg)]
  have hs_pos : 0 < s := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have h1g : g = 1 := by simpa [dilation_zero] using hs
      subst h1g
      simp at h3'
      linarith [translationLength_pos hg]
    · have hinv_eq :
          g = (σ₀ * pslS) * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * (σ₀ * pslS)⁻¹ := by
        calc g = σ₀ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ₀⁻¹ := hs
          _ = σ₀ * (pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * pslS) * σ₀⁻¹ := by
                rw [pslS_mul_dilation_mul_pslS, neg_neg]
          _ = (σ₀ * pslS) * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * (σ₀ * pslS)⁻¹ := by
                simp only [mul_inv_rev, pslS_inv, mul_assoc]
      have hattr := attractingFixedPoint_eq_of_conj_dilation (neg_pos.mpr hlt) hinv_eq hg
      dsimp [σ₀] at hattr
      rw [hb, mul_smul, pslS_smul_infty, axisMatrix_psl_smul_zero hab, OnePoint.coe_eq_coe] at hattr
      linarith
  have hlen : s = translationLength hg := by
    have h1' : dist (g • (σ₀ • UpperHalfPlane.I)) (σ₀ • UpperHalfPlane.I) = s := by
      rw [hs, dist_conj_dilation_smul_smul_I σ₀ s, abs_of_pos hs_pos]
    have h2' : translationLength hg ≤ s :=
      h1' ▸ translationLength_le_dist_smul hg (σ₀ • UpperHalfPlane.I)
    have h4' : s ≤ translationLength hg := by
      have := abs_le_dist_conj_dilation_smul σ₀ s (hyperbolicAxis hg • UpperHalfPlane.I)
      rw [← hs, abs_of_pos hs_pos, h3'] at this
      exact this
    linarith
  rwa [hlen] at hs

/-- Explicit action of `g` on `(x : OnePoint ℝ)` for `x ≥ 0` when `a < 0 < b`:
`g • x` is a strictly positive real number. -/
theorem hyperbolic_smul_coe_of_nonneg {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b)
    (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    let ℓ := translationLength hg
    let y := (a * (b - x) + b * Real.exp ℓ * (x - a)) / ((b - x) + Real.exp ℓ * (x - a))
    0 < y ∧ g • (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
  intro ℓ y
  have hab : a < b := ha_neg.trans hb_pos
  have hℓ : 0 < ℓ := translationLength_pos hg
  have hexp_gt_one : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hden : 0 < (b - x) + Real.exp ℓ * (x - a) := by
    have : (b - x) + Real.exp ℓ * (x - a) = (Real.exp ℓ - 1) * x + (b - a * Real.exp ℓ) := by ring
    rw [this]
    have h1 : 0 ≤ (Real.exp ℓ - 1) * x := mul_nonneg (sub_pos.mpr hexp_gt_one).le hx
    have h2 : 0 < b - a * Real.exp ℓ := by nlinarith [Real.exp_pos ℓ]
    linarith
  have hnum : 0 < a * (b - x) + b * Real.exp ℓ * (x - a) := by
    have : a * (b - x) + b * Real.exp ℓ * (x - a) =
        (b * Real.exp ℓ - a) * x + (-a) * b * (Real.exp ℓ - 1) := by ring
    rw [this]
    have h1 : 0 ≤ (b * Real.exp ℓ - a) * x := mul_nonneg (by nlinarith) hx
    have h2 : 0 < (-a) * b * (Real.exp ℓ - 1) :=
      mul_pos (mul_pos (neg_pos.mpr ha_neg) hb_pos) (sub_pos.mpr hexp_gt_one)
    linarith
  refine ⟨div_pos hnum hden, ?_⟩
  have hconj := eq_axisMatrix_conj_dilation hg hab ha hb
  dsimp only at hconj
  set σ₀ : PSL(2, ℝ) := ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))
  rcases eq_or_ne x b with hxb | hxb
  · rw [hxb, ← hb, smul_attractingFixedPoint hg, hb]
    congr 1
    dsimp [y]
    rw [eq_comm, div_eq_iff hden.ne', hxb]
    ring
  · have hbx : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
    rw [hconj, mul_assoc, mul_smul, mul_smul, axisMatrix_psl_inv_smul_coe hab hxb,
      dilation_smul_coe]
    have hu : Real.exp ℓ * ((x - a) / (b - x)) + 1 ≠ 0 := by
      have : Real.exp ℓ * ((x - a) / (b - x)) + 1 =
          ((b - x) + Real.exp ℓ * (x - a)) / (b - x) := by
        field_simp [hbx]
        ring
      rw [this]
      exact div_ne_zero hden.ne' hbx
    rw [axisMatrix_psl_smul_coe hab hu]
    congr 1
    dsimp [y]
    rw [div_eq_div_iff hu hden.ne']
    field_simp [hbx]
    ring

/-- Explicit image of `∞` under `g`: $g(\infty) = \frac{b e^{\ell(g)} - a}{e^{\ell(g)} - 1} > b$. -/
theorem hyperbolic_smul_infty_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) :
    let ℓ := translationLength hg
    let y := (b * Real.exp ℓ - a) / (Real.exp ℓ - 1)
    b < y ∧ g • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) := by
  intro ℓ y
  have hℓ : 0 < ℓ := translationLength_pos hg
  have hexp_gt_one : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hden : 0 < Real.exp ℓ - 1 := sub_pos.mpr hexp_gt_one
  refine ⟨?_, ?_⟩
  · dsimp [y]
    rw [lt_div_iff₀ hden]
    nlinarith
  · have hconj := eq_axisMatrix_conj_dilation hg hab ha hb
    dsimp only at hconj
    set σ₀ : PSL(2, ℝ) := ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))
    rw [hconj, mul_assoc, mul_smul, mul_smul, axisMatrix_psl_inv_smul_infty hab,
      dilation_smul_coe]
    have hu : Real.exp ℓ * (-1) + 1 ≠ 0 := by linarith
    rw [axisMatrix_psl_smul_coe hab hu]
    congr 1
    dsimp [y]
    rw [div_eq_div_iff hu hden.ne']
    ring

/-- Explicit image of `∞` under `g⁻¹`:
$g^{-1}(\infty) = \frac{a e^{\ell(g)} - b}{e^{\ell(g)} - 1} < a$. -/
theorem hyperbolic_inv_smul_infty_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) :
    let ℓ := translationLength hg
    let y := (a * Real.exp ℓ - b) / (Real.exp ℓ - 1)
    y < a ∧ g⁻¹ • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) := by
  intro ℓ y
  have hℓ : 0 < ℓ := translationLength_pos hg
  have hexp_gt_one : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hden : 0 < Real.exp ℓ - 1 := sub_pos.mpr hexp_gt_one
  refine ⟨?_, ?_⟩
  · dsimp [y]
    rw [div_lt_iff₀ hden]
    nlinarith
  · have hconj := eq_axisMatrix_conj_dilation hg hab ha hb
    dsimp only at hconj
    set σ₀ : PSL(2, ℝ) := ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))
    have hinv : g⁻¹ = σ₀ * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ₀⁻¹ := by
      rw [hconj]
      simp only [mul_inv_rev, inv_inv, ← QuotientGroup.mk_inv, dilation_inv, mul_assoc]
      rfl
    rw [hinv, mul_assoc, mul_smul, mul_smul, axisMatrix_psl_inv_smul_infty hab,
      dilation_smul_coe]
    have hexp_neg_lt_one : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hℓ)
    have hu : Real.exp (-ℓ) * (-1) + 1 ≠ 0 := by linarith
    rw [axisMatrix_psl_smul_coe hab hu]
    congr 1
    dsimp [y]
    have hprod : Real.exp ℓ * Real.exp (-ℓ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_eq_div_iff hu hden.ne']
    linear_combination (a - b) * hprod

/-- Explicit image of `0` under `g⁻¹`: $a < g^{-1}(0) < 0$ when $a < 0 < b$. -/
theorem hyperbolic_inv_smul_zero_eq {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b)
    (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) :
    let ℓ := translationLength hg
    let y := a * b * (Real.exp ℓ - 1) / (b * Real.exp ℓ - a)
    a < y ∧ y < 0 ∧ g⁻¹ • ((0 : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ) := by
  intro ℓ y
  have hab : a < b := ha_neg.trans hb_pos
  have hℓ : 0 < ℓ := translationLength_pos hg
  have hexp_gt_one : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hden : 0 < b * Real.exp ℓ - a := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [y]
    rw [lt_div_iff₀ hden]
    nlinarith
  · dsimp [y]
    refine div_neg_of_neg_of_pos ?_ hden
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha_neg hb_pos) (sub_pos.mpr hexp_gt_one)
  · have hconj := eq_axisMatrix_conj_dilation hg hab ha hb
    dsimp only at hconj
    set σ₀ : PSL(2, ℝ) := ((axisMatrix hab : SL(2, ℝ)) : PSL(2, ℝ))
    have hinv : g⁻¹ = σ₀ * ((dilation (-ℓ) : SL(2, ℝ)) : PSL(2, ℝ)) * σ₀⁻¹ := by
      rw [hconj]
      simp only [mul_inv_rev, inv_inv, ← QuotientGroup.mk_inv, dilation_inv, mul_assoc]
      rfl
    rw [hinv, mul_assoc, mul_smul, mul_smul, axisMatrix_psl_inv_smul_coe hab hb_pos.ne,
      dilation_smul_coe]
    have hexp_neg_pos : 0 < Real.exp (-ℓ) := Real.exp_pos (-ℓ)
    have hprod : Real.exp ℓ * Real.exp (-ℓ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hu : Real.exp (-ℓ) * ((0 - a) / (b - 0)) + 1 ≠ 0 := by
      have : Real.exp (-ℓ) * ((0 - a) / (b - 0)) + 1 =
          (b * Real.exp ℓ - a) / (b * Real.exp ℓ) := by
        rw [eq_comm, div_eq_iff (mul_pos hb_pos (Real.exp_pos ℓ)).ne']
        field_simp [hb_pos.ne']
        linear_combination a * b * hprod
      rw [this]
      exact div_ne_zero hden.ne' (mul_pos hb_pos (Real.exp_pos ℓ)).ne'
    rw [axisMatrix_psl_smul_coe hab hu]
    congr 1
    dsimp [y]
    rw [div_eq_div_iff hu hden.ne']
    field_simp [hb_pos.ne']
    linear_combination (a ^ 2 * b - a * b ^ 2) * hprod

/-- Strict monotonicity of the real action of `g` on `[0, +∞)`, together with the upper bound
`g • x < g • ∞` for every `x ≥ 0`. -/
theorem hyperbolic_smul_strictMono_nonneg {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) :
    let f : ℝ → ℝ := fun x ↦
      (a * (b - x) + b * Real.exp (translationLength hg) * (x - a)) /
        ((b - x) + Real.exp (translationLength hg) * (x - a))
    StrictMonoOn f (Set.Ici 0) ∧
      ∀ x ≥ 0, f x < (b * Real.exp (translationLength hg) - a) /
        (Real.exp (translationLength hg) - 1) := by
  intro f
  set ℓ := translationLength hg
  have hab : a < b := ha_neg.trans hb_pos
  have hℓ : 0 < ℓ := translationLength_pos hg
  have hexp_gt_one : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hden (x : ℝ) (hx : 0 ≤ x) : 0 < (b - x) + Real.exp ℓ * (x - a) := by
    have : (b - x) + Real.exp ℓ * (x - a) = (Real.exp ℓ - 1) * x + (b - a * Real.exp ℓ) := by ring
    rw [this]
    have h1 : 0 ≤ (Real.exp ℓ - 1) * x := mul_nonneg (sub_pos.mpr hexp_gt_one).le hx
    have h2 : 0 < b - a * Real.exp ℓ := by nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hdx := hden x hx
    have hdy := hden y hy
    dsimp [f]
    rw [div_lt_div_iff₀ hdx hdy]
    have hdiff :
        (a * (b - y) + b * Real.exp ℓ * (y - a)) * ((b - x) + Real.exp ℓ * (x - a)) -
          (a * (b - x) + b * Real.exp ℓ * (x - a)) * ((b - y) + Real.exp ℓ * (y - a)) =
        (b - a) ^ 2 * Real.exp ℓ * (y - x) := by ring
    have hpos : 0 < (b - a) ^ 2 * Real.exp ℓ * (y - x) :=
      mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hab)) (Real.exp_pos ℓ)) (sub_pos.mpr hxy)
    linarith
  · intro x hx
    have hdx := hden x hx
    have hden' : 0 < Real.exp ℓ - 1 := sub_pos.mpr hexp_gt_one
    dsimp [f]
    rw [div_lt_div_iff₀ hdx hden']
    have hdiff :
        (b * Real.exp ℓ - a) * ((b - x) + Real.exp ℓ * (x - a)) -
          (a * (b - x) + b * Real.exp ℓ * (x - a)) * (Real.exp ℓ - 1) =
        (b - a) ^ 2 * Real.exp ℓ := by ring
    have hpos : 0 < (b - a) ^ 2 * Real.exp ℓ :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hab)) (Real.exp_pos ℓ)
    linarith

/-- If `x > b`, then `g • x > b` as well. -/
theorem hyperbolic_smul_gt_attractingReal {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) {x : ℝ} (hx : b < x) :
    b < (a * (b - x) + b * Real.exp (translationLength hg) * (x - a)) /
      ((b - x) + Real.exp (translationLength hg) * (x - a)) := by
  set ℓ := translationLength hg
  have hab : a < b := ha_neg.trans hb_pos
  have hℓ : 0 < ℓ := translationLength_pos hg
  have hexp_gt_one : 1 < Real.exp ℓ := Real.one_lt_exp_iff.mpr hℓ
  have hx0 : 0 ≤ x := by linarith
  have hden : 0 < (b - x) + Real.exp ℓ * (x - a) := by
    have : (b - x) + Real.exp ℓ * (x - a) = (Real.exp ℓ - 1) * x + (b - a * Real.exp ℓ) := by ring
    rw [this]
    have h1 : 0 ≤ (Real.exp ℓ - 1) * x := mul_nonneg (sub_pos.mpr hexp_gt_one).le hx0
    have h2 : 0 < b - a * Real.exp ℓ := by nlinarith
    linarith
  rw [lt_div_iff₀ hden]
  have hdiff :
      (a * (b - x) + b * Real.exp ℓ * (x - a)) - b * ((b - x) + Real.exp ℓ * (x - a)) =
      (b - a) * (x - b) := by ring
  have hpos : 0 < (b - a) * (x - b) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hx)
  linarith

end NorthSouthDynamics

end Papers.arxiv_2604_02649
