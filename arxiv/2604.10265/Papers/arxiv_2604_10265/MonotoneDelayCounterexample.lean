module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2604_10265.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Global Uniqueness in Proposition 2

Explicit scalar counterexample demonstrating that Proposition 2 of
Rezounenko (`arXiv:2604.10265v1`, Section 3, lines 781–793) holds **locally** on
$[-h, \min(\widehat{\alpha}, T_1, T_2)]$ (as formalized in
`Papers.arxiv_2604_10265.proposition2_local_uniqueness`), rather than globally on $[-h, T]$
for arbitrary $T > 0$:

* Domain $D = (-1, 1) \subseteq \mathbb{R}$, delay bound $h = 2$, horizon $T = 3/4$;
* Globally affine right-hand side $F(x, y) = -1 + 2y$ and globally affine delay $g(x) = 1 - x$
  ($g'(x) = -1$), mapping $D$ into $[0, 2]$;
* Continuous initial function $\varphi \colon [-2, 0] \to D$ given by $\varphi(\theta) = 1/2$ on
  $[-2, -1]$, $\varphi(\theta) = \sqrt{-3/4 - \theta}$ on $[-1, -3/4]$,
  $\varphi(\theta) = \sqrt{\theta + 3/4}$ on $[-3/4, -1/2]$, and $\varphi(\theta) = -\theta$ on
  $[-1/2, 0]$;
* At $t = 0$, $\varphi(0) = 0$, $g(\varphi(0)) = 1$, $\varphi(-g(\varphi(0))) = 1/2$, and
  $\langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle = (-1)\cdot 0 = 0 \neq 1$,
  satisfying condition (15);
* Both solutions follow $x(t) = -t^2$ on $[0, 1/2]$ (where $s(t) = -1 + t - t^2 \in [-1, -3/4]$),
  reaching $x(1/2) = -1/4$ and $s(1/2) = -3/4$ with $\dot{s}(1/2) = 0$ (violating (15) at the
  later time $t = 1/2$), where they bifurcate into a red branch $x_{\mathrm{red}}(t) = -1/4 -
  (t - 1/2)$ ($s_{\mathrm{red}}(t) \equiv -3/4$) and a yellow branch $x_{\mathrm{yel}}(t) = -1/4 -
  (t - 1/2) + (t - 1/2)^2$ ($s_{\mathrm{yel}}(t) = -3/4 + (t - 1/2)^2$).

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* `prop2CounterDomain`, `prop2CounterRHS`, `prop2CounterDelay`, `prop2CounterIC`
* `prop2CounterRed`, `prop2CounterYellow`
* `prop2Counter_nonunique`

## Source correspondence

- Source preprint: `20260330_Rezounenko_SDD-nonuniq_5-preprint.tex`
  (`arXiv:2604.10265v1`), Section 3 Proposition 2 (`\label{sdd-AR-prop2}`, lines 781–793) and
  Section 4 Item 2(c) (line 884).
- Companion erratum entry: `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2604_10265

section Prop2Counterexample

/-- Open state domain $D = (-1, 1) \subseteq \mathbb{R}$ for the global Proposition 2
counterexample. -/
def prop2CounterDomain : Set ℝ := Ioo (-1) 1

/-- Globally affine right-hand side $F(x, y) = -1 + 2y$ on $\mathbb{R} \times \mathbb{R}$. -/
def prop2CounterRHS (_x y : ℝ) : ℝ := -1 + 2 * y

/-- Globally affine state-dependent delay $g(x) = 1 - x$, mapping $(-1, 1)$ into $[0, 2]$. -/
def prop2CounterDelay (x : ℝ) : ℝ := 1 - x

/-- Continuous initial history $\varphi \colon [-2, 0] \to (-1, 1)$ with a square-root cusp at
$\theta = -3/4$ and $\varphi(0) = 0$, $\varphi(-1) = 1/2$. -/
noncomputable def prop2CounterIC (θ : ℝ) : ℝ :=
  if θ ≤ -1 then 1 / 2
  else if θ ≤ -3 / 4 then Real.sqrt (-3 / 4 - θ)
  else if θ ≤ -1 / 2 then Real.sqrt (θ + 3 / 4)
  else -θ

/-- First global solution $x_{\mathrm{red}}$ on $[-2, 3/4]$, following $-t^2$ on $[0, 1/2]$ and
branching linearly as $-1/4 - (t - 1/2)$ on $[1/2, 3/4]$ with constant delayed argument
$s_{\mathrm{red}}(t) = -3/4$. -/
noncomputable def prop2CounterRed (t : ℝ) : ℝ :=
  if t ≤ 0 then prop2CounterIC t
  else if t ≤ 1 / 2 then -t ^ 2
  else -1 / 4 - (t - 1 / 2)

/-- Second global solution $x_{\mathrm{yel}}$ on $[-2, 3/4]$, agreeing with $x_{\mathrm{red}}$ on
$[-2, 1/2]$ and branching quadratically as $-1/4 - (t - 1/2) + (t - 1/2)^2$ on $[1/2, 3/4]$. -/
noncomputable def prop2CounterYellow (t : ℝ) : ℝ :=
  if t ≤ 0 then prop2CounterIC t
  else if t ≤ 1 / 2 then -t ^ 2
  else -1 / 4 - (t - 1 / 2) + (t - 1 / 2) ^ 2

private lemma prop2CounterIC_of_le_m1 {θ : ℝ} (h1 : θ ≤ -1) :
    prop2CounterIC θ = 1 / 2 := by
  simp only [prop2CounterIC, h1, ↓reduceIte]

private lemma prop2CounterIC_of_mem_Icc_m1_m34 {θ : ℝ} (h1 : -1 ≤ θ) (h2 : θ ≤ -3 / 4) :
    prop2CounterIC θ = Real.sqrt (-3 / 4 - θ) := by
  simp only [prop2CounterIC]
  split_ifs with hle1
  · have hθ_eq : θ = -1 := le_antisymm hle1 h1
    subst hθ_eq
    have hq : -3 / 4 - (-1 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]
  · rfl

private lemma prop2CounterIC_of_mem_Icc_m34_m12 {θ : ℝ} (h1 : -3 / 4 ≤ θ) (h2 : θ ≤ -1 / 2) :
    prop2CounterIC θ = Real.sqrt (θ + 3 / 4) := by
  simp only [prop2CounterIC]
  split_ifs with hle1 hle2
  · linarith
  · have hθ_eq : θ = -3 / 4 := le_antisymm hle2 h1
    subst hθ_eq
    norm_num
  · rfl

private lemma prop2CounterIC_of_mem_Icc_m12_zero {θ : ℝ} (h1 : -1 / 2 ≤ θ) :
    prop2CounterIC θ = -θ := by
  simp only [prop2CounterIC]
  split_ifs with hle1 hle2 hle3
  · linarith
  · linarith
  · have hθ_eq : θ = -1 / 2 := le_antisymm hle3 h1
    subst hθ_eq
    have hq : (-1 / 2 : ℝ) + 3 / 4 = (1 / 2) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]
    norm_num
  · rfl

private lemma prop2CounterRed_of_Icc_zero_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    prop2CounterRed t = -t ^ 2 := by
  simp only [prop2CounterRed]
  split_ifs with h0
  · have ht_eq : t = 0 := le_antisymm h0 ht0
    subst ht_eq
    rw [prop2CounterIC_of_mem_Icc_m12_zero (by norm_num)]
    norm_num
  · rfl

private lemma prop2CounterRed_of_gt_half {t : ℝ} (ht1 : 1 / 2 < t) :
    prop2CounterRed t = -1 / 4 - (t - 1 / 2) := by
  simp only [prop2CounterRed, show ¬t ≤ 0 by linarith, show ¬t ≤ 1 / 2 by linarith, ↓reduceIte]

private lemma prop2CounterYellow_of_Icc_zero_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    prop2CounterYellow t = -t ^ 2 := by
  simp only [prop2CounterYellow]
  split_ifs with h0
  · have ht_eq : t = 0 := le_antisymm h0 ht0
    subst ht_eq
    rw [prop2CounterIC_of_mem_Icc_m12_zero (by norm_num)]
    norm_num
  · rfl

private lemma prop2CounterYellow_of_gt_half {t : ℝ} (ht1 : 1 / 2 < t) :
    prop2CounterYellow t = -1 / 4 - (t - 1 / 2) + (t - 1 / 2) ^ 2 := by
  simp only [prop2CounterYellow, show ¬t ≤ 0 by linarith, show ¬t ≤ 1 / 2 by linarith, ↓reduceIte]

lemma prop2CounterDomain_isOpen : IsOpen prop2CounterDomain := isOpen_Ioo

lemma prop2CounterDelay_mapsTo : MapsTo prop2CounterDelay prop2CounterDomain (Icc 0 2) := by
  intro x hx
  simp only [prop2CounterDomain, mem_Ioo] at hx
  simp only [prop2CounterDelay, mem_Icc]
  constructor <;> linarith

lemma prop2CounterDelay_hasGradientAt (x : ℝ) : HasGradientAt prop2CounterDelay (-1 : ℝ) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasDerivAt prop2CounterDelay (-1 : ℝ) x := (hasDerivAt_id x).const_sub (1 : ℝ)
  convert hd.hasFDerivAt using 1
  ext
  simp

lemma prop2CounterDelay_deriv_lipschitz :
    LocallyLipschitzOn prop2CounterDomain (fun _ : ℝ ↦ (-1 : ℝ)) :=
  fun _ _ ↦ ⟨0, univ, Filter.univ_mem, (LipschitzWith.const (-1 : ℝ)).lipschitzOnWith⟩

lemma prop2CounterRHS_lipschitz :
    LocallyLipschitzOn (prop2CounterDomain ×ˢ prop2CounterDomain)
      (Function.uncurry prop2CounterRHS) := by
  have hlip : LipschitzWith 2 (Function.uncurry prop2CounterRHS) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simp only [Function.uncurry, prop2CounterRHS, Real.dist_eq, Prod.dist_eq, NNReal.coe_ofNat]
    have h1 : |(-1 + 2 * p.2) - (-1 + 2 * q.2)| = 2 * |p.2 - q.2| := by
      have : (-1 + 2 * p.2) - (-1 + 2 * q.2) = 2 * (p.2 - q.2) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  exact fun _ _ ↦ ⟨2, univ, Filter.univ_mem, hlip.lipschitzOnWith⟩

lemma prop2CounterIC_continuousOn : ContinuousOn prop2CounterIC (Icc (-2) 0) := by
  have h1 : ContinuousOn prop2CounterIC (Icc (-2) (-1)) :=
    continuousOn_const.congr fun _ hθ ↦ prop2CounterIC_of_le_m1 hθ.2
  have h2 : ContinuousOn prop2CounterIC (Icc (-1) (-3 / 4)) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)).congr
      fun _ hθ ↦ prop2CounterIC_of_mem_Icc_m1_m34 hθ.1 hθ.2
  have h3 : ContinuousOn prop2CounterIC (Icc (-3 / 4) (-1 / 2)) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.add continuousOn_const)).congr
      fun _ hθ ↦ prop2CounterIC_of_mem_Icc_m34_m12 hθ.1 hθ.2
  have h4 : ContinuousOn prop2CounterIC (Icc (-1 / 2) 0) :=
    continuousOn_neg.congr fun _ hθ ↦ prop2CounterIC_of_mem_Icc_m12_zero hθ.1
  have h12 : ContinuousOn prop2CounterIC (Icc (-2) (-3 / 4)) := by
    rw [← Icc_union_Icc_eq_Icc (b := -1) (by norm_num) (by norm_num)]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have h123 : ContinuousOn prop2CounterIC (Icc (-2) (-1 / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (b := -3 / 4) (by norm_num) (by norm_num)]
    exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (b := -1 / 2) (by norm_num) (by norm_num)]
  exact h123.union_of_isClosed h4 isClosed_Icc isClosed_Icc

lemma prop2CounterIC_mapsTo : MapsTo prop2CounterIC (Icc (-2) 0) prop2CounterDomain := by
  intro θ hθ
  simp only [prop2CounterDomain, mem_Ioo, prop2CounterIC]
  split_ifs with h1 h2 h3
  · norm_num
  · constructor
    · linarith [Real.sqrt_nonneg (-3 / 4 - θ)]
    · rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith [hθ.1])
  · constructor
    · linarith [Real.sqrt_nonneg (θ + 3 / 4)]
    · rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  · constructor <;> linarith [hθ.2]

/-- Condition (15) holds at $t = 0$:
$\langle g'(\varphi(0)), F(\varphi(0), \varphi(-g(\varphi(0)))) \rangle = (-1) \cdot 0
= 0 \neq 1$. -/
theorem prop2Counter_cond15 :
    ⟪(-1 : ℝ), prop2CounterRHS (prop2CounterIC 0)
      (prop2CounterIC (-prop2CounterDelay (prop2CounterIC 0)))⟫ ≠ 1 := by
  have h0 : prop2CounterIC 0 = 0 := by
    rw [prop2CounterIC_of_mem_Icc_m12_zero (by norm_num)]
    norm_num
  have hd : prop2CounterDelay 0 = 1 := by simp [prop2CounterDelay]
  have hm1 : prop2CounterIC (-1) = 1 / 2 := prop2CounterIC_of_le_m1 le_rfl
  rw [h0, hd, hm1]
  simp [prop2CounterRHS]

private lemma prop2CounterRed_mapsTo :
    MapsTo prop2CounterRed (Icc (-2) (3 / 4)) prop2CounterDomain := by
  intro t ht
  simp only [prop2CounterRed]
  split_ifs with h0 h1
  · exact prop2CounterIC_mapsTo ⟨ht.1, h0⟩
  · simp only [prop2CounterDomain, mem_Ioo]
    constructor <;> nlinarith
  · simp only [prop2CounterDomain, mem_Ioo]
    constructor <;> linarith [ht.2]

private lemma prop2CounterYellow_mapsTo :
    MapsTo prop2CounterYellow (Icc (-2) (3 / 4)) prop2CounterDomain := by
  intro t ht
  simp only [prop2CounterYellow]
  split_ifs with h0 h1
  · exact prop2CounterIC_mapsTo ⟨ht.1, h0⟩
  · simp only [prop2CounterDomain, mem_Ioo]
    constructor <;> nlinarith
  · simp only [prop2CounterDomain, mem_Ioo]
    constructor <;> nlinarith [ht.2]

private lemma prop2CounterRed_continuousOn : ContinuousOn prop2CounterRed (Icc (-2) (3 / 4)) := by
  have h1 : ContinuousOn prop2CounterRed (Icc (-2) 0) :=
    prop2CounterIC_continuousOn.congr fun t ht ↦ by simp [prop2CounterRed, ht.2]
  have h2 : ContinuousOn prop2CounterRed (Icc 0 (1 / 2)) :=
    (continuousOn_id.pow 2).neg.congr fun _ ht ↦ prop2CounterRed_of_Icc_zero_half ht.1 ht.2
  have h3 : ContinuousOn prop2CounterRed (Icc (1 / 2) (3 / 4)) :=
    ((continuousOn_const (c := (-1 / 4 : ℝ))).sub
      (continuousOn_id.sub (continuousOn_const (c := (1 / 2 : ℝ))))).congr fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rw [prop2CounterRed_of_Icc_zero_half (by norm_num) le_rfl]
        norm_num
      · exact prop2CounterRed_of_gt_half hgt
  have h12 : ContinuousOn prop2CounterRed (Icc (-2) (1 / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (b := 0) (by norm_num) (by norm_num)]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (b := 1 / 2) (by norm_num) (by norm_num)]
  exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc

private lemma prop2CounterYellow_continuousOn :
    ContinuousOn prop2CounterYellow (Icc (-2) (3 / 4)) := by
  have h1 : ContinuousOn prop2CounterYellow (Icc (-2) 0) :=
    prop2CounterIC_continuousOn.congr fun t ht ↦ by simp [prop2CounterYellow, ht.2]
  have h2 : ContinuousOn prop2CounterYellow (Icc 0 (1 / 2)) :=
    (continuousOn_id.pow 2).neg.congr fun _ ht ↦ prop2CounterYellow_of_Icc_zero_half ht.1 ht.2
  have h3 : ContinuousOn prop2CounterYellow (Icc (1 / 2) (3 / 4)) :=
    (((continuousOn_const (c := (-1 / 4 : ℝ))).sub
      (continuousOn_id.sub (continuousOn_const (c := (1 / 2 : ℝ))))).add
      ((continuousOn_id.sub (continuousOn_const (c := (1 / 2 : ℝ)))).pow 2)).congr fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rw [prop2CounterYellow_of_Icc_zero_half (by norm_num) le_rfl]
        norm_num
      · exact prop2CounterYellow_of_gt_half hgt
  have h12 : ContinuousOn prop2CounterYellow (Icc (-2) (1 / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (b := 0) (by norm_num) (by norm_num)]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (b := 1 / 2) (by norm_num) (by norm_num)]
  exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc

/-- First global solution $x_{\mathrm{red}}$ is an SDD solution on $[-2, 3/4]$. -/
theorem prop2CounterRed_isSDDSolOn :
    IsSDDSolOn prop2CounterDomain prop2CounterRHS prop2CounterDelay 2 prop2CounterIC (3 / 4)
      prop2CounterRed := by
  refine IsSDDSolOn.of_mapsTo_Icc (by norm_num) prop2CounterDelay_mapsTo
    (fun θ hθ ↦ by simp [prop2CounterRed, hθ.2])
    prop2CounterRed_continuousOn prop2CounterRed_mapsTo fun t ht ↦ ?_
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hright : HasDerivWithinAt prop2CounterRed (-2 * t) (Ici t) t := by
      have hd_quad : HasDerivAt (fun τ : ℝ ↦ -τ ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).neg using 1
        ring
      refine hd_quad.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (prop2CounterRed_of_Icc_zero_half ht.1 hlt.le)
      filter_upwards [Ico_mem_nhdsGE hlt] with τ hτ
      exact prop2CounterRed_of_Icc_zero_half (ht.1.trans hτ.1) hτ.2.le
    have hxt := prop2CounterRed_of_Icc_zero_half ht.1 hlt.le
    have hs_eq : sddDelayedArg prop2CounterDelay prop2CounterRed t = -1 + t - t ^ 2 := by
      simp only [sddDelayedArg_apply, prop2CounterDelay, hxt]; ring
    have hs_ge_m1 : -1 ≤ sddDelayedArg prop2CounterDelay prop2CounterRed t := by
      rw [hs_eq]; nlinarith [ht.1]
    have hs_le_m34 : sddDelayedArg prop2CounterDelay prop2CounterRed t ≤ -3 / 4 := by
      rw [hs_eq]; nlinarith
    have hφ_s :
        prop2CounterRed (sddDelayedArg prop2CounterDelay prop2CounterRed t) = 1 / 2 - t := by
      have hs_nonpos : sddDelayedArg prop2CounterDelay prop2CounterRed t ≤ 0 := by linarith
      simp only [prop2CounterRed, hs_nonpos, ↓reduceIte]
      rw [prop2CounterIC_of_mem_Icc_m1_m34 hs_ge_m1 hs_le_m34, hs_eq]
      have harg : -3 / 4 - (-1 + t - t ^ 2) = (1 / 2 - t) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by linarith)]
    have hrhs : prop2CounterRHS (prop2CounterRed t)
        (prop2CounterRed (sddDelayedArg prop2CounterDelay prop2CounterRed t)) = -2 * t := by
      rw [hφ_s]; simp only [prop2CounterRHS]; ring
    rwa [hrhs]
  · have hright : HasDerivWithinAt prop2CounterRed (-1 : ℝ) (Ici (1 / 2)) (1 / 2) := by
      have hd_lin : HasDerivAt (fun τ : ℝ ↦ -1 / 4 - (τ - 1 / 2)) (-1 : ℝ) (1 / 2) := by
        simpa using ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_sub (-1 / 4 : ℝ)
      refine hd_lin.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by rw [prop2CounterRed_of_Icc_zero_half (by norm_num) le_rfl]; norm_num)
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 1 / 2 ≤ τ)
      rcases eq_or_lt_of_le hτ with rfl | hgt
      · rw [prop2CounterRed_of_Icc_zero_half (by norm_num) le_rfl]; norm_num
      · exact prop2CounterRed_of_gt_half hgt
    have hxt : prop2CounterRed (1 / 2) = -1 / 4 := by
      rw [prop2CounterRed_of_Icc_zero_half (by norm_num) le_rfl]; norm_num
    have hs_eq : sddDelayedArg prop2CounterDelay prop2CounterRed (1 / 2) = -3 / 4 := by
      simp only [sddDelayedArg_apply, prop2CounterDelay, hxt]; norm_num
    have hrhs : prop2CounterRHS (prop2CounterRed (1 / 2))
        (prop2CounterRed (sddDelayedArg prop2CounterDelay prop2CounterRed (1 / 2))) = -1 := by
      rw [hs_eq]
      simp only [prop2CounterRed, show (-3 / 4 : ℝ) ≤ 0 by norm_num, ↓reduceIte,
        prop2CounterIC_of_mem_Icc_m1_m34 (by norm_num) le_rfl, prop2CounterRHS]
      norm_num
    rwa [hrhs]
  · have hright : HasDerivWithinAt prop2CounterRed (-1 : ℝ) (Ici t) t := by
      have hd_lin : HasDerivAt (fun τ : ℝ ↦ -1 / 4 - (τ - 1 / 2)) (-1 : ℝ) t := by
        simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_sub (-1 / 4 : ℝ)
      refine hd_lin.hasDerivWithinAt.congr_of_eventuallyEq ?_ (prop2CounterRed_of_gt_half hgt)
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : t ≤ τ)
      exact prop2CounterRed_of_gt_half (hgt.trans_le hτ)
    have hxt := prop2CounterRed_of_gt_half hgt
    have hs_eq : sddDelayedArg prop2CounterDelay prop2CounterRed t = -3 / 4 := by
      simp only [sddDelayedArg_apply, prop2CounterDelay, hxt]; ring
    have hrhs : prop2CounterRHS (prop2CounterRed t)
        (prop2CounterRed (sddDelayedArg prop2CounterDelay prop2CounterRed t)) = -1 := by
      rw [hs_eq]
      simp only [prop2CounterRed, show (-3 / 4 : ℝ) ≤ 0 by norm_num, ↓reduceIte,
        prop2CounterIC_of_mem_Icc_m1_m34 (by norm_num) le_rfl, prop2CounterRHS]
      norm_num
    rwa [hrhs]

/-- Second global solution $x_{\mathrm{yel}}$ is an SDD solution on $[-2, 3/4]$. -/
theorem prop2CounterYellow_isSDDSolOn :
    IsSDDSolOn prop2CounterDomain prop2CounterRHS prop2CounterDelay 2 prop2CounterIC (3 / 4)
      prop2CounterYellow := by
  refine IsSDDSolOn.of_mapsTo_Icc (by norm_num) prop2CounterDelay_mapsTo
    (fun θ hθ ↦ by simp [prop2CounterYellow, hθ.2])
    prop2CounterYellow_continuousOn prop2CounterYellow_mapsTo fun t ht ↦ ?_
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hright : HasDerivWithinAt prop2CounterYellow (-2 * t) (Ici t) t := by
      have hd_quad : HasDerivAt (fun τ : ℝ ↦ -τ ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).neg using 1
        ring
      refine hd_quad.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (prop2CounterYellow_of_Icc_zero_half ht.1 hlt.le)
      filter_upwards [Ico_mem_nhdsGE hlt] with τ hτ
      exact prop2CounterYellow_of_Icc_zero_half (ht.1.trans hτ.1) hτ.2.le
    have hxt := prop2CounterYellow_of_Icc_zero_half ht.1 hlt.le
    have hs_eq : sddDelayedArg prop2CounterDelay prop2CounterYellow t = -1 + t - t ^ 2 := by
      simp only [sddDelayedArg_apply, prop2CounterDelay, hxt]; ring
    have hs_ge_m1 : -1 ≤ sddDelayedArg prop2CounterDelay prop2CounterYellow t := by
      rw [hs_eq]; nlinarith [ht.1]
    have hs_le_m34 : sddDelayedArg prop2CounterDelay prop2CounterYellow t ≤ -3 / 4 := by
      rw [hs_eq]; nlinarith
    have hφ_s : prop2CounterYellow (sddDelayedArg prop2CounterDelay prop2CounterYellow t) =
        1 / 2 - t := by
      have hs_nonpos : sddDelayedArg prop2CounterDelay prop2CounterYellow t ≤ 0 := by linarith
      simp only [prop2CounterYellow, hs_nonpos, ↓reduceIte]
      rw [prop2CounterIC_of_mem_Icc_m1_m34 hs_ge_m1 hs_le_m34, hs_eq]
      have harg : -3 / 4 - (-1 + t - t ^ 2) = (1 / 2 - t) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by linarith)]
    have hrhs : prop2CounterRHS (prop2CounterYellow t)
        (prop2CounterYellow (sddDelayedArg prop2CounterDelay prop2CounterYellow t)) = -2 * t := by
      rw [hφ_s]; simp only [prop2CounterRHS]; ring
    rwa [hrhs]
  · have hright : HasDerivWithinAt prop2CounterYellow (-1 : ℝ) (Ici (1 / 2)) (1 / 2) := by
      have hd_poly : HasDerivAt (fun τ : ℝ ↦ -1 / 4 - (τ - 1 / 2) + (τ - 1 / 2) ^ 2)
          (-1 : ℝ) (1 / 2) := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ - 1 / 2) 1 (1 / 2) :=
          (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
        convert (h1.const_sub (-1 / 4 : ℝ)).add (h1.pow 2) using 1
        norm_num
      refine hd_poly.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by rw [prop2CounterYellow_of_Icc_zero_half (by norm_num) le_rfl]; norm_num)
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 1 / 2 ≤ τ)
      rcases eq_or_lt_of_le hτ with rfl | hgt
      · rw [prop2CounterYellow_of_Icc_zero_half (by norm_num) le_rfl]; norm_num
      · exact prop2CounterYellow_of_gt_half hgt
    have hxt : prop2CounterYellow (1 / 2) = -1 / 4 := by
      rw [prop2CounterYellow_of_Icc_zero_half (by norm_num) le_rfl]; norm_num
    have hs_eq : sddDelayedArg prop2CounterDelay prop2CounterYellow (1 / 2) = -3 / 4 := by
      simp only [sddDelayedArg_apply, prop2CounterDelay, hxt]; norm_num
    have hrhs : prop2CounterRHS (prop2CounterYellow (1 / 2))
        (prop2CounterYellow (sddDelayedArg prop2CounterDelay prop2CounterYellow (1 / 2))) = -1 := by
      rw [hs_eq]
      simp only [prop2CounterYellow, show (-3 / 4 : ℝ) ≤ 0 by norm_num, ↓reduceIte,
        prop2CounterIC_of_mem_Icc_m1_m34 (by norm_num) le_rfl, prop2CounterRHS]
      norm_num
    rwa [hrhs]
  · have hright : HasDerivWithinAt prop2CounterYellow (-1 + 2 * (t - 1 / 2)) (Ici t) t := by
      have hd_poly : HasDerivAt (fun τ : ℝ ↦ -1 / 4 - (τ - 1 / 2) + (τ - 1 / 2) ^ 2)
          (-1 + 2 * (t - 1 / 2)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ - 1 / 2) 1 t := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
        convert (h1.const_sub (-1 / 4 : ℝ)).add (h1.pow 2) using 1
        ring
      refine hd_poly.hasDerivWithinAt.congr_of_eventuallyEq ?_ (prop2CounterYellow_of_gt_half hgt)
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : t ≤ τ)
      exact prop2CounterYellow_of_gt_half (hgt.trans_le hτ)
    have hxt := prop2CounterYellow_of_gt_half hgt
    have hs_eq : sddDelayedArg prop2CounterDelay prop2CounterYellow t =
        -3 / 4 + (t - 1 / 2) ^ 2 := by
      simp only [sddDelayedArg_apply, prop2CounterDelay, hxt]; ring
    have hs_ge_m34 : -3 / 4 ≤ sddDelayedArg prop2CounterDelay prop2CounterYellow t := by
      rw [hs_eq]; nlinarith
    have hs_le_m12 : sddDelayedArg prop2CounterDelay prop2CounterYellow t ≤ -1 / 2 := by
      rw [hs_eq]; nlinarith [ht.2]
    have hφ_s : prop2CounterYellow (sddDelayedArg prop2CounterDelay prop2CounterYellow t) =
        t - 1 / 2 := by
      have hs_nonpos : sddDelayedArg prop2CounterDelay prop2CounterYellow t ≤ 0 := by linarith
      simp only [prop2CounterYellow, hs_nonpos, ↓reduceIte]
      rw [prop2CounterIC_of_mem_Icc_m34_m12 hs_ge_m34 hs_le_m12, hs_eq]
      have harg : -3 / 4 + (t - 1 / 2) ^ 2 + 3 / 4 = (t - 1 / 2) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by linarith)]
    have hrhs : prop2CounterRHS (prop2CounterYellow t)
        (prop2CounterYellow (sddDelayedArg prop2CounterDelay prop2CounterYellow t)) =
        -1 + 2 * (t - 1 / 2) := by
      rw [hφ_s]; simp only [prop2CounterRHS]
    rwa [hrhs]

/-- **Counterexample to global uniqueness in Proposition 2**: All
hypotheses of Proposition 2 hold (including condition (15) at $t = 0$), yet there exist two
distinct global SDD solutions `prop2CounterRed` and `prop2CounterYellow` on $[-2, 3/4]$ that
coincide on $[-2, 1/2]$ and bifurcate at $t = 1/2$ (where $\dot{s}(1/2) = 0$). -/
theorem prop2Counter_nonunique :
    IsOpen prop2CounterDomain ∧
    ContinuousOn prop2CounterIC (Icc (-2) 0) ∧
    MapsTo prop2CounterIC (Icc (-2) 0) prop2CounterDomain ∧
    MapsTo prop2CounterDelay prop2CounterDomain (Icc 0 2) ∧
    (∀ z ∈ prop2CounterDomain, HasGradientAt prop2CounterDelay (-1 : ℝ) z) ∧
    LocallyLipschitzOn prop2CounterDomain (fun _ : ℝ ↦ (-1 : ℝ)) ∧
    LocallyLipschitzOn (prop2CounterDomain ×ˢ prop2CounterDomain)
      (Function.uncurry prop2CounterRHS) ∧
    ⟪(-1 : ℝ), prop2CounterRHS (prop2CounterIC 0)
      (prop2CounterIC (-prop2CounterDelay (prop2CounterIC 0)))⟫ ≠ 1 ∧
    IsSDDSolOn prop2CounterDomain prop2CounterRHS prop2CounterDelay 2 prop2CounterIC (3 / 4)
      prop2CounterRed ∧
    IsSDDSolOn prop2CounterDomain prop2CounterRHS prop2CounterDelay 2 prop2CounterIC (3 / 4)
      prop2CounterYellow ∧
    EqOn prop2CounterRed prop2CounterYellow (Icc (-2) (1 / 2)) ∧
    prop2CounterRed (3 / 4) ≠ prop2CounterYellow (3 / 4) := by
  refine ⟨prop2CounterDomain_isOpen, prop2CounterIC_continuousOn, prop2CounterIC_mapsTo,
    prop2CounterDelay_mapsTo, fun z _ ↦ prop2CounterDelay_hasGradientAt z,
    prop2CounterDelay_deriv_lipschitz, prop2CounterRHS_lipschitz, prop2Counter_cond15,
    prop2CounterRed_isSDDSolOn, prop2CounterYellow_isSDDSolOn, ?_, ?_⟩
  · intro t ht
    simp only [prop2CounterRed, prop2CounterYellow]
    split_ifs with h0 h1
    · rfl
    · rfl
    · linarith [ht.2]
  · simp only [prop2CounterRed, prop2CounterYellow]
    norm_num

end Prop2Counterexample

end Papers.arxiv_2604_10265
