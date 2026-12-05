module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Gradient Convergence and Upper-Differential Extensions

Formalization of closure extensions of quadratic-shift semiconcavity, upper-differential
equivalences, and a coarea-free uniform-semiconcavity gradient convergence bridge in `L^p`,
`W^{1,p}`, and `W^{1,∞}(K)` in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.07770».isPaperDomain_Ioo`:
  admissibility of bounded open 1D intervals `Ioo a b` in `EuclideanSpace ℝ (Fin 1)`.
* `Papers.«arxiv-2602.07770».convexOn_half_mul_norm_sq_sub_closure`,
  `Papers.«arxiv-2602.07770».isSemiConcaveUnitOn_closure_of_continuousOn`,
  `Papers.«arxiv-2602.07770».isSemiConcaveOn_closure_of_lipschitzOnWith`,
  `Papers.«arxiv-2602.07770».mem_upperDiff_iff_forall_paraboloid`:
  closure extension, upper-differential equivalence, and uniform upper-differential bounds.
* `Papers.«arxiv-2602.07770».tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn`,
  `Papers.«arxiv-2602.07770».ae_tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn`,
  `Papers.«arxiv-2602.07770».tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn`,
  `Papers.«arxiv-2602.07770».hasWeakFDerivOn_of_lipschitzOnWith`,
  `Papers.«arxiv-2602.07770».w1pOfLipschitzOnWith`,
  `Papers.«arxiv-2602.07770».tendsto_w1p_of_tendstoUniformlyOn_isSemiConcaveOn`,
  `Papers.«arxiv-2602.07770».tendsto_gradient_uniform_of_singleton_upperDiff`:
  coarea-free gradient convergence in `L^p`, `W^{1,p}`, and uniformly on singleton-`D^+ v` sets.

## Source correspondence

Corresponds to the upper-differential and closure-extension steps in the proof of Theorem 2.1
(`theo:SemiConcaveRepresentation`, lines 288–326 of `main.tex`,
`arXiv:2602.07770v2`; equation `(2.2)` at line 303) and to the coarea-free gradient convergence
bridge for Proposition 2.1 (`prop:discreteRep`, lines 331–374: `(2.3)`/`eq:kk3` at line 336 and
proof line 361, `(2.4)`/`eq:kk33` at line 340, and `(2.5)`/`eq:kk333` at line 344 and proof lines
365, 373).

## Formalization notes

* Equation `eq:kk3` (`prop:discreteRep`, line 336 of `main.tex`, `arXiv:2602.07770v2`) writes
  `‖∇ v_n - ∇ v‖_{W^{1,p}(Ω)}` where the gradient `L^p(Ω)` norm (or `‖v_n - v‖_{W^{1,p}(Ω)}`) is
  meant (proof line 361).
* Equation `eq:kk333` (`prop:discreteRep`, lines 344–346 and 373; cf. `W^{1,∞}(K)` at proof line
  365) claims `v_n → v` in `C¹(K)` whenever `D^+ v(x)` is a singleton on `K`; the repaired
  convergence holds in `W^{1,∞}(K)` (`tendsto_eLpNorm_top_gradient_of_singleton_upperDiff`) and
  uniformly over differentiability points (`tendsto_gradient_uniform_of_singleton_upperDiff`,
  `tendstoUniformlyOn_gradient_of_singleton_upperDiff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-- Every nonempty bounded open interval `Ioo a b` defines an admissible domain in `ℝ¹`. -/
theorem isPaperDomain_Ioo {a b : ℝ} (hab : a < b) :
    IsPaperDomain {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a b} := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo a b}
  have hΩo : IsOpen Ω := by
    rw [show Ω = {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} by ext x; simp [Ω, mem_Ioo]]
    exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hΩb : Bornology.IsBounded Ω :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1)))
      (r := max |a| |b| + 1)).subset fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖x‖ = |x 0| := by
        have := congrArg Real.sqrt (by simp [EuclideanSpace.norm_sq_eq] : ‖x‖ ^ 2 = (x 0) ^ 2)
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
      rw [hnorm, abs_lt]
      rcases hx with ⟨hx1, hx2⟩
      constructor <;> linarith [neg_le_abs a, le_abs_self b, le_max_left |a| |b|,
        le_max_right |a| |b|]
  have hΩc : Convex ℝ Ω := fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ by
    change c₁ * x 0 + c₂ * y 0 ∈ Ioo a b
    exact (convex_Ioo a b) hx hy hc₁ hc₂ hsum
  refine ⟨hΩo, hΩb, hΩc, ⟨((a + b) / 2 : ℝ) • EuclideanSpace.single 0 1, ?_⟩⟩
  have he0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    simp [EuclideanSpace.single]
  change a < (((a + b) / 2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 1))) 0 ∧ (((a + b) / 2 : ℝ) •
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) 0 < b
  simp only [PiLp.smul_apply, smul_eq_mul, he0, mul_one]
  exact ⟨by linarith, by linarith⟩

/-! ### Extension of semiconcavity to `closure Ω` and upper-differential bounds -/

section ClosureAndUpperDiff

/-- Extending `x ↦ (C / 2) * ‖x‖ ^ 2 - v x` by continuity from a convex set `Ω` to `closure Ω`
preserves convexity. -/
theorem convexOn_half_mul_norm_sq_sub_closure {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩc : Convex ℝ Ω) (hv_cont : ContinuousOn v (closure Ω))
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) :
    ConvexOn ℝ (closure Ω) (fun x ↦ (C / 2) * ‖x‖ ^ 2 - v x) :=
  (hv_sc.convexOn_half_mul_norm_sq_sub hΩc).closure_of_continuousOn
    (((continuous_const.mul (continuous_norm.pow 2)).continuousOn).sub hv_cont)

/-- Unit-quadratic semiconcavity extends by continuity from an admissible domain `Ω` to
`closure Ω`. -/
theorem isSemiConcaveUnitOn_closure_of_continuousOn {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hv_cont : ContinuousOn v (closure Ω))
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) :
    IsSemiConcaveUnitOn (C / 2) (closure Ω) v :=
  (isSemiConcaveUnitOn_iff_convexOn).2
    (convexOn_half_mul_norm_sq_sub_closure hΩ.convex hv_cont hv_sc)

/-- Separation note: paraboloid semiconcavity `TauCeti.IsSemiConcaveOn` does not in general extend
from `Ω` to `closure Ω` without Lipschitzness on the boundary, as witnessed by `x ↦ Real.sqrt x`
on `(0, 1)`. -/
theorem not_isSemiConcaveOn_closure_sqrt :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sqrt (x 0)
    IsPaperDomain Ω ∧ ContinuousOn v (closure Ω) ∧ TauCeti.IsSemiConcaveOn 1 Ω v ∧
      ¬ TauCeti.IsSemiConcaveOn 1 (closure Ω) v := by
  intro Ω v
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he0 : e 0 = 1 := by simp [e, EuclideanSpace.single]
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo zero_lt_one
  have hv_cont : ContinuousOn v (closure Ω) :=
    (Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ 0)).continuousOn
  have hsqrt_conc : ConcaveOn ℝ (Ici (0 : ℝ)) Real.sqrt := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h2 : 2 * Real.sqrt x * Real.sqrt y ≤ x + y := by
      nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y :=
      calc (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = a ^ 2 * Real.sqrt x ^ 2 + b ^ 2 * Real.sqrt y ^ 2 +
              a * b * (2 * Real.sqrt x * Real.sqrt y) := by ring
        _ ≤ a ^ 2 * x + b ^ 2 * y + a * b * (x + y) := by
            rw [Real.sq_sqrt hx, Real.sq_sqrt hy]; gcongr
        _ = (a + b) * (a * x + b * y) := by ring
        _ = a * x + b * y := by rw [hab, one_mul]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ a * Real.sqrt x + b * Real.sqrt y)] using
      Real.sqrt_le_sqrt hsq
  have hv_unit : IsSemiConcaveUnitOn (1 / 2 : ℝ) Ω v := by
    rw [isSemiConcaveUnitOn_iff_convexOn]
    have hq : ConvexOn ℝ Ω (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      refine ⟨hΩ.convex, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]; ring
      have hcomb : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
        have : b = 1 - a := by linarith
        subst this; rw [h1, norm_sub_sq_real x y]; ring
      simp only [smul_eq_mul]; nlinarith [mul_nonneg ha hb, sq_nonneg ‖x - y‖]
    exact hq.sub ⟨hΩ.convex, fun _ hx _ hy _ _ ha hb hab ↦
      hsqrt_conc.2 (le_of_lt hx.1) (le_of_lt hy.1) ha hb hab⟩
  have hv_sc : TauCeti.IsSemiConcaveOn 1 Ω v := by
    rw [show (1 : ℝ) = 2 * (1 / 2 : ℝ) by norm_num]
    exact (isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩ.isOpen hΩ.convex).1 hv_unit
  refine ⟨hΩ, hv_cont, hv_sc, fun hclos ↦ ?_⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure Ω :=
    mem_closure_iff_seq_limit.2 ⟨fun n ↦ (1 / ((n : ℝ) + 2) : ℝ) • e, fun n ↦ by
      simp only [Ω, Set.mem_ofPred_eq, mem_Ioo, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
      exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, by
      have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      exact (zero_smul ℝ e) ▸ hlim.smul_const e⟩
  obtain ⟨p, hp⟩ := hclos 0 h0_mem
  set t : ℝ := 1 / (4 * (‖p‖ + 1) ^ 2)
  have ht_pos : 0 < t := by positivity
  have hineq := hp (t • e) (subset_closure (by
    simp only [Ω, Set.mem_ofPred_eq, mem_Ioo, PiLp.smul_apply, smul_eq_mul, he0, mul_one]
    exact ⟨ht_pos, (div_lt_one (by positivity)).2 (by nlinarith [norm_nonneg p])⟩))
  have hvt : v (t • e) = 1 / (2 * (‖p‖ + 1)) := by
    simp only [v, PiLp.smul_apply, smul_eq_mul, he0, mul_one, t]
    rw [show (1 : ℝ) / (4 * (‖p‖ + 1) ^ 2) = (1 / (2 * (‖p‖ + 1))) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have hnorm_te : ‖t • e - 0‖ = t := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le, he_norm, mul_one]
  have hinner_le : ⟪p, t • e - 0⟫_ℝ ≤ ‖p‖ * t := by
    rw [sub_zero, real_inner_smul_right]
    have h1 := real_inner_le_norm p e; rw [he_norm, mul_one] at h1; nlinarith
  rw [show v 0 = 0 by simp [v], hvt, hnorm_te] at hineq
  have ht_sq_le : t ^ 2 ≤ t / 4 := by
    have : t ≤ 1 / 4 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by nlinarith [norm_nonneg p])
    nlinarith
  have hbound : ⟪p, t • e - 0⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 ≤
      (‖p‖ + 1 / 8) / (4 * (‖p‖ + 1) ^ 2) :=
    (by linarith : ⟪p, t • e - 0⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 ≤ (‖p‖ + 1 / 8) * t).trans_eq
      (by simp only [t]; field_simp)
  have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).1 (by linarith :
    1 / (2 * (‖p‖ + 1)) ≤ (‖p‖ + 1 / 8) / (4 * (‖p‖ + 1) ^ 2))
  nlinarith [norm_nonneg p]

/-- Passing an upper paraboloid bound from `Ω` to `closure Ω` by continuity of `v` on
`closure Ω`. -/
theorem paraboloid_forall_mem_closure_of_mem {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)}
    (hv_cont : ContinuousOn v (closure Ω))
    (hpar : ∀ x ∈ Ω, v x ≤ v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2) :
    ∀ x ∈ closure Ω, v x ≤ v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2 :=
  fun _ hx ↦ le_on_closure hpar hv_cont (((continuousOn_const.add
    (((innerSL ℝ p).continuous.comp (continuous_id.sub continuous_const)).continuousOn)).add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn)) hx

/-- At an interior point `y ∈ Ω`, any element `p ∈ upperDiff v y` of a `L`-Lipschitz function
satisfies `‖p‖ ≤ L`. -/
theorem norm_le_of_mem_upperDiff_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)}
    (hΩo : IsOpen Ω) (hv_lip : LipschitzOnWith L v Ω) (hy : y ∈ Ω) (hp : p ∈ upperDiff v y) :
    ‖p‖ ≤ L := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1 (hp η hη)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hΩo y hy
  set ε : ℝ := min r₁ r₂ / 2
  have hε_pos : 0 < ε := by positivity
  set x : EuclideanSpace ℝ (Fin d) := y - (ε / ‖p‖) • p
  have hx_norm : ‖x - y‖ = ε := by
    simp only [x, sub_sub_cancel_left, norm_neg, norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hp_pos.ne'
  have hx_dist : dist x y < min r₁ r₂ := by
    rw [dist_eq_norm, hx_norm]; exact half_lt_self (lt_min hr₁ hr₂)
  have hx_ne : x ≠ y := fun h ↦ by
    rw [h, sub_self, norm_zero] at hx_norm; exact hε_pos.ne' hx_norm.symm
  have hup := hball₁ ⟨hx_dist.trans_le (min_le_left _ _), hx_ne⟩
  have hlip := hv_lip.dist_le_mul y hy x (hball₂ (hx_dist.trans_le (min_le_right _ _)))
  rw [Real.dist_eq, dist_comm, dist_eq_norm, hx_norm] at hlip
  have hinner : ⟪p, x - y⟫_ℝ = -(ε * ‖p‖) := by
    simp only [x, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hp_pos.ne']
  simp only [Set.mem_ofPred_eq, hinner, hx_norm] at hup
  exact le_of_mul_le_mul_right (by linarith [(le_abs_self _).trans hlip] :
    ‖p‖ * ε ≤ (L + η) * ε) hε_pos

/-- At an interior point `y ∈ Ω`, any upper paraboloid slope of a `L`-Lipschitz function has norm
bounded by `L`. -/
theorem norm_le_of_paraboloid_of_lipschitzOnWith {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)}
    (hΩo : IsOpen Ω) (hv_lip : LipschitzOnWith L v Ω) (hy : y ∈ Ω)
    (hpar : ∀ x ∈ Ω, v x ≤ v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2) :
    ‖p‖ ≤ L :=
  norm_le_of_mem_upperDiff_of_lipschitzOnWith hΩo hv_lip hy
    (mem_upperDiff_of_paraboloid (eventually_of_mem (hΩo.mem_nhds hy) hpar))

private lemma paraboloid_sub_quad_eq {d : ℕ} (C : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (y x p : EuclideanSpace ℝ (Fin d)) :
    v x ≤ v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2 ↔
      ((C / 2) * ‖y‖ ^ 2 - v y) + ⟪C • y - p, x - y⟫_ℝ ≤ (C / 2) * ‖x‖ ^ 2 - v x := by
  have hnorm : ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    have := norm_add_sq_real y (x - y); rw [add_sub_cancel] at this; linarith
  have hin : ⟪C • y - p, x - y⟫_ℝ = C * ⟪y, x - y⟫_ℝ - ⟪p, x - y⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [hnorm, hin]; constructor <;> intro h <;> linarith

/-- On an open convex set `Ω`, a `C`-semiconcave function satisfies `p ∈ upperDiff v y` at `y ∈ Ω`
if and only if `p` gives a global upper paraboloid bound on `Ω`. -/
theorem mem_upperDiff_iff_forall_paraboloid {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {y p : EuclideanSpace ℝ (Fin d)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) (hy : y ∈ Ω) :
    p ∈ upperDiff v y ↔ ∀ x ∈ Ω, v x ≤ v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2 := by
  refine ⟨fun hp x hx ↦ ?_, fun hpar ↦
    mem_upperDiff_of_paraboloid (eventually_of_mem (hΩo.mem_nhds hy) hpar)⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [paraboloid_sub_quad_eq]
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (C / 2) * ‖z‖ ^ 2 - v z
  have hu : ConvexOn ℝ Ω u := hv_sc.convexOn_half_mul_norm_sq_sub hΩc
  set g : EuclideanSpace ℝ (Fin d) := x - y
  have hg_ne : g ≠ 0 := sub_ne_zero.2 hxy
  suffices hη : ∀ η > 0, ⟪C • y - p, g⟫_ℝ - η * ‖g‖ ≤ u x - u y by
    by_contra hlt; push Not at hlt
    have hlt' : u x - u y < ⟪C • y - p, g⟫_ℝ := by simp only [u]; linarith
    set δ := ⟪C • y - p, g⟫_ℝ - (u x - u y)
    have hδ : 0 < δ := sub_pos.2 hlt'
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg_ne
    have hη_bound := hη (δ / (2 * ‖g‖)) (by positivity)
    have hsimp : δ / (2 * ‖g‖) * ‖g‖ = δ / 2 := by field_simp [hg_pos.ne']
    rw [hsimp] at hη_bound; linarith
  intro η hη
  have hlim_z : Tendsto (fun t : ℝ ↦ y + t • g) (𝓝[>] 0) (𝓝[≠] y) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Continuous.tendsto' (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [smul_eq_zero, ht.ne', hg_ne]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ⟪C • y - p, g⟫_ℝ - η * ‖g‖ + (C / 2) * t * ‖g‖ ^ 2 ≤ u x - u y := by
    filter_upwards [hlim_z.eventually (hp η hη), self_mem_nhdsWithin,
      Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht htp ht1
    have hconv := hu.2 hy hx (sub_nonneg.2 ht1.2) htp.le (by ring)
    have hlin : (1 - t) • y + t • x = y + t • g := by simp [g]; module
    rw [hlin, smul_eq_mul, smul_eq_mul] at hconv
    have hnorm : ‖y + t • g‖ ^ 2 = ‖y‖ ^ 2 + 2 * t * ⟪y, g⟫_ℝ + t ^ 2 * ‖g‖ ^ 2 := by
      have := norm_add_sq_real y (t • g)
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg htp.le, mul_pow] at this; linarith
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le, real_inner_smul_right] at ht
    have hu_diff : u (y + t • g) - u y =
        C * t * ⟪y, g⟫_ℝ + (C / 2) * t ^ 2 * ‖g‖ ^ 2 - (v (y + t • g) - v y) := by
      simp only [u, hnorm]; ring
    have hin : ⟪C • y - p, g⟫_ℝ = C * ⟪y, g⟫_ℝ - ⟪p, g⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]
    have hmul : t * (⟪C • y - p, g⟫_ℝ - η * ‖g‖ + (C / 2) * t * ‖g‖ ^ 2) ≤ t * (u x - u y) := by
      rw [hin]; nlinarith
    exact le_of_mul_le_mul_left hmul htp
  have hc : Continuous fun t : ℝ ↦ ⟪C • y - p, g⟫_ℝ - η * ‖g‖ + (C / 2) * t * ‖g‖ ^ 2 := by
    fun_prop
  exact le_of_tendsto (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds) hbound

/-- For a continuous Lipschitz semiconcave function on open `Ω`, every boundary/closure point
`y ∈ closure Ω` admits an upper paraboloid slope `p` with `‖p‖ ≤ L`. -/
theorem exists_paraboloid_bound_closure_of_isSemiConcaveOn {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hv_cont : ContinuousOn v (closure Ω))
    (hv_lip : LipschitzOnWith L v Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) :
    ∀ y ∈ closure Ω, ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ L ∧
      ∀ x ∈ closure Ω, v x ≤ v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2 := by
  intro y hy
  obtain ⟨ys, hys_mem, hys_lim⟩ := mem_closure_iff_seq_limit.1 hy
  have hps : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ (Fin d),
      ‖p‖ ≤ L ∧ ∀ x ∈ closure Ω, v x ≤ v (ys k) + ⟪p, x - ys k⟫_ℝ + (C / 2) * ‖x - ys k‖ ^ 2 :=
    fun k ↦ let ⟨p, hp⟩ := hv_sc (ys k) (hys_mem k)
      ⟨p, norm_le_of_paraboloid_of_lipschitzOnWith hΩo hv_lip (hys_mem k) hp,
        paraboloid_forall_mem_closure_of_mem hv_cont hp⟩
  choose ps hps_norm hps_par using hps
  obtain ⟨p, hp_mem, φ, hφ_mono, hp_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) L).tendsto_subseq
      fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hps_norm k
  refine ⟨p, by simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem, fun x hx ↦ ?_⟩
  have hys_sub : Tendsto (fun m ↦ ys (φ m)) atTop (𝓝 y) := hys_lim.comp hφ_mono.tendsto_atTop
  have hv_sub : Tendsto (fun m ↦ v (ys (φ m))) atTop (𝓝 (v y)) :=
    (hv_cont y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hys_sub (Eventually.of_forall fun m ↦ subset_closure (hys_mem (φ m))))
  have hrhs_lim : Tendsto
      (fun m ↦ v (ys (φ m)) + ⟪ps (φ m), x - ys (φ m)⟫_ℝ + (C / 2) * ‖x - ys (φ m)‖ ^ 2)
      atTop (𝓝 (v y + ⟪p, x - y⟫_ℝ + (C / 2) * ‖x - y‖ ^ 2)) :=
    (hv_sub.add (hp_lim.inner (tendsto_const_nhds.sub hys_sub))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hys_sub).norm).pow 2))
  exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun m ↦ hps_par (φ m) x hx)

/-- Under continuity on `closure Ω` and Lipschitzness on `Ω`, paraboloid semiconcavity extends
from open `Ω` to `closure Ω`. -/
theorem isSemiConcaveOn_closure_of_lipschitzOnWith {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hv_cont : ContinuousOn v (closure Ω))
    (hv_lip : LipschitzOnWith L v Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) :
    TauCeti.IsSemiConcaveOn C (closure Ω) v := fun y hy ↦
  let ⟨p, _, hp⟩ := exists_paraboloid_bound_closure_of_isSemiConcaveOn hΩo hv_cont hv_lip hv_sc y hy
  ⟨p, hp⟩

end ClosureAndUpperDiff

/-! ### Coarea-free gradient convergence and Sobolev embeddings -/

section GradientConvergence

/-- At any common differentiability point `x ∈ Ω` of a family `(vk k)` of uniformly
`C`-semiconcave functions converging uniformly on `Ω` to `v`, the gradients `∇ (vk k) x`
converge to `∇ v x`. -/
theorem tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn_filter
    {α : Type*} {l : Filter α} {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {vk : α → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΩo : IsOpen Ω) (hx : x ∈ Ω) (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hunif : TendstoUniformlyOn vk v l Ω)
    (hdv : DifferentiableAt ℝ v x) (hdk : ∀ k, DifferentiableAt ℝ (vk k) x) :
    Tendsto (fun k ↦ ∇ (vk k) x) l (𝓝 (∇ v x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hΩo x hx
  have hlittle := (hasGradientAt_iff_isLittleO.1 hdv.hasGradientAt).bound (show 0 < ε / 4 by
    positivity)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hlittle
  set Cpos : ℝ := max C 0
  set t : ℝ := min (min r₁ r₂ / 2) (ε / (4 * (Cpos + 1)))
  have ht_pos : 0 < t := by positivity
  have hC_bound : C / 2 * t ≤ ε / 8 := by
    have ht_le : t ≤ ε / (4 * (Cpos + 1)) := min_le_right _ _
    have hmul : Cpos / 2 * t ≤ Cpos / 2 * (ε / (4 * (Cpos + 1))) :=
      mul_le_mul_of_nonneg_left ht_le (by positivity)
    have hfrac : Cpos / (2 * (4 * (Cpos + 1))) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [le_max_right C 0]
    calc C / 2 * t ≤ Cpos / 2 * t := by gcongr; exact le_max_left C 0
      _ ≤ Cpos / 2 * (ε / (4 * (Cpos + 1))) := hmul
      _ = (Cpos / (2 * (4 * (Cpos + 1)))) * ε := by field_simp
      _ ≤ (1 / 8 : ℝ) * ε := by gcongr
      _ = ε / 8 := by ring
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / 8 * t) (by positivity)] with k hk
  rw [dist_eq_norm]
  set d_k : EuclideanSpace ℝ (Fin d) := ∇ (vk k) x - ∇ v x
  rcases eq_or_ne d_k 0 with hd0 | hd0
  · simpa [hd0] using hε
  have hd_pos : 0 < ‖d_k‖ := norm_pos_iff.2 hd0
  set y : EuclideanSpace ℝ (Fin d) := x - (t / ‖d_k‖) • d_k
  have hy_norm : ‖y - x‖ = t := by
    simp only [y, sub_sub_cancel_left, norm_neg, norm_smul]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hd_pos.ne'
  have hy_dist : dist y x < min r₁ r₂ := by
    rw [dist_eq_norm, hy_norm]; exact (min_le_left _ _).trans_lt (half_lt_self (lt_min hr₁ hr₂))
  have hy_mem : y ∈ Ω := hball₁ (hy_dist.trans_le (min_le_left _ _))
  obtain ⟨pk, hpk⟩ := hvk_sc k x hx
  have hpk_eq : pk = ∇ (vk k) x :=
    TauCeti.eq_gradient_of_paraboloid (hdk k) (eventually_of_mem (hΩo.mem_nhds hx) hpk)
  have hpar := hpk y hy_mem
  rw [hpk_eq, hy_norm] at hpar
  have hinner : ⟪∇ (vk k) x, y - x⟫_ℝ = ⟪∇ v x, y - x⟫_ℝ - t * ‖d_k‖ := by
    have hdecomp : ∇ (vk k) x = ∇ v x + d_k := by simp [d_k]
    rw [hdecomp, inner_add_left]
    simp only [y, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have : t / ‖d_k‖ * ‖d_k‖ ^ 2 = t * ‖d_k‖ := by field_simp [hd_pos.ne']
    linarith
  have hv_err := hball₂ (hy_dist.trans_le (min_le_right _ _))
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, hy_norm] at hv_err
  have hv_le : v x + ⟪∇ v x, y - x⟫_ℝ - v y ≤ ε / 4 * t := by linarith [(abs_le.1 hv_err).1]
  have hkx := hk x hx; have hky := hk y hy_mem
  rw [Real.dist_eq, abs_sub_comm] at hkx; rw [Real.dist_eq] at hky
  have hkx_le : vk k x - v x ≤ ε / 8 * t := (le_abs_self _).trans hkx.le
  have hky_le : v y - vk k y ≤ ε / 8 * t := (le_abs_self _).trans hky.le
  have hC_sq : C / 2 * t ^ 2 ≤ ε / 8 * t :=
    (mul_le_mul_of_nonneg_right hC_bound ht_pos.le).trans_eq' (by ring)
  have htot : ‖d_k‖ * t ≤ (3 * ε / 4) * t := by
    have hrhs : (vk k x - v x) + (v y - vk k y) + (v x + ⟪∇ v x, y - x⟫_ℝ - v y) +
        C / 2 * t ^ 2 ≤ (3 * ε / 4) * t :=
      (by linarith : (vk k x - v x) + (v y - vk k y) + (v x + ⟪∇ v x, y - x⟫_ℝ - v y) +
        C / 2 * t ^ 2 ≤ ε / 8 * t + ε / 8 * t + ε / 4 * t + ε / 8 * t).trans (by nlinarith)
    linarith [mul_comm t ‖d_k‖]
  linarith [le_of_mul_le_mul_right htot ht_pos]

/-- Specialization of `tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn_filter` to
sequences (`atTop`). -/
theorem tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΩo : IsOpen Ω) (hx : x ∈ Ω) (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hunif : TendstoUniformlyOn vk v atTop Ω)
    (hdv : DifferentiableAt ℝ v x) (hdk : ∀ k, DifferentiableAt ℝ (vk k) x) :
    Tendsto (fun k ↦ ∇ (vk k) x) atTop (𝓝 (∇ v x)) :=
  tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn_filter hΩo hx hvk_sc hunif hdv hdk

/-- **Coarea-free almost-everywhere gradient convergence**: if `(vk k)` are uniformly
`C`-semiconcave on open `Ω` and converge uniformly on `Ω` to a `C`-semiconcave function `v`, then
`∇ (vk k) → ∇ v` almost everywhere on `Ω`. -/
theorem ae_tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hunif : TendstoUniformlyOn vk v atTop Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun k ↦ ∇ (vk k) x) atTop (𝓝 (∇ v x)) := by
  have hdv : ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ v x := by
    rw [ae_restrict_iff' hΩo.measurableSet]
    filter_upwards [hv_sc.ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩo] with x hx hxΩ
    exact (hx hxΩ).1
  have hdk : ∀ k, ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (vk k) x := fun k ↦ by
    rw [ae_restrict_iff' hΩo.measurableSet]
    filter_upwards [(hvk_sc k).ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩo]
      with x hx hxΩ
    exact (hx hxΩ).1
  filter_upwards [ae_restrict_mem hΩo.measurableSet, hdv, ae_all_iff.2 hdk] with x hxΩ hdx hdkx
  exact tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn hΩo hxΩ hvk_sc hunif hdx hdkx

/-- On an open set `Ω`, any `L`-Lipschitz function satisfies `‖∇ u x‖ ≤ L` everywhere on `Ω`. -/
theorem norm_gradient_le_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩo : IsOpen Ω) (hu : LipschitzOnWith L u Ω) :
    ∀ x ∈ Ω, ‖∇ u x‖ ≤ L := fun x hx ↦ by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  simpa using norm_fderiv_le_of_lipschitzOn ℝ (hΩo.mem_nhds hx) hu

/-- **Coarea-free `L^p(Ω)` gradient convergence (from pointwise gradient bound at differentiability
points)**: if `(vk k)` are uniformly `C`-semiconcave on an admissible domain `Ω`, converge
uniformly on `Ω` to `C`-semiconcave `v`, and satisfy `‖∇ (vk k) x‖ ≤ L` at differentiability
points in `Ω`, then `∇ (vk k) → ∇ v` in `L^p(Ω)` for all `1 ≤ p < ⊤`. -/
theorem tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn_of_bound
    {d : ℕ} {C : ℝ} {L : ℝ} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hvk_grad : ∀ k, ∀ x ∈ Ω, DifferentiableAt ℝ (vk k) x → ‖∇ (vk k) x‖ ≤ L)
    (hunif : TendstoUniformlyOn vk v atTop Ω) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ ∇ (vk k) x - ∇ v x) p (volume.restrict Ω))
      atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hmeas : ∀ k, Measurable (fun x ↦ ∇ (vk k) x - ∇ v x) := fun k ↦
    (TauCeti.measurable_gradient (vk k)).sub (TauCeti.measurable_gradient v)
  have heLp_eq : ∀ k, eLpNorm (fun x ↦ ∇ (vk k) x - ∇ v x) p (volume.restrict Ω) =
      (∫⁻ x, ‖∇ (vk k) x - ∇ v x‖ₑ ^ p.toReal ∂(volume.restrict Ω)) ^ (1 / p.toReal) :=
    fun k ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top (hmeas k).aestronglyMeasurable,
        one_div]
  simp_rw [heLp_eq]
  have hlim_int : Tendsto
      (fun k ↦ ∫⁻ x, ‖∇ (vk k) x - ∇ v x‖ₑ ^ p.toReal ∂(volume.restrict Ω))
      atTop (𝓝 0) := by
    have hae_lim := ae_tendsto_gradient_of_tendstoUniformlyOn_isSemiConcaveOn
      hΩ.isOpen hv_sc hvk_sc hunif
    have hdk : ∀ k, ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ (vk k) x := fun k ↦ by
      rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
      filter_upwards [(hvk_sc k).ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩ.isOpen]
        with x hx hxΩ
      exact (hx hxΩ).1
    have hae_bound_v : ∀ᵐ x ∂(volume.restrict Ω), ‖∇ v x‖ ≤ L := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, ae_all_iff.2 hdk, hae_lim]
        with x hxΩ hdkx hlimx
      exact le_of_tendsto hlimx.norm (Eventually.of_forall fun k ↦ hvk_grad k x hxΩ (hdkx k))
    have hdom := tendsto_lintegral_of_dominated_convergence
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (2 * L)) ^ p.toReal)
      (fun k ↦ (hmeas k).eNorm.pow_const p.toReal)
      (fun k ↦ by
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet, hdk k, hae_bound_v]
          with x hxΩ hdkx hbv
        have hsub : ‖∇ (vk k) x - ∇ v x‖ ≤ 2 * L :=
          (norm_sub_le _ _).trans (by linarith [hvk_grad k x hxΩ hdkx])
        exact ENNReal.rpow_le_rpow
          (ofReal_norm (∇ (vk k) x - ∇ v x) ▸ ENNReal.ofReal_le_ofReal hsub) hp_pos.le)
      (by
        have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
        rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
          (measure_lt_top (volume.restrict Ω) univ).ne)
      (by
        filter_upwards [hae_lim] with x hx
        have hdiff_lim : Tendsto (fun k ↦ ‖∇ (vk k) x - ∇ v x‖ₑ) atTop (𝓝 0) := by
          simpa [sub_self] using (hx.sub (tendsto_const_nhds (x := ∇ v x))).eNorm
        have hrp : Tendsto (fun k ↦ ‖∇ (vk k) x - ∇ v x‖ₑ ^ p.toReal) atTop
            (𝓝 ((0 : ℝ≥0∞) ^ p.toReal)) := (ENNReal.continuous_rpow_const.tendsto 0).comp hdiff_lim
        simpa [ENNReal.zero_rpow_of_pos hp_pos] using hrp)
    simpa only [lintegral_zero] using hdom
  have hpow : Tendsto
      (fun k ↦ (∫⁻ x, ‖∇ (vk k) x - ∇ v x‖ₑ ^ p.toReal ∂(volume.restrict Ω)) ^ (1 / p.toReal))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
    (ENNReal.continuous_rpow_const.tendsto 0).comp hlim_int
  have h0 : (0 : ℝ≥0∞) ^ (1 / p.toReal) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  rwa [h0] at hpow

/-- **Coarea-free `L^p(Ω)` gradient convergence (Lipschitz variant)**: if `(vk k)` are uniformly
`C`-semiconcave and uniformly `L`-Lipschitz on an admissible domain `Ω` and converge uniformly
on `Ω` to `C`-semiconcave `v`, then `∇ (vk k) → ∇ v` in `L^p(Ω)` for all `1 ≤ p < ⊤`. -/
theorem tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn
    {d : ℕ} {C : ℝ} {L : ℝ≥0} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hvk_lip : ∀ k, LipschitzOnWith L (vk k) Ω)
    (hunif : TendstoUniformlyOn vk v atTop Ω) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦ ∇ (vk k) x - ∇ v x) p (volume.restrict Ω))
      atTop (𝓝 0) :=
  tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn_of_bound hΩ hp1 hp_top hv_sc hvk_sc
    (fun k x hx _ ↦ norm_gradient_le_of_lipschitzOnWith hΩ.isOpen (hvk_lip k) x hx) hunif

private lemma eq_of_innerSL_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (h : innerSL ℝ a = innerSL ℝ b) : a = b := by
  have h0 : ⟪a - b, a - b⟫_ℝ = 0 := by
    have h1 := congrArg (fun L : E →L[ℝ] ℝ ↦ L (a - b)) h
    simp only [innerSL_apply_apply] at h1
    rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- A function `u` that is Lipschitz on an open set `Ω` has `innerSL ℝ (∇ u x)` as its weak
Fréchet derivative on `Ω`, obtained via `TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul` on the
constant function `1` and Rademacher's theorem. -/
theorem hasWeakFDerivOn_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzOnWith L u Ω) :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩo⟩ u (fun x ↦ innerSL ℝ (∇ u x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro w
  have hconst : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩo⟩
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) w :=
    TauCeti.hasWeakLineDerivOn_const 1
  have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ω, hΩo⟩ u (fun x ↦ lineDeriv ℝ u x w) w := by
    simpa [smul_eq_mul] using hconst.lipschitzOnWith_smul hu
  refine hline.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem hΩo.measurableSet,
    hu.ae_differentiableWithinAt hΩo.measurableSet (μ := volume)] with x hxΩ hx
  have hdiff : DifferentiableAt ℝ u x := hx.differentiableAt (hΩo.mem_nhds hxΩ)
  rw [hdiff.lineDeriv_eq_fderiv, hdiff.hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

/-- A function `u` that is Lipschitz on an admissible domain `Ω` lies in `L^p(Ω)` for every
exponent `p : ℝ≥0∞`. -/
theorem memLp_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzOnWith L u Ω) :
    MemLp u p (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall x₀
  have hbound : ∀ x ∈ Ω, ‖u x‖ ≤ |u x₀| + (L : ℝ) * R := fun x hx ↦ by
    have hdist := hu.dist_le_mul x hx x₀ hx₀
    rw [Real.dist_eq] at hdist
    have hmul : (L : ℝ) * dist x x₀ ≤ (L : ℝ) * R :=
      mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hR hx) L.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(abs_le.1 (hdist.trans hmul)).1, (abs_le.1 (hdist.trans hmul)).2,
      le_abs_self (u x₀), neg_le_abs (u x₀)]
  exact (memLp_top_of_bound (hu.continuousOn.aestronglyMeasurable hΩ.isOpen.measurableSet)
    (|u x₀| + (L : ℝ) * R)
    ((ae_restrict_mem hΩ.isOpen.measurableSet).mono hbound)).mono_exponent le_top

/-- The gradient `∇ u` of a function `u` Lipschitz on an admissible domain `Ω` lies in `L^p(Ω)`
for every exponent `p : ℝ≥0∞`. -/
theorem memLp_gradient_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LipschitzOnWith L u Ω) :
    MemLp (∇ u) p (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  exact (memLp_top_of_bound (TauCeti.measurable_gradient u).aestronglyMeasurable (L : ℝ)
    ((ae_restrict_mem hΩ.isOpen.measurableSet).mono
      (norm_gradient_le_of_lipschitzOnWith hΩ.isOpen hu))).mono_exponent le_top

/-- Canonical embedding of a function `u` that is Lipschitz on an admissible domain `Ω` into
`TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p`. -/
def w1pOfLipschitzOnWith {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : LipschitzOnWith L u Ω) :
    TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p :=
  let hu_lp := memLp_of_lipschitzOnWith (p := p) hΩ hu
  let hg_lp := memLp_gradient_of_lipschitzOnWith (p := p) hΩ hu
  TauCeti.W1p.mk (hu_lp.toLp u) (hg_lp.toLp (∇ u)) <|
    (((hasWeakFDerivOn_of_lipschitzOnWith hΩ.isOpen hu).congr_ae
      hu_lp.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hg_lp.coeFn_toLp] with x hx; rw [hx]))

/-- The value component of `w1pOfLipschitzOnWith` agrees almost everywhere on `Ω` with `u`. -/
theorem value_w1pOfLipschitzOnWith_ae {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : LipschitzOnWith L u Ω) :
    TauCeti.W1p.value (w1pOfLipschitzOnWith hΩ p u hu) =ᵐ[volume.restrict Ω] u := by
  rw [w1pOfLipschitzOnWith, TauCeti.W1p.value_mk]; exact (memLp_of_lipschitzOnWith hΩ hu).coeFn_toLp

/-- The weak gradient of `w1pOfLipschitzOnWith` agrees almost everywhere on `Ω` with `∇ u`. -/
theorem gradient_w1pOfLipschitzOnWith_ae {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : LipschitzOnWith L u Ω) :
    TauCeti.W1p.gradient (w1pOfLipschitzOnWith hΩ p u hu) =ᵐ[volume.restrict Ω] ∇ u := by
  rw [w1pOfLipschitzOnWith, TauCeti.W1p.gradient_mk]
  exact (memLp_gradient_of_lipschitzOnWith hΩ hu).coeFn_toLp

/-- Every function Lipschitz on an admissible domain `Ω` is represented in `W^{1,p}(Ω)` with
weak gradient `∇ u`. -/
theorem exists_w1p_of_lipschitzOnWith {d : ℕ} {L : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsPaperDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : LipschitzOnWith L u Ω) :
    ∃ U : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p,
      TauCeti.W1p.value U =ᵐ[volume.restrict Ω] u ∧
      TauCeti.W1p.gradient U =ᵐ[volume.restrict Ω] ∇ u :=
  ⟨w1pOfLipschitzOnWith hΩ p u hu,
    value_w1pOfLipschitzOnWith_ae hΩ p u hu, gradient_w1pOfLipschitzOnWith_ae hΩ p u hu⟩

private lemma tendsto_lp_of_tendsto_eLpNorm {α G : Type*} {m : MeasurableSpace α}
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup G]
    {f : ℕ → Lp G p μ} {g : Lp G p μ}
    (h : Tendsto (fun k ↦ eLpNorm (⇑(f k - g)) p μ) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ k, ‖f k - g‖ = (eLpNorm (⇑(f k - g)) p μ).toReal := fun k ↦ Lp.norm_def _
  simp_rw [hnorm]
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr'
    (Eventually.of_forall fun _ ↦ rfl)

/-- **Coarea-free `W^{1,p}(Ω)` convergence**: if `(vk k)` are uniformly `C`-semiconcave and
uniformly `L`-Lipschitz on an admissible domain `Ω`, converge uniformly on `Ω` to `C`-semiconcave
`v`, and `Vk k, V ∈ W^{1,p}(Ω)` represent `vk k, v` (`1 ≤ p < ⊤`), then `Vk k → V` in
`W^{1,p}(Ω)`. -/
theorem tendsto_w1p_of_tendstoUniformlyOn_isSemiConcaveOn {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hp_top : p ≠ ⊤)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ k, TauCeti.IsSemiConcaveOn C Ω (vk k))
    (hvk_lip : ∀ k, LipschitzOnWith L (vk k) Ω)
    (hunif : TendstoUniformlyOn vk v atTop Ω)
    {Vk : ℕ → TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p}
    {V : TauCeti.W1p volume ⟨Ω, hΩ.isOpen⟩ p}
    (hVk_val : ∀ k, TauCeti.W1p.value (Vk k) =ᵐ[volume.restrict Ω] vk k)
    (hV_val : TauCeti.W1p.value V =ᵐ[volume.restrict Ω] v) :
    Tendsto Vk atTop (𝓝 V) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  rw [TauCeti.W1p.tendsto_iff_value_gradient]
  refine ⟨tendsto_lp_of_tendsto_eLpNorm ?_, tendsto_lp_of_tendsto_eLpNorm ?_⟩
  · have hae_eq : ∀ k, ⇑(TauCeti.W1p.value (Vk k) - TauCeti.W1p.value V) =ᵐ[volume.restrict Ω]
        fun x ↦ vk k x - v x := fun k ↦ by
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (Vk k)) (TauCeti.W1p.value V),
        hVk_val k, hV_val] with x hx hx1 hx2; rw [hx, Pi.sub_apply, hx1, hx2]
    have heq : ∀ k, eLpNorm (⇑(TauCeti.W1p.value (Vk k) - TauCeti.W1p.value V)) p
        (volume.restrict Ω) = eLpNorm (fun x ↦ vk k x - v x) p (volume.restrict Ω) := fun k ↦
      eLpNorm_congr_ae (hae_eq k)
    dsimp only [TopologicalSpace.Opens.coe_mk] at heq hae_eq ⊢
    simp_rw [heq]
    have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    set M := (volume.restrict Ω univ) ^ (1 / p.toReal)
    have hM_ne : M ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_lt_top (volume.restrict Ω) univ).ne
    have hε : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε * M ≤ δ := by
      rcases eq_or_ne M 0 with hM0 | hM0
      · exact ⟨1, one_pos, by simp [hM0]⟩
      · rcases eq_or_ne δ ⊤ with rfl | hdt
        · exact ⟨1, one_pos, le_top⟩
        · have hpos : 0 < (δ / M).toReal :=
            ENNReal.toReal_pos (ENNReal.div_pos hδ.ne' hM_ne).ne' (ENNReal.div_ne_top hdt hM0)
          refine ⟨(δ / M).toReal, hpos, ?_⟩
          rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hdt hM0)]
          exact (ENNReal.div_mul_cancel hM0 hM_ne).le
    obtain ⟨ε, hε_pos, hε_mul⟩ := hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε_pos] with k hk
    have hae_le : ∀ᵐ x ∂(volume.restrict Ω), ‖vk k x - v x‖ ≤ ε := by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      have hdist := (hk x hx).le; rw [Real.dist_eq, abs_sub_comm] at hdist
      simpa [Real.norm_eq_abs] using hdist
    calc eLpNorm (fun x ↦ vk k x - v x) p (volume.restrict Ω)
        ≤ (volume.restrict Ω univ) ^ p.toReal⁻¹ * ENNReal.ofReal ε :=
          eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable _).congr (hae_eq k)) hae_le
      _ = ENNReal.ofReal ε * M := by rw [mul_comm]; simp [M, one_div]
      _ ≤ δ := hε_mul
  · have hVk_grad : ∀ k, TauCeti.W1p.gradient (Vk k) =ᵐ[volume.restrict Ω] ∇ (vk k) :=
      fun k ↦ (((TauCeti.W1p.hasWeakFDerivOn (Vk k)).congr_ae (hVk_val k)).ae_eq
        (hasWeakFDerivOn_of_lipschitzOnWith hΩ.isOpen (hvk_lip k))).mono
        fun _ hx ↦ eq_of_innerSL_eq hx
    have hV_grad : TauCeti.W1p.gradient V =ᵐ[volume.restrict Ω] ∇ v := by
      have hv_lip : LipschitzOnWith L v Ω := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
        le_of_tendsto ((hunif.tendsto_at hx).dist (hunif.tendsto_at hy))
          (Eventually.of_forall fun k ↦ (hvk_lip k).dist_le_mul x hx y hy)
      exact (((TauCeti.W1p.hasWeakFDerivOn V).congr_ae hV_val).ae_eq
        (hasWeakFDerivOn_of_lipschitzOnWith hΩ.isOpen hv_lip)).mono
        fun _ hx ↦ eq_of_innerSL_eq hx
    have heq : ∀ k, eLpNorm (⇑(TauCeti.W1p.gradient (Vk k) - TauCeti.W1p.gradient V)) p
        (volume.restrict Ω) = eLpNorm (fun x ↦ ∇ (vk k) x - ∇ v x) p (volume.restrict Ω) :=
      fun k ↦ eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (Vk k)) (TauCeti.W1p.gradient V),
          hVk_grad k, hV_grad] with x hx hx1 hx2; rw [hx, Pi.sub_apply, hx1, hx2])
    dsimp only [TopologicalSpace.Opens.coe_mk] at heq ⊢
    simp_rw [heq]
    exact tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn
      hΩ hp1 hp_top hv_sc hvk_sc hvk_lip hunif

/-- If a `C`-semiconcave function on an open convex set `Ω` has upper differential contained in
`{p}` at `x ∈ Ω` (hence `{p}` by nonemptiness), then it is differentiable at `x` with gradient
`p`. -/
theorem hasGradientAt_of_singleton_upperDiff {d : ℕ} {C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x p : EuclideanSpace ℝ (Fin d)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v) (hx : x ∈ Ω)
    (hp_uniq : ∀ q ∈ upperDiff v x, q = p) :
    HasGradientAt v p x := by
  classical
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (C / 2) * ‖z‖ ^ 2 - v z
  have hu : ConvexOn ℝ Ω u := hv_sc.convexOn_half_mul_norm_sq_sub hΩc
  obtain ⟨M, t, ht, hM_lip⟩ := (hu.locallyLipschitzOn hΩo) hx
  rw [nhdsWithin_eq_nhds.2 (hΩo.mem_nhds hx)] at ht
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht (hΩo.mem_nhds hx))
  have hT_ex : ∀ z ∈ ball x r, ∃ q : EuclideanSpace ℝ (Fin d),
      ∀ y ∈ Ω, u z + ⟪q, y - z⟫_ℝ ≤ u y := fun z hz ↦ by
    obtain ⟨q, hq⟩ := hu.exists_forall_add_inner_le hΩo (hr_sub hz).2
    exact ⟨q, fun y hy ↦ by simpa only [real_inner_comm] using hq y hy⟩
  choose T hT_ineq using hT_ex
  let T' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ if hz : z ∈ ball x r then T z hz else 0
  have hT'_eq : ∀ z (hz : z ∈ ball x r), T' z = T z hz := fun z hz ↦ dite_eq_left hz
  have hT_norm : ∀ z ∈ ball x (r / 2), ‖T' z‖ ≤ M := fun z hz ↦ by
    have hzr : z ∈ ball x r := ball_subset_ball (half_le_self hr.le) hz
    rw [hT'_eq z hzr]
    rcases eq_or_ne (T z hzr) 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < ‖T z hzr‖ := norm_pos_iff.2 h0
    set y : EuclideanSpace ℝ (Fin d) := z + ((r / 4) / ‖T z hzr‖) • T z hzr
    have hyr : y ∈ ball x r := by
      rw [Metric.mem_ball] at hz ⊢
      have hyz : dist y z = r / 4 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact div_mul_cancel₀ _ hpos.ne'
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ < r / 4 + r / 2 := add_lt_add_of_le_of_lt hyz.le hz
        _ < r := by linarith
    have h1 := hT_ineq z hzr y (hr_sub hyr).2
    have h2 := hM_lip.dist_le_mul y (hr_sub hyr).1 z (hr_sub hzr).1
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne'] at h2
    have h3 : ⟪T z hzr, y - z⟫_ℝ = (r / 4) * ‖T z hzr‖ := by
      simp only [y, add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    rw [h3] at h1
    exact le_of_mul_le_mul_right (by linarith [(abs_le.1 h2).2] :
      ‖T z hzr‖ * (r / 4) ≤ (M : ℝ) * (r / 4)) (by positivity)
  have hTx_eq : T' x = C • x - p := by
    have h1 : C • x - T' x = p := by
      refine hp_uniq (C • x - T' x) ?_
      rw [mem_upperDiff_iff_forall_paraboloid hΩo hΩc hv_sc hx]
      intro y hy; dsimp only [u] at hT_ineq
      have hid : C • x - (C • x - T' x) = T' x := by abel
      rw [paraboloid_sub_quad_eq, hid, hT'_eq x (mem_ball_self hr)]
      exact hT_ineq x (mem_ball_self hr) y hy
    calc T' x = C • x - (C • x - T' x) := by abel
      _ = C • x - p := by rw [h1]
  have hT_cont : ContinuousAt T' x := by
    rw [Metric.continuousAt_iff]
    intro ε hε; by_contra hnot; push Not at hnot
    choose zs hzs_ball hzs_ge using fun k : ℕ ↦
      hnot (min (r / 2) (1 / ((k : ℝ) + 1))) (by positivity)
    have hzs_lim : Tendsto zs atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact eventually_atTop.2 ⟨N, fun k hk ↦ ((hzs_ball k).trans_le (min_le_right _ _)).trans_le
        ((by gcongr : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)).trans hN.le)⟩
    obtain ⟨q, -, φ, hφ_mono, hq_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) M).tendsto_subseq fun k ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hT_norm (zs k) ((hzs_ball k).trans_le (min_le_left _ _))
    have hzx_lim : Tendsto (fun m ↦ zs (φ m)) atTop (𝓝 x) := hzs_lim.comp hφ_mono.tendsto_atTop
    have hu_cont : ContinuousOn u Ω :=
      hu.continuousOn_interior.mono fun z hz ↦ by rwa [hΩo.interior_eq]
    have hu_lim : Tendsto (fun m ↦ u (zs (φ m))) atTop (𝓝 (u x)) :=
      (hu_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hzx_lim (Eventually.of_forall fun m ↦ (hr_sub (ball_subset_ball (half_le_self hr.le)
          ((hzs_ball (φ m)).trans_le (min_le_left _ _)))).2))
    have hq_sub : ∀ y ∈ Ω, u x + ⟪q, y - x⟫_ℝ ≤ u y := fun y hy ↦ by
      refine le_of_tendsto (hu_lim.add (hq_lim.inner (tendsto_const_nhds.sub hzx_lim)))
        (Eventually.of_forall fun m ↦ ?_)
      have hzm : zs (φ m) ∈ ball x r :=
        ball_subset_ball (half_le_self hr.le) ((hzs_ball (φ m)).trans_le (min_le_left _ _))
      have hqm : ((fun n ↦ T' (zs n)) ∘ φ) m = T (zs (φ m)) hzm := hT'_eq (zs (φ m)) hzm
      rw [hqm]; exact hT_ineq (zs (φ m)) hzm y hy
    have hq_eq : C • x - q = p := by
      refine hp_uniq (C • x - q) ?_
      rw [mem_upperDiff_iff_forall_paraboloid hΩo hΩc hv_sc hx]; intro y hy
      dsimp only [u] at hq_sub
      have hid : C • x - (C • x - q) = q := by abel
      rw [paraboloid_sub_quad_eq, hid]; exact hq_sub y hy
    have hq_Tx : q = T' x := sub_right_inj.1 (hq_eq.trans (by rw [hTx_eq]; abel))
    have hlim_zero : Tendsto (fun m ↦ dist (T' (zs (φ m))) (T' x)) atTop (𝓝 0) := by
      have ht := hq_lim.dist (tendsto_const_nhds (x := T' x)); rwa [hq_Tx, dist_self] at ht
    linarith [ge_of_tendsto hlim_zero (Eventually.of_forall fun m ↦ hzs_ge (φ m))]
  have hgrad_u : HasGradientAt u (T' x) x := by
    rw [hasGradientAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_close⟩ := Metric.continuousAt_iff.1 hT_cont ε hε
    have hT_close : ∀ᶠ z in 𝓝 x, ‖T' z - T' x‖ ≤ ε :=
      eventually_of_mem (Metric.ball_mem_nhds x hδ) fun z hz ↦
        (dist_eq_norm (T' z) (T' x) ▸ hδ_close hz).le
    filter_upwards [Metric.ball_mem_nhds x hr, hT_close] with z hz hTz
    have hlo : 0 ≤ u z - u x - ⟪T' x, z - x⟫_ℝ := by
      have := hT_ineq x (mem_ball_self hr) z (hr_sub hz).2
      rw [hT'_eq x (mem_ball_self hr)]; linarith
    have hhi : u z - u x - ⟪T' x, z - x⟫_ℝ ≤ ⟪T' z - T' x, z - x⟫_ℝ := by
      have h2 := hT_ineq z hz x (hr_sub (mem_ball_self hr)).2
      rw [← hT'_eq z hz] at h2
      have hin : ⟪T' z, x - z⟫_ℝ = -⟪T' z, z - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      rw [hin] at h2; rw [inner_sub_left]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    exact hhi.trans (((abs_real_inner_le_norm _ _).trans' (le_abs_self _)).trans
      (mul_le_mul_of_nonneg_right hTz (norm_nonneg _)))
  have hq_grad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (C / 2) * ‖z‖ ^ 2)
      (C • x) x := by simpa using TauCeti.hasGradientAt_mul_norm_sq_add C 0 x
  rw [show v = fun z ↦ (C / 2) * ‖z‖ ^ 2 - u z from funext fun z ↦ by simp [u],
    hasGradientAt_iff_hasFDerivAt]
  refine (hq_grad.hasFDerivAt.sub hgrad_u.hasFDerivAt).congr_fderiv ?_
  rw [hTx_eq, ← map_sub]; congr 1; abel

/-- Uniform gradient convergence at differentiability points on compact subsets where
`upperDiff v x` is a singleton: if `K ⊆ Ω` is compact and `upperDiff v x` is a singleton
for all `x ∈ K`, then `‖∇ (vk n) x - ∇ v x‖ → 0` uniformly over `x ∈ K` where `vk n` is
differentiable. -/
theorem tendsto_gradient_uniform_of_singleton_upperDiff {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ n, TauCeti.IsSemiConcaveOn C Ω (vk n))
    (hvk_lip : ∀ n, LipschitzOnWith L (vk n) Ω)
    (hunif : TendstoUniformlyOn vk v atTop Ω)
    (huniq : ∀ x ∈ K, ∃! p, p ∈ upperDiff v x) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x ∈ K, DifferentiableAt ℝ (vk n) x → ‖∇ (vk n) x - ∇ v x‖ ≤ ε := by
  classical
  intro ε hε; by_contra hnot; push Not at hnot
  choose n hn_ge x hxK hx_diff hx_err using fun k : ℕ ↦ Filter.frequently_atTop.1 hnot k
  obtain ⟨xbar, hxbar, φ, hφ_mono, hx_lim⟩ := hK.tendsto_subseq hxK
  have hv_lip : LipschitzOnWith L v Ω := LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦
    le_of_tendsto ((hunif.tendsto_at ha).dist (hunif.tendsto_at hb))
      (Eventually.of_forall fun k ↦ (hvk_lip k).dist_le_mul a ha b hb)
  have hv_grad : ∀ y ∈ K, HasGradientAt v (∇ v y) y := fun y hy ↦ by
    obtain ⟨py, -, hpy_uniq⟩ := huniq y hy
    have hgd := hasGradientAt_of_singleton_upperDiff hΩ.isOpen hΩ.convex hv_sc (hKΩ hy)
      (fun q hq ↦ hpy_uniq q hq)
    simpa [hgd.gradient] using hgd
  obtain ⟨p, -, ψ, hψ_mono, hp_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) L).tendsto_subseq fun m ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_gradient_le_of_lipschitzOnWith
        hΩ.isOpen (hvk_lip (n (φ m))) (x (φ m)) (hKΩ (hxK (φ m)))
  obtain ⟨q, -, η, hη_mono, hq_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) L).tendsto_subseq fun m ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using norm_gradient_le_of_lipschitzOnWith
        hΩ.isOpen hv_lip (x (φ (ψ m))) (hKΩ (hxK (φ (ψ m))))
  let idx : ℕ → ℕ := fun m ↦ φ (ψ (η m))
  have hidx_lim : Tendsto (fun m ↦ n (idx m)) atTop atTop :=
    Filter.tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨N, fun m hm ↦
      (hm.trans ((hφ_mono.comp (hψ_mono.comp hη_mono)).id_le m)).trans (hn_ge (idx m))⟩
  have hx_sub : Tendsto (fun m ↦ x (idx m)) atTop (𝓝 xbar) :=
    (hx_lim.comp hψ_mono.tendsto_atTop).comp hη_mono.tendsto_atTop
  have hp_sub : Tendsto (fun m ↦ ∇ (vk (n (idx m))) (x (idx m))) atTop (𝓝 p) :=
    hp_lim.comp hη_mono.tendsto_atTop
  have hvx_v_lim : Tendsto (fun m ↦ v (x (idx m))) atTop (𝓝 (v xbar)) :=
    (hv_lip.continuousOn xbar (hKΩ hxbar)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub
        (Eventually.of_forall fun m ↦ hKΩ (hxK (idx m))))
  have hvx_lim : Tendsto (fun m ↦ vk (n (idx m)) (x (idx m))) atTop (𝓝 (v xbar)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have h1 := hidx_lim.eventually (Metric.tendstoUniformlyOn_iff.1 hunif (δ / 2) (by positivity))
    have h2 := hvx_v_lim.eventually (Metric.ball_mem_nhds (v xbar) (by positivity : 0 < δ / 2))
    filter_upwards [h1, h2] with m hm1 hm2
    have hmx := hm1 (x (idx m)) (hKΩ (hxK (idx m)))
    rw [Real.dist_eq] at hmx hm2 ⊢; rw [abs_sub_comm] at hmx
    exact (abs_sub_le _ (v (x (idx m))) _).trans_lt (add_lt_add hmx hm2) |>.trans_eq (add_halves δ)
  have hp_upper : p ∈ upperDiff v xbar := by
    rw [mem_upperDiff_iff_forall_paraboloid hΩ.isOpen hΩ.convex hv_sc (hKΩ hxbar)]; intro y hy
    refine le_of_tendsto_of_tendsto ((hunif.tendsto_at hy).comp hidx_lim)
      ((hvx_lim.add (hp_sub.inner (tendsto_const_nhds.sub hx_sub))).add
        (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hx_sub).norm).pow 2)))
      (Eventually.of_forall fun m ↦ ?_)
    obtain ⟨pm, hpm⟩ := hvk_sc (n (idx m)) (x (idx m)) (hKΩ (hxK (idx m)))
    have hpm_eq : pm = ∇ (vk (n (idx m))) (x (idx m)) :=
      TauCeti.eq_gradient_of_paraboloid (hx_diff (idx m))
        (eventually_of_mem (hΩ.isOpen.mem_nhds (hKΩ (hxK (idx m)))) hpm)
    simpa only [← hpm_eq, Function.comp_apply] using hpm y hy
  have hq_upper : q ∈ upperDiff v xbar := by
    rw [mem_upperDiff_iff_forall_paraboloid hΩ.isOpen hΩ.convex hv_sc (hKΩ hxbar)]; intro y hy
    refine ge_of_tendsto ((hvx_v_lim.add (hq_lim.inner (tendsto_const_nhds.sub hx_sub))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hx_sub).norm).pow 2)))
      (Eventually.of_forall fun m ↦ ?_)
    obtain ⟨qm, hqm⟩ := hv_sc (x (idx m)) (hKΩ (hxK (idx m)))
    have hqm_eq : qm = ∇ v (x (idx m)) :=
      TauCeti.eq_gradient_of_paraboloid (hv_grad (x (idx m)) (hxK (idx m))).differentiableAt
        (eventually_of_mem (hΩ.isOpen.mem_nhds (hKΩ (hxK (idx m)))) hqm)
    simpa only [← hqm_eq, Function.comp_apply, idx] using hqm y hy
  have hpq : p = q := by
    obtain ⟨_, _, hpx_uniq⟩ := huniq xbar hxbar
    exact (hpx_uniq p hp_upper).trans (hpx_uniq q hq_upper).symm
  have hdiff_lim : Tendsto (fun m ↦ ‖∇ (vk (n (idx m))) (x (idx m)) - ∇ v (x (idx m))‖)
      atTop (𝓝 0) := by simpa [hpq, sub_self] using (hp_sub.sub hq_lim).norm
  linarith [ge_of_tendsto hdiff_lim (Eventually.of_forall fun m ↦ (hx_err (idx m)).le)]

/-- Uniform gradient convergence on `K ∩ {x | ∀ n, DifferentiableAt ℝ (vk n) x}` when
`upperDiff v x` is a singleton on compact `K ⊆ Ω`. -/
theorem tendstoUniformlyOn_gradient_of_singleton_upperDiff {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ n, TauCeti.IsSemiConcaveOn C Ω (vk n))
    (hvk_lip : ∀ n, LipschitzOnWith L (vk n) Ω)
    (hunif : TendstoUniformlyOn vk v atTop Ω)
    (huniq : ∀ x ∈ K, ∃! p, p ∈ upperDiff v x) :
    TendstoUniformlyOn (fun n ↦ ∇ (vk n)) (∇ v) atTop
      (K ∩ {x | ∀ n, DifferentiableAt ℝ (vk n) x}) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [tendsto_gradient_uniform_of_singleton_upperDiff hΩ hK hKΩ hv_sc hvk_sc
    hvk_lip hunif huniq (ε / 2) (by positivity)] with n hn x hx
  rw [dist_comm, dist_eq_norm]; exact (hn x hx.1 (hx.2 n)).trans_lt (half_lt_self hε)

/-- Repaired `W^{1,∞}(K)` gradient convergence (`eLpNorm ... ⊤ → 0`) on compact `K ⊆ Ω` where
`upperDiff v x` is a singleton. -/
theorem tendsto_eLpNorm_top_gradient_of_singleton_upperDiff {d : ℕ} {C : ℝ} {L : ℝ≥0}
    {Ω K : Set (EuclideanSpace ℝ (Fin d))} {vk : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    (hvk_sc : ∀ n, TauCeti.IsSemiConcaveOn C Ω (vk n))
    (hvk_lip : ∀ n, LipschitzOnWith L (vk n) Ω)
    (hunif : TendstoUniformlyOn vk v atTop Ω)
    (huniq : ∀ x ∈ K, ∃! p, p ∈ upperDiff v x) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ ∇ (vk n) x - ∇ v x) ⊤ (volume.restrict K))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  have hε : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | hdt
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hdt, by rw [ENNReal.ofReal_toReal hdt]⟩
  obtain ⟨ε, hε_pos, hε_le⟩ := hε
  filter_upwards [tendsto_gradient_uniform_of_singleton_upperDiff hΩ hK hKΩ hv_sc hvk_sc
    hvk_lip hunif huniq ε hε_pos] with n hn
  have hae_diff : ∀ᵐ x ∂(volume.restrict K), DifferentiableAt ℝ (vk n) x := by
    refine ae_restrict_of_ae_restrict_of_subset hKΩ ?_
    rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
    filter_upwards [(hvk_sc n).ae_existsUnique_isSymmetric_isLittleO (μ := volume) hΩ.isOpen]
      with x hx hxΩ
    exact (hx hxΩ).1
  have hm : AEStronglyMeasurable (fun x ↦ ∇ (vk n) x - ∇ v x) (volume.restrict K) :=
    ((TauCeti.measurable_gradient (vk n)).sub (TauCeti.measurable_gradient v)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  exact (eLpNormEssSup_le_of_ae_bound (by
    filter_upwards [ae_restrict_mem hK.measurableSet, hae_diff] with x hxK hdx
    exact hn x hxK hdx)).trans hε_le

end GradientConvergence

end Papers.arxiv_2602_07770
