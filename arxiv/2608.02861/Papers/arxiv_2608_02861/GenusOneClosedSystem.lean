module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02861.GenusLoopHierarchy

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.UniformConvergence
import Papers.arxiv_2608_02861.UnitaryDevelopment

/-!
# Closed Genus-One Loop Hierarchy and Euler Discrete Loop Equations

This module formalizes Appendix A and Section 5.2.2 of `arXiv:2608.02861v1` under standard Lean
axioms:

- Smooth three-segment concatenation `concatThreePath`
  ($\gamma|_{[a, u]} * \gamma|_{[v, e]} * \gamma|_{[c, v]}$) and two-point source `beta0`
  (`\label{eq:beta0}`).
- Planar two-point loop equation `planarTwoPoint_solves_loop_eq` (`\label{prop:W2-loop}`,
  `\label{eq:W2-loop}`, `\label{eq:W2-loop-main}`) derived from the planar two-trace
  Schwinger--Dyson recursion (`planarConnMoment_sd`) and Chen concatenation.
- Volterra uniqueness for the coupled closed genus-one integral hierarchy
  `closed_genusOne_hierarchy_unique` (`\label{eq:int-0-app}`, `\label{eq:int-2}`,
  `\label{eq:int-1-app}`).
- Explicit Euler discrete loop recurrences `discreteK0`, `discreteC2`, `discreteK1` on increment
  lists, together with their base cases and exact recurrence equations (`\label{eq:euler-ct}`,
  `\label{eq:c2-disc}`, `\label{eq:K1-disc}`).
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2608_02861

/-! ### 1. Three-Segment Concatenation and Planar Two-Point Source $\beta_0$ -/

section PlanarTwoPointLoop

variable {d : ℕ}

/-- Smooth three-segment concatenated path
$\gamma|_{[a, u]} * \gamma|_{[v, e]} * \gamma|_{[c, v]}$ parametrized on $[0, 1]$
(`\label{eq:beta0}`). -/
noncomputable def concatThreePath (γ : SmoothPath d) (a u c v e : ℝ) : SmoothPath d :=
  ⟨smoothConcat (smoothConcat γ.1 a u γ.1 v e) 0 1 γ.1 c v,
    contDiff_smoothConcat (contDiff_smoothConcat γ.2 γ.2 a u v e) γ.2 0 1 c v⟩

theorem concatThreePath_val (γ : SmoothPath d) (a u c v e : ℝ) :
    (concatThreePath γ a u c v e).1 =
      smoothConcat (smoothConcat γ.1 a u γ.1 v e) 0 1 γ.1 c v := by
  unfold concatThreePath; rfl

/-- Source term $\beta_0(a, b; c, e) = -\int_a^b \int_c^e \langle \dot{\gamma}(u),
\dot{\gamma}(v) \rangle\,\mathcal{W}_0(\gamma|_{[a, u]} * \gamma|_{[v, e]} * \gamma|_{[c, v]})\,
\mathrm{d}v\,\mathrm{d}u$ of the planar two-point loop equation (`\label{eq:beta0}`). -/
noncomputable def beta0 (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) : ℂ :=
  -∫ u in a..b, ∫ v in c..e,
    ((inner ℝ (deriv γ.1 u) (deriv γ.1 v) : ℝ) : ℂ) *
      planarWilsonLine d (concatThreePath γ a u c v e) 0 1

theorem beta0_def (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    beta0 d γ a b c e =
      -∫ u in a..b, ∫ v in c..e,
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 v) : ℝ) : ℂ) *
          planarWilsonLine d (concatThreePath γ a u c v e) 0 1 := by
  unfold beta0; rfl

private lemma sigma_triple_ext {α : Type*} {w₁ w₂ : List α} (hw : w₁ = w₂)
    {i₁ : Fin (w₁.length + 1)} {i₂ : Fin (w₂.length + 1)} (hi : i₁.1 = i₂.1)
    {j₁ : Fin ((w₁.take i₁.1).length + 1)} {j₂ : Fin ((w₂.take i₂.1).length + 1)}
    (hj : j₁.1 = j₂.1) :
    (⟨w₁, i₁, j₁⟩ : Σ w : List α, Σ i : Fin (w.length + 1), Fin ((w.take i.1).length + 1)) =
      ⟨w₂, i₂, j₂⟩ := by
  subst hw
  obtain rfl : i₁ = i₂ := Fin.ext hi
  obtain rfl : j₁ = j₂ := Fin.ext hj
  rfl

private def listTripleSplitEquiv (α : Type*) :
    (Σ w : List α, Σ i : Fin (w.length + 1), Fin ((w.take i.1).length + 1)) ≃
      List α × List α × List α where
  toFun p := ((p.1.take p.2.1.1).take p.2.2.1, (p.1.take p.2.1.1).drop p.2.2.1, p.1.drop p.2.1.1)
  invFun q := ⟨q.1 ++ q.2.1 ++ q.2.2,
    ⟨(q.1 ++ q.2.1).length, by simp⟩,
    ⟨q.1.length, by rw [List.take_left]; simp⟩⟩
  left_inv p := by
    have h1 : (p.1.take p.2.1.1).take p.2.2.1 ++ (p.1.take p.2.1.1).drop p.2.2.1 =
        p.1.take p.2.1.1 := List.take_append_drop _ _
    have h2 : (p.1.take p.2.1.1).take p.2.2.1 ++ (p.1.take p.2.1.1).drop p.2.2.1 ++
        p.1.drop p.2.1.1 = p.1 := by rw [h1, List.take_append_drop]
    have hi : ((p.1.take p.2.1.1).take p.2.2.1 ++ (p.1.take p.2.1.1).drop p.2.2.1).length =
        p.2.1.1 := by rw [h1, List.length_take_of_le (Nat.lt_succ_iff.mp p.2.1.2)]
    have hj : ((p.1.take p.2.1.1).take p.2.2.1).length = p.2.2.1 :=
      List.length_take_of_le (Nat.lt_succ_iff.mp p.2.2.2)
    exact sigma_triple_ext h2 hi hj
  right_inv q := by
    have h1 : (q.1 ++ q.2.1 ++ q.2.2).take (q.1 ++ q.2.1).length = q.1 ++ q.2.1 := List.take_left
    have h2 : (q.1 ++ q.2.1 ++ q.2.2).drop (q.1 ++ q.2.1).length = q.2.2 := List.drop_left
    exact Prod.ext (by dsimp; rw [h1]; exact List.take_left)
      (Prod.ext (by dsimp; rw [h1]; exact List.drop_left) (by dsimp; exact h2))

private lemma planarWilsonLine_concatThreePath_eq_tsum (γ : SmoothPath d) (a u c v e : ℝ) :
    planarWilsonLine d (concatThreePath γ a u c v e) 0 1 =
      ∑' q : List (Fin d) × List (Fin d) × List (Fin d),
        planarMoment d (q.1 ++ q.2.1 ++ q.2.2) *
          (pathSig γ.1 a u q.1 : ℂ) * (pathSig γ.1 v e q.2.1 : ℂ) *
            (pathSig γ.1 c v q.2.2 : ℂ) := by
  let g : List (Fin d) × List (Fin d) × List (Fin d) → ℂ := fun q ↦
    planarMoment d (q.1 ++ q.2.1 ++ q.2.2) *
      (pathSig γ.1 a u q.1 : ℂ) * (pathSig γ.1 v e q.2.1 : ℂ) * (pathSig γ.1 c v q.2.2 : ℂ)
  have hg_sum : Summable g := by
    let V₁ := ∫ x in min a u..max a u, ‖deriv γ.1 x‖
    let V₂ := ∫ x in min v e..max v e, ‖deriv γ.1 x‖
    let V₃ := ∫ x in min c v..max c v, ‖deriv γ.1 x‖
    have hV₁ : 0 ≤ V₁ := intervalIntegral.integral_nonneg inf_le_sup fun _ _ ↦ norm_nonneg _
    have hV₂ : 0 ≤ V₂ := intervalIntegral.integral_nonneg inf_le_sup fun _ _ ↦ norm_nonneg _
    have hV₃ : 0 ≤ V₃ := intervalIntegral.integral_nonneg inf_le_sup fun _ _ ↦ norm_nonneg _
    refine Summable.of_norm_bounded (summable_exp_bound_triple d 1 (2 * V₁) (2 * V₂) (2 * V₃)
      zero_le_one (by positivity) (by positivity) (by positivity)) fun q ↦ ?_
    dsimp [g]; rw [norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have h0 : ‖planarMoment d (q.1 ++ q.2.1 ++ q.2.2)‖ ≤
        (2 : ℝ) ^ (q.1.length + q.2.1.length + q.2.2.length) := by
      simpa [List.length_append, Nat.add_assoc] using norm_planarMoment_le d (q.1 ++ q.2.1 ++ q.2.2)
    have h1 := abs_pathSig_le_factorial_any γ.contDiff_one a u q.1
    have h2 := abs_pathSig_le_factorial_any γ.contDiff_one v e q.2.1
    have h3 := abs_pathSig_le_factorial_any γ.contDiff_one c v q.2.2
    calc ‖planarMoment d (q.1 ++ q.2.1 ++ q.2.2)‖ * |pathSig γ.1 a u q.1| *
            |pathSig γ.1 v e q.2.1| * |pathSig γ.1 c v q.2.2|
        ≤ (2 : ℝ) ^ (q.1.length + q.2.1.length + q.2.2.length) *
            (V₁ ^ q.1.length / (q.1.length.factorial : ℝ)) *
            (V₂ ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
            (V₃ ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by gcongr
      _ = 1 * ((2 * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
            ((2 * V₂) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
            ((2 * V₃) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by
          rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
  rw [planarWilsonLine_def, evSeries_def]
  have hword : ∀ w : List (Fin d),
      wordCoeff (planarMGF d) w * (pathSig (concatThreePath γ a u c v e).1 0 1 w : ℂ) =
        ∑' p : (Σ i : Fin (w.length + 1), Fin ((w.take i.1).length + 1)),
          g (listTripleSplitEquiv (Fin d) ⟨w, p⟩) := fun w ↦ by
    rw [tsum_fintype, planarMGF_wordCoeff, concatThreePath_val,
      pathSig_smoothConcat (contDiff_one_smoothConcat γ.contDiff_one γ.contDiff_one a u v e)
        γ.contDiff_one 0 1 c v w,
      List.sum_map_wordSplits, Complex.ofReal_sum, Finset.mul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pathSig_smoothConcat γ.contDiff_one γ.contDiff_one a u v e (w.take i.1),
      List.sum_map_wordSplits, Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g, listTripleSplitEquiv, Equiv.coe_fn_mk]
    have hw : (w.take i.1).take j.1 ++ (w.take i.1).drop j.1 ++ w.drop i.1 = w := by
      rw [List.take_append_drop, List.take_append_drop]
    rw [hw]; push_cast; ring
  simp_rw [hword]
  have hsum_sig : Summable (fun p : (Σ w : List (Fin d),
      Σ i : Fin (w.length + 1), Fin ((w.take i.1).length + 1)) ↦
        g (listTripleSplitEquiv (Fin d) p)) :=
    (listTripleSplitEquiv (Fin d)).summable_iff.mpr hg_sum
  rw [← (listTripleSplitEquiv (Fin d)).tsum_eq g]
  exact hsum_sig.tsum_sigma.symm

private lemma continuous_planarWilsonLine_concatThreePath (γ : SmoothPath d) (a c e : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ planarWilsonLine d (concatThreePath γ a p.1 c p.2 e) 0 1) := by
  simp_rw [planarWilsonLine_concatThreePath_eq_tsum]
  rw [continuous_iff_continuousAt]
  intro p₀
  let R : ℝ := max (max |a| (max |c| |e|)) (max |p₀.1| |p₀.2|) + 1
  have hR : 0 ≤ R := by
    have : 0 ≤ |a| := abs_nonneg a
    have h1 : |a| ≤ max (max |a| (max |c| |e|)) (max |p₀.1| |p₀.2|) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have ha : a ∈ Set.Icc (-R) R := abs_le.mp <| by
    have := le_trans (le_max_left |a| (max |c| |e|)) (le_max_left _ (max |p₀.1| |p₀.2|)); linarith
  have hc : c ∈ Set.Icc (-R) R := abs_le.mp <| by
    have := le_trans (le_trans (le_max_left |c| |e|) (le_max_right |a| _))
      (le_max_left _ (max |p₀.1| |p₀.2|)); linarith
  have he : e ∈ Set.Icc (-R) R := abs_le.mp <| by
    have := le_trans (le_trans (le_max_right |c| |e|) (le_max_right |a| _))
      (le_max_left _ (max |p₀.1| |p₀.2|)); linarith
  let box : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hbox_nhds : box ∈ 𝓝 p₀ := by
    have hm1 : |p₀.1| < R := by
      have := le_trans (le_max_left |p₀.1| |p₀.2|) (le_max_right (max |a| (max |c| |e|)) _)
      linarith
    have hm2 : |p₀.2| < R := by
      have := le_trans (le_max_right |p₀.1| |p₀.2|) (le_max_right (max |a| (max |c| |e|)) _)
      linarith
    exact prod_mem_nhds (Icc_mem_nhds (abs_lt.mp hm1).1 (abs_lt.mp hm1).2)
      (Icc_mem_nhds (abs_lt.mp hm2).1 (abs_lt.mp hm2).2)
  let L : ℝ := ∫ x in (-R)..R, ‖deriv γ.1 x‖
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  have hint_R : IntervalIntegrable (fun x ↦ ‖deriv γ.1 x‖) volume (-R) R :=
    (γ.contDiff_one.continuous_deriv le_rfl).norm.intervalIntegrable _ _
  have hseg : ∀ {x y : ℝ}, x ∈ Set.Icc (-R) R → y ∈ Set.Icc (-R) R → ∀ w : List (Fin d),
      |pathSig γ.1 x y w| ≤ L ^ w.length / (w.length.factorial : ℝ) := fun {x y} hx hy w ↦
    (abs_pathSig_le_factorial_any γ.contDiff_one x y w).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _)
          (intervalIntegral.integral_mono_interval (le_min hx.1 hy.1) min_le_max
            (max_le hx.2 hy.2) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_R) _)
        (by positivity))
  have hcont_on : ContinuousOn (fun p : ℝ × ℝ ↦
      ∑' q : List (Fin d) × List (Fin d) × List (Fin d),
        planarMoment d (q.1 ++ q.2.1 ++ q.2.2) * (pathSig γ.1 a p.1 q.1 : ℂ) *
          (pathSig γ.1 p.2 e q.2.1 : ℂ) * (pathSig γ.1 c p.2 q.2.2 : ℂ)) box := by
    refine continuousOn_tsum (u := fun q : List (Fin d) × List (Fin d) × List (Fin d) ↦
        1 * ((2 * L) ^ q.1.length / (q.1.length.factorial : ℝ)) *
          ((2 * L) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
          ((2 * L) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)))
      (fun q ↦ ?_)
      (summable_exp_bound_triple d 1 (2 * L) (2 * L) (2 * L)
        zero_le_one (by positivity) (by positivity) (by positivity))
      (fun q p hp ↦ ?_)
    · have h1 : Continuous (fun p : ℝ × ℝ ↦ (pathSig γ.1 a p.1 q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_pathSig γ.contDiff_one a q.1).comp continuous_fst)
      have h2 : Continuous (fun p : ℝ × ℝ ↦ (pathSig γ.1 p.2 e q.2.1 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_uncurry_pathSig γ.contDiff_one q.2.1).comp
            (continuous_snd.prodMk continuous_const))
      have h3 : Continuous (fun p : ℝ × ℝ ↦ (pathSig γ.1 c p.2 q.2.2 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_pathSig γ.contDiff_one c q.2.2).comp continuous_snd)
      exact (((continuous_const.mul h1).mul h2).mul h3).continuousOn
    · rw [norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have h0 : ‖planarMoment d (q.1 ++ q.2.1 ++ q.2.2)‖ ≤
          (2 : ℝ) ^ (q.1.length + q.2.1.length + q.2.2.length) := by
        simpa [List.length_append, Nat.add_assoc] using
          norm_planarMoment_le d (q.1 ++ q.2.1 ++ q.2.2)
      have h1 := hseg ha hp.1 q.1
      have h2 := hseg hp.2 he q.2.1
      have h3 := hseg hc hp.2 q.2.2
      calc ‖planarMoment d (q.1 ++ q.2.1 ++ q.2.2)‖ * |pathSig γ.1 a p.1 q.1| *
              |pathSig γ.1 p.2 e q.2.1| * |pathSig γ.1 c p.2 q.2.2|
          ≤ (2 : ℝ) ^ (q.1.length + q.2.1.length + q.2.2.length) *
              (L ^ q.1.length / (q.1.length.factorial : ℝ)) *
              (L ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
              (L ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by gcongr
        _ = 1 * ((2 * L) ^ q.1.length / (q.1.length.factorial : ℝ)) *
              ((2 * L) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
              ((2 * L) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by
            rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
  exact hcont_on.continuousAt hbox_nhds

/-! ### 2. Proof of the Planar Two-Point Loop Equation -/

private lemma planarTwoPoint_termA_triple_summable (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) (μ : Fin d) :
    Summable (fun q : List (Fin d) × List (Fin d) × List (Fin d) ↦
      (planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
        planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1) *
        (pathSig γ.1 a b (q.1 ++ [μ] ++ q.2.1 ++ [μ]) : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ)) := by
  obtain ⟨C, hC, r0, hr0, hb⟩ := exists_norm_connGenusMoment_bound d 0
  have hconn : ∀ K L : List (Fin d), ‖planarConnMoment d K L‖ ≤ C * r0 ^ (K.length + L.length) :=
    fun K L ↦ by simpa only [planarConnMoment_def] using hb K L
  let V₁ := oneVar γ.1 a b; let V₂ := oneVar γ.1 c e
  have hV₁ : 0 ≤ V₁ := oneVar_nonneg γ.contDiff_one hab
  have hV₂ : 0 ≤ V₂ := oneVar_nonneg γ.contDiff_one hce
  let R₀ : ℝ := max 2 r0
  have hR₀ : 0 ≤ R₀ := le_trans (by norm_num) (le_max_left _ _)
  refine Summable.of_norm_bounded (summable_exp_bound_triple d (2 * C * V₁ ^ 2)
    (R₀ * V₁) (R₀ * V₁) (R₀ * V₂) (by positivity) (by positivity) (by positivity)
    (by positivity)) fun q ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hlen : (q.1 ++ [μ] ++ q.2.1 ++ [μ]).length = (q.1.length + q.2.1.length) + 2 := by
    simp; omega
  have hsig1 : |pathSig γ.1 a b (q.1 ++ [μ] ++ q.2.1 ++ [μ])| ≤
      V₁ ^ 2 * ((V₁ ^ q.1.length / (q.1.length.factorial : ℝ)) *
        (V₁ ^ q.2.1.length / (q.2.1.length.factorial : ℝ))) := by
    have h1 := abs_pathSig_le_factorial γ.contDiff_one hab (q.1 ++ [μ] ++ q.2.1 ++ [μ])
    rw [hlen, pow_add] at h1
    have hfac : ((q.1.length + q.2.1.length).factorial : ℝ) ≤
        (((q.1.length + q.2.1.length) + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h2 : V₁ ^ (q.1.length + q.2.1.length) * V₁ ^ 2 /
          (((q.1.length + q.2.1.length) + 2).factorial : ℝ) ≤
        V₁ ^ 2 * (V₁ ^ (q.1.length + q.2.1.length) /
          ((q.1.length + q.2.1.length).factorial : ℝ)) := by
      rw [mul_comm (V₁ ^ (q.1.length + q.2.1.length)), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (pow_nonneg hV₁ _) (by positivity) hfac) (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (pow_add_div_factorial_le_prod V₁ hV₁ q.1.length q.2.1.length) (by positivity)))
  have hsig2 := abs_pathSig_le_factorial γ.contDiff_one hce q.2.2
  have hcoeff : ‖planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
      planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1‖ ≤
      2 * C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
    have h1 : ‖planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2‖ ≤
        C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
      rw [norm_mul]
      calc ‖planarMoment d q.1‖ * ‖planarConnMoment d q.2.1 q.2.2‖
          ≤ R₀ ^ q.1.length * (C * R₀ ^ (q.2.1.length + q.2.2.length)) :=
            mul_le_mul ((norm_planarMoment_le d q.1).trans
              (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
              ((hconn q.2.1 q.2.2).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr0.le (le_max_right _ _) _) hC.le))
              (norm_nonneg _) (by positivity)
        _ = C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
            rw [pow_add, pow_add]; ring
    have h2 : ‖planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1‖ ≤
        C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
      rw [norm_mul]
      calc ‖planarConnMoment d q.1 q.2.2‖ * ‖planarMoment d q.2.1‖
          ≤ (C * R₀ ^ (q.1.length + q.2.2.length)) * R₀ ^ q.2.1.length :=
            mul_le_mul ((hconn q.1 q.2.2).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr0.le (le_max_right _ _) _) hC.le))
              ((norm_planarMoment_le d q.2.1).trans
                (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
              (norm_nonneg _) (by positivity)
        _ = C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
            rw [pow_add, pow_add]; ring
    exact (norm_add_le _ _).trans (by linarith)
  calc ‖planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
          planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1‖ *
          |pathSig γ.1 a b (q.1 ++ [μ] ++ q.2.1 ++ [μ])| * |pathSig γ.1 c e q.2.2|
      ≤ (2 * C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length)) *
          (V₁ ^ 2 * ((V₁ ^ q.1.length / (q.1.length.factorial : ℝ)) *
            (V₁ ^ q.2.1.length / (q.2.1.length.factorial : ℝ)))) *
          (V₂ ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by gcongr
    _ = 2 * C * V₁ ^ 2 * ((R₀ * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
          ((R₀ * V₁) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
          ((R₀ * V₂) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by
        rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring

private lemma abs_pathSig_append_singleton_le (γ : SmoothPath d) {a b : ℝ} (hab : a ≤ b)
    (w : List (Fin d)) (μ : Fin d) :
    |pathSig γ.1 a b (w ++ [μ])| ≤
      oneVar γ.1 a b * ((oneVar γ.1 a b) ^ w.length / (w.length.factorial : ℝ)) := by
  have hV : 0 ≤ oneVar γ.1 a b := oneVar_nonneg γ.contDiff_one hab
  have h1 := abs_pathSig_le_factorial γ.contDiff_one hab (w ++ [μ])
  simp only [List.length_append, List.length_singleton] at h1
  have hfac : (w.length.factorial : ℝ) ≤ ((w.length + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  rw [pow_succ'] at h1
  exact h1.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hV _) (by positivity) hfac) hV)

private lemma planarTwoPoint_termB_triple_summable (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) (μ : Fin d) :
    Summable (fun q : List (Fin d) × List (Fin d) × List (Fin d) ↦
      planarMoment d (q.1 ++ q.2.2 ++ q.2.1) *
        (pathSig γ.1 a b (q.1 ++ [μ]) : ℂ) * (pathSig γ.1 c e (q.2.1 ++ [μ] ++ q.2.2) : ℂ)) := by
  let V₁ := oneVar γ.1 a b; let V₂ := oneVar γ.1 c e
  have hV₁ : 0 ≤ V₁ := oneVar_nonneg γ.contDiff_one hab
  have hV₂ : 0 ≤ V₂ := oneVar_nonneg γ.contDiff_one hce
  refine Summable.of_norm_bounded (summable_exp_bound_triple d (V₁ * V₂)
    (2 * V₁) (2 * V₂) (2 * V₂) (by positivity) (by positivity) (by positivity)
    (by positivity)) fun q ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 : ‖planarMoment d (q.1 ++ q.2.2 ++ q.2.1)‖ ≤
      (2 : ℝ) ^ (q.1.length + q.2.2.length + q.2.1.length) := by
    simpa [List.length_append, Nat.add_assoc] using norm_planarMoment_le d (q.1 ++ q.2.2 ++ q.2.1)
  have hsig1 := abs_pathSig_append_singleton_le γ hab q.1 μ
  have hsig2 : |pathSig γ.1 c e (q.2.1 ++ [μ] ++ q.2.2)| ≤
      V₂ * ((V₂ ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
        (V₂ ^ q.2.2.length / (q.2.2.length.factorial : ℝ))) := by
    have h1 := abs_pathSig_le_factorial γ.contDiff_one hce (q.2.1 ++ [μ] ++ q.2.2)
    have hlen : (q.2.1 ++ [μ] ++ q.2.2).length = (q.2.1.length + q.2.2.length) + 1 := by
      simp; omega
    rw [hlen, pow_succ'] at h1
    have hfac : ((q.2.1.length + q.2.2.length).factorial : ℝ) ≤
        (((q.2.1.length + q.2.2.length) + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ _)
    exact h1.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_left (pow_nonneg hV₂ _) (by positivity) hfac).trans
          (pow_add_div_factorial_le_prod V₂ hV₂ q.2.1.length q.2.2.length)) hV₂)
  calc ‖planarMoment d (q.1 ++ q.2.2 ++ q.2.1)‖ * |pathSig γ.1 a b (q.1 ++ [μ])| *
          |pathSig γ.1 c e (q.2.1 ++ [μ] ++ q.2.2)|
      ≤ (2 : ℝ) ^ (q.1.length + q.2.2.length + q.2.1.length) *
          (V₁ * (V₁ ^ q.1.length / (q.1.length.factorial : ℝ))) *
          (V₂ * ((V₂ ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
            (V₂ ^ q.2.2.length / (q.2.2.length.factorial : ℝ)))) := by gcongr
    _ = V₁ * V₂ * ((2 * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
          ((2 * V₂) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
          ((2 * V₂) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by
        rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring

private lemma planarTwoPoint_termA_eq (γ : SmoothPath d) {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (μ : Fin d) :
    (∑' q : List (Fin d) × List (Fin d) × List (Fin d),
      (planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
        planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1) *
        (pathSig γ.1 a b (q.1 ++ [μ] ++ q.2.1 ++ [μ]) : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ)) =
      ∫ r in a..b, ∫ u in a..r,
        (planarWilsonLine d γ a u * planarTwoPoint d γ u r c e +
          planarTwoPoint d γ a u c e * planarWilsonLine d γ u r) *
          ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ)) := by
  obtain ⟨C, hC, r0, hr0, hb⟩ := exists_norm_connGenusMoment_bound d 0
  have hconn : ∀ K L : List (Fin d), ‖planarConnMoment d K L‖ ≤ C * r0 ^ (K.length + L.length) :=
    fun K L ↦ by simpa only [planarConnMoment_def] using hb K L
  obtain ⟨B, hB, hderiv_le⟩ := path_deriv_bound γ a b
  let V₁ := oneVar γ.1 a b; let V₂ := oneVar γ.1 c e
  have hV₁ : 0 ≤ V₁ := oneVar_nonneg γ.contDiff_one hab
  have hV₂ : 0 ≤ V₂ := oneVar_nonneg γ.contDiff_one hce
  let R₀ : ℝ := max 2 r0
  have hR₀ : 0 ≤ R₀ := le_trans (by norm_num) (le_max_left _ _)
  let F : List (Fin d) × List (Fin d) × List (Fin d) → ℝ → ℝ → ℂ := fun q r u ↦
    (planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
      planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1) *
      (pathSig γ.1 a u q.1 : ℂ) * (pathSig γ.1 u r q.2.1 : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ) *
      ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))
  have hF_cont : ∀ q : List (Fin d) × List (Fin d) × List (Fin d),
      Continuous (Function.uncurry (F q)) := fun q ↦
    ((((continuous_const.mul ((Complex.continuous_ofReal.comp
      (continuous_pathSig γ.contDiff_one a q.1)).comp continuous_snd)).mul
      ((Complex.continuous_ofReal.comp
        (continuous_uncurry_pathSig γ.contDiff_one q.2.1)).comp continuous_swap)).mul
      continuous_const).mul
      (((Complex.continuous_ofReal.comp
        (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_snd).mul
        ((Complex.continuous_ofReal.comp
          (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_fst)))
  have hpair : ∀ q : List (Fin d) × List (Fin d) × List (Fin d),
      (planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
        planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1) *
        (pathSig γ.1 a b (q.1 ++ [μ] ++ q.2.1 ++ [μ]) : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ) =
        ∫ r in a..b, ∫ u in a..r, F q r u := fun q ↦ by
    rw [pathSig_marked_word γ.contDiff_one hab q.1 q.2.1 μ]
    have hc_in : ∀ r : ℝ, Continuous (fun u ↦
        pathSig γ.1 a u q.1 * pathSig γ.1 u r q.2.1 * (deriv γ.1 u μ * deriv γ.1 r μ)) := fun r ↦
      ((continuous_pathSig γ.contDiff_one a q.1).mul
        ((continuous_uncurry_pathSig γ.contDiff_one q.2.1).comp
          (continuous_id.prodMk continuous_const))).mul
        ((continuous_coord_deriv γ.contDiff_one μ).mul continuous_const)
    have hc_out : Continuous (fun r ↦ ∫ u in a..r,
        pathSig γ.1 a u q.1 * pathSig γ.1 u r q.2.1 * (deriv γ.1 u μ * deriv γ.1 r μ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        ((((continuous_pathSig γ.contDiff_one a q.1).comp continuous_snd).mul
          ((continuous_uncurry_pathSig γ.contDiff_one q.2.1).comp continuous_swap)).mul
          (((continuous_coord_deriv γ.contDiff_one μ).comp continuous_snd).mul
            ((continuous_coord_deriv γ.contDiff_one μ).comp continuous_fst))) continuous_id
    rw [mul_right_comm, const_mul_ofReal_intervalIntegral _ _ hc_out]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [const_mul_ofReal_intervalIntegral _ _ (hc_in r)]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [F]; push_cast; ring
  simp_rw [hpair]
  let M : List (Fin d) × List (Fin d) × List (Fin d) → ℝ := fun q ↦
    (2 * C * B ^ 2) * ((R₀ * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
      ((R₀ * V₁) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
      ((R₀ * V₂) ^ q.2.2.length / (q.2.2.length.factorial : ℝ))
  have hM_sum : Summable M :=
    summable_exp_bound_triple d (2 * C * B ^ 2) (R₀ * V₁) (R₀ * V₁) (R₀ * V₂)
      (by positivity) (by positivity) (by positivity) (by positivity)
  have hpt : ∀ (q : List (Fin d) × List (Fin d) × List (Fin d)) {u r : ℝ},
      a ≤ u → u ≤ r → r ≤ b → ‖F q r u‖ ≤ M q := fun q u r hau hur hrb ↦ by
    dsimp [F, M]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : ‖planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
        planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1‖ ≤
        2 * C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
      have h1 : ‖planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2‖ ≤
          C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
        rw [norm_mul]
        calc ‖planarMoment d q.1‖ * ‖planarConnMoment d q.2.1 q.2.2‖
            ≤ R₀ ^ q.1.length * (C * R₀ ^ (q.2.1.length + q.2.2.length)) :=
              mul_le_mul ((norm_planarMoment_le d q.1).trans
                (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
                ((hconn q.2.1 q.2.2).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hr0.le (le_max_right _ _) _) hC.le))
                (norm_nonneg _) (by positivity)
          _ = C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
              rw [pow_add, pow_add]; ring
      have h2 : ‖planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1‖ ≤
          C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
        rw [norm_mul]
        calc ‖planarConnMoment d q.1 q.2.2‖ * ‖planarMoment d q.2.1‖
            ≤ (C * R₀ ^ (q.1.length + q.2.2.length)) * R₀ ^ q.2.1.length :=
              mul_le_mul ((hconn q.1 q.2.2).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hr0.le (le_max_right _ _) _) hC.le))
                ((norm_planarMoment_le d q.2.1).trans
                  (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
                (norm_nonneg _) (by positivity)
          _ = C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length) := by
              rw [pow_add, pow_add]; ring
      exact (norm_add_le _ _).trans (by linarith)
    have hs1 := abs_pathSig_le_sub γ.contDiff_one le_rfl hau (hur.trans hrb) q.1
    have hs2 := abs_pathSig_le_sub γ.contDiff_one hau hur hrb q.2.1
    have hs3 := abs_pathSig_le_factorial γ.contDiff_one hce q.2.2
    have hd1 := hderiv_le u ⟨hau, hur.trans hrb⟩ μ
    have hd2 := hderiv_le r ⟨hau.trans hur, hrb⟩ μ
    calc ‖planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
            planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1‖ *
            |pathSig γ.1 a u q.1| * |pathSig γ.1 u r q.2.1| * |pathSig γ.1 c e q.2.2| *
            (|deriv γ.1 u μ| * |deriv γ.1 r μ|)
        ≤ (2 * C * R₀ ^ (q.1.length + q.2.1.length + q.2.2.length)) *
            (V₁ ^ q.1.length / (q.1.length.factorial : ℝ)) *
            (V₁ ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
            (V₂ ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) * (B * B) := by gcongr
      _ = 2 * C * B ^ 2 * ((R₀ * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
            ((R₀ * V₁) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
            ((R₀ * V₂) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by
          rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
  have houter_bound : ∀ q r, r ∈ Set.Icc a b → ‖∫ u in a..r, F q r u‖ ≤ (b - a) * M q :=
    fun q r hr ↦ by
      calc ‖∫ u in a..r, F q r u‖ ≤ M q * |r - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
              rw [Set.uIoc_of_le hr.1] at hu; exact hpt q hu.1.le hu.2 hr.2
        _ ≤ (b - a) * M q := by
            rw [abs_of_nonneg (sub_nonneg.mpr hr.1), mul_comm]
            exact mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 a) (by dsimp [M]; positivity)
  rw [tsum_intervalIntegral_eq_of_bound (fun q r ↦ ∫ u in a..r, F q r u) hab
    (fun q ↦ (b - a) * M q)
    (fun q ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (hF_cont q)
      continuous_id)
    houter_bound (hM_sum.mul_left (b - a))
    (fun r hr ↦ Summable.of_norm_bounded (hM_sum.mul_left (b - a)) fun q ↦ houter_bound q r hr)]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hab] at hr
  rw [tsum_intervalIntegral_eq_of_bound (fun q u ↦ F q r u) hr.1 M
    (fun q ↦ (hF_cont q).comp (continuous_const.prodMk continuous_id))
    (fun q u hu ↦ hpt q hu.1 hu.2 hr.2) hM_sum
    (fun u hu ↦ Summable.of_norm_bounded hM_sum fun q ↦ hpt q hu.1 hu.2 hr.2)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [F]
  rw [tsum_mul_right]
  congr 1
  let t1 : List (Fin d) × List (Fin d) × List (Fin d) → ℂ := fun q ↦
    (planarMoment d q.1 * (pathSig γ.1 a u q.1 : ℂ)) *
      (planarConnMoment d q.2.1 q.2.2 * (pathSig γ.1 u r q.2.1 : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ))
  let t2 : List (Fin d) × List (Fin d) × List (Fin d) → ℂ := fun q ↦
    (planarConnMoment d q.1 q.2.2 * (pathSig γ.1 a u q.1 : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ)) *
      (planarMoment d q.2.1 * (pathSig γ.1 u r q.2.1 : ℂ))
  have hs1 : Summable t1 := by
    have ha1 := summable_norm_evSeries (hasExpGrowth_planarMGF d) γ.contDiff_one a u
    have ha2 := summable_norm_planarTwoPoint d γ u r c e
    refine Summable.of_norm_bounded
      (ha1.mul_of_nonneg ha2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) fun q ↦ ?_
    dsimp [t1]; rw [norm_mul, planarMGF_wordCoeff]
  have hs2 : Summable t2 := by
    let e2 : (List (Fin d) × List (Fin d)) × List (Fin d) ≃
        List (Fin d) × List (Fin d) × List (Fin d) :=
      ⟨fun p ↦ (p.1.1, p.2, p.1.2), fun q ↦ ((q.1, q.2.2), q.2.1),
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    refine e2.summable_iff.mp ?_
    have ha1 := summable_norm_planarTwoPoint d γ a u c e
    have ha2 := summable_norm_evSeries (hasExpGrowth_planarMGF d) γ.contDiff_one u r
    refine Summable.of_norm_bounded
      (ha1.mul_of_nonneg ha2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
    dsimp [t2, e2]; rw [norm_mul, planarMGF_wordCoeff]
  have hsplit : (fun q : List (Fin d) × List (Fin d) × List (Fin d) ↦
      (planarMoment d q.1 * planarConnMoment d q.2.1 q.2.2 +
        planarConnMoment d q.1 q.2.2 * planarMoment d q.2.1) *
        (pathSig γ.1 a u q.1 : ℂ) * (pathSig γ.1 u r q.2.1 : ℂ) * (pathSig γ.1 c e q.2.2 : ℂ)) =
      fun q ↦ t1 q + t2 q := funext fun q ↦ by dsimp [t1, t2]; ring
  rw [hsplit, hs1.tsum_add hs2]
  have hts1 : (∑' q, t1 q) = planarWilsonLine d γ a u * planarTwoPoint d γ u r c e := by
    have hfa : Summable (fun w : List (Fin d) ↦ planarMoment d w * (pathSig γ.1 a u w : ℂ)) :=
      (summable_evSeries (hasExpGrowth_planarMGF d) γ.contDiff_one a u).congr
        fun w ↦ by rw [planarMGF_wordCoeff]
    have hfb := summable_planarTwoPoint d γ u r c e
    rw [planarWilsonLine_def, evSeries_def, planarTwoPoint_def]
    simp_rw [planarMGF_wordCoeff]
    exact (hfa.tsum_mul_tsum hfb hs1).symm
  have hts2 : (∑' q, t2 q) = planarTwoPoint d γ a u c e * planarWilsonLine d γ u r := by
    let e2 : (List (Fin d) × List (Fin d)) × List (Fin d) ≃
        List (Fin d) × List (Fin d) × List (Fin d) :=
      ⟨fun p ↦ (p.1.1, p.2, p.1.2), fun q ↦ ((q.1, q.2.2), q.2.1),
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [← e2.tsum_eq t2]
    have hfa := summable_planarTwoPoint d γ a u c e
    have hfb : Summable (fun w : List (Fin d) ↦ planarMoment d w * (pathSig γ.1 u r w : ℂ)) :=
      (summable_evSeries (hasExpGrowth_planarMGF d) γ.contDiff_one u r).congr
        fun w ↦ by rw [planarMGF_wordCoeff]
    rw [planarTwoPoint_def, planarWilsonLine_def, evSeries_def]
    simp_rw [planarMGF_wordCoeff]
    exact (hfa.tsum_mul_tsum hfb (e2.summable_iff.mpr hs2)).symm
  rw [hts1, hts2]

private lemma planarTwoPoint_termB_eq (γ : SmoothPath d) {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (μ : Fin d) :
    (∑' q : List (Fin d) × List (Fin d) × List (Fin d),
      planarMoment d (q.1 ++ q.2.2 ++ q.2.1) *
        (pathSig γ.1 a b (q.1 ++ [μ]) : ℂ) * (pathSig γ.1 c e (q.2.1 ++ [μ] ++ q.2.2) : ℂ)) =
      ∫ u in a..b, ∫ v in c..e,
        ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
          planarWilsonLine d (concatThreePath γ a u c v e) 0 1 := by
  obtain ⟨B₁, hB₁, hd₁⟩ := path_deriv_bound γ a b
  obtain ⟨B₂, hB₂, hd₂⟩ := path_deriv_bound γ c e
  let V₁ := oneVar γ.1 a b; let V₂ := oneVar γ.1 c e
  have hV₁ : 0 ≤ V₁ := oneVar_nonneg γ.contDiff_one hab
  have hV₂ : 0 ≤ V₂ := oneVar_nonneg γ.contDiff_one hce
  let F : List (Fin d) × List (Fin d) × List (Fin d) → ℝ → ℝ → ℂ := fun q u v ↦
    ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
      (planarMoment d (q.1 ++ q.2.2 ++ q.2.1) * (pathSig γ.1 a u q.1 : ℂ) *
        (pathSig γ.1 v e q.2.2 : ℂ) * (pathSig γ.1 c v q.2.1 : ℂ))
  have hF_cont : ∀ q : List (Fin d) × List (Fin d) × List (Fin d),
      Continuous (Function.uncurry (F q)) := fun q ↦
    (((Complex.continuous_ofReal.comp
      (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp
        (continuous_coord_deriv γ.contDiff_one μ)).comp continuous_snd)).mul
      (((continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_pathSig γ.contDiff_one a q.1)).comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp
          (continuous_uncurry_pathSig γ.contDiff_one q.2.2)).comp
          (continuous_snd.prodMk continuous_const))).mul
        ((Complex.continuous_ofReal.comp
          (continuous_pathSig γ.contDiff_one c q.2.1)).comp continuous_snd))
  have hpair : ∀ q : List (Fin d) × List (Fin d) × List (Fin d),
      planarMoment d (q.1 ++ q.2.2 ++ q.2.1) *
        (pathSig γ.1 a b (q.1 ++ [μ]) : ℂ) * (pathSig γ.1 c e (q.2.1 ++ [μ] ++ q.2.2) : ℂ) =
        ∫ u in a..b, ∫ v in c..e, F q u v := fun q ↦ by
    rw [pathSig_append_singleton, pathSig_marked_mid γ.contDiff_one q.2.1 q.2.2 μ hce]
    have hc1 : Continuous (fun u ↦ pathSig γ.1 a u q.1 * deriv γ.1 u μ) :=
      (continuous_pathSig γ.contDiff_one a q.1).mul (continuous_coord_deriv γ.contDiff_one μ)
    have hc2 : Continuous (fun v ↦
        pathSig γ.1 c v q.2.1 * deriv γ.1 v μ * pathSig γ.1 v e q.2.2) :=
      ((continuous_pathSig γ.contDiff_one c q.2.1).mul
        (continuous_coord_deriv γ.contDiff_one μ)).mul
        ((continuous_uncurry_pathSig γ.contDiff_one q.2.2).comp
          (continuous_id.prodMk continuous_const))
    rw [mul_right_comm, const_mul_ofReal_intervalIntegral _ _ hc1]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show planarMoment d (q.1 ++ q.2.2 ++ q.2.1) *
          ((∫ v in c..e, pathSig γ.1 c v q.2.1 * deriv γ.1 v μ * pathSig γ.1 v e q.2.2 : ℝ) : ℂ) *
          ((pathSig γ.1 a u q.1 * deriv γ.1 u μ : ℝ) : ℂ) =
        (planarMoment d (q.1 ++ q.2.2 ++ q.2.1) *
          ((pathSig γ.1 a u q.1 * deriv γ.1 u μ : ℝ) : ℂ)) *
          ((∫ v in c..e, pathSig γ.1 c v q.2.1 * deriv γ.1 v μ * pathSig γ.1 v e q.2.2 : ℝ) : ℂ)
        by ring,
      const_mul_ofReal_intervalIntegral _ _ hc2]
    exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [F]; push_cast; ring
  simp_rw [hpair]
  let M : List (Fin d) × List (Fin d) × List (Fin d) → ℝ := fun q ↦
    (B₁ * B₂) * ((2 * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
      ((2 * V₂) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
      ((2 * V₂) ^ q.2.2.length / (q.2.2.length.factorial : ℝ))
  have hM_sum : Summable M :=
    summable_exp_bound_triple d (B₁ * B₂) (2 * V₁) (2 * V₂) (2 * V₂)
      (by positivity) (by positivity) (by positivity) (by positivity)
  have hpt : ∀ (q : List (Fin d) × List (Fin d) × List (Fin d)) {u v : ℝ},
      u ∈ Set.Icc a b → v ∈ Set.Icc c e → ‖F q u v‖ ≤ M q := fun q u v hu hv ↦ by
    dsimp [F, M]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have h0 : ‖planarMoment d (q.1 ++ q.2.2 ++ q.2.1)‖ ≤
        (2 : ℝ) ^ (q.1.length + q.2.2.length + q.2.1.length) := by
      simpa [List.length_append, Nat.add_assoc] using norm_planarMoment_le d (q.1 ++ q.2.2 ++ q.2.1)
    have hs1 := abs_pathSig_le_sub γ.contDiff_one le_rfl hu.1 hu.2 q.1
    have hs2 := abs_pathSig_le_sub γ.contDiff_one hv.1 hv.2 le_rfl q.2.2
    have hs3 := abs_pathSig_le_sub γ.contDiff_one le_rfl hv.1 hv.2 q.2.1
    have hd1 := hd₁ u hu μ; have hd2 := hd₂ v hv μ
    calc |deriv γ.1 u μ| * |deriv γ.1 v μ| *
            (‖planarMoment d (q.1 ++ q.2.2 ++ q.2.1)‖ * |pathSig γ.1 a u q.1| *
              |pathSig γ.1 v e q.2.2| * |pathSig γ.1 c v q.2.1|)
        ≤ B₁ * B₂ *
            ((2 : ℝ) ^ (q.1.length + q.2.2.length + q.2.1.length) *
              (V₁ ^ q.1.length / (q.1.length.factorial : ℝ)) *
              (V₂ ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) *
              (V₂ ^ q.2.1.length / (q.2.1.length.factorial : ℝ))) := by gcongr
      _ = B₁ * B₂ * ((2 * V₁) ^ q.1.length / (q.1.length.factorial : ℝ)) *
            ((2 * V₂) ^ q.2.1.length / (q.2.1.length.factorial : ℝ)) *
            ((2 * V₂) ^ q.2.2.length / (q.2.2.length.factorial : ℝ)) := by
          rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
  have houter_bound : ∀ q u, u ∈ Set.Icc a b → ‖∫ v in c..e, F q u v‖ ≤ (e - c) * M q :=
    fun q u hu ↦ by
      calc ‖∫ v in c..e, F q u v‖ ≤ M q * |e - c| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
              rw [Set.uIoc_of_le hce] at hv; exact hpt q hu ⟨hv.1.le, hv.2⟩
        _ = (e - c) * M q := by rw [abs_of_nonneg (sub_nonneg.mpr hce), mul_comm]
  rw [tsum_intervalIntegral_eq_of_bound (fun q u ↦ ∫ v in c..e, F q u v) hab
    (fun q ↦ (e - c) * M q)
    (fun q ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (hF_cont q)
      continuous_const)
    houter_bound (hM_sum.mul_left (e - c))
    (fun u hu ↦ Summable.of_norm_bounded (hM_sum.mul_left (e - c)) fun q ↦ houter_bound q u hu)]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hab] at hu
  rw [tsum_intervalIntegral_eq_of_bound (fun q v ↦ F q u v) hce M
    (fun q ↦ (hF_cont q).comp (continuous_const.prodMk continuous_id))
    (fun q v hv ↦ hpt q hu hv) hM_sum
    (fun v hv ↦ Summable.of_norm_bounded hM_sum fun q ↦ hpt q hu hv)]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  dsimp only [F]
  rw [tsum_mul_left, planarWilsonLine_concatThreePath_eq_tsum]
  congr 1
  let eSwap : List (Fin d) × List (Fin d) × List (Fin d) ≃
      List (Fin d) × List (Fin d) × List (Fin d) :=
    ⟨fun q ↦ (q.1, q.2.2, q.2.1), fun q ↦ (q.1, q.2.2, q.2.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  exact eSwap.tsum_eq fun q ↦
    planarMoment d (q.1 ++ q.2.1 ++ q.2.2) * (pathSig γ.1 a u q.1 : ℂ) *
      (pathSig γ.1 v e q.2.1 : ℂ) * (pathSig γ.1 c v q.2.2 : ℂ)

private noncomputable def twoPointTermA (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ)
    (q : (List (Fin d) × Fin d) × List (Fin d)) : ℂ :=
  (∑ k : Fin q.1.1.length,
    if q.1.1.get k = q.1.2 then
      planarMoment d (q.1.1.take k.1) * planarConnMoment d (q.1.1.drop (k.1 + 1)) q.2 +
        planarConnMoment d (q.1.1.take k.1) q.2 * planarMoment d (q.1.1.drop (k.1 + 1))
    else 0) * (pathSig γ.1 a b (q.1.1 ++ [q.1.2]) : ℂ) * (pathSig γ.1 c e q.2 : ℂ)

private noncomputable def twoPointTermB (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ)
    (q : (List (Fin d) × Fin d) × List (Fin d)) : ℂ :=
  (∑ m : Fin q.2.length,
    if q.2.get m = q.1.2 then
      planarMoment d (q.1.1 ++ q.2.drop (m.1 + 1) ++ q.2.take m.1)
    else 0) * (pathSig γ.1 a b (q.1.1 ++ [q.1.2]) : ℂ) * (pathSig γ.1 c e q.2 : ℂ)

private lemma summable_norm_twoPointTermA (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) :
    Summable (fun q ↦ ‖twoPointTermA d γ a b c e q‖) := by
  obtain ⟨C, hC, r0, hr0, hb⟩ := exists_norm_connGenusMoment_bound d 0
  have hconn : ∀ K L : List (Fin d), ‖planarConnMoment d K L‖ ≤ C * r0 ^ (K.length + L.length) :=
    fun K L ↦ by simpa only [planarConnMoment_def] using hb K L
  let V₁ := oneVar γ.1 a b; let V₂ := oneVar γ.1 c e
  have hV₁ : 0 ≤ V₁ := oneVar_nonneg γ.contDiff_one hab
  have hV₂ : 0 ≤ V₂ := oneVar_nonneg γ.contDiff_one hce
  let R₀ : ℝ := max 2 r0
  have hR1 : 1 ≤ R₀ := le_trans (by norm_num) (le_max_left _ _)
  let boundA : (List (Fin d) × Fin d) × List (Fin d) → ℝ := fun q ↦
    (2 * C * V₁) * ((2 * R₀ * V₁) ^ q.1.1.length / (q.1.1.length.factorial : ℝ)) *
      ((R₀ * V₂) ^ q.2.length / (q.2.length.factorial : ℝ))
  have hboundA_sum : Summable boundA := by
    let e : (List (Fin d) × Fin d) × List (Fin d) ≃ Fin d × (List (Fin d) × List (Fin d)) :=
      ⟨fun q ↦ (q.1.2, (q.1.1, q.2)), fun p ↦ ((p.2.1, p.1), p.2.2),
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [← e.symm.summable_iff]
    refine (summable_prod_of_nonneg fun _ ↦ by dsimp [boundA, e]; positivity).mpr
      ⟨fun _ ↦ summable_exp_bound_pair d (2 * C * V₁) (2 * R₀ * V₁) (R₀ * V₂)
          (by positivity) (by positivity) (by positivity), Summable.of_finite⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hboundA_sum
  dsimp only [twoPointTermA, boundA]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum_le : ‖∑ k : Fin q.1.1.length,
      if q.1.1.get k = q.1.2 then
        planarMoment d (q.1.1.take k.1) * planarConnMoment d (q.1.1.drop (k.1 + 1)) q.2 +
          planarConnMoment d (q.1.1.take k.1) q.2 * planarMoment d (q.1.1.drop (k.1 + 1))
      else 0‖ ≤ (q.1.1.length : ℝ) * (2 * C * R₀ ^ (q.1.1.length + q.2.length)) := by
    calc _ ≤ ∑ _k : Fin q.1.1.length, (2 * C * R₀ ^ (q.1.1.length + q.2.length)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            split_ifs
            · have hlen : (q.1.1.take k.1).length + (q.1.1.drop (k.1 + 1)).length ≤
                  q.1.1.length := by
                have := k.2; simp [List.length_take, List.length_drop]; omega
              have h1 : ‖planarMoment d (q.1.1.take k.1) *
                  planarConnMoment d (q.1.1.drop (k.1 + 1)) q.2‖ ≤
                  C * R₀ ^ (q.1.1.length + q.2.length) := by
                rw [norm_mul]
                calc ‖planarMoment d (q.1.1.take k.1)‖ *
                        ‖planarConnMoment d (q.1.1.drop (k.1 + 1)) q.2‖
                    ≤ R₀ ^ (q.1.1.take k.1).length *
                        (C * R₀ ^ ((q.1.1.drop (k.1 + 1)).length + q.2.length)) :=
                      mul_le_mul ((norm_planarMoment_le d _).trans
                        (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
                        ((hconn _ _).trans (mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ hr0.le (le_max_right _ _) _) hC.le))
                        (norm_nonneg _) (by positivity)
                  _ = C * R₀ ^ ((q.1.1.take k.1).length +
                        (q.1.1.drop (k.1 + 1)).length + q.2.length) := by
                      rw [pow_add, pow_add]; ring
                  _ ≤ C * R₀ ^ (q.1.1.length + q.2.length) :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) hC.le
              have h2 : ‖planarConnMoment d (q.1.1.take k.1) q.2 *
                  planarMoment d (q.1.1.drop (k.1 + 1))‖ ≤
                  C * R₀ ^ (q.1.1.length + q.2.length) := by
                rw [norm_mul]
                calc ‖planarConnMoment d (q.1.1.take k.1) q.2‖ *
                        ‖planarMoment d (q.1.1.drop (k.1 + 1))‖
                    ≤ (C * R₀ ^ ((q.1.1.take k.1).length + q.2.length)) *
                        R₀ ^ (q.1.1.drop (k.1 + 1)).length :=
                      mul_le_mul ((hconn _ _).trans (mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ hr0.le (le_max_right _ _) _) hC.le))
                        ((norm_planarMoment_le d _).trans
                          (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
                        (norm_nonneg _) (by positivity)
                  _ = C * R₀ ^ ((q.1.1.take k.1).length +
                        (q.1.1.drop (k.1 + 1)).length + q.2.length) := by
                      rw [pow_add, pow_add]; ring
                  _ ≤ C * R₀ ^ (q.1.1.length + q.2.length) :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) hC.le
              exact (norm_add_le _ _).trans (by linarith)
            · rw [norm_zero]; positivity)
      _ = (q.1.1.length : ℝ) * (2 * C * R₀ ^ (q.1.1.length + q.2.length)) := by simp
  have hlen_le : (q.1.1.length : ℝ) ≤ (2 : ℝ) ^ q.1.1.length := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q.1.1.length)).le
  have hsig1 := abs_pathSig_append_singleton_le γ hab q.1.1 q.1.2
  have hsig2 := abs_pathSig_le_factorial γ.contDiff_one hce q.2
  calc _ ≤ ((q.1.1.length : ℝ) * (2 * C * R₀ ^ (q.1.1.length + q.2.length))) *
            (V₁ * (V₁ ^ q.1.1.length / (q.1.1.length.factorial : ℝ))) *
            (V₂ ^ q.2.length / (q.2.length.factorial : ℝ)) := by gcongr
    _ ≤ ((2 : ℝ) ^ q.1.1.length * (2 * C * R₀ ^ (q.1.1.length + q.2.length))) *
            (V₁ * (V₁ ^ q.1.1.length / (q.1.1.length.factorial : ℝ))) *
            (V₂ ^ q.2.length / (q.2.length.factorial : ℝ)) := by gcongr
    _ = 2 * C * V₁ * ((2 * R₀ * V₁) ^ q.1.1.length / (q.1.1.length.factorial : ℝ)) *
            ((R₀ * V₂) ^ q.2.length / (q.2.length.factorial : ℝ)) := by
          rw [pow_add, mul_pow, mul_pow, mul_pow]; ring

private lemma summable_norm_twoPointTermB (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) :
    Summable (fun q ↦ ‖twoPointTermB d γ a b c e q‖) := by
  let V₁ := oneVar γ.1 a b; let V₂ := oneVar γ.1 c e
  have hV₁ : 0 ≤ V₁ := oneVar_nonneg γ.contDiff_one hab
  have hV₂ : 0 ≤ V₂ := oneVar_nonneg γ.contDiff_one hce
  let boundB : (List (Fin d) × Fin d) × List (Fin d) → ℝ := fun q ↦
    V₁ * ((2 * V₁) ^ q.1.1.length / (q.1.1.length.factorial : ℝ)) *
      ((4 * V₂) ^ q.2.length / (q.2.length.factorial : ℝ))
  have hboundB_sum : Summable boundB := by
    let e : (List (Fin d) × Fin d) × List (Fin d) ≃ Fin d × (List (Fin d) × List (Fin d)) :=
      ⟨fun q ↦ (q.1.2, (q.1.1, q.2)), fun p ↦ ((p.2.1, p.1), p.2.2),
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [← e.symm.summable_iff]
    refine (summable_prod_of_nonneg fun _ ↦ by dsimp [boundB, e]; positivity).mpr
      ⟨fun _ ↦ summable_exp_bound_pair d V₁ (2 * V₁) (4 * V₂)
          (by positivity) (by positivity) (by positivity), Summable.of_finite⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hboundB_sum
  dsimp only [twoPointTermB, boundB]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hsum_le : ‖∑ m : Fin q.2.length,
      if q.2.get m = q.1.2 then
        planarMoment d (q.1.1 ++ q.2.drop (m.1 + 1) ++ q.2.take m.1)
      else 0‖ ≤ (q.2.length : ℝ) * (2 : ℝ) ^ (q.1.1.length + q.2.length) := by
    calc _ ≤ ∑ _m : Fin q.2.length, (2 : ℝ) ^ (q.1.1.length + q.2.length) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
            split_ifs
            · have hlen : (q.1.1 ++ q.2.drop (m.1 + 1) ++ q.2.take m.1).length ≤
                  q.1.1.length + q.2.length := by
                have := m.2; simp [List.length_drop, List.length_take]; omega
              exact (norm_planarMoment_le d _).trans (pow_le_pow_right₀ (by norm_num) hlen)
            · rw [norm_zero]; positivity)
      _ = (q.2.length : ℝ) * (2 : ℝ) ^ (q.1.1.length + q.2.length) := by simp
  have hlen_le : (q.2.length : ℝ) ≤ (2 : ℝ) ^ q.2.length := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q.2.length)).le
  have hsig1 := abs_pathSig_append_singleton_le γ hab q.1.1 q.1.2
  have hsig2 := abs_pathSig_le_factorial γ.contDiff_one hce q.2
  calc _ ≤ ((q.2.length : ℝ) * (2 : ℝ) ^ (q.1.1.length + q.2.length)) *
            (V₁ * (V₁ ^ q.1.1.length / (q.1.1.length.factorial : ℝ))) *
            (V₂ ^ q.2.length / (q.2.length.factorial : ℝ)) := by gcongr
    _ ≤ ((2 : ℝ) ^ q.2.length * (2 : ℝ) ^ (q.1.1.length + q.2.length)) *
            (V₁ * (V₁ ^ q.1.1.length / (q.1.1.length.factorial : ℝ))) *
            (V₂ ^ q.2.length / (q.2.length.factorial : ℝ)) := by gcongr
    _ = V₁ * ((2 * V₁) ^ q.1.1.length / (q.1.1.length.factorial : ℝ)) *
            ((4 * V₂) ^ q.2.length / (q.2.length.factorial : ℝ)) := by
          rw [pow_add, mul_pow, show (4 : ℝ) * V₂ = 2 * (2 * V₂) by ring, mul_pow, mul_pow]
          ring

private lemma tsum_twoPointTermA_eq (γ : SmoothPath d) {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    (∑' q, twoPointTermA d γ a b c e q) =
      ∫ r in a..b, ∫ u in a..r,
        (planarWilsonLine d γ a u * planarTwoPoint d γ u r c e +
          planarTwoPoint d γ a u c e * planarWilsonLine d γ u r) *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ) := by
  let eA : (List (Fin d) × Fin d) × List (Fin d) ≃ Fin d × (List (Fin d) × List (Fin d)) :=
    ⟨fun q ↦ (q.1.2, (q.2, q.1.1)), fun p ↦ ((p.2.2, p.1), p.2.1),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [← eA.symm.tsum_eq (twoPointTermA d γ a b c e)]
  have hsA' : Summable (fun p : Fin d × (List (Fin d) × List (Fin d)) ↦
      twoPointTermA d γ a b c e (eA.symm p)) :=
    eA.symm.summable_iff.mpr (summable_norm_twoPointTermA γ hab hce).of_norm
  rw [hsA'.tsum_prod' (fun μ ↦ hsA'.comp_injective (Prod.mk_right_injective μ)), tsum_fintype]
  have hmu : ∀ μ : Fin d,
      (∑' p : List (Fin d) × List (Fin d), twoPointTermA d γ a b c e (eA.symm (μ, p))) =
      ∫ r in a..b, ∫ u in a..r,
        (planarWilsonLine d γ a u * planarTwoPoint d γ u r c e +
          planarTwoPoint d γ a u c e * planarWilsonLine d γ u r) *
        ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ)) := fun μ ↦ by
    rw [← planarTwoPoint_termA_eq γ hab hce μ]
    have hsub : Summable (fun p : List (Fin d) × List (Fin d) ↦
        twoPointTermA d γ a b c e (eA.symm (μ, p))) :=
      hsA'.comp_injective (Prod.mk_right_injective μ)
    rw [hsub.tsum_prod' (fun J ↦ hsub.comp_injective (Prod.mk_right_injective J))]
    let eSwapA : List (Fin d) × (List (Fin d) × List (Fin d)) ≃
        List (Fin d) × List (Fin d) × List (Fin d) :=
      ⟨fun p ↦ (p.2.1, p.2.2, p.1), fun q ↦ (q.2.2, (q.1, q.2.1)),
        fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    have hsumA_sw : Summable (fun p : List (Fin d) × (List (Fin d) × List (Fin d)) ↦
        (planarMoment d p.2.1 * planarConnMoment d p.2.2 p.1 +
          planarConnMoment d p.2.1 p.1 * planarMoment d p.2.2) *
          (pathSig γ.1 a b (p.2.1 ++ [μ] ++ p.2.2 ++ [μ]) : ℂ) * (pathSig γ.1 c e p.1 : ℂ)) :=
      eSwapA.summable_iff.mpr (planarTwoPoint_termA_triple_summable γ hab hce μ)
    rw [← eSwapA.tsum_eq]
    dsimp only [eSwapA, Equiv.coe_fn_mk]
    rw [hsumA_sw.tsum_prod' (fun J ↦ hsumA_sw.comp_injective (Prod.mk_right_injective J))]
    refine tsum_congr fun J ↦ ?_
    have hinner : (fun I : List (Fin d) ↦ twoPointTermA d γ a b c e (eA.symm (μ, (J, I)))) =
        fun I : List (Fin d) ↦ ∑ k : Fin I.length,
          if I.get k = μ then
            (planarMoment d (I.take k.1) * planarConnMoment d (I.drop (k.1 + 1)) J +
              planarConnMoment d (I.take k.1) J * planarMoment d (I.drop (k.1 + 1))) *
              (pathSig γ.1 a b (I.take k.1 ++ [μ] ++ I.drop (k.1 + 1) ++ [μ]) : ℂ) *
              (pathSig γ.1 c e J : ℂ)
          else 0 := by
      ext I
      change (∑ k : Fin I.length,
        if I.get k = μ then
          planarMoment d (I.take k.1) * planarConnMoment d (I.drop (k.1 + 1)) J +
            planarConnMoment d (I.take k.1) J * planarMoment d (I.drop (k.1 + 1))
        else 0) * (pathSig γ.1 a b (I ++ [μ]) : ℂ) * (pathSig γ.1 c e J : ℂ) = _
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : I.get k = μ
      · simp only [hk, ↓reduceIte]
        have hI : I.take k.1 ++ [μ] ++ I.drop (k.1 + 1) = I := by
          have h := take_append_singleton_drop I k; rwa [hk] at h
        rw [hI]
      · simp only [hk, ↓reduceIte, zero_mul]
    rw [hinner]
    exact tsum_split_mark μ _ (hsumA_sw.comp_injective (Prod.mk_right_injective J))
  simp_rw [hmu]
  have hinner_eq : ∀ u r : ℝ, ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ) =
      ∑ μ : Fin d, (deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ) := fun u r ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hinner_eq, Finset.mul_sum]
  have hcont_f : Continuous (fun p : ℝ × ℝ ↦
      planarWilsonLine d γ a p.2 * planarTwoPoint d γ p.2 p.1 c e +
        planarTwoPoint d γ a p.2 c e * planarWilsonLine d γ p.2 p.1) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ planarWilsonLine d γ a p.2) :=
      (continuous_planarWilsonLine d γ).comp
        ((continuous_const (y := a)).prodMk continuous_snd)
    have h2 : Continuous (fun p : ℝ × ℝ ↦ planarTwoPoint d γ p.2 p.1 c e) :=
      (continuous_planarTwoPoint d γ).comp
        (continuous_swap.prodMk (continuous_const (y := (c, e))))
    have h3 : Continuous (fun p : ℝ × ℝ ↦ planarTwoPoint d γ a p.2 c e) :=
      (continuous_planarTwoPoint d γ).comp
        (((continuous_const (y := a)).prodMk continuous_snd).prodMk
          (continuous_const (y := (c, e))))
    have h4 : Continuous (fun p : ℝ × ℝ ↦ planarWilsonLine d γ p.2 p.1) :=
      (continuous_planarWilsonLine d γ).comp continuous_swap
    exact (h1.mul h2).add (h3.mul h4)
  have hint_mu : ∀ μ : Fin d, Continuous (fun r : ℝ ↦ ∫ u in a..r,
      (planarWilsonLine d γ a u * planarTwoPoint d γ u r c e +
        planarTwoPoint d γ a u c e * planarWilsonLine d γ u r) *
      ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))) := fun μ ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (hcont_f.mul
        (((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
          continuous_snd).mul
          ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
            continuous_fst)))
      continuous_id
  rw [← intervalIntegral_finset_sum_loop fun μ _ ↦ (hint_mu μ).intervalIntegrable a b]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hint_u : ∀ μ : Fin d, Continuous (fun u : ℝ ↦
      (planarWilsonLine d γ a u * planarTwoPoint d γ u r c e +
        planarTwoPoint d γ a u c e * planarWilsonLine d γ u r) *
      ((deriv γ.1 u μ : ℂ) * (deriv γ.1 r μ : ℂ))) := fun μ ↦
    (hcont_f.comp ((continuous_const (y := r)).prodMk continuous_id)).mul
      ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).mul
        continuous_const)
  rw [intervalIntegral_finset_sum_loop fun μ _ ↦ (hint_u μ).intervalIntegrable a r]

private lemma twoPointTermB_apply (γ : SmoothPath d) (a b c e : ℝ)
    (I J : List (Fin d)) (μ : Fin d) :
    twoPointTermB d γ a b c e ((I, μ), J) =
      (∑ m : Fin J.length,
        if J.get m = μ then
          planarMoment d (I ++ J.drop (m.1 + 1) ++ J.take m.1)
        else 0) * (pathSig γ.1 a b (I ++ [μ]) : ℂ) * (pathSig γ.1 c e J : ℂ) := rfl

private lemma tsum_twoPointTermB_mu_eq (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) (μ : Fin d)
    (hsub : Summable (fun p : List (Fin d) × List (Fin d) ↦
      twoPointTermB d γ a b c e ((p.1, μ), p.2))) :
    (∑' p : List (Fin d) × List (Fin d), twoPointTermB d γ a b c e ((p.1, μ), p.2)) =
      ∫ u in a..b, ∫ v in c..e,
        ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
          planarWilsonLine d (concatThreePath γ a u c v e) 0 1 := by
  rw [← planarTwoPoint_termB_eq γ hab hce μ]
  have hsumB := planarTwoPoint_termB_triple_summable γ hab hce μ
  rw [hsub.tsum_prod' (fun I ↦ hsub.comp_injective (Prod.mk_right_injective I)),
    hsumB.tsum_prod' (fun I ↦ hsumB.comp_injective (Prod.mk_right_injective I))]
  refine tsum_congr fun I ↦ ?_
  have hinner : (fun J : List (Fin d) ↦ twoPointTermB d γ a b c e ((I, μ), J)) =
      fun J : List (Fin d) ↦ ∑ m : Fin J.length,
        if J.get m = μ then
          planarMoment d (I ++ J.drop (m.1 + 1) ++ J.take m.1) *
            (pathSig γ.1 a b (I ++ [μ]) : ℂ) *
            (pathSig γ.1 c e (J.take m.1 ++ [μ] ++ J.drop (m.1 + 1)) : ℂ)
        else 0 := by
    ext J
    rw [twoPointTermB_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : J.get m = μ
    · simp only [hm, ↓reduceIte]
      have hJ : J.take m.1 ++ [μ] ++ J.drop (m.1 + 1) = J := by
        have h := take_append_singleton_drop J m; rwa [hm] at h
      rw [hJ]
    · simp only [hm, ↓reduceIte, zero_mul]
  rw [hinner]
  exact tsum_split_mark μ _ (hsumB.comp_injective (Prod.mk_right_injective I))

private lemma neg_tsum_twoPointTermB_eq (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) :
    -(∑' q, twoPointTermB d γ a b c e q) = beta0 d γ a b c e := by
  rw [beta0_def]; congr 1
  let eB : Fin d × (List (Fin d) × List (Fin d)) ≃ (List (Fin d) × Fin d) × List (Fin d) :=
    ⟨fun p ↦ ((p.2.1, p.1), p.2.2), fun q ↦ (q.1.2, (q.1.1, q.2)),
      fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have heB : ∀ p : Fin d × (List (Fin d) × List (Fin d)), eB p = ((p.2.1, p.1), p.2.2) :=
    fun _ ↦ rfl
  rw [← eB.tsum_eq (twoPointTermB d γ a b c e)]
  have hsB0 : Summable (fun p ↦ twoPointTermB d γ a b c e (eB p)) :=
    eB.summable_iff.mpr (summable_norm_twoPointTermB γ hab hce).of_norm
  have hsB' : Summable (fun p : Fin d × (List (Fin d) × List (Fin d)) ↦
      twoPointTermB d γ a b c e ((p.2.1, p.1), p.2.2)) :=
    hsB0.congr fun p ↦ congrArg (twoPointTermB d γ a b c e) (heB p)
  have hsB_mu : ∀ μ : Fin d, Summable (fun p : List (Fin d) × List (Fin d) ↦
      twoPointTermB d γ a b c e ((p.1, μ), p.2)) := fun μ ↦
    (hsB'.comp_injective (Prod.mk_right_injective μ)).congr fun _ ↦
      congrArg (twoPointTermB d γ a b c e) rfl
  rw [tsum_congr (fun p ↦ congrArg (twoPointTermB d γ a b c e) (heB p))]
  rw [hsB'.tsum_prod' hsB_mu, tsum_fintype]
  have hmu : ∀ μ : Fin d,
      (∑' p : List (Fin d) × List (Fin d), twoPointTermB d γ a b c e ((p.1, μ), p.2)) =
      ∫ u in a..b, ∫ v in c..e,
        ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
          planarWilsonLine d (concatThreePath γ a u c v e) 0 1 := fun μ ↦
    tsum_twoPointTermB_mu_eq γ hab hce μ (hsB_mu μ)
  simp_rw [hmu]
  have hinner_eq : ∀ u v : ℝ, ((inner ℝ (deriv γ.1 u) (deriv γ.1 v) : ℝ) : ℂ) =
      ∑ μ : Fin d, (deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ) := fun u v ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hinner_eq, Finset.sum_mul]
  have hcont_c3 := continuous_planarWilsonLine_concatThreePath γ a c e
  have hint_mu : ∀ μ : Fin d, Continuous (fun u : ℝ ↦ ∫ v in c..e,
      ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
        planarWilsonLine d (concatThreePath γ a u c v e) 0 1) := fun μ ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u v ↦ ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
        planarWilsonLine d (concatThreePath γ a u c v e) 0 1)
      (s := fun _ ↦ e)
      ((((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
        continuous_fst).mul
        ((Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ)).comp
          continuous_snd)).mul hcont_c3)
      (continuous_const (y := e))
  rw [← intervalIntegral_finset_sum_loop fun μ _ ↦ (hint_mu μ).intervalIntegrable a b]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hcont_c3_u : Continuous (fun v : ℝ ↦
      planarWilsonLine d (concatThreePath γ a u c v e) 0 1) :=
    Continuous.comp
      (g := fun p : ℝ × ℝ ↦ planarWilsonLine d (concatThreePath γ a p.1 c p.2 e) 0 1)
      (f := fun v : ℝ ↦ (u, v))
      hcont_c3 ((continuous_const (y := u)).prodMk continuous_id)
  have hint_v : ∀ μ : Fin d, Continuous (fun v : ℝ ↦
      ((deriv γ.1 u μ : ℂ) * (deriv γ.1 v μ : ℂ)) *
        planarWilsonLine d (concatThreePath γ a u c v e) 0 1) := fun μ ↦
    ((continuous_const (y := (deriv γ.1 u μ : ℂ))).mul
      (Complex.continuous_ofReal.comp (continuous_coord_deriv γ.contDiff_one μ))).mul
      hcont_c3_u
  rw [intervalIntegral_finset_sum_loop fun μ _ ↦ (hint_v μ).intervalIntegrable c e]

/-- **Planar two-point loop equation (`\label{prop:W2-loop}`, `\label{eq:W2-loop}`,
`\label{eq:W2-loop-main}`)**: for $a \le b$ and $c \le e$,
$\mathcal{W}_{0,2}(a, b; c, e) = (L_0 \mathcal{W}_{0,2}(\cdot, \cdot; c, e))(a, b) +
\beta_0(a, b; c, e)$. -/
theorem planarTwoPoint_solves_loop_eq (d : ℕ) (γ : SmoothPath d) {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) :
    planarTwoPoint d γ a b c e =
      -(∫ r in a..b, ∫ u in a..r,
        (planarWilsonLine d γ a u * planarTwoPoint d γ u r c e +
          planarTwoPoint d γ a u c e * planarWilsonLine d γ u r) *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) +
      beta0 d γ a b c e := by
  have hsplit_main : planarTwoPoint d γ a b c e =
      -(∑' q, twoPointTermA d γ a b c e q) + -(∑' q, twoPointTermB d γ a b c e q) := by
    rw [planarTwoPoint_def]
    have hbij : (∑' p : List (Fin d) × List (Fin d),
          planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)) =
        ∑' q : (List (Fin d) × Fin d) × List (Fin d),
          planarConnMoment d (q.1.1 ++ [q.1.2]) q.2 *
            (pathSig γ.1 a b (q.1.1 ++ [q.1.2]) : ℂ) * (pathSig γ.1 c e q.2 : ℂ) := by
      refine (Function.Injective.tsum_eq
        (g := fun q : (List (Fin d) × Fin d) × List (Fin d) ↦ (q.1.1 ++ [q.1.2], q.2))
        (fun ⟨⟨I₁, μ₁⟩, J₁⟩ ⟨⟨I₂, μ₂⟩, J₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext (List.append_inj_left' h.1 rfl)
            (List.singleton_injective (List.append_inj_right' h.1 rfl))) h.2) ?_).symm
      rintro ⟨I, J⟩ hne
      induction I using List.reverseRecOn with
      | nil => exact (hne (by simp)).elim
      | append_singleton I' μ _ => exact ⟨((I', μ), J), rfl⟩
    rw [hbij]
    have hrew : (fun q : (List (Fin d) × Fin d) × List (Fin d) ↦
        planarConnMoment d (q.1.1 ++ [q.1.2]) q.2 *
          (pathSig γ.1 a b (q.1.1 ++ [q.1.2]) : ℂ) * (pathSig γ.1 c e q.2 : ℂ)) =
        fun q ↦ -twoPointTermA d γ a b c e q + -twoPointTermB d γ a b c e q := funext fun q ↦ by
      rw [planarConnMoment_sd]; dsimp [twoPointTermA, twoPointTermB]; ring
    rw [hrew, (summable_norm_twoPointTermA γ hab hce).of_norm.neg.tsum_add
      (summable_norm_twoPointTermB γ hab hce).of_norm.neg, tsum_neg, tsum_neg]
  rw [hsplit_main, tsum_twoPointTermA_eq γ hab hce, neg_tsum_twoPointTermB_eq γ hab hce]

/-- **Uniqueness for the closed genus-one integral hierarchy (`\label{eq:int-0-app}`,
`\label{eq:int-2}`, `\label{eq:int-1-app}`)**: on any compact interval $[a_0, b_0]$, any
continuous solutions $(W_0, W_{0,2}, W_1)$ to the three coupled Volterra equations with boundary
data $W_0(s, s) = 1$, $W_{0,2}(s, s; c, e) = 0$, $W_1(s, s) = 0$ coincide on
$a_0 \le s \le t \le b_0$ (and $a_0 \le c \le e \le b_0$) with `planarWilsonLine d γ`,
`planarTwoPoint d γ`, and `genusWilsonLine d 1 γ`. -/
theorem closed_genusOne_hierarchy_unique (d : ℕ) (γ : SmoothPath d) {a₀ b₀ : ℝ}
    {W0 : ℝ → ℝ → ℂ} {W02 : ℝ → ℝ → ℝ → ℝ → ℂ} {W1 : ℝ → ℝ → ℂ}
    (hW0_cont : Continuous (Function.uncurry W0))
    (hW02_cont : ∀ c e, a₀ ≤ c → c ≤ e → e ≤ b₀ →
      Continuous (Function.uncurry fun s t ↦ W02 s t c e))
    (hW1_cont : Continuous (Function.uncurry W1))
    (hW0_diag : ∀ s, a₀ ≤ s → s ≤ b₀ → W0 s s = 1)
    (hW02_diag : ∀ s c e, a₀ ≤ s → s ≤ b₀ → a₀ ≤ c → c ≤ e → e ≤ b₀ → W02 s s c e = 0)
    (hW1_diag : ∀ s, a₀ ≤ s → s ≤ b₀ → W1 s s = 0)
    (hW0 : ∀ s t, a₀ ≤ s → s < t → t ≤ b₀ →
      W0 s t = 1 - ∫ r in s..t, ∫ u in s..r,
        W0 s u * W0 u r * ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ))
    (hW02 : ∀ s t c e, a₀ ≤ s → s < t → t ≤ b₀ → a₀ ≤ c → c ≤ e → e ≤ b₀ →
      W02 s t c e = -(∫ r in s..t, ∫ u in s..r,
        (W0 s u * W02 u r c e + W02 s u c e * W0 u r) *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)) + beta0 d γ s t c e)
    (hW1 : ∀ s t, a₀ ≤ s → s < t → t ≤ b₀ →
      W1 s t = -(∫ r in s..t, ∫ u in s..r,
        (W0 s u * W1 u r + W1 s u * W0 u r + W02 s u u r) *
        ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ))) :
    (∀ s t, a₀ ≤ s → s ≤ t → t ≤ b₀ → W0 s t = planarWilsonLine d γ s t) ∧
    (∀ s t c e, a₀ ≤ s → s ≤ t → t ≤ b₀ → a₀ ≤ c → c ≤ e → e ≤ b₀ →
      W02 s t c e = planarTwoPoint d γ s t c e) ∧
    (∀ s t, a₀ ≤ s → s ≤ t → t ≤ b₀ → W1 s t = genusWilsonLine d 1 γ s t) := by
  let K : ℝ → ℝ → ℂ := fun u r ↦ ((inner ℝ (deriv γ.1 u) (deriv γ.1 r) : ℝ) : ℂ)
  have hK_cont : Continuous (Function.uncurry K) :=
    Complex.continuous_ofReal.comp
      (((γ.contDiff_one.continuous_deriv le_rfl).comp continuous_fst).inner
        ((γ.contDiff_one.continuous_deriv le_rfl).comp continuous_snd))
  have hW0_eq : ∀ s t, a₀ ≤ s → s ≤ t → t ≤ b₀ → W0 s t = planarWilsonLine d γ s t := by
    intro s t has hst htb
    exact eq_of_quadratic_twoSimplex_volterra hK_cont hW0_cont (continuous_planarWilsonLine d γ)
      (fun x y hax hxy hyb ↦ by
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · exact hW0 x y hax hlt hyb
        · simp [hW0_diag x hax hyb])
      (fun x y _ hxy _ ↦ by
        simpa [pathConv_def, K] using planarWilsonLine_solves_planar_eq γ hxy)
      s t has hst htb
  have hW02_eq : ∀ s t c e, a₀ ≤ s → s ≤ t → t ≤ b₀ → a₀ ≤ c → c ≤ e → e ≤ b₀ →
      W02 s t c e = planarTwoPoint d γ s t c e := by
    intro s t c e has hst htb hac hce heb
    have hP2_cont : Continuous (Function.uncurry fun x y ↦ planarTwoPoint d γ x y c e) :=
      (continuous_planarTwoPoint d γ).comp
        (continuous_id.prodMk (continuous_const (y := (c, e))))
    exact eq_of_linear_twoSimplex_volterra (W₀ := planarWilsonLine d γ)
      (src := fun x y ↦ beta0 d γ x y c e)
      hK_cont (continuous_planarWilsonLine d γ) (hW02_cont c e hac hce heb) hP2_cont
      (fun x y hax hxy hyb ↦ by
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · rw [hW02 x y c e hax hlt hyb hac hce heb]
          congr 2
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le hlt.le] at hr
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hr.1] at hu
          rw [hW0_eq x u hax hu.1 (hu.2.trans (hr.2.trans hyb)),
            hW0_eq u r (hax.trans hu.1) hu.2 (hr.2.trans hyb)]
        · simp [hW02_diag x c e hax hyb hac hce heb, beta0_def])
      (fun x y _ hxy _ ↦ planarTwoPoint_solves_loop_eq d γ hxy hce)
      s t has hst htb
  have hW1_eq : ∀ s t, a₀ ≤ s → s ≤ t → t ≤ b₀ → W1 s t = genusWilsonLine d 1 γ s t := by
    intro s t has hst htb
    let src : ℝ → ℝ → ℂ := fun x y ↦
      -(∫ r in x..y, ∫ u in x..r, planarTwoPoint d γ x u u r * K u r)
    have hsplit_int : ∀ (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (x y : ℝ),
        -(∫ r in x..y, ∫ u in x..r,
          (planarWilsonLine d γ x u * F u r + F x u * planarWilsonLine d γ u r +
            planarTwoPoint d γ x u u r) * K u r) =
        -(∫ r in x..y, ∫ u in x..r,
          (planarWilsonLine d γ x u * F u r + F x u * planarWilsonLine d γ u r) * K u r) +
          src x y := fun F hF x y ↦ by
      have hc1 : Continuous (Function.uncurry fun r u : ℝ ↦
          (planarWilsonLine d γ x u * F u r + F x u * planarWilsonLine d γ u r) * K u r) :=
        ((((continuous_planarWilsonLine d γ).comp (continuous_const.prodMk continuous_snd)).mul
            (hF.comp continuous_swap)).add
          ((hF.comp (continuous_const.prodMk continuous_snd)).mul
            ((continuous_planarWilsonLine d γ).comp continuous_swap))).mul
          (hK_cont.comp continuous_swap)
      have hc2 : Continuous (Function.uncurry fun r u : ℝ ↦
          planarTwoPoint d γ x u u r * K u r) :=
        ((continuous_planarTwoPoint d γ).comp
          ((continuous_const.prodMk continuous_snd).prodMk
            (continuous_snd.prodMk continuous_fst))).mul
          (hK_cont.comp continuous_swap)
      have ho1 : IntervalIntegrable (fun r ↦ ∫ u in x..r,
          (planarWilsonLine d γ x u * F u r + F x u * planarWilsonLine d γ u r) * K u r)
          volume x y :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc1
          continuous_id).intervalIntegrable x y
      have ho2 : IntervalIntegrable (fun r ↦ ∫ u in x..r,
          planarTwoPoint d γ x u u r * K u r) volume x y :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc2
          continuous_id).intervalIntegrable x y
      dsimp only [src]
      rw [show ∀ a b : ℂ, -a + -b = -(a + b) by intros; ring,
        ← intervalIntegral.integral_add ho1 ho2]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hi1 : IntervalIntegrable (fun u ↦
          (planarWilsonLine d γ x u * F u r + F x u * planarWilsonLine d γ u r) * K u r)
          volume x r :=
        (hc1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x r
      have hi2 : IntervalIntegrable (fun u ↦
          planarTwoPoint d γ x u u r * K u r) volume x r :=
        (hc2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x r
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    exact eq_of_linear_twoSimplex_volterra (W₀ := planarWilsonLine d γ) (src := src)
      hK_cont (continuous_planarWilsonLine d γ) hW1_cont (continuous_genusWilsonLine d 1 γ)
      (fun x y hax hxy hyb ↦ by
        rcases lt_or_eq_of_le hxy with hlt | rfl
        · rw [hW1 x y hax hlt hyb, ← hsplit_int W1 hW1_cont x y]
          congr 1
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le hlt.le] at hr
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [Set.uIcc_of_le hr.1] at hu
          rw [hW0_eq x u hax hu.1 (hu.2.trans (hr.2.trans hyb)),
            hW0_eq u r (hax.trans hu.1) hu.2 (hr.2.trans hyb),
            hW02_eq x u u r hax hu.1 (hu.2.trans (hr.2.trans hyb))
              (hax.trans hu.1) hu.2 (hr.2.trans hyb)]
        · simp [hW1_diag x hax hyb, src])
      (fun x y _ hxy _ ↦ by
        rw [genusWilsonLine_one_eq d γ hxy, hsplit_int _ (continuous_genusWilsonLine d 1 γ) x y])
      s t has hst htb
  exact ⟨hW0_eq, hW02_eq, hW1_eq⟩

end PlanarTwoPointLoop

/-! ### 3. Section 5.2.2 Euler Discrete Loop Equations -/

section DiscreteLoopEquations

variable {d : ℕ}

/-- Explicit Euler discretisation $K_0[\sigma]$ of the planar path development equation
(`\label{eq:euler-ct}`). -/
noncomputable def discreteK0 : List (EuclideanSpace ℝ (Fin d)) → ℝ
  | [] => 1
  | a :: t =>
    let σ := a :: t
    let σ' := σ.dropLast
    let last := σ.getLast (List.cons_ne_nil a t)
    have hdrop : σ'.length < σ.length := by simp [σ, σ']
    discreteK0 σ' -
      ∑ ℓ : Fin σ'.length,
        have hlt1 : (σ'.take ℓ.1).length < σ.length := by
          have := ℓ.2; simp [List.length_take]; omega
        have hlt2 : (σ'.drop (ℓ.1 + 1)).length < σ.length := by
          have := ℓ.2; simp [List.length_drop]; omega
        inner ℝ (σ'.get ℓ) last * discreteK0 (σ'.take ℓ.1) * discreteK0 (σ'.drop (ℓ.1 + 1))
termination_by σ => σ.length

@[simp]
theorem discreteK0_nil : discreteK0 ([] : List (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [discreteK0]

/-- Exact Euler recurrence for $K_0[\sigma]$ on any non-empty increment list
(`\label{eq:euler-ct}`). -/
theorem discreteK0_eq_of_ne_nil {σ : List (EuclideanSpace ℝ (Fin d))} (hσ : σ ≠ []) :
    discreteK0 σ =
      discreteK0 σ.dropLast -
        ∑ ℓ : Fin σ.dropLast.length,
          inner ℝ (σ.dropLast.get ℓ) (σ.getLast hσ) *
            discreteK0 (σ.dropLast.take ℓ.1) * discreteK0 (σ.dropLast.drop (ℓ.1 + 1)) := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons a t => rw [discreteK0]

private lemma fin_sum_dropLast_concat {α : Type*} (σ : List α) (v : α)
    (f : α → List α → List α → ℝ) :
    (∑ ℓ : Fin (σ ++ [v]).dropLast.length,
      f ((σ ++ [v]).dropLast.get ℓ) ((σ ++ [v]).dropLast.take ℓ.1)
        ((σ ++ [v]).dropLast.drop (ℓ.1 + 1))) =
      ∑ ℓ : Fin σ.length, f (σ.get ℓ) (σ.take ℓ.1) (σ.drop (ℓ.1 + 1)) := by
  have hdl : (σ ++ [v]).dropLast = σ := List.dropLast_concat
  refine Fintype.sum_equiv (finCongr (by rw [hdl])) _ _ fun x ↦ ?_
  have hg : (σ ++ [v]).dropLast.get x = σ.get (finCongr (by rw [hdl]) x) := by simp [hdl]
  simp only [hg, hdl, finCongr_apply, Fin.val_cast]

/-- Exact Euler recurrence for $K_0[\sigma' * (v)]$ (`\label{eq:euler-ct}`). -/
theorem discreteK0_append_singleton (σ : List (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    discreteK0 (σ ++ [v]) =
      discreteK0 σ -
        ∑ ℓ : Fin σ.length,
          inner ℝ (σ.get ℓ) v * discreteK0 (σ.take ℓ.1) * discreteK0 (σ.drop (ℓ.1 + 1)) := by
  have hne : σ ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (List.cons_ne_nil v [])
  rw [discreteK0_eq_of_ne_nil hne, List.getLast_concat,
    fin_sum_dropLast_concat σ v fun x a b ↦ inner ℝ x v * discreteK0 a * discreteK0 b,
    List.dropLast_concat]

/-- Explicit Euler discretisation $c_2[\sigma; \rho]$ of the planar two-point loop equation
(`\label{eq:c2-disc}`). -/
noncomputable def discreteC2 :
    List (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d)) → ℝ
  | [], _ => 0
  | a :: t, ρ =>
    let σ := a :: t
    let σ' := σ.dropLast
    let last := σ.getLast (List.cons_ne_nil a t)
    have hdrop : σ'.length < σ.length := by simp [σ, σ']
    discreteC2 σ' ρ -
      (∑ ℓ : Fin σ'.length,
        have hlt1 : (σ'.take ℓ.1).length < σ.length := by
          have := ℓ.2; simp [List.length_take]; omega
        have hlt2 : (σ'.drop (ℓ.1 + 1)).length < σ.length := by
          have := ℓ.2; simp [List.length_drop]; omega
        inner ℝ (σ'.get ℓ) last *
          (discreteK0 (σ'.take ℓ.1) * discreteC2 (σ'.drop (ℓ.1 + 1)) ρ +
            discreteC2 (σ'.take ℓ.1) ρ * discreteK0 (σ'.drop (ℓ.1 + 1)))) -
      ∑ m : Fin ρ.length,
        inner ℝ (ρ.get m) last * discreteK0 (σ' ++ (ρ.drop (m.1 + 1) ++ ρ.take m.1))
termination_by σ _ => σ.length

@[simp]
theorem discreteC2_nil (ρ : List (EuclideanSpace ℝ (Fin d))) :
    discreteC2 ([] : List (EuclideanSpace ℝ (Fin d))) ρ = 0 := by
  rw [discreteC2]

/-- Exact Euler recurrence for $c_2[\sigma; \rho]$ on any non-empty $\sigma$
(`\label{eq:c2-disc}`). -/
theorem discreteC2_eq_of_ne_nil {σ : List (EuclideanSpace ℝ (Fin d))} (hσ : σ ≠ [])
    (ρ : List (EuclideanSpace ℝ (Fin d))) :
    discreteC2 σ ρ =
      discreteC2 σ.dropLast ρ -
        (∑ ℓ : Fin σ.dropLast.length,
          inner ℝ (σ.dropLast.get ℓ) (σ.getLast hσ) *
            (discreteK0 (σ.dropLast.take ℓ.1) * discreteC2 (σ.dropLast.drop (ℓ.1 + 1)) ρ +
              discreteC2 (σ.dropLast.take ℓ.1) ρ * discreteK0 (σ.dropLast.drop (ℓ.1 + 1)))) -
        ∑ m : Fin ρ.length,
          inner ℝ (ρ.get m) (σ.getLast hσ) *
            discreteK0 (σ.dropLast ++ (ρ.drop (m.1 + 1) ++ ρ.take m.1)) := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons a t => rw [discreteC2]

/-- Exact Euler recurrence for $c_2[\sigma' * (v); \rho]$ (`\label{eq:c2-disc}`). -/
theorem discreteC2_append_singleton (σ ρ : List (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    discreteC2 (σ ++ [v]) ρ =
      discreteC2 σ ρ -
        (∑ ℓ : Fin σ.length,
          inner ℝ (σ.get ℓ) v *
            (discreteK0 (σ.take ℓ.1) * discreteC2 (σ.drop (ℓ.1 + 1)) ρ +
              discreteC2 (σ.take ℓ.1) ρ * discreteK0 (σ.drop (ℓ.1 + 1)))) -
        ∑ m : Fin ρ.length,
          inner ℝ (ρ.get m) v * discreteK0 (σ ++ (ρ.drop (m.1 + 1) ++ ρ.take m.1)) := by
  have hne : σ ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (List.cons_ne_nil v [])
  rw [discreteC2_eq_of_ne_nil hne ρ, List.getLast_concat,
    fin_sum_dropLast_concat σ v fun x a b ↦
      inner ℝ x v * (discreteK0 a * discreteC2 b ρ + discreteC2 a ρ * discreteK0 b),
    List.dropLast_concat]

/-- Explicit Euler discretisation $K_1[\sigma]$ of the genus-one loop equation
(`\label{eq:K1-disc}`). -/
noncomputable def discreteK1 : List (EuclideanSpace ℝ (Fin d)) → ℝ
  | [] => 0
  | a :: t =>
    let σ := a :: t
    let σ' := σ.dropLast
    let last := σ.getLast (List.cons_ne_nil a t)
    have hdrop : σ'.length < σ.length := by simp [σ, σ']
    discreteK1 σ' -
      ∑ ℓ : Fin σ'.length,
        have hlt1 : (σ'.take ℓ.1).length < σ.length := by
          have := ℓ.2; simp [List.length_take]; omega
        have hlt2 : (σ'.drop (ℓ.1 + 1)).length < σ.length := by
          have := ℓ.2; simp [List.length_drop]; omega
        inner ℝ (σ'.get ℓ) last *
          (discreteK1 (σ'.take ℓ.1) * discreteK0 (σ'.drop (ℓ.1 + 1)) +
            discreteK0 (σ'.take ℓ.1) * discreteK1 (σ'.drop (ℓ.1 + 1)) +
            discreteC2 (σ'.take ℓ.1) (σ'.drop (ℓ.1 + 1)))
termination_by σ => σ.length

@[simp]
theorem discreteK1_nil : discreteK1 ([] : List (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [discreteK1]

/-- Exact Euler recurrence for $K_1[\sigma]$ on any non-empty increment list
(`\label{eq:K1-disc}`). -/
theorem discreteK1_eq_of_ne_nil {σ : List (EuclideanSpace ℝ (Fin d))} (hσ : σ ≠ []) :
    discreteK1 σ =
      discreteK1 σ.dropLast -
        ∑ ℓ : Fin σ.dropLast.length,
          inner ℝ (σ.dropLast.get ℓ) (σ.getLast hσ) *
            (discreteK1 (σ.dropLast.take ℓ.1) * discreteK0 (σ.dropLast.drop (ℓ.1 + 1)) +
              discreteK0 (σ.dropLast.take ℓ.1) * discreteK1 (σ.dropLast.drop (ℓ.1 + 1)) +
              discreteC2 (σ.dropLast.take ℓ.1) (σ.dropLast.drop (ℓ.1 + 1))) := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons a t => rw [discreteK1]

/-- Exact Euler recurrence for $K_1[\sigma' * (v)]$ (`\label{eq:K1-disc}`). -/
theorem discreteK1_append_singleton (σ : List (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    discreteK1 (σ ++ [v]) =
      discreteK1 σ -
        ∑ ℓ : Fin σ.length,
          inner ℝ (σ.get ℓ) v *
            (discreteK1 (σ.take ℓ.1) * discreteK0 (σ.drop (ℓ.1 + 1)) +
              discreteK0 (σ.take ℓ.1) * discreteK1 (σ.drop (ℓ.1 + 1)) +
              discreteC2 (σ.take ℓ.1) (σ.drop (ℓ.1 + 1))) := by
  have hne : σ ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil σ (List.cons_ne_nil v [])
  rw [discreteK1_eq_of_ne_nil hne, List.getLast_concat,
    fin_sum_dropLast_concat σ v fun x a b ↦
      inner ℝ x v * (discreteK1 a * discreteK0 b + discreteK0 a * discreteK1 b + discreteC2 a b),
    List.dropLast_concat]

end DiscreteLoopEquations

end Papers.arxiv_2608_02861
