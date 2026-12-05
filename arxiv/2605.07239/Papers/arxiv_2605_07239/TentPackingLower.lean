module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Yinghao Zheng, Marco
   Molinaro, Amitabh Basu, "Sample Complexity of Stochastic Optimization with Integer
   Variables", arXiv:2605.07239 (v1), https://arxiv.org/abs/2605.07239v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07239.Defs
public import Papers.arxiv_2605_07239.TestingAndPacking
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2605_07239.SubgaussianChaining
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Disjoint Tent Packing Reduction and Continuous Euclidean Ball Sample Complexity

Lower-bound reduction from well-separated sphere packings via disjoint tent losses (`Lemma D.3`)
and tight anchored uniform convergence and optimal proper-learning sample complexity bounds over
the continuous Euclidean ball $B_R^{(2)}$ (`Theorem 4.1`).

## Main declarations

- `Papers.arxiv_2605_07239.tent_opt_lower_of_packing`: packing-to-optimization lower bound
  $m_X^\star(\varepsilon, \delta; \mathfrak{D}) \ge c (r^2 / \varepsilon^2)(\log |W| +
  \log(1/\delta))$ via disjoint $1$-Lipschitz tents and Fano / two-point testing.
- `Papers.arxiv_2605_07239.l2_continuous_anchoredUC_upper`,
  `Papers.arxiv_2605_07239.l2_continuous_opt_lower`,
  `Papers.arxiv_2605_07239.thm_l2_continuous_nonconvex`: tight $\Theta((R^2/\varepsilon^2)
  (d + \log(1/\delta)))$ anchored UC and optimal sample complexity over $B_R^{(2)}$.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2605.07239v1`), proved under
standard Lean axioms:
- Lemma D.3: `tent_opt_lower_of_packing`.
- Theorem 4.1:
  `l2_continuous_anchoredUC_upper`, `l2_continuous_opt_lower`, `thm_l2_continuous_nonconvex`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_07239

/-! ### 1. Disjoint Tent Lower Bound from Well-Separated Packings -/

section TentLower

private noncomputable def tentFn {d : ℕ} (r : ℝ)
    (w x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (r / 4 - ‖x - w‖)

private lemma tentFn_nonneg {d : ℕ} (r : ℝ) (w x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentFn r w x :=
  le_max_left 0 _

private lemma tentFn_le_quarter {d : ℕ} {r : ℝ} (hr : 0 < r)
    (w x : EuclideanSpace ℝ (Fin d)) :
    tentFn r w x ≤ r / 4 :=
  max_le (by linarith) (sub_le_self _ (norm_nonneg _))

private lemma tentFn_self {d : ℕ} {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin d)) :
    tentFn r w w = r / 4 := by
  have hr4 : 0 ≤ r / 4 := by linarith
  simp [tentFn, hr4]

private lemma tentFn_zero_of_norm_eq {d : ℕ} {r : ℝ} (hr : 0 < r)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = r) :
    tentFn r w 0 = 0 := by
  rw [tentFn, zero_sub, norm_neg, hw]
  exact max_eq_left (by linarith)

private lemma tentFn_lipschitzWith {d : ℕ} (r : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith 1 (tentFn r w) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hnorm : |‖x - w‖ - ‖y - w‖| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - w) (y - w)
  have hsub : |(r / 4 - ‖x - w‖) - (r / 4 - ‖y - w‖)| ≤ ‖x - y‖ := by
    simpa [abs_sub_comm] using hnorm
  rcases le_total 0 (r / 4 - ‖x - w‖) with hx | hx <;>
    rcases le_total 0 (r / 4 - ‖y - w‖) with hy | hy
  · simp only [tentFn, max_eq_right hx, max_eq_right hy]; exact hsub
  · simp only [tentFn, max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    linarith [abs_le.mp hsub]
  · simp only [tentFn, max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    linarith [abs_le.mp hsub]
  · simp only [tentFn, max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact norm_nonneg _

private lemma tentFn_disjoint_pos {d : ℕ} {r : ℝ} {w w' : EuclideanSpace ℝ (Fin d)}
    (hsep : r ≤ ‖w - w'‖) {x : EuclideanSpace ℝ (Fin d)}
    (hw : 0 < tentFn r w x) (hw' : 0 < tentFn r w' x) : False := by
  have h1 : ‖x - w‖ < r / 4 := by
    by_contra hle; push Not at hle
    exact (max_eq_left (sub_nonpos.mpr hle)).not_gt hw
  have h2 : ‖x - w'‖ < r / 4 := by
    by_contra hle; push Not at hle
    exact (max_eq_left (sub_nonpos.mpr hle)).not_gt hw'
  have htri : ‖w - w'‖ ≤ ‖w - x‖ + ‖x - w'‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (w - x) (x - w')
  rw [norm_sub_rev w x] at htri
  linarith [norm_nonneg (x - w)]

private noncomputable def tentLoss {d : ℕ} (r : ℝ)
    (W : Finset (EuclideanSpace ℝ (Fin d))) (hW : W.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) (V : W → Bool) : ℝ :=
  -(W.attach.sup' (Finset.attach_nonempty_iff.mpr hW)
    (fun w ↦ if V w then tentFn r w.1 x else 0))

private lemma tentLoss_lipschitzOnWith {d : ℕ} (r : ℝ)
    (W : Finset (EuclideanSpace ℝ (Fin d))) (hW : W.Nonempty) (X : Set (EuclideanSpace ℝ (Fin d)))
    (V : W → Bool) :
    LipschitzOnWith 1 (fun x ↦ tentLoss r W hW x V) X := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  set s : Finset W := W.attach
  have hs : s.Nonempty := Finset.attach_nonempty_iff.mpr hW
  let g : EuclideanSpace ℝ (Fin d) → W → ℝ :=
    fun z w ↦ if V w then tentFn r w.1 z else 0
  have hstep : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      s.sup' hs (g z₁) - s.sup' hs (g z₂) ≤ ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hs _ fun w hw ↦ ?_
    have hle : g z₁ w - g z₂ w ≤ ‖z₁ - z₂‖ := by
      dsimp only [g]; split_ifs
      · have hd := (tentFn_lipschitzWith r w.1).dist_le_mul z₁ z₂
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hd
        exact (abs_le.mp hd).2
      · rw [sub_self]; exact norm_nonneg _
    linarith [Finset.le_sup' (g z₂) hw]
  have habs : |s.sup' hs (g x) - s.sup' hs (g y)| ≤ ‖x - y‖ :=
    abs_le.mpr ⟨by linarith [hstep y x, norm_sub_rev y x], hstep x y⟩
  have heq : tentLoss r W hW x V - tentLoss r W hW y V =
      -(s.sup' hs (g x) - s.sup' hs (g y)) := by
    simp [tentLoss, s, g]; ring
  rw [heq, abs_neg]; exact habs

private lemma tentLoss_zero {d : ℕ} {r : ℝ} (hr : 0 < r)
    {W : Finset (EuclideanSpace ℝ (Fin d))} (hW : W.Nonempty)
    (hnorm : ∀ w ∈ W, ‖w‖ = r) (V : W → Bool) :
    tentLoss r W hW 0 V = 0 := by
  rw [tentLoss, neg_eq_zero]
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) ?_
  · split_ifs
    · rw [tentFn_zero_of_norm_eq hr (hnorm w.1 w.2)]
    · exact le_rfl
  · obtain ⟨w₀, hw₀⟩ := hW
    have hmem : (⟨w₀, hw₀⟩ : W) ∈ W.attach := Finset.mem_attach _ _
    refine le_trans ?_ (Finset.le_sup' (fun w : W ↦ if V w then tentFn r w.1 0 else 0) hmem)
    split_ifs
    · rw [tentFn_zero_of_norm_eq hr (hnorm w₀ hw₀)]
    · exact le_rfl

private noncomputable def tentDist {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (u : EuclideanSpace ℝ (Fin d)) :
    Measure (W → Bool) :=
  Measure.pi fun w : W ↦
    if w.1 = u then pmOneBernoulli ρ (by linarith) (by linarith)
    else pmOneBernoulli (-ρ) (by linarith) (by linarith)

private noncomputable def tentRefDist {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) : Measure (W → Bool) :=
  Measure.pi fun _ : W ↦ pmOneBernoulli (-ρ) (by linarith) (by linarith)

private instance instIsProbabilityMeasureTentDist {d : ℕ}
    (W : Finset (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (tentDist W ρ hρ0 hρ1 u) := by
  dsimp [tentDist]; infer_instance

private instance instIsProbabilityMeasureTentRefDist {d : ℕ}
    (W : Finset (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    IsProbabilityMeasure (tentRefDist W ρ hρ0 hρ1) := by
  dsimp [tentRefDist]; infer_instance

private lemma tentLoss_eval_of_mem_pos {d : ℕ} {r : ℝ}
    {W : Finset (EuclideanSpace ℝ (Fin d))} (hW : W.Nonempty)
    (hsep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → r ≤ ‖w - w'‖)
    {x : EuclideanSpace ℝ (Fin d)} {w₀ : W} (hw₀ : 0 < tentFn r w₀.1 x) (V : W → Bool) :
    tentLoss r W hW x V = if V w₀ then -tentFn r w₀.1 x else 0 := by
  have hother : ∀ w : W, w ≠ w₀ → tentFn r w.1 x = 0 := fun w hne ↦ by
    have hne1 : w.1 ≠ w₀.1 := fun heq ↦ hne (Subtype.ext heq)
    have hle : tentFn r w.1 x ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact tentFn_disjoint_pos (hsep w.1 w.2 w₀.1 w₀.2 hne1) hgt hw₀
    exact le_antisymm hle (tentFn_nonneg r w.1 x)
  rw [tentLoss]
  have hsup : W.attach.sup' (Finset.attach_nonempty_iff.mpr hW)
      (fun w ↦ if V w then tentFn r w.1 x else 0) = if V w₀ then tentFn r w₀.1 x else 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_)
      (Finset.le_sup' (fun w : W ↦ if V w then tentFn r w.1 x else 0) (Finset.mem_attach W w₀))
    by_cases hw : w = w₀
    · subst hw; exact le_rfl
    · rw [hother w hw, ite_self]
      split_ifs
      · exact tentFn_nonneg r w₀.1 x
      · exact le_rfl
  rw [hsup]; split_ifs <;> simp

private lemma tentLoss_eval_of_all_zero {d : ℕ} {r : ℝ}
    {W : Finset (EuclideanSpace ℝ (Fin d))} (hW : W.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ w ∈ W, tentFn r w x = 0) (V : W → Bool) :
    tentLoss r W hW x V = 0 := by
  rw [tentLoss, neg_eq_zero]
  refine le_antisymm (Finset.sup'_le _ _ fun w _ ↦ ?_) ?_
  · rw [hx w.1 w.2, ite_self]
  · obtain ⟨w₀, hw₀⟩ := hW
    refine le_trans ?_ (Finset.le_sup' (fun w : W ↦ if V w then tentFn r w.1 x else 0)
      (Finset.mem_attach W ⟨w₀, hw₀⟩))
    rw [hx w₀ hw₀, ite_self]

private lemma populationLoss_tentDist_eval_coord {d : ℕ} {r : ℝ}
    {W : Finset (EuclideanSpace ℝ (Fin d))} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (w₀ : W) :
    (∫ V : W → Bool, (if V w₀ then -tentFn r w₀.1 x else 0) ∂(tentDist W ρ hρ0 hρ1 u)) =
      -(if w₀.1 = u then (1 + ρ) / 2 else (1 - ρ) / 2) * tentFn r w₀.1 x := by
  let c : ℝ := -tentFn r w₀.1 x
  have hind : (fun V : W → Bool ↦ if V w₀ then c else 0) =
      ({V : W → Bool | V w₀ = true} : Set (W → Bool)).indicator (fun _ ↦ c) := by
    ext V; by_cases hV : V w₀ <;> simp [hV]
  have hset : ({V : W → Bool | V w₀ = true} : Set (W → Bool)) =
      Function.eval w₀ ⁻¹' ({true} : Set Bool) := rfl
  have hm : MeasurableSet ({V : W → Bool | V w₀ = true} : Set (W → Bool)) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply w₀)
  rw [hind, integral_indicator_const c hm, smul_eq_mul, hset]
  let measCoord : W → Measure Bool := fun w ↦
    if w.1 = u then pmOneBernoulli ρ (by linarith) (by linarith)
    else pmOneBernoulli (-ρ) (by linarith) (by linarith)
  have hmp := MeasureTheory.measurePreserving_eval measCoord w₀
  have hreal : (tentDist W ρ hρ0 hρ1 u).real (Function.eval w₀ ⁻¹' {true}) =
      (measCoord w₀).real {true} := by
    rw [Measure.real_def, Measure.real_def,
      ← Measure.map_apply (measurable_pi_apply w₀) (measurableSet_singleton true)]
    exact congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) hmp.map_eq
  rw [hreal]
  have hprob_t : (measCoord w₀).real {true} =
      if w₀.1 = u then (1 + ρ) / 2 else (1 - ρ) / 2 := by
    dsimp only [measCoord]; split_ifs
    · rw [pmOneBernoulli_real_singleton, boolSign_true, mul_one]
    · rw [pmOneBernoulli_real_singleton, boolSign_true, mul_one]; ring
  rw [hprob_t]; dsimp only [c]; ring

private lemma populationLoss_tentDist_eval {d : ℕ} {r : ℝ}
    {W : Finset (EuclideanSpace ℝ (Fin d))} (hW : W.Nonempty)
    (hsep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → r ≤ ‖w - w'‖)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ W)
    (x : EuclideanSpace ℝ (Fin d)) :
    populationLoss (fun y (V : W → Bool) ↦ tentLoss r W hW y V) (tentDist W ρ hρ0 hρ1 u) x =
      -((1 + ρ) / 2) * tentFn r u x -
        ((1 - ρ) / 2) * ∑ w ∈ W.erase u, tentFn r w x := by
  classical
  by_cases hex : ∃ w₀ ∈ W, 0 < tentFn r w₀ x
  · obtain ⟨w₀, hw₀_mem, hw₀_pos⟩ := hex
    let wSub : W := ⟨w₀, hw₀_mem⟩
    have huniq : ∀ w ∈ W, w ≠ w₀ → tentFn r w x = 0 := fun w hw hne ↦ by
      by_contra hnz
      have hpos : 0 < tentFn r w x := lt_of_le_of_ne (tentFn_nonneg r w x) (Ne.symm hnz)
      exact tentFn_disjoint_pos (hsep w hw w₀ hw₀_mem hne) hpos hw₀_pos
    rw [populationLoss_apply]
    have hcongr (V : W → Bool) :
        tentLoss r W hW x V = if V wSub then -tentFn r wSub.1 x else 0 :=
      tentLoss_eval_of_mem_pos hW hsep (w₀ := wSub) hw₀_pos V
    simp_rw [hcongr]
    rw [populationLoss_tentDist_eval_coord hρ0 hρ1 u x wSub]
    by_cases hwu : w₀ = u
    · subst hwu
      have hsum_erase : ∑ w ∈ W.erase w₀, tentFn r w x = 0 :=
        Finset.sum_eq_zero fun w hw ↦
          huniq w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)
      simp [wSub, hsum_erase]
    · have hmem_erase : w₀ ∈ W.erase u := Finset.mem_erase.mpr ⟨hwu, hw₀_mem⟩
      have hsum_erase : ∑ w ∈ W.erase u, tentFn r w x = tentFn r w₀ x := by
        rw [← Finset.add_sum_erase (W.erase u) (fun w ↦ tentFn r w x) hmem_erase]
        have hrest : ∑ w ∈ (W.erase u).erase w₀, tentFn r w x = 0 :=
          Finset.sum_eq_zero fun w hw ↦
            huniq w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
              (Finset.ne_of_mem_erase hw)
        rw [hrest, add_zero]
      have hu_zero : tentFn r u x = 0 := huniq u hu (Ne.symm hwu)
      simp [wSub, hwu, hsum_erase, hu_zero]
  · push Not at hex
    have hall : ∀ w ∈ W, tentFn r w x = 0 := fun w hw ↦
      le_antisymm (hex w hw) (tentFn_nonneg r w x)
    have hloss : (fun V : W → Bool ↦ tentLoss r W hW x V) = fun _ ↦ 0 :=
      funext fun V ↦ tentLoss_eval_of_all_zero hW hall V
    rw [populationLoss_apply, hloss, integral_zero, hall u hu,
      Finset.sum_eq_zero fun w hw ↦ hall w (Finset.mem_of_mem_erase hw)]
    ring

private lemma klDiv_pmOneBernoulli_neg_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) :
    InformationTheory.klDiv (pmOneBernoulli (-ρ) (by linarith) (by linarith))
      (pmOneBernoulli ρ (by linarith) (by linarith)) ≤ ENNReal.ofReal (4 * ρ ^ 2) := by
  rw [pmOneBernoulli_def, pmOneBernoulli_def]
  let p : unitInterval := ⟨(1 + ρ) / 2, ⟨by linarith, by linarith⟩⟩
  let q : unitInterval := ⟨(1 + -ρ) / 2, ⟨by linarith, by linarith⟩⟩
  have hps : unitInterval.symm p = q := by ext; change 1 - (1 + ρ) / 2 = (1 + -ρ) / 2; ring
  have hqs : unitInterval.symm q = p := by ext; change 1 - (1 + -ρ) / 2 = (1 + ρ) / 2; ring
  have hsym := InformationTheory.binaryKL_symm p q
  rw [hps, hqs] at hsym
  rw [← InformationTheory.binaryKL_def q p, hsym, InformationTheory.binaryKL_def]
  simpa [pmOneBernoulli_def] using klDiv_pmOneBernoulli_le hρ0 hρ1

private lemma tentDist_klDiv_le {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (u v : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (tentDist W ρ hρ0 hρ1 u) (tentDist W ρ hρ0 hρ1 v) ≤
      ENNReal.ofReal (8 * ρ ^ 2) := by
  dsimp [tentDist]
  rw [klDiv_pi_eq_sum]
  have hterm : ∀ w : W,
      InformationTheory.klDiv
        (if w.1 = u then pmOneBernoulli ρ (by linarith) (by linarith)
          else pmOneBernoulli (-ρ) (by linarith) (by linarith))
        (if w.1 = v then pmOneBernoulli ρ (by linarith) (by linarith)
          else pmOneBernoulli (-ρ) (by linarith) (by linarith)) ≤
        (if w.1 = u then ENNReal.ofReal (4 * ρ ^ 2) else 0) +
          (if w.1 = v then ENNReal.ofReal (4 * ρ ^ 2) else 0) := fun w ↦ by
    split_ifs
    · rw [InformationTheory.klDiv_self]; exact zero_le
    · exact (klDiv_pmOneBernoulli_le hρ0.le hρ1).trans_eq (add_zero _).symm
    · exact (klDiv_pmOneBernoulli_neg_le hρ0.le hρ1).trans_eq (zero_add _).symm
    · rw [InformationTheory.klDiv_self, add_zero]
  refine (Finset.sum_le_sum fun w _ ↦ hterm w).trans ?_
  rw [Finset.sum_add_distrib]
  have hsum_le : ∀ a : EuclideanSpace ℝ (Fin d),
      (∑ w : W, if w.1 = a then ENNReal.ofReal (4 * ρ ^ 2) else 0) ≤
        ENNReal.ofReal (4 * ρ ^ 2) := fun a ↦ by
    by_cases ha : a ∈ W
    · have heq : (∑ w : W, if w.1 = a then ENNReal.ofReal (4 * ρ ^ 2) else 0) =
          ENNReal.ofReal (4 * ρ ^ 2) := by
        rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp
        · intro w _ hne
          have hne1 : w.1 ≠ a := fun h ↦ hne (Subtype.ext h)
          simp [hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact heq.le
    · have heq : (∑ w : W, if w.1 = a then ENNReal.ofReal (4 * ρ ^ 2) else 0) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          have hne : w.1 ≠ a := fun h ↦ ha (h ▸ w.2)
          simp [hne]
      rw [heq]; exact zero_le
  exact (add_le_add (hsum_le u) (hsum_le v)).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

private lemma tentDist_klDiv_ref_le {d : ℕ} (W : Finset (EuclideanSpace ℝ (Fin d)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (u : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.klDiv (tentDist W ρ hρ0 hρ1 u) (tentRefDist W ρ hρ0 hρ1) ≤
      ENNReal.ofReal (4 * ρ ^ 2) := by
  dsimp [tentDist, tentRefDist]
  rw [klDiv_pi_eq_sum]
  refine (Finset.sum_le_sum (g := fun w : W ↦
      if w.1 = u then ENNReal.ofReal (4 * ρ ^ 2) else 0) fun w _ ↦ ?_).trans ?_
  · split_ifs
    · exact klDiv_pmOneBernoulli_le hρ0.le hρ1
    · rw [InformationTheory.klDiv_self]
  · by_cases hu : u ∈ W
    · rw [Finset.sum_eq_single ⟨u, hu⟩]
      · simp
      · intro w _ hne; have hne1 : w.1 ≠ u := fun h ↦ hne (Subtype.ext h); simp [hne1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun w _ ↦ by
        have hne : w.1 ≠ u := fun h ↦ hu (h ▸ w.2); simp [hne]]
      exact zero_le

private lemma tentDist_testing_lower {d : ℕ} {W : Finset (EuclideanSpace ℝ (Fin d))}
    (hW2 : 2 ≤ W.card) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {m : ℕ}
    {uHat : (Fin m → (W → Bool)) → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ u ∈ W, MeasurableSet {S : Fin m → (W → Bool) | uHat S = u})
    (hsucc : ∀ u ∈ W,
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ tentDist W ρ hρ0 hρ1 u).real {S | uHat S = u}) :
    (1 / 96 : ℝ) * ρ⁻¹ ^ 2 * (Real.log W.card + Real.log (1 / δ)) ≤ (m : ℝ) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  let P := fun u ↦ Measure.pi fun _ : Fin m ↦ tentDist W ρ hρ0 hρ1 u
  have hP_prob : ∀ u, IsProbabilityMeasure (P u) := fun _ ↦ inferInstance
  have hkl_uv : InformationTheory.klDiv (P u₁) (P u₂) ≤ ENNReal.ofReal (8 * m * ρ ^ 2) := by
    dsimp [P]; rw [klDiv_pi_const]
    have hmul := mul_le_mul_of_nonneg_left (tentDist_klDiv_le W hρ0 hρ1 u₁ u₂)
      (zero_le : (0 : ℝ≥0∞) ≤ m)
    refine hmul.trans_eq ?_
    rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    congr 1; ring
  have hkl_uv_ne : InformationTheory.klDiv (P u₁) (P u₂) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_uv
  let E : Set (Fin m → (W → Bool)) := {S | uHat S = u₁}
  have hPE : 1 - δ ≤ (P u₁).real E := hsucc u₁ hu₁
  have hQE : (P u₂).real E ≤ δ := by
    have hsub : E ⊆ ({S | uHat S = u₂} : Set (Fin m → (W → Bool)))ᶜ := fun S hS hEq ↦
      hne (hS.symm.trans hEq)
    have hc : (P u₂).real ({S | uHat S = u₂}ᶜ) ≤ δ := by
      rw [probReal_compl_eq_one_sub (hmeas u₂ hu₂)]; linarith [hsucc u₂ hu₂]
    exact (measureReal_mono hsub).trans hc
  have hsep_kl := toReal_klDiv_ge_of_event_separation (P u₁) (P u₂) hkl_uv_ne
    (hmeas u₁ hu₁) hδ0 hδ1 hPE hQE
  have hkl_uv_real : (InformationTheory.klDiv (P u₁) (P u₂)).toReal ≤ 8 * (m : ℝ) * ρ ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hkl_uv
  have hm_conf : (1 / 32 : ℝ) * ρ⁻¹ ^ 2 * Real.log (1 / δ) ≤ (m : ℝ) := by
    have hlog2 : Real.log (1 / δ) ≤ 2 * Real.log (1 / (2 * δ)) := by
      have h1d : (1 / δ : ℝ) ≤ (1 / (2 * δ)) ^ 2 := by
        rw [div_pow, one_pow, div_le_div_iff₀ hδ0 (by positivity)]
        nlinarith
      have := Real.log_le_log (one_div_pos.mpr hδ0) h1d
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have h8m : (1 / 4 : ℝ) * Real.log (1 / δ) ≤ 8 * (m : ℝ) * ρ ^ 2 := by linarith
    have hdiv : (1 / 32 : ℝ) * Real.log (1 / δ) / ρ ^ 2 ≤ (m : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hρ0)]; linarith
    calc (1 / 32 : ℝ) * ρ⁻¹ ^ 2 * Real.log (1 / δ)
        = (1 / 32 : ℝ) * Real.log (1 / δ) / ρ ^ 2 := by rw [inv_pow, div_eq_mul_inv]; ring
      _ ≤ (m : ℝ) := hdiv
  by_cases hsmall : Real.log W.card < 4 * Real.log 2
  · have hlogd : Real.log (1 / δ) ≥ 2 * Real.log 2 := by
      have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have := Real.log_le_log (by positivity) h4
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hcomb : Real.log W.card + Real.log (1 / δ) ≤ 3 * Real.log (1 / δ) := by linarith
    calc (1 / 96 : ℝ) * ρ⁻¹ ^ 2 * (Real.log W.card + Real.log (1 / δ))
        ≤ (1 / 96 : ℝ) * ρ⁻¹ ^ 2 * (3 * Real.log (1 / δ)) := by gcongr
      _ = (1 / 32 : ℝ) * ρ⁻¹ ^ 2 * Real.log (1 / δ) := by ring
      _ ≤ (m : ℝ) := hm_conf
  · push Not at hsmall
    let Q₀ : Measure (Fin m → (W → Bool)) := Measure.pi fun _ : Fin m ↦ tentRefDist W ρ hρ0 hρ1
    have hkl_ref : ∀ u ∈ W,
        InformationTheory.klDiv (P u) Q₀ ≤ ENNReal.ofReal (4 * m * ρ ^ 2) := fun u _ ↦ by
      dsimp [P, Q₀]; rw [klDiv_pi_const]
      have hmul := mul_le_mul_of_nonneg_left (tentDist_klDiv_ref_le W hρ0 hρ1 u)
        (zero_le : (0 : ℝ≥0∞) ≤ m)
      refine hmul.trans_eq ?_
      rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1; ring
    have hkl_ref_ne : ∀ u ∈ W, InformationTheory.klDiv (P u) Q₀ ≠ ⊤ := fun u hu ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl_ref u hu)
    have hfano := fano_avg_error_ge_of_klDiv hW2 (fun u _ ↦ hP_prob u) Q₀ hkl_ref_ne hmeas
    have hcard_pos : (0 : ℝ) < W.card := by exact_mod_cast (by omega : 0 < W.card)
    have hlog_W_pos : 0 < Real.log W.card :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < W.card))
    have havg_err : (∑ u ∈ W, (P u).real {S | uHat S ≠ u}) / W.card ≤ δ := by
      rw [div_le_iff₀ hcard_pos]
      calc ∑ u ∈ W, (P u).real {S | uHat S ≠ u}
          ≤ ∑ _u ∈ W, δ := Finset.sum_le_sum fun u hu ↦ by
            rw [show {S : Fin m → (W → Bool) | uHat S ≠ u} = ({S | uHat S = u})ᶜ from rfl,
              probReal_compl_eq_one_sub (hmeas u hu)]
            linarith [hsucc u hu]
        _ = δ * W.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have havg_kl : (∑ u ∈ W, (InformationTheory.klDiv (P u) Q₀).toReal) / W.card ≤
        4 * (m : ℝ) * ρ ^ 2 := by
      rw [div_le_iff₀ hcard_pos]
      calc ∑ u ∈ W, (InformationTheory.klDiv (P u) Q₀).toReal
          ≤ ∑ _u ∈ W, (4 * (m : ℝ) * ρ ^ 2) := Finset.sum_le_sum fun u hu ↦
            ENNReal.toReal_le_of_le_ofReal (by positivity) (hkl_ref u hu)
        _ = (4 * (m : ℝ) * ρ ^ 2) * W.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h1d : 1 - (4 * (m : ℝ) * ρ ^ 2 + Real.log 2) / Real.log W.card ≤ δ := by
      have hdiv : ((∑ u ∈ W, (InformationTheory.klDiv (P u) Q₀).toReal) / W.card + Real.log 2) /
          Real.log W.card ≤ (4 * (m : ℝ) * ρ ^ 2 + Real.log 2) / Real.log W.card := by
        gcongr
      linarith
    have h34 : (3 / 4 : ℝ) ≤ (4 * (m : ℝ) * ρ ^ 2 + Real.log 2) / Real.log W.card := by linarith
    have h4m : (3 / 4 : ℝ) * Real.log W.card ≤ 4 * (m : ℝ) * ρ ^ 2 + Real.log 2 :=
      (le_div_iff₀ hlog_W_pos).mp h34
    have h8m : (1 / 2 : ℝ) * Real.log W.card ≤ 4 * (m : ℝ) * ρ ^ 2 := by linarith
    have hm_fano : (1 / 8 : ℝ) * ρ⁻¹ ^ 2 * Real.log W.card ≤ (m : ℝ) := by
      have hdiv : (1 / 8 : ℝ) * Real.log W.card / ρ ^ 2 ≤ (m : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hρ0)]; linarith
      calc (1 / 8 : ℝ) * ρ⁻¹ ^ 2 * Real.log W.card
          = (1 / 8 : ℝ) * Real.log W.card / ρ ^ 2 := by rw [inv_pow, div_eq_mul_inv]; ring
        _ ≤ (m : ℝ) := hdiv
    have h1 : (1 / 96 : ℝ) * ρ⁻¹ ^ 2 * Real.log W.card ≤
        (1 / 96 : ℝ) * (8 * (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hm_fano (by positivity : 0 ≤ (8 / 96 : ℝ))
      linarith
    have h2 : (1 / 96 : ℝ) * ρ⁻¹ ^ 2 * Real.log (1 / δ) ≤
        (1 / 96 : ℝ) * (32 * (m : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hm_conf (by positivity : 0 ≤ (32 / 96 : ℝ))
      linarith
    linarith

/-- **Lemma D.3**: Given a well-separated constant-norm
packing $W \subseteq X \subseteq B_R^{(2)}$ with $|W| \ge 2$, $\|\mathbf{w}\|_2 = r > 0$, and
$\|\mathbf{w} - \mathbf{w}'\|_2 \ge r$ for distinct $\mathbf{w}, \mathbf{w}' \in W$, there exist a
finite sample space $\mathcal{Z}$, a $1$-Lipschitz anchored loss $f$, and a family $\mathfrak{D}$
of probability distributions on $\mathcal{Z}$ such that for all $0 < \varepsilon \le r / 16$ and
$0 < \delta \le 1 / 4$,
$m_X^\star(\varepsilon, \delta; \mathfrak{D}) \ge c \frac{r^2}{\varepsilon^2}
(\log |W| + \log(1/\delta))$. -/
theorem tent_opt_lower_of_packing :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ} {R : ℝ}, 0 < R → ∀ {X : Set (EuclideanSpace ℝ (Fin d))},
        X ⊆ l2Ball d R → ∀ {r : ℝ}, 0 < r → ∀ {W : Finset (EuclideanSpace ℝ (Fin d))},
        (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ X → 2 ≤ W.card →
        (∀ w ∈ W, ‖w‖ = r) → (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → r ≤ ‖w - w'‖) →
        ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : Fintype Z)
          (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (𝔇 : Set (Measure Z)),
          (∀ x, Measurable (f x)) ∧
          (∀ D ∈ 𝔇, IsProbabilityMeasure D) ∧
          (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) ∧
          (∀ z : Z, f 0 z = 0) ∧
          ∀ {ε δ : ℝ}, 0 < ε → ε ≤ r / 16 → 0 < δ → δ ≤ 1 / 4 →
            ENNReal.ofReal (c * (r ^ 2 / ε ^ 2) * (Real.log W.card + Real.log (1 / δ))) ≤
              (optSampleComplexity X f ε δ 𝔇 : ℝ≥0∞) := by
  refine ⟨1 / 6144, by norm_num, ?_⟩
  intro d R _ X _ r hr W hWX hW2 hnorm hsep
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  let Z : Type := (W → Bool)
  let f : EuclideanSpace ℝ (Fin d) → Z → ℝ := tentLoss r W hWne
  let 𝔇 : Set (Measure Z) :=
    {D | ∃ u ∈ W, ∃ ρ : ℝ, ∃ hρ0 : 0 < ρ, ∃ hρ1 : ρ ≤ 1 / 2, D = tentDist W ρ hρ0 hρ1 u}
  refine ⟨Z, inferInstance, inferInstance, f, 𝔇, fun _ ↦ measurable_of_countable _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, _, ρ, hρ0, hρ1, rfl⟩
    exact instIsProbabilityMeasureTentDist W ρ hρ0 hρ1 u
  · intro z; exact tentLoss_lipschitzOnWith r W hWne (l2Ball d R) z
  · intro z; exact tentLoss_zero hr hWne hnorm z
  · intro ε δ hε hεr hδ0 hδ1
    rw [ofReal_le_optSampleComplexity_iff]
    intro m hm
    obtain ⟨_, A, -, hA_acc⟩ := (isOptSampleSize_iff).mp hm
    let ρ : ℝ := 8 * ε / r
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 / 2 := by dsimp [ρ]; rw [div_le_iff₀ hr]; linarith
    classical
    let uHat : (Fin m → Z) → EuclideanSpace ℝ (Fin d) := fun S ↦
      if h : ∃ w ∈ W, 0 < tentFn r w (A S) then h.choose else (0 : EuclideanSpace ℝ (Fin d))
    have huHat_meas : ∀ u ∈ W, MeasurableSet {S : Fin m → Z | uHat S = u} := fun u _ ↦
      MeasurableSet.of_discrete
    have huHat_succ : ∀ u ∈ W,
        1 - δ ≤ (Measure.pi fun _ : Fin m ↦ tentDist W ρ hρ0 hρ1 u).real {S | uHat S = u} := by
      intro u hu
      have hD_mem : tentDist W ρ hρ0 hρ1 u ∈ 𝔇 := ⟨u, hu, ρ, hρ0, hρ1, rfl⟩
      refine (hA_acc _ hD_mem).trans (measureReal_mono fun S hS ↦ ?_)
      have hFu : populationLoss f (tentDist W ρ hρ0 hρ1 u) u = -((1 + ρ) / 8) * r := by
        rw [show f = fun y V ↦ tentLoss r W hWne y V from rfl,
          populationLoss_tentDist_eval hWne hsep hρ0 hρ1 hu u, tentFn_self hr u,
          Finset.sum_eq_zero fun w hw ↦ by
            by_contra hnz
            have hpos : 0 < tentFn r w u := lt_of_le_of_ne (tentFn_nonneg r w u) (Ne.symm hnz)
            exact tentFn_disjoint_pos (hsep w (Finset.mem_of_mem_erase hw) u hu
              (Finset.ne_of_mem_erase hw)) hpos (by rw [tentFn_self hr u]; linarith)]
        ring
      have hgap : populationLoss f (tentDist W ρ hρ0 hρ1 u) (A S) -
          populationLoss f (tentDist W ρ hρ0 hρ1 u) u ≤ ε := hS u (hWX hu)
      have hpos_u : 0 < tentFn r u (A S) := by
        by_contra hle; push Not at hle
        have hu0 : tentFn r u (A S) = 0 := le_antisymm hle (tentFn_nonneg r u (A S))
        have hsum_le : ∑ w ∈ W.erase u, tentFn r w (A S) ≤ r / 4 := by
          by_cases hexw : ∃ w₀ ∈ W.erase u, 0 < tentFn r w₀ (A S)
          · obtain ⟨w₀, hw₀_e, hw₀_pos⟩ := hexw
            rw [← Finset.add_sum_erase (W.erase u) (fun w ↦ tentFn r w (A S)) hw₀_e]
            have hrest : ∑ w ∈ (W.erase u).erase w₀, tentFn r w (A S) = 0 :=
              Finset.sum_eq_zero fun w hw ↦ by
                by_contra hnz
                have hpos : 0 < tentFn r w (A S) :=
                  lt_of_le_of_ne (tentFn_nonneg r w (A S)) (Ne.symm hnz)
                exact tentFn_disjoint_pos
                  (hsep w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)) w₀
                    (Finset.mem_of_mem_erase hw₀_e) (Finset.ne_of_mem_erase hw))
                  hpos hw₀_pos
            rw [hrest, add_zero]
            exact tentFn_le_quarter hr w₀ (A S)
          · push Not at hexw
            rw [Finset.sum_eq_zero fun w hw ↦ le_antisymm (hexw w hw) (tentFn_nonneg r w (A S))]
            linarith
        have hFA : -((1 - ρ) / 8) * r ≤ populationLoss f (tentDist W ρ hρ0 hρ1 u) (A S) := by
          rw [show f = fun y V ↦ tentLoss r W hWne y V from rfl,
            populationLoss_tentDist_eval hWne hsep hρ0 hρ1 hu (A S), hu0]
          nlinarith
        have hdiff_ge : ρ * r / 4 ≤ populationLoss f (tentDist W ρ hρ0 hρ1 u) (A S) -
            populationLoss f (tentDist W ρ hρ0 hρ1 u) u := by linarith
        have h2eps : ρ * r / 4 = 2 * ε := by dsimp [ρ]; field_simp [hr.ne']; ring
        linarith
      change uHat S = u
      dsimp only [uHat]
      split_ifs with hex
      · by_contra hne
        exact tentFn_disjoint_pos (hsep _ hex.choose_spec.1 u hu hne)
          hex.choose_spec.2 hpos_u
      · exact absurd ⟨u, hu, hpos_u⟩ hex
    have htest := tentDist_testing_lower hW2 hρ0 hρ1 hδ0 hδ1 huHat_meas huHat_succ
    have hconst : (1 / 6144 : ℝ) * (r ^ 2 / ε ^ 2) = (1 / 96 : ℝ) * ρ⁻¹ ^ 2 := by
      dsimp [ρ]; field_simp [hr.ne', hε.ne']; ring
    rw [show (1 / 6144 : ℝ) * (r ^ 2 / ε ^ 2) * (Real.log W.card + Real.log (1 / δ)) =
      (1 / 96 : ℝ) * ρ⁻¹ ^ 2 * (Real.log W.card + Real.log (1 / δ)) by rw [hconst]]
    exact htest

end TentLower

/-! ### 2. Continuous Euclidean Ball Sample Complexity (`thm:l2-continuous`) -/

section L2Continuous

/-- Anchored uniform convergence sample complexity upper bound on $B_R^{(2)}$:
$m_{B_R^{(2)}}^{\mathrm{a-UC}}(\varepsilon, \delta; \mathfrak{D}) \le
\lceil C (R^2 / \varepsilon^2) (d + \log(1/\delta)) \rceil$ for all $d \in \mathbb{N}$, $R > 0$,
$\varepsilon > 0$, and $\delta \in (0, 1)$. -/
theorem l2_continuous_anchoredUC_upper :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) {R : ℝ}, 0 < R → ∀ {Z : Type*} [MeasurableSpace Z]
        {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
        (∀ x ∈ l2Ball d R, Measurable (f x)) →
        (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity (l2Ball d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) := by
  obtain ⟨C, hC_pos, hcov_uc⟩ := anchoredUCSampleComplexity_le_of_covering
  refine ⟨C, hC_pos, fun d R hR Z _ f hmeas hlip 𝔇 hprob ε δ hε hδ0 hδ1 ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
    have hceil_pos : 1 ≤ Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((0 : ℕ) + Real.log (1 / δ))) := by
      rw [Nat.cast_zero, zero_add]
      exact Nat.ceil_pos.mpr (by positivity)
    refine (anchoredUCSampleComplexity_le_of_isUCSampleSize ?_).trans
      (by exact_mod_cast hceil_pos)
    refine isUCSampleSize_iff.mpr ⟨Nat.one_pos, fun D hD ↦ ?_⟩
    have _ : IsProbabilityMeasure D := hprob D hD
    have huniv : {S : Fin 1 → Z | ∀ x ∈ l2Ball 0 R,
        |populationLoss (anchoredLoss f) D x - empiricalLoss (anchoredLoss f) S x| ≤ ε} =
        Set.univ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, populationLoss_anchoredLoss_zero, empiricalLoss_anchoredLoss_zero, sub_self,
        abs_zero]
      exact hε.le
    rw [huniv, probReal_univ]; linarith
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hK_comp : IsCompact (l2Ball d R) := by
      rw [l2Ball_def]; exact isCompact_closedBall 0 R
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ l2Ball d R := zero_mem_l2Ball hR.le
    have hK_rad : ∀ x ∈ l2Ball d R, ‖x‖ ≤ R := fun _ hx ↦ mem_l2Ball_iff.mp hx
    have hcov : ∀ η : ℝ, 0 < η → η < 1 →
        (Metric.externalCoveringNumber (Real.toNNReal (η * R)) (l2Ball d R) : ℝ≥0∞) ≤
          ENNReal.ofReal ((3 / η) ^ (d : ℝ)) := fun η hη0 hη1 ↦ by
      have hvol := externalCoveringNumber_le_volumetric ⟨0, h0⟩ hK_rad (mul_pos hη0 hR)
      rw [finrank_euclideanSpace_fin] at hvol
      have h12 : 1 + 2 * R / (η * R) ≤ 3 / η := by
        rw [show 1 + 2 * R / (η * R) = 1 + 2 / η by field_simp [hR.ne', hη0.ne']]
        have h1 : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1.le
        linarith [show (3 / η : ℝ) = 1 / η + 2 / η by ring]
      exact hvol.trans (ENNReal.ofReal_le_ofReal
        ((pow_le_pow_left₀ (by positivity) h12 d).trans_eq (Real.rpow_natCast _ d).symm))
    exact hcov_uc hK_comp h0 hR hK_rad hmeas hlip hd1 hcov 𝔇 hprob hε hδ0 hδ1

/-- Optimal proper-algorithm sample complexity lower bound on $B_R^{(2)}$:
for every $d \ge 1$ and $R > 0$, there is a family $\mathfrak{D}$ of distributions over
$1$-Lipschitz anchored losses on $B_R^{(2)}$ such that for all $0 < \varepsilon \le c_0 R$ and
$0 < \delta \le 1 / 4$,
$m_{B_R^{(2)}}^\star(\varepsilon, \delta; \mathfrak{D}) \ge c \frac{R^2}{\varepsilon^2}
(d + \log(1/\delta))$. -/
theorem l2_continuous_opt_lower :
    ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
      ∀ (d : ℕ) {R : ℝ}, 1 ≤ d → 0 < R →
        ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : Fintype Z)
          (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (𝔇 : Set (Measure Z)),
          (∀ x, Measurable (f x)) ∧
          (∀ D ∈ 𝔇, IsProbabilityMeasure D) ∧
          (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) ∧
          (∀ z : Z, f 0 z = 0) ∧
          ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * R → 0 < δ → δ ≤ 1 / 4 →
            ENNReal.ofReal (c * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) ≤
              (optSampleComplexity (l2Ball d R) f ε δ 𝔇 : ℝ≥0∞) := by
  obtain ⟨c₁, hc₁, hpack⟩ := exists_sparse_sign_packing
  obtain ⟨c₂, hc₂, htent⟩ := tent_opt_lower_of_packing
  refine ⟨c₂ * min c₁ 1, 1 / 16, by positivity, by norm_num, fun d R hd hR ↦ ?_⟩
  obtain ⟨U, hU2, hU_mem, hU_sep, hU_log⟩ := hpack d d hd hd le_rfl
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  classical
  let scale : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (R / √(d : ℝ)) • u
  let W : Finset (EuclideanSpace ℝ (Fin d)) := U.image scale
  have hscale_pos : 0 < R / √(d : ℝ) := div_pos hR hsqrt_pos
  have hW_card : W.card = U.card :=
    Finset.card_image_of_injective _ fun _ _ huv ↦ (smul_right_inj hscale_pos.ne').mp huv
  have hW_norm : ∀ w ∈ W, ‖w‖ = R := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hu_norm : ‖u‖ = √(d : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg u), (hU_mem u hu).2]
    rw [norm_smul, Real.norm_of_nonneg hscale_pos.le, hu_norm,
      div_mul_cancel₀ R hsqrt_pos.ne']
  have hW_sub : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ l2Ball d R := fun w hw ↦
    mem_l2Ball_iff.mpr (hW_norm w hw).le
  have hW_sep : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → R ≤ ‖w - w'‖ := fun w hw w' hw' hne ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hw'
    have hinner : inner ℝ (scale u) (scale u') ≤ R ^ 2 / 2 := by
      have hu_inner := hU_sep u hu u' hu' fun h ↦ hne (congrArg scale h)
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsq : (R / √(d : ℝ)) * ((R / √(d : ℝ)) * inner ℝ u u') =
          (R ^ 2 / (d : ℝ)) * inner ℝ u u' := by
        have hsqrt2 : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        rw [← mul_assoc, div_mul_div_comm, hsqrt2]; ring
      rw [hsq]
      calc (R ^ 2 / (d : ℝ)) * inner ℝ u u'
          ≤ (R ^ 2 / (d : ℝ)) * ((d : ℝ) / 2) := by gcongr
        _ = R ^ 2 / 2 := by field_simp [hd_pos.ne']
    have hsq_ge : R ^ 2 ≤ ‖scale u - scale u'‖ ^ 2 := by
      rw [norm_sub_sq_real, hW_norm _ hw, hW_norm _ hw']; linarith
    exact (Real.le_sqrt_of_sq_le hsq_ge).trans_eq (Real.sqrt_sq (norm_nonneg _))
  obtain ⟨Z, _, _, f, 𝔇, hf_meas, hprob, hlip, hf0, hopt⟩ :=
    htent hR Subset.rfl hR hW_sub (hW_card ▸ hU2) hW_norm hW_sep
  refine ⟨Z, inferInstance, inferInstance, f, 𝔇, hf_meas, hprob, hlip, hf0, ?_⟩
  intro ε δ hε hεR hδ0 hδ1
  have hW_log : c₁ * (d : ℝ) ≤ Real.log W.card := by
    rw [hW_card]
    have hexp : Real.log (Real.exp 1 * (d : ℝ) / (d : ℝ)) = 1 := by
      rw [mul_div_cancel_right₀ _ hd_pos.ne', Real.log_exp]
    simpa [hexp, mul_one] using hU_log
  have hlogd_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hmin_le : min c₁ 1 * ((d : ℝ) + Real.log (1 / δ)) ≤
      Real.log W.card + Real.log (1 / δ) := by
    have h1 : min c₁ 1 * (d : ℝ) ≤ Real.log W.card :=
      (mul_le_mul_of_nonneg_right (min_le_left c₁ 1) hd_pos.le).trans hW_log
    have h2 : min c₁ 1 * Real.log (1 / δ) ≤ Real.log (1 / δ) :=
      mul_le_of_le_one_left hlogd_nn (min_le_right c₁ 1)
    linarith
  have hscaled : c₂ * min c₁ 1 * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)) ≤
      c₂ * (R ^ 2 / ε ^ 2) * (Real.log W.card + Real.log (1 / δ)) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_le (by positivity : 0 ≤ c₂ * (R ^ 2 / ε ^ 2))
    linarith [hmul]
  exact (ENNReal.ofReal_le_ofReal hscaled).trans (hopt hε (by linarith) hδ0 hδ1)

/-- **Theorem 4.1**: Combined tight anchored
uniform convergence upper bound and proper-algorithm lower bound for $1$-Lipschitz nonconvex
stochastic optimization over $B_R^{(2)}$. -/
theorem thm_l2_continuous_nonconvex :
    (∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) {R : ℝ}, 0 < R → ∀ {Z : Type*} [MeasurableSpace Z]
        {f : EuclideanSpace ℝ (Fin d) → Z → ℝ},
        (∀ x ∈ l2Ball d R, Measurable (f x)) →
        (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) →
        ∀ (𝔇 : Set (Measure Z)), (∀ D ∈ 𝔇, IsProbabilityMeasure D) →
        ∀ {ε δ : ℝ}, 0 < ε → 0 < δ → δ < 1 →
          anchoredUCSampleComplexity (l2Ball d R) f ε δ 𝔇 ≤
            Nat.ceil (C * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ)))) ∧
    (∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
      ∀ (d : ℕ) {R : ℝ}, 1 ≤ d → 0 < R →
        ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : Fintype Z)
          (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (𝔇 : Set (Measure Z)),
          (∀ x, Measurable (f x)) ∧
          (∀ D ∈ 𝔇, IsProbabilityMeasure D) ∧
          (∀ z : Z, LipschitzOnWith 1 (fun x ↦ f x z) (l2Ball d R)) ∧
          (∀ z : Z, f 0 z = 0) ∧
          ∀ {ε δ : ℝ}, 0 < ε → ε ≤ c₀ * R → 0 < δ → δ ≤ 1 / 4 →
            ENNReal.ofReal (c * (R ^ 2 / ε ^ 2) * ((d : ℝ) + Real.log (1 / δ))) ≤
              (optSampleComplexity (l2Ball d R) f ε δ 𝔇 : ℝ≥0∞)) :=
  ⟨l2_continuous_anchoredUC_upper, l2_continuous_opt_lower⟩

end L2Continuous

end Papers.arxiv_2605_07239
