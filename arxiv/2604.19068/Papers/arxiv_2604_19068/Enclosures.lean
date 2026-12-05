module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_19068.LogNormTube

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic

/-!
# Taylor Tube Enclosures, Direct Method Combination, and Admissible Scaffolds

Formalization of Sections 3 and 4 of *Taylor Tube Method for Validated IVP*:

1. **Taylor Tube Enclosures** (`taylorTubeRadius`, `taylorTubeFullSet`,
   `taylorTube_endEnclosure`, `taylorTube_fullEnclosure`, `\label{thm:taylorTube}`):
   for an admissible triple `(E₀, h, F₁)` with `E₀ = Metric.closedBall q₀ r₀`, step size
   `0 < hbar ≤ min h (hTaylor p h Mbar μbar δ)`, logarithmic-norm bound `μbar` on `F₁`, and
   derivative bound `Mbar ≥ ‖f^{[p+1]}(F₁)‖`:
   * (a) `Metric.closedBall (taylorCurve f p q₀ hbar h) (r₀ * Real.exp (μbar * h) + δ)` is an
     end-enclosure of `(E₀, h)`;
   * (b) `taylorCurve f p q₀ hbar '' Set.Icc 0 h + IntervalBox.centered 0 r` with
     `r = δ + max r₀ (r₀ * Real.exp (μbar * h))` is a full-enclosure of `(E₀, h)`.
2. **Direct Method and Combined Enclosures** (`directPoint`, `directPointError`,
   `directRangeError`, `directEnclosure`, `directFullEnclosure`, `\label{eq:direct}`,
   `combinedEndEnclosure`, `combinedFullEnclosure`, `\label{eq:E1h1}`):
   Nedialkov–Jackson–Corliss Taylor-series enclosure formula with Jacobian range term, soundness
   inclusions (`endSet_subset_directEnclosure`, `imageSet_subset_directFullEnclosure`), and
   hybrid intersection enclosure `E₁(h)` combining the Direct Method with the Taylor Tube.
3. **A Priori Step-Image Inclusion Check** (`imageSet_subset_of_taylorApriori`,
   `\label{eq:image1}`): topological connectedness bootstrap proving `imageSet f {qᵢ} hbar ⊆ F₁`
   from the single-step Taylor box enclosure `T^p_{qᵢ}([0, hbar]) + [-r, r]^n ⊆ F₁`.
4. **Scaffold Data Structure and Stage Refinement** (`IsAdmissibleTriple`, `IsAdmissibleQuad`,
   `ScaffoldStage`, `AdmissibleScaffold`, `\label{seqAB}`, `\label{refineStage}`): multi-stage
   enclosure scaffolds, terminal end-enclosure composition, union full-enclosure, stage
   extension (`extend`), stage refinement (`refineStage`), and initial-box subdivision
   inheritance (`restrictInit`).

## Main declarations

* `Papers.«arxiv-2604.19068».taylorTubeRadius`, `Papers.«arxiv-2604.19068».taylorTubeFullSet`,
  `Papers.«arxiv-2604.19068».taylorTube_endEnclosure`,
  `Papers.«arxiv-2604.19068».taylorTube_fullEnclosure`.
* `Papers.«arxiv-2604.19068».directPoint`, `Papers.«arxiv-2604.19068».directPointError`,
  `Papers.«arxiv-2604.19068».directRangeError`, `Papers.«arxiv-2604.19068».directEnclosure`,
  `Papers.«arxiv-2604.19068».directFullEnclosure`,
  `Papers.«arxiv-2604.19068».endSet_subset_directEnclosure`,
  `Papers.«arxiv-2604.19068».imageSet_subset_directFullEnclosure`.
* `Papers.«arxiv-2604.19068».combinedEndEnclosure`,
  `Papers.«arxiv-2604.19068».combinedFullEnclosure`,
  `Papers.«arxiv-2604.19068».combinedEndEnclosure_isEndEnclosure`,
  `Papers.«arxiv-2604.19068».combinedFullEnclosure_isFullEnclosure`.
* `Papers.«arxiv-2604.19068».imageSet_subset_of_taylorApriori`.
* `Papers.«arxiv-2604.19068».IsAdmissibleTriple`, `Papers.«arxiv-2604.19068».IsAdmissibleQuad`,
  `Papers.«arxiv-2604.19068».ScaffoldStage`, `Papers.«arxiv-2604.19068».AdmissibleScaffold`.

## Source correspondence

* `inc/3-overview.tex` (`Section 3: Overview of the End-Cover
  Algorithm`, `\label{seqAB}`, `\label{refineStage}`) -> `IsAdmissibleTriple`, `IsAdmissibleQuad`,
  `ScaffoldStage`, `AdmissibleScaffold`.
* `inc/4-algo.tex` (`Section 4: Refining End- and Full-Enclosures
  with Taylor Tubes`, `\label{eq:direct}`, `\label{thm:taylorTube}`, `\label{eq:E1h1}`,
  `\label{eq:image1}`) -> `directEnclosure`, `taylorTube_endEnclosure`,
  `taylorTube_fullEnclosure`, `combinedEndEnclosure`, `imageSet_subset_of_taylorApriori`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

/-! ### 1. Taylor Tube Enclosures (`\label{thm:taylorTube}`) -/

section TaylorTubeTheorem

/-- Full-enclosure box half-width `r = δ + max r₀ (r₀ * exp(μbar * h))` from Theorem 1(b)
(`\label{thm:taylorTube}`). -/
def taylorTubeRadius (r₀ μbar h δ : ℝ) : ℝ :=
  δ + max r₀ (r₀ * Real.exp (μbar * h))

/-- Defining formula for `taylorTubeRadius`. -/
theorem taylorTubeRadius_def (r₀ μbar h δ : ℝ) :
    taylorTubeRadius r₀ μbar h δ = δ + max r₀ (r₀ * Real.exp (μbar * h)) := rfl

/-- Nonnegativity of `taylorTubeRadius` when `0 ≤ r₀` and `0 ≤ δ`. -/
theorem taylorTubeRadius_nonneg {r₀ μbar h δ : ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) :
    0 ≤ taylorTubeRadius r₀ μbar h δ := by
  unfold taylorTubeRadius
  have : 0 ≤ max r₀ (r₀ * Real.exp (μbar * h)) := le_max_of_le_left hr₀
  linarith

/-- Pointwise upper bound `r₀ * exp(μbar * t) + δ ≤ taylorTubeRadius r₀ μbar h δ` for all
`t ∈ [0, h]` when `0 ≤ r₀`. -/
theorem mul_exp_add_le_taylorTubeRadius {r₀ μbar h δ t : ℝ}
    (hr₀ : 0 ≤ r₀) (ht : t ∈ Set.Icc 0 h) :
    r₀ * Real.exp (μbar * t) + δ ≤ taylorTubeRadius r₀ μbar h δ := by
  unfold taylorTubeRadius
  have hexp_le : r₀ * Real.exp (μbar * t) ≤ max r₀ (r₀ * Real.exp (μbar * h)) := by
    rcases le_total μbar 0 with hμ | hμ
    · have h1 : Real.exp (μbar * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hμ ht.1)
      exact le_max_of_le_left (by nlinarith)
    · have h1 : Real.exp (μbar * t) ≤ Real.exp (μbar * h) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hμ)
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left h1 hr₀)
  linarith

/-- Exact supremum characterization `sSup {r₀ * exp(μbar * t) + δ | t ∈ [0, h]} =
taylorTubeRadius r₀ μbar h δ` for `0 ≤ r₀` and `0 ≤ h` (`\label{thm:taylorTube}`(b)). -/
theorem taylorTubeRadius_eq_sSup {r₀ μbar h δ : ℝ} (hr₀ : 0 ≤ r₀) (hh : 0 ≤ h) :
    sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) =
      taylorTubeRadius r₀ μbar h δ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨r₀ * Real.exp (μbar * 0) + δ, 0, ⟨le_rfl, hh⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mul_exp_add_le_taylorTubeRadius hr₀ ht
  · have hbdd : BddAbove ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) :=
      ⟨taylorTubeRadius r₀ μbar h δ, by
        rintro _ ⟨t, ht, rfl⟩
        exact mul_exp_add_le_taylorTubeRadius hr₀ ht⟩
    have h0 : r₀ + δ ≤ sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) := by
      have hm : r₀ * Real.exp (μbar * 0) + δ ≤
          sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) :=
        le_csSup hbdd ⟨0, ⟨le_rfl, hh⟩, rfl⟩
      simpa using hm
    have hh_le : r₀ * Real.exp (μbar * h) + δ ≤
        sSup ((fun t ↦ r₀ * Real.exp (μbar * t) + δ) '' Set.Icc 0 h) :=
      le_csSup hbdd ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    unfold taylorTubeRadius
    rcases le_total r₀ (r₀ * Real.exp (μbar * h)) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith

/-- Full-enclosure Minkowski-sum set `T^p_{q₀, hbar}([0, h]) + [-r, r]^n` from Theorem 1(b)
(`\label{thm:taylorTube}`). -/
def taylorTubeFullSet {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : ℕ) (q₀ : EuclideanSpace ℝ (Fin n)) (hbar h r₀ μbar δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (taylorCurve f p q₀ hbar '' Set.Icc 0 h) +
    ((IntervalBox.centered 0 (taylorTubeRadius r₀ μbar h δ) : IntervalBox n) :
      Set (EuclideanSpace ℝ (Fin n)))

/-- Trajectory-to-Taylor-curve error bound `‖x t - taylorCurve f p q₀ hbar t‖ ≤
r₀ * exp(μbar * t) + δ` for any IVP solution `x` starting in `Metric.closedBall q₀ r₀`. -/
theorem norm_sub_taylorCurve_le_of_mem_closedBall {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hF₁c : Convex ℝ F₁)
    (hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall q₀ r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ F₁)
    (hx : IsIVPSolution f (Metric.closedBall q₀ r₀) h x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    ‖x t - taylorCurve f p q₀ hbar t‖ ≤ r₀ * Real.exp (μbar * t) + δ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hp)
  have hq₀_mem : q₀ ∈ Metric.closedBall q₀ r₀ := Metric.mem_closedBall_self hr₀
  let x₀ := ivpSol hwp hq₀_mem
  have hx₀_sol : IsIVPSolution f {q₀} h x₀ :=
    ⟨ivpSol_zero hwp hq₀_mem, (ivpSol_isIVPSolution hwp hq₀_mem).2⟩
  have hF₁_q₀ : IsFullEnclosure f {q₀} h F₁ :=
    hF₁.mono_init (Set.singleton_subset_iff.mpr hq₀_mem)
  have hxF₁ : ∀ s ∈ Set.Icc 0 h, x s ∈ F₁ := fun s hs ↦ hF₁.mem_of_isIVPSolution hx hs
  have hx₀F₁ : ∀ s ∈ Set.Icc 0 h, x₀ s ∈ F₁ := fun s hs ↦ hF₁_q₀.mem_of_isIVPSolution hx₀_sol hs
  have hsep : ‖x t - x₀ t‖ ≤ r₀ * Real.exp (μbar * t) :=
    norm_sub_le_r_mul_exp_of_mem_closedBall hf1 hF₁c hx hx₀_sol hxF₁ hx₀F₁ hμ ht
  have htube : InTubeRegion x₀ h δ (taylorCurve f p q₀ hbar) :=
    taylorCurve_inTubeRegion hp hh hhbar hδ hf hF₁c hx₀_sol hF₁_q₀ hμ hM hhbar_le himg
  have hct : ‖taylorCurve f p q₀ hbar t - x₀ t‖ ≤ δ := (inTubeRegion_iff _ _ _ _).mp htube t ht
  calc ‖x t - taylorCurve f p q₀ hbar t‖
      ≤ ‖x t - x₀ t‖ + ‖x₀ t - taylorCurve f p q₀ hbar t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖x t - x₀ t‖ + ‖taylorCurve f p q₀ hbar t - x₀ t‖ := by
        rw [norm_sub_rev (x₀ t) (taylorCurve f p q₀ hbar t)]
    _ ≤ r₀ * Real.exp (μbar * t) + δ := add_le_add hsep hct

/-- **Theorem 1(a) (`\label{thm:taylorTube}`)**: under the Taylor Tube hypotheses on an
admissible triple `(Metric.closedBall q₀ r₀, h, F₁)`, the Euclidean ball
`Metric.closedBall (taylorCurve f p q₀ hbar h) (r₀ * Real.exp (μbar * h) + δ)` is an
end-enclosure of `endSet f (Metric.closedBall q₀ r₀) h`. -/
theorem taylorTube_endEnclosure {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hF₁c : Convex ℝ F₁)
    (hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall q₀ r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ F₁) :
    IsEndEnclosure f (Metric.closedBall q₀ r₀) h
      (Metric.closedBall (taylorCurve f p q₀ hbar h) (r₀ * Real.exp (μbar * h) + δ)) := by
  rintro z ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_taylorCurve_le_of_mem_closedBall hp hr₀ hh hhbar hδ hf hF₁c hwp hF₁
    hμ hM hhbar_le himg hx ⟨hh.le, le_rfl⟩

/-- **Theorem 1(b) (`\label{thm:taylorTube}`)**: under the Taylor Tube hypotheses on an
admissible triple `(Metric.closedBall q₀ r₀, h, F₁)`, the Minkowski sum
`taylorCurve f p q₀ hbar '' Set.Icc 0 h + IntervalBox.centered 0 r` with
`r = δ + max r₀ (r₀ * Real.exp (μbar * h))` is a full-enclosure of
`imageSet f (Metric.closedBall q₀ r₀) h`. -/
theorem taylorTube_fullEnclosure {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q₀ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf : ContDiff ℝ (p : ℕ∞ω) f) (hF₁c : Convex ℝ F₁)
    (hwp : IsIVPWellPosed f (Metric.closedBall q₀ r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall q₀ r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p q₀ hbar i} hbar ∧
        imageSet f {taylorSeq f p q₀ hbar i} hbar ⊆ F₁) :
    IsFullEnclosure f (Metric.closedBall q₀ r₀) h
      (taylorTubeFullSet f p q₀ hbar h r₀ μbar δ) := by
  rintro z ⟨x, hx, t, ht, rfl⟩
  have hnorm : ‖x t - taylorCurve f p q₀ hbar t‖ ≤ taylorTubeRadius r₀ μbar h δ :=
    (norm_sub_taylorCurve_le_of_mem_closedBall hp hr₀ hh hhbar hδ hf hF₁c hwp hF₁
      hμ hM hhbar_le himg hx ht).trans (mul_exp_add_le_taylorTubeRadius hr₀ ht)
  have hdiff_mem : x t - taylorCurve f p q₀ hbar t ∈
      ((IntervalBox.centered 0 (taylorTubeRadius r₀ μbar h δ) : IntervalBox n) :
        Set (EuclideanSpace ℝ (Fin n))) := by
    apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
      (taylorTubeRadius r₀ μbar h δ)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  refine ⟨taylorCurve f p q₀ hbar t, ⟨t, ht, rfl⟩,
    x t - taylorCurve f p q₀ hbar t, hdiff_mem, ?_⟩
  abel_nf

end TaylorTubeTheorem

/-! ### 2. Direct Method (`\label{eq:direct}`) and Combined Enclosures (`\label{eq:E1h1}`) -/

section DirectAndCombined

/-- Point term `∑_{i=0}^{k-1} h^i f^{[i]}(m(E₀)) = T^{k-1}_{m(E₀)}(h)` of the Direct Method
(`\label{eq:direct}`). -/
def directPoint {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ) : EuclideanSpace ℝ (Fin n) :=
  taylorPoly f (k - 1) E₀.mid h

/-- Point error set `h^k f^{[k]}(F₁)` of the Direct Method (`\label{eq:direct}`). -/
def directPointError {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ y ∈ F₁, v = h ^ k • normalizedTaylorCoeff f k y}

/-- Jacobian range-enclosure set `(∫_0^1 D(T^{k-1}_{·}(h))(m(E₀) + u (x₀ - m(E₀))) du) (x₀ - m(E₀))`
for `x₀ ∈ E₀` (`\label{eq:direct}`). -/
def directRangeError {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ x₀ ∈ (E₀ : Set (EuclideanSpace ℝ (Fin n))),
    v = (∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (E₀.mid + u • (x₀ - E₀.mid)))
      (x₀ - E₀.mid)}

/-- Direct Method end-enclosure `Direct(E₀, h, F₁)` (`\label{eq:direct}`). -/
def directEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {directPoint f k E₀ h} + closedConvexHull ℝ (directPointError f k F₁ h) +
    directRangeError f k E₀ h

/-- Direct Method full-enclosure `Direct(E₀, [0, h], F₁)` (`\label{eq:direct}`). -/
def directFullEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n))) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ s ∈ Set.Icc 0 h, directEnclosure f k E₀ F₁ s

private lemma contDiff_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {m : ℕ} (hf : ContDiff ℝ (m : ℕ∞ω) f) (h : ℝ) :
    ContDiff ℝ 1 (fun y ↦ taylorPoly f m y h) := by
  have hfun : (fun y ↦ taylorPoly f m y h) =
      fun y ↦
        ∑ i ∈ Finset.range (m + 1), (h ^ i / (i.factorial : ℝ)) • ODE.autonomousJet f i y := by
    ext y
    rfl
  rw [hfun]
  have hsub : ∀ i ∈ Finset.range (m + 1),
      ContDiff ℝ 1 (fun y ↦ (h ^ i / (i.factorial : ℝ)) • ODE.autonomousJet f i y) := by
    intro i hi
    have him : (i : ℕ∞ω) ≤ (m : ℕ∞ω) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hr : (1 : ℕ∞ω) + (i : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 := by
      rw [add_comm]
      exact add_le_add_left him 1
    have hj : ContDiff ℝ 1 (ODE.autonomousJet f i) := ODE.contDiff_autonomousJet hf hr
    exact hj.const_smul _
  revert hsub
  induction (Finset.range (m + 1)) using Finset.induction_on with
  | empty =>
    intro _
    simpa using contDiff_const
  | insert a s ha ih =>
    intro hsub
    simp only [Finset.sum_insert ha]
    exact (hsub a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))

private lemma directRangeError_integral_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {k : ℕ} (hf : ContDiff ℝ (k : ℕ∞ω) f)
    (x₀ q : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    (∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (q + u • (x₀ - q))) (x₀ - q) =
      taylorPoly f (k - 1) x₀ h - taylorPoly f (k - 1) q h := by
  have hkm : ((k - 1 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast Nat.sub_le k 1
  have hpoly_c1 : ContDiff ℝ 1 (fun y ↦ taylorPoly f (k - 1) y h) :=
    contDiff_taylorPoly (hf.of_le hkm) h
  have hf_diff : Differentiable ℝ (fun y ↦ taylorPoly f (k - 1) y h) :=
    hpoly_c1.differentiable one_ne_zero
  have hf_cont : Continuous (fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h)) :=
    hpoly_c1.continuous_fderiv one_ne_zero
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ q + u • (x₀ - q)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (x₀ - q) u := fun u ↦ by
    dsimp [γ]
    simpa using ((hasDerivAt_id u).smul_const (x₀ - q)).const_add q
  have hint_deriv : IntervalIntegrable
      (fun u : ℝ ↦ fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q)) volume 0 1 :=
    ((hf_cont.comp hγ_cont).clm_apply continuous_const).intervalIntegrable 0 1
  have hint_op : IntervalIntegrable
      (fun u : ℝ ↦ fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u)) volume 0 1 :=
    (hf_cont.comp hγ_cont).intervalIntegrable 0 1
  have hftc : ∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q) =
      taylorPoly f (k - 1) (γ 1) h - taylorPoly f (k - 1) (γ 0) h :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hf_diff (γ u)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)) hint_deriv
  have happ : (∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u)) (x₀ - q) =
      ∫ u in (0 : ℝ)..1,
        fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (x₀ - q)).intervalIntegral_comp_comm
      hint_op).symm
  calc (∫ u in (0 : ℝ)..1,
        fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (q + u • (x₀ - q))) (x₀ - q)
      = (∫ u in (0 : ℝ)..1,
          fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u)) (x₀ - q) := rfl
    _ = ∫ u in (0 : ℝ)..1,
          fderiv ℝ (fun y ↦ taylorPoly f (k - 1) y h) (γ u) (x₀ - q) := happ
    _ = taylorPoly f (k - 1) (γ 1) h - taylorPoly f (k - 1) (γ 0) h := hftc
    _ = taylorPoly f (k - 1) x₀ h - taylorPoly f (k - 1) q h := by simp [γ]

/-- Soundness of the Direct Method end-enclosure (`\label{eq:direct}`): for `k ≥ 1`, `0 ≤ h`,
`f ∈ C^k`, and any full-enclosure `F₁` of `(E₀, h)`, `Direct(E₀, h, F₁)` is an end-enclosure
for `(E₀, h)`. -/
theorem endSet_subset_directEnclosure {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (hk : 1 ≤ k) (hh : 0 ≤ h) (hf : ContDiff ℝ (k : ℕ∞ω) f)
    (hF₁ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directEnclosure f k E₀ F₁ h) := by
  rintro z ⟨x, hx, rfl⟩
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hfp : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) f :=
    hf.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hrem := sub_autonomousTaylorStep_mem_of_isIVPSolution (p := k - 1) hx hfp le_rfl hh
    (by linarith) (convex_closedConvexHull (𝕜 := ℝ)) isClosed_closedConvexHull
    subset_closedConvexHull
  rw [zero_add, hk_eq] at hrem
  rcases hrem with ⟨w, hw, hweq⟩
  have hrem_sub : x h - taylorPoly f (k - 1) (x 0) h ∈
      closedConvexHull ℝ (directPointError f k F₁ h) := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (h ^ k / (k.factorial : ℝ)) • ContinuousLinearMap.id ℝ _
    have hL_img : L '' (ODE.autonomousJet f k '' (x '' Set.Icc 0 h)) ⊆
        directPointError f k F₁ h := by
      rintro _ ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x s, hF₁.mem_of_isIVPSolution hx hs, ?_⟩
      simp only [L, smul_apply, ContinuousLinearMap.id_apply,
        normalizedTaylorCoeff_def, smul_smul, div_eq_mul_inv]
    have hL_conv : L '' convexHull ℝ (ODE.autonomousJet f k '' (x '' Set.Icc 0 h)) ⊆
        convexHull ℝ (directPointError f k F₁ h) := by
      rw [IsLinearMap.image_convexHull
        (⟨fun u v ↦ map_add L u v, fun c u ↦ map_smul L c u⟩ : IsLinearMap ℝ L)]
      exact convexHull_mono hL_img
    rw [closedConvexHull_eq_closure_convexHull] at hw ⊢
    have hLw : L w ∈ closure (convexHull ℝ (directPointError f k F₁ h)) :=
      closure_mono hL_conv (image_closure_subset_closure_image L.continuous ⟨w, hw, rfl⟩)
    simpa [L, taylorPoly_def, hweq] using hLw
  have hrng : taylorPoly f (k - 1) (x 0) h - directPoint f k E₀ h ∈
      directRangeError f k E₀ h := by
    refine ⟨x 0, hx.1, ?_⟩
    exact (directRangeError_integral_eq hf (x 0) E₀.mid h).symm
  refine ⟨directPoint f k E₀ h + (x h - taylorPoly f (k - 1) (x 0) h),
    ⟨directPoint f k E₀ h, Set.mem_singleton _,
      x h - taylorPoly f (k - 1) (x 0) h, hrem_sub, rfl⟩,
    taylorPoly f (k - 1) (x 0) h - directPoint f k E₀ h, hrng, ?_⟩
  abel_nf

/-- Soundness of the Direct Method full-enclosure (`\label{eq:direct}`): for `k ≥ 1`,
`f ∈ C^k`, and any admissible pair `(E₀, h, F₁)`, `Direct(E₀, [0, h], F₁)` is a full-enclosure
for `(E₀, h)`. -/
theorem imageSet_subset_directFullEnclosure {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))} {h : ℝ}
    (hk : 1 ≤ k) (hf : ContDiff ℝ (k : ℕ∞ω) f)
    (hwp : IsIVPWellPosed f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h)
    (hF₁ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁) :
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directFullEnclosure f k E₀ F₁ h) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hk)
  rintro z ⟨x, hx, s, hs, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
  exact endSet_subset_directEnclosure hk hs.1 hf
    (hF₁.mono_time hwp hf1.locallyLipschitz hs.2)
    ⟨x, hx.restrict_Icc hs.2, rfl⟩

/-- Combined end-enclosure `E₁(h)` (`\label{eq:E1h1}`), intersecting `Direct(E₀, h, F₁)` with the
Taylor Tube ball `Ball_{T^p_{q₀, hbar}(h)}(r₀ e^{μbar h} + δ)` when `p ≠ k - 1`, and with the
sum of `T^p_{m(E₀), hbar}(h)` (which equals `T^{k-1}_{m(E₀)}(h)` when `h ≤ hbar`) and the `δ`-
and `r₀ e^{μbar h}`-boxes when `p = k - 1`. -/
def combinedEndEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k p : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  if p ≠ k - 1 then
    directEnclosure f k E₀ F₁ h ∩
      Metric.closedBall (taylorCurve f p E₀.mid hbar h) (r₀ * Real.exp (μbar * h) + δ)
  else
    directEnclosure f k E₀ F₁ h ∩
      ({taylorCurve f p E₀.mid hbar h} +
        ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))))

/-- When `p = k - 1` and `0 ≤ h < hbar`, `taylorCurve f p E₀.mid hbar h = directPoint f k E₀ h`,
so the second term in `combinedEndEnclosure` reduces to `{directPoint f k E₀ h} + Box(δ) +
Box(r₀ e^{μbar h})`. -/
theorem taylorCurve_eq_directPoint_of_lt {n k p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) {h hbar : ℝ} (hp : p = k - 1) (hh : 0 ≤ h) (hlt : h < hbar) :
    taylorCurve f p E₀.mid hbar h = directPoint f k E₀ h := by
  have hfloor : Nat.floor (h / hbar) = 0 :=
    Nat.floor_eq_zero.mpr ((div_lt_one (lt_of_le_of_lt hh hlt)).mpr hlt)
  simp [taylorCurve_def, directPoint, hp, hfloor]

/-- Combined full-enclosure `E₁([0, h]) ∩ F₁` (`inc/4-algo.tex`). -/
def combinedFullEnclosure {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k p : ℕ) (E₀ : IntervalBox n) (F₁ : Set (EuclideanSpace ℝ (Fin n)))
    (h hbar r₀ μbar δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (⋃ s ∈ Set.Icc 0 h, combinedEndEnclosure f k p E₀ F₁ s hbar r₀ μbar δ) ∩ F₁

/-- Soundness of the combined end-enclosure `E₁(h)` (`\label{eq:E1h1}`) in both branches
(`p ≠ k - 1` and `p = k - 1`). -/
theorem combinedEndEnclosure_isEndEnclosure {n k p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf_k : ContDiff ℝ (k : ℕ∞ω) f) (hf_p : ContDiff ℝ (p : ℕ∞ω) f)
    (hF₁c : Convex ℝ F₁)
    (hE₀_ball : (E₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall E₀.mid r₀)
    (hwp : IsIVPWellPosed f (Metric.closedBall E₀.mid r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall E₀.mid r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p E₀.mid hbar i} hbar ∧
        imageSet f {taylorSeq f p E₀.mid hbar i} hbar ⊆ F₁) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (combinedEndEnclosure f k p E₀ F₁ h hbar r₀ μbar δ) := by
  have hF₁_E₀ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁ :=
    hF₁.mono_init hE₀_ball
  have hdir : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (directEnclosure f k E₀ F₁ h) :=
    endSet_subset_directEnclosure hk hh.le hf_k hF₁_E₀
  have htube : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (Metric.closedBall (taylorCurve f p E₀.mid hbar h) (r₀ * Real.exp (μbar * h) + δ)) :=
    (taylorTube_endEnclosure hp hr₀ hh hhbar hδ hf_p hF₁c hwp hF₁ hμ hM hhbar_le himg).mono_init
      hE₀_ball
  unfold combinedEndEnclosure
  split_ifs with hne
  · rintro z hz
    exact ⟨hdir hz, htube hz⟩
  · rintro z ⟨x, hx, rfl⟩
    refine ⟨hdir ⟨x, hx, rfl⟩, ?_⟩
    have hf1 : ContDiff ℝ 1 f := hf_p.of_le (by exact_mod_cast hp)
    have hq₀_mem : E₀.mid ∈ Metric.closedBall E₀.mid r₀ := Metric.mem_closedBall_self hr₀
    let x₀ := ivpSol hwp hq₀_mem
    have hx₀_sol : IsIVPSolution f {E₀.mid} h x₀ :=
      ⟨ivpSol_zero hwp hq₀_mem, (ivpSol_isIVPSolution hwp hq₀_mem).2⟩
    have hF₁_q₀ : IsFullEnclosure f {E₀.mid} h F₁ :=
      hF₁.mono_init (Set.singleton_subset_iff.mpr hq₀_mem)
    have hx_ball : IsIVPSolution f (Metric.closedBall E₀.mid r₀) h x := hx.mono_init hE₀_ball
    have hxF₁ : ∀ s ∈ Set.Icc 0 h, x s ∈ F₁ := fun s hs ↦ hF₁.mem_of_isIVPSolution hx_ball hs
    have hx₀F₁ : ∀ s ∈ Set.Icc 0 h, x₀ s ∈ F₁ := fun s hs ↦ hF₁_q₀.mem_of_isIVPSolution hx₀_sol hs
    have hsep : ‖x h - x₀ h‖ ≤ r₀ * Real.exp (μbar * h) :=
      norm_sub_le_r_mul_exp_of_mem_closedBall hf1 hF₁c hx_ball hx₀_sol hxF₁ hx₀F₁ hμ
        ⟨hh.le, le_rfl⟩
    have htube_c : InTubeRegion x₀ h δ (taylorCurve f p E₀.mid hbar) :=
      taylorCurve_inTubeRegion hp hh hhbar hδ hf_p hF₁c hx₀_sol hF₁_q₀ hμ hM hhbar_le himg
    have hct : ‖x₀ h - taylorCurve f p E₀.mid hbar h‖ ≤ δ := by
      rw [norm_sub_rev]
      exact (inTubeRegion_iff _ _ _ _).mp htube_c h ⟨hh.le, le_rfl⟩
    have hbox_δ : x₀ h - taylorCurve f p E₀.mid hbar h ∈
        ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) := by
      apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) δ
      simpa [Metric.mem_closedBall, dist_eq_norm] using hct
    have hbox_r : x h - x₀ h ∈
        ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * h)) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))) := by
      apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
        (r₀ * Real.exp (μbar * h))
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsep
    refine ⟨taylorCurve f p E₀.mid hbar h + (x₀ h - taylorCurve f p E₀.mid hbar h),
      ⟨taylorCurve f p E₀.mid hbar h, Set.mem_singleton _,
        x₀ h - taylorCurve f p E₀.mid hbar h, hbox_δ, rfl⟩,
      x h - x₀ h, hbox_r, ?_⟩
    abel_nf

private lemma hTaylor_antitone_time {p : ℕ} {s h M μ δ : ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hsh : s ≤ h) (hδ : 0 < δ) (hM : 0 ≤ M) :
    hTaylor p h M μ δ ≤ hTaylor p s M μ δ := by
  have hh : 0 < h := lt_of_lt_of_le hs hsh
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hp_inv : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hz : ∀ t, hTaylor p t 0 μ δ = 0 := fun t ↦ by
      rw [hTaylor_def]
      split_ifs with h1 h2
      · simp [Real.zero_rpow hp_inv]
      · simp [Real.zero_rpow hp_inv]
      · have hneg : μ < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
        have hpos_neg : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hneg.le
        simp [Real.zero_rpow hp_inv, min_eq_left hpos_neg]
    rw [hz h, hz s]
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · rw [hTaylor_of_neg hμ_neg, hTaylor_of_neg hμ_neg]
    refine min_le_min ?_ le_rfl
    have hexp_s_neg : Real.exp (μ * s) - 1 < 0 :=
      sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hμ_neg hs))
    have hexp_le : Real.exp (μ * h) - 1 ≤ Real.exp (μ * s) - 1 := by
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsh hμ_neg.le)]
    have hden_s_neg : 2 * M * (Real.exp (μ * s) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hexp_s_neg
    have hden_h_neg : 2 * M * (Real.exp (μ * h) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (lt_of_le_of_lt hexp_le hexp_s_neg)
    have hq : μ * δ / (2 * M * (Real.exp (μ * h) - 1)) ≤
        μ * δ / (2 * M * (Real.exp (μ * s) - 1)) := by
      rw [div_le_iff_of_neg hden_h_neg, div_mul_eq_mul_div, div_le_iff_of_neg hden_s_neg]
      have hden_le : 2 * M * (Real.exp (μ * h) - 1) ≤ 2 * M * (Real.exp (μ * s) - 1) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      exact mul_le_mul_of_nonpos_left hden_le (mul_neg_of_neg_of_pos hμ_neg hδ).le
    exact Real.rpow_le_rpow
      (div_nonneg_of_nonpos (mul_neg_of_neg_of_pos hμ_neg hδ).le hden_h_neg.le) hq hp_nonneg
  · rw [hTaylor_of_zero, hTaylor_of_zero]
    refine Real.rpow_le_rpow (div_nonneg hδ.le (mul_pos hM_pos hh).le) ?_ hp_nonneg
    exact div_le_div_of_nonneg_left hδ.le (mul_pos hM_pos hs)
      (mul_le_mul_of_nonneg_left hsh hM_pos.le)
  · rw [hTaylor_of_pos hμ_pos, hTaylor_of_pos hμ_pos]
    have hexp_s_pos : 0 < Real.exp (μ * s) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hμ_pos hs))
    have hexp_h_pos : 0 < Real.exp (μ * h) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hμ_pos hh))
    have hexp_le : Real.exp (μ * s) - 1 ≤ Real.exp (μ * h) - 1 := by
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsh hμ_pos.le)]
    refine Real.rpow_le_rpow
      (div_nonneg (mul_pos hμ_pos hδ).le (mul_pos hM_pos hexp_h_pos).le) ?_ hp_nonneg
    exact div_le_div_of_nonneg_left (mul_pos hμ_pos hδ).le
      (mul_pos hM_pos hexp_s_pos) (mul_le_mul_of_nonneg_left hexp_le hM_pos.le)

/-- Soundness of the combined full-enclosure `E₁([0, h]) ∩ F₁` (`inc/4-algo.tex`). -/
theorem combinedFullEnclosure_isFullEnclosure {n k p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ : IntervalBox n} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ h hbar Mbar μbar δ : ℝ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hr₀ : 0 ≤ r₀) (hh : 0 < h) (hhbar : 0 < hbar) (hδ : 0 < δ)
    (hf_k : ContDiff ℝ (k : ℕ∞ω) f) (hf_p : ContDiff ℝ (p : ℕ∞ω) f)
    (hF₁c : Convex ℝ F₁)
    (hE₀_ball : (E₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall E₀.mid r₀)
    (hwp : IsIVPWellPosed f (Metric.closedBall E₀.mid r₀) h)
    (hF₁ : IsFullEnclosure f (Metric.closedBall E₀.mid r₀) h F₁)
    (hμ : IsLogNormBound f F₁ μbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hhbar_le : hbar ≤ hTaylor p h Mbar μbar δ)
    (himg : ∀ i ≤ Nat.floor (h / hbar),
      IsIVPWellPosed f {taylorSeq f p E₀.mid hbar i} hbar ∧
        imageSet f {taylorSeq f p E₀.mid hbar i} hbar ⊆ F₁) :
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h
      (combinedFullEnclosure f k p E₀ F₁ h hbar r₀ μbar δ) := by
  have hf1 : ContDiff ℝ 1 f := hf_p.of_le (by exact_mod_cast hp)
  have hF₁_E₀ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁ :=
    hF₁.mono_init hE₀_ball
  rintro z ⟨x, hx, s, hs, rfl⟩
  refine ⟨Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩, hF₁_E₀.mem_of_isIVPSolution hx hs⟩
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · have hF₁_0 : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) 0 F₁ := by
      rintro w ⟨y, hy, t, ht, rfl⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have hsol := (ivpSol_isIVPSolution hwp (hE₀_ball hy.1)).mono_init
        (Set.singleton_subset_iff.mpr (hE₀_ball hy.1))
      have hmem := hF₁.mem_of_isIVPSolution hsol ⟨le_rfl, hh.le⟩
      rwa [ivpSol_zero hwp (hE₀_ball hy.1)] at hmem
    have hdir0 : x 0 ∈ directEnclosure f k E₀ F₁ 0 :=
      endSet_subset_directEnclosure hk le_rfl hf_k hF₁_0 ⟨x, hx.restrict_Icc hs.2, rfl⟩
    have hcurve0 : taylorCurve f p E₀.mid hbar 0 = E₀.mid := by
      simpa using taylorCurve_nat_mul (f := f) (p := p) (q₀ := E₀.mid) hhbar 0
    have hnorm0 : ‖x 0 - taylorCurve f p E₀.mid hbar 0‖ ≤ r₀ := by
      rw [hcurve0, ← dist_eq_norm]
      exact Metric.mem_closedBall.mp (hE₀_ball hx.1)
    unfold combinedEndEnclosure
    split_ifs with hne
    · refine ⟨hdir0, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, mul_zero, Real.exp_zero, mul_one]
      linarith
    · refine ⟨hdir0, ?_⟩
      have h0_δ : (0 : EuclideanSpace ℝ (Fin n)) ∈
          ((IntervalBox.centered 0 δ : IntervalBox n) : Set (EuclideanSpace ℝ (Fin n))) :=
        IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) δ
          (Metric.mem_closedBall_self hδ.le)
      have hbox_r0 : x 0 - taylorCurve f p E₀.mid hbar 0 ∈
          ((IntervalBox.centered 0 (r₀ * Real.exp (μbar * 0)) : IntervalBox n) :
            Set (EuclideanSpace ℝ (Fin n))) := by
        rw [mul_zero, Real.exp_zero, mul_one]
        apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) r₀
        simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm0
      refine ⟨taylorCurve f p E₀.mid hbar 0 + 0,
        ⟨taylorCurve f p E₀.mid hbar 0, Set.mem_singleton _, 0, h0_δ, rfl⟩,
        x 0 - taylorCurve f p E₀.mid hbar 0, hbox_r0, ?_⟩
      abel_nf
  · have hfloor_le : Nat.floor (s / hbar) ≤ Nat.floor (h / hbar) :=
      Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hhbar.le)
    have hM_nonneg : 0 ≤ Mbar := by
      have hq₀_mem : E₀.mid ∈ Metric.closedBall E₀.mid r₀ := Metric.mem_closedBall_self hr₀
      have hq₀ : E₀.mid ∈ F₁ := by
        have hsol := (ivpSol_isIVPSolution hwp hq₀_mem).mono_init
          (Set.singleton_subset_iff.mpr hq₀_mem)
        have hm := hF₁.mem_of_isIVPSolution hsol ⟨le_rfl, hh.le⟩
        rwa [ivpSol_zero hwp hq₀_mem] at hm
      exact (norm_nonneg _).trans (hM E₀.mid hq₀)
    have hhbar_s : hbar ≤ hTaylor p s Mbar μbar δ :=
      hhbar_le.trans (hTaylor_antitone_time hp hs_pos hs.2 hδ hM_nonneg)
    exact combinedEndEnclosure_isEndEnclosure hk hp hr₀ hs_pos hhbar hδ hf_k hf_p hF₁c
      hE₀_ball (hwp.mono_time_of_contDiff hf1 hs_pos hs.2)
      (hF₁.mono_time hwp hf1.locallyLipschitz hs.2) hμ hM hhbar_s
      (fun i hi ↦ himg i (hi.trans hfloor_le))
      ⟨x, hx.restrict_Icc hs.2, rfl⟩

end DirectAndCombined

/-! ### 3. A Priori Step-Image Inclusion Check (`\label{eq:image1}`) -/

section AprioriCheck

private lemma continuous_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (p : ℕ) (q : E) : Continuous (taylorPoly f p q) := by
  have hfun : taylorPoly f p q =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (p + 1), t ^ i • normalizedTaylorCoeff f i q := by
    ext t
    exact taylorPoly_eq_sum_normalizedTaylorCoeff f p q t
  rw [hfun]
  induction (Finset.range (p + 1)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((continuous_pow a).smul continuous_const).add ih

/-- **A Priori Step-Image Check (`\label{eq:image1}`)**: if `F₁` is closed and convex,
`‖f^{[p+1]}(y)‖ ≤ Mbar` on `F₁` with `0 < Mbar`, and for every `s ∈ [0, hbar]` the single-step
Taylor box `{taylorPoly f p qᵢ s} + IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar)` is
contained in `F₁`, then `imageSet f {qᵢ} hbar ⊆ F₁`. -/
theorem imageSet_subset_of_taylorApriori {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {qᵢ : EuclideanSpace ℝ (Fin n)} {F₁ : Set (EuclideanSpace ℝ (Fin n))}
    {hbar Mbar : ℝ}
    (hhbar : 0 < hbar) (hM_pos : 0 < Mbar)
    (hf : ContDiff ℝ ((p + 1 : ℕ) : ℕ∞ω) f)
    (hF₁_closed : IsClosed F₁)
    (hwp : IsIVPWellPosed f {qᵢ} hbar)
    (hM : ∀ y ∈ F₁, ‖normalizedTaylorCoeff f (p + 1) y‖ ≤ Mbar)
    (hapriori : ∀ s ∈ Set.Icc 0 hbar,
      (({taylorPoly f p qᵢ s} : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n)))) ⊆ F₁) :
    imageSet f {qᵢ} hbar ⊆ F₁ := by
  have hjetM : ∀ y ∈ F₁, ‖ODE.autonomousJet f (p + 1) y‖ ≤ Mbar * ((p + 1).factorial : ℝ) := by
    intro y hy
    have h1 := hM y hy
    rw [norm_normalizedTaylorCoeff_eq, div_le_iff₀ (by positivity)] at h1
    exact h1
  have hqᵢ_F₁ : qᵢ ∈ F₁ := by
    have h0 : taylorPoly f p qᵢ 0 = qᵢ := by
      simp [taylorPoly_def, ODE.autonomousTaylorStep_zero_dt]
    have hbox0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
        ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n))) :=
      IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n)) _
        (Metric.mem_closedBall_self (by positivity))
    have hm : qᵢ + 0 ∈ (({taylorPoly f p qᵢ 0} : Set (EuclideanSpace ℝ (Fin n))) +
        ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
          Set (EuclideanSpace ℝ (Fin n)))) :=
      ⟨taylorPoly f p qᵢ 0, by simp [h0], 0, hbox0, by simp [h0]⟩
    simpa using hapriori 0 ⟨le_rfl, hhbar.le⟩ hm
  rintro z ⟨x, hx, t, ht, rfl⟩
  let S : Set ℝ := {s ∈ Set.Icc 0 hbar | ∀ u ∈ Set.Icc 0 s, x u ∈ F₁}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hhbar.le⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    have hx0 : x 0 = qᵢ := hx.1
    rw [hx0]
    exact hqᵢ_F₁⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    have hs_icc : s ∈ Set.Icc 0 hbar :=
      isClosed_Icc.closure_subset_iff.mpr (fun y (hy : y ∈ S) ↦ hy.1) hs
    refine ⟨hs_icc, fun u hu ↦ ?_⟩
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · rcases hu.1.eq_or_lt with rfl | hu_pos
      · have hx0 : x 0 = qᵢ := hx.1
        rw [hx0]
        exact hqᵢ_F₁
      · have hico_sub : Set.Ico 0 u ⊆ S := by
          intro v hv
          refine ⟨⟨hv.1, hv.2.le.trans hs_icc.2⟩, fun w hw ↦ ?_⟩
          have hw_lt : w < u := lt_of_le_of_lt hw.2 hv.2
          rw [mem_closure_iff_nhds] at hs
          obtain ⟨s', hs'_nhds, hs'_S⟩ := hs (Set.Ioi w) (Ioi_mem_nhds hw_lt)
          exact hs'_S.2 w ⟨hw.1, le_of_lt hs'_nhds⟩
        have hu_clos : u ∈ closure (Set.Ico 0 u) := by
          rw [closure_Ico hu_pos.ne]
          exact ⟨hu.1, le_rfl⟩
        have hx_cont_clos : ContinuousOn x (closure (Set.Ico 0 u)) := by
          rw [closure_Ico hu_pos.ne]
          exact hx.continuousOn.mono (Icc_subset_Icc_right hs_icc.2)
        have hx_clos : x u ∈ closure (x '' Set.Ico 0 u) :=
          hx_cont_clos.image_closure ⟨u, hu_clos, rfl⟩
        exact hF₁_closed.closure_subset_iff.mpr
          (Set.image_subset_iff.mpr fun v hv ↦ (hico_sub hv).2 v ⟨hv.1, le_rfl⟩) hx_clos
    · rw [mem_closure_iff_nhds] at hs
      obtain ⟨s', hs'_nhds, hs'_S⟩ := hs (Set.Ioi u) (Ioi_mem_nhds hu_lt)
      exact hs'_S.2 u ⟨hu.1, le_of_lt hs'_nhds⟩
  have hS_open : IsOpen ((Subtype.val : Set.Icc 0 hbar → ℝ) ⁻¹' S) := by
    rw [Metric.isOpen_iff]
    rintro ⟨s, hs⟩ hsS
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · refine ⟨1, zero_lt_one, fun ⟨u, hu⟩ _ ↦ ?_⟩
      exact ⟨hu, fun v hv ↦ hsS.2 v ⟨hv.1, hv.2.trans hu.2⟩⟩
    · have hx0 : x 0 = qᵢ := hx.1
      have hfp : ContDiff ℝ (p : ℕ∞ω) f := hf.of_le (by exact_mod_cast Nat.le_succ p)
      have hb := norm_sub_autonomousTaylorStep_le_of_isIVPSolution hx hfp le_rfl hs.1
        (by linarith [hs.2]) (fun u hu ↦ hjetM (x u) (hsS.2 u (by simpa using hu)))
      rw [hx0, zero_add] at hb
      have hfac_ne : (((p + 1).factorial : ℝ)) ≠ 0 := by positivity
      have hrem_s : ‖x s - taylorPoly f p qᵢ s‖ ≤ s ^ (p + 1) * Mbar := by
        calc ‖x s - taylorPoly f p qᵢ s‖
            ≤ Mbar * ((p + 1).factorial : ℝ) * s ^ (p + 1) / ((p + 1).factorial : ℝ) := hb
          _ = s ^ (p + 1) * Mbar := by field_simp [hfac_ne]
      have hpow_lt : s ^ (p + 1) * Mbar < hbar ^ (p + 1) * Mbar :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs_lt hs.1 (Nat.succ_ne_zero p)) hM_pos
      have hlt_s : ‖x s - taylorPoly f p qᵢ s‖ < hbar ^ (p + 1) * Mbar :=
        lt_of_le_of_lt hrem_s hpow_lt
      let d : ℝ → ℝ := fun u ↦ ‖x u - taylorPoly f p qᵢ u‖
      have hd_cont : ContinuousOn d (Set.Icc 0 hbar) :=
        (hx.continuousOn.sub (continuous_taylorPoly f p qᵢ).continuousOn).norm
      have hd_tendsto : ContinuousWithinAt d (Set.Icc 0 hbar) s := hd_cont s hs
      have hev := hd_tendsto.eventually (Iio_mem_nhds hlt_s)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
      refine ⟨δ, hδ_pos, fun ⟨u, hu⟩ hdist ↦ ?_⟩
      refine ⟨hu, fun v hv ↦ ?_⟩
      by_cases hvs : v ≤ s
      · exact hsS.2 v ⟨hv.1, hvs⟩
      · push Not at hvs
        have hv_mem : v ∈ Set.Icc 0 hbar := ⟨hv.1, hv.2.trans hu.2⟩
        have hvu : v ≤ u := hv.2
        have hv_dist : dist v s < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvs)]
          have hu_dist : dist u s < δ := hdist
          rw [Real.dist_eq] at hu_dist
          linarith [le_abs_self (u - s), hvu]
        have hv_norm : ‖x v - taylorPoly f p qᵢ v‖ ≤ hbar ^ (p + 1) * Mbar :=
          (hδ_ball ⟨Metric.mem_ball.mpr hv_dist, hv_mem⟩).le
        have hbox_v : x v - taylorPoly f p qᵢ v ∈
            ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
              Set (EuclideanSpace ℝ (Fin n))) := by
          apply IntervalBox.closedBall_subset_centered (0 : EuclideanSpace ℝ (Fin n))
            (hbar ^ (p + 1) * Mbar)
          simpa [Metric.mem_closedBall, dist_eq_norm] using hv_norm
        have hsum_v : x v ∈ (({taylorPoly f p qᵢ v} : Set (EuclideanSpace ℝ (Fin n))) +
            ((IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar) : IntervalBox n) :
              Set (EuclideanSpace ℝ (Fin n)))) := by
          refine ⟨taylorPoly f p qᵢ v, Set.mem_singleton _,
            x v - taylorPoly f p qᵢ v, hbox_v, ?_⟩
          abel_nf
        exact hapriori v hv_mem hsum_v
  have : ConnectedSpace (Set.Icc (0 : ℝ) hbar) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc hhbar.le)
  have hpre_eq : ((Subtype.val : Set.Icc 0 hbar → ℝ) ⁻¹' S) = Set.univ := by
    refine IsClopen.eq_univ ⟨?_, hS_open⟩ ?_
    · exact hS_closed.preimage continuous_subtype_val
    · obtain ⟨s₀, hs₀⟩ := hS_ne
      exact ⟨⟨s₀, hs₀.1⟩, hs₀⟩
  have ht_in : (⟨t, ht⟩ : Set.Icc 0 hbar) ∈ ((Subtype.val : Set.Icc 0 hbar → ℝ) ⁻¹' S) := by
    rw [hpre_eq]
    trivial
  exact ht_in.2 t ⟨ht.1, le_rfl⟩

end AprioriCheck

/-! ### 4. Scaffold Data Structure and Stage Refinement (`\label{seqAB}`, `\label{refineStage}`) -/

section Scaffold

/-- An admissible triple `(E₀, h, F₁)` from `\label{seqAB}`: well-posedness and full enclosure
on `[0, h]`. -/
def IsAdmissibleTriple {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) (h : ℝ) (F₁ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsIVPWellPosed f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h ∧
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h F₁

/-- An admissible quad `(E₀, h, F₁, E₁)` from `\label{seqAB}`: an admissible triple together
with an end-enclosure `E₁`. -/
def IsAdmissibleQuad {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E₀ : IntervalBox n) (h : ℝ) (F₁ E₁ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsAdmissibleTriple f E₀ h F₁ ∧
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h E₁

/-- Monotonicity of `IsAdmissibleTriple` when shrinking the initial box `E₀` or enlarging `F₁`. -/
theorem IsAdmissibleTriple.mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E'₀ E₀ : IntervalBox n} {h : ℝ} {F₁ F'₁ : Set (EuclideanSpace ℝ (Fin n))}
    (htr : IsAdmissibleTriple f E₀ h F₁)
    (hE : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (E₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hF : F₁ ⊆ F'₁) :
    IsAdmissibleTriple f E'₀ h F'₁ :=
  ⟨htr.1.mono_init hE, (htr.2.mono hF).mono_init hE⟩

/-- Monotonicity of `IsAdmissibleQuad` when shrinking `E₀` or enlarging `F₁` and `E₁`. -/
theorem IsAdmissibleQuad.mono {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E'₀ E₀ : IntervalBox n} {h : ℝ} {F₁ F'₁ E₁ E'₁ : Set (EuclideanSpace ℝ (Fin n))}
    (hq : IsAdmissibleQuad f E₀ h F₁ E₁)
    (hE : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (E₀ : Set (EuclideanSpace ℝ (Fin n))))
    (hF : F₁ ⊆ F'₁) (hE₁ : E₁ ⊆ E'₁) :
    IsAdmissibleQuad f E'₀ h F'₁ E'₁ :=
  ⟨hq.1.mono hE hF, (hq.2.mono hE₁).mono_init hE⟩

/-- Two-stage composition of admissible quads (`\label{seqAB}`): if `F₁` and `E₁` are full- and
end-enclosures for `(E₀, h₁)` and `(E₁, h₂, F₂, E₂)` is an admissible quad with `0 ≤ h₁` and
`0 ≤ h₂`, then `E₂` is an end-enclosure and `F₁ ∪ F₂` is a full-enclosure for `(E₀, h₁ + h₂)`. -/
theorem admissibleQuad_comp {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {E₀ E₁ E₂ : IntervalBox n} {F₁ F₂ : Set (EuclideanSpace ℝ (Fin n))}
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hfull₁ : IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁ F₁)
    (hend₁ : IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁
      (E₁ : Set (EuclideanSpace ℝ (Fin n))))
    (hq₂ : IsAdmissibleQuad f E₁ h₂ F₂ (E₂ : Set (EuclideanSpace ℝ (Fin n)))) :
    IsEndEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) (h₁ + h₂)
      (E₂ : Set (EuclideanSpace ℝ (Fin n))) ∧
    IsFullEnclosure f (E₀ : Set (EuclideanSpace ℝ (Fin n))) (h₁ + h₂) (F₁ ∪ F₂) := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    have hx₁ : IsIVPSolution f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁ x :=
      hx.restrict_Icc (by linarith)
    have hx₁_end : x h₁ ∈ (E₁ : Set (EuclideanSpace ℝ (Fin n))) :=
      hend₁ ⟨x, hx₁, rfl⟩
    have hx₂ : IsIVPSolution f (E₁ : Set (EuclideanSpace ℝ (Fin n))) h₂ (fun s ↦ x (h₁ + s)) :=
      (hx.shift (dt := h₂) hh₁ le_rfl).mono_init (Set.singleton_subset_iff.mpr hx₁_end)
    exact hq₂.2 ⟨fun s ↦ x (h₁ + s), hx₂, rfl⟩
  · rintro z ⟨x, hx, t, ht, rfl⟩
    by_cases hth₁ : t ≤ h₁
    · left
      exact hfull₁.mem_of_isIVPSolution (hx.restrict_Icc (by linarith)) ⟨ht.1, hth₁⟩
    · right
      push Not at hth₁
      have hx₁ : IsIVPSolution f (E₀ : Set (EuclideanSpace ℝ (Fin n))) h₁ x :=
        hx.restrict_Icc (by linarith)
      have hx₁_end : x h₁ ∈ (E₁ : Set (EuclideanSpace ℝ (Fin n))) :=
        hend₁ ⟨x, hx₁, rfl⟩
      have hx₂ : IsIVPSolution f (E₁ : Set (EuclideanSpace ℝ (Fin n))) h₂ (fun s ↦ x (h₁ + s)) :=
        (hx.shift (dt := h₂) hh₁ le_rfl).mono_init (Set.singleton_subset_iff.mpr hx₁_end)
      have hmem := hq₂.1.2.mem_of_isIVPSolution hx₂
        ⟨sub_nonneg.mpr hth₁.le, sub_le_iff_le_add'.mpr ht.2⟩
      have harg : h₁ + (t - h₁) = t := add_sub_cancel h₁ t
      rwa [harg] at hmem

/-- A single stage `(hᵢ, Fᵢ, Eᵢ)` of a scaffold structure (`inc/3-overview.tex`). -/
structure ScaffoldStage (n : ℕ) where
  /-- Time step `hᵢ > 0` of the stage. -/
  h : ℝ
  /-- Full-enclosure box `Fᵢ` over the stage. -/
  F : IntervalBox n
  /-- End-enclosure box `Eᵢ` at the end of the stage. -/
  E : IntervalBox n
  /-- Positivity of the stage step size. -/
  hh : 0 < h

/-- The scaffold data structure `S` storing an initial box `S.E₀` and `S.m` admissible stages
`(E_{i-1}, hᵢ, Fᵢ, Eᵢ)` (`inc/3-overview.tex`, `\label{seqAB}`). -/
structure AdmissibleScaffold {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  /-- Initial box `S.E₀`. -/
  E₀ : IntervalBox n
  /-- Ordered list of `m` stages `(hᵢ, Fᵢ, Eᵢ)`. -/
  stages : List (ScaffoldStage n)
  /-- Admissibility of each stage `(E_{i-1}, hᵢ, Fᵢ, Eᵢ)`. -/
  admissible : ∀ k : Fin stages.length,
    IsAdmissibleQuad f
      (if _ : k.1 = 0 then E₀ else (stages[k.1 - 1]).E)
      (stages[k]).h
      ((stages[k]).F : Set (EuclideanSpace ℝ (Fin n)))
      ((stages[k]).E : Set (EuclideanSpace ℝ (Fin n)))

namespace AdmissibleScaffold

/-- Number of stages `S.m` of a scaffold. -/
def numStages {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : ℕ :=
  S.stages.length

/-- Total elapsed time `S.t = ∑_{i=1}^m hᵢ` of a scaffold (`inc/3-overview.tex`). -/
def totalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : ℝ :=
  (S.stages.map ScaffoldStage.h).sum

/-- Nonnegativity of `S.totalTime`. -/
theorem totalTime_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : 0 ≤ S.totalTime := by
  unfold totalTime
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hx
    exact st.hh.le

/-- Terminal end-enclosure box `S.E_m` of a scaffold (`inc/3-overview.tex`). -/
def terminalBox {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) : IntervalBox n :=
  if h : S.stages.length = 0 then S.E₀ else (S.stages[S.stages.length - 1]).E

private def prefixTotalTime {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (m : ℕ) : ℝ :=
  ((S.stages.take m).map ScaffoldStage.h).sum

private lemma prefixTotalTime_succ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) {m : ℕ} (hm : m < S.stages.length) :
    S.prefixTotalTime (m + 1) = S.prefixTotalTime m + (S.stages[m]).h := by
  simp only [prefixTotalTime, List.take_add_one, List.getElem?_eq_getElem hm,
    Option.toList_some, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private lemma prefixTotalTime_nonneg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (m : ℕ) : 0 ≤ S.prefixTotalTime m := by
  unfold prefixTotalTime
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp hx
    exact st.hh.le

private lemma prefix_enclosure_succ {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) :
    ∀ m (hm : m < S.stages.length),
      IsEndEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) (S.prefixTotalTime (m + 1))
        ((S.stages[m]).E : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsFullEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) (S.prefixTotalTime (m + 1))
        (⋃ (k : Fin S.stages.length) (_ : k.1 ≤ m),
          ((S.stages[k]).F : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 := S.admissible ⟨0, hm⟩
    simp only [↓reduceDIte] at h0
    have ht1 : S.prefixTotalTime 1 = (S.stages[0]).h := by
      simp [prefixTotalTime, List.take_one, List.head?_eq_getElem?, hm]
    rw [ht1]
    refine ⟨h0.2, ?_⟩
    rintro z hz
    have hmem : z ∈ ((S.stages[0]).F : Set (EuclideanSpace ℝ (Fin n))) := h0.1.2 hz
    exact Set.mem_iUnion₂.mpr ⟨⟨0, hm⟩, le_rfl, hmem⟩
  | succ m ih =>
    intro hm
    have hm_lt : m < S.stages.length := Nat.lt_of_succ_lt hm
    obtain ⟨hend_m, hfull_m⟩ := ih hm_lt
    have hadm_s := S.admissible ⟨m + 1, hm⟩
    have hne : ¬ ((m + 1 : ℕ) = 0) := Nat.succ_ne_zero m
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel] at hadm_s
    have hcomp := admissibleQuad_comp (S.prefixTotalTime_nonneg (m + 1)) (S.stages[m + 1]).hh.le
      hfull_m hend_m hadm_s
    rw [S.prefixTotalTime_succ hm]
    refine ⟨hcomp.1, ?_⟩
    rintro z hz
    rcases hcomp.2 hz with hz1 | hz2
    · obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp hz1
      exact Set.mem_iUnion₂.mpr ⟨k, Nat.le_succ_of_le hk, hzk⟩
    · exact Set.mem_iUnion₂.mpr ⟨⟨m + 1, hm⟩, le_rfl, hz2⟩

/-- Terminal end-enclosure theorem (`\label{seqAB}`): `S.E_m` is an end-enclosure for
`(S.E₀, S.t)`. -/
theorem isEndEnclosure_terminal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) :
    IsEndEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) S.totalTime
      (S.terminalBox : Set (EuclideanSpace ℝ (Fin n))) := by
  unfold terminalBox totalTime
  split_ifs with hlen
  · rintro z ⟨x, hx, rfl⟩
    have hsum0 : (S.stages.map ScaffoldStage.h).sum = 0 := by
      have hnil : S.stages = [] := List.eq_nil_of_length_eq_zero hlen
      simp [hnil]
    rw [hsum0]
    exact hx.1
  · have hpos : 0 < S.stages.length := Nat.pos_of_ne_zero hlen
    have hm : S.stages.length - 1 < S.stages.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hsucc : S.stages.length - 1 + 1 = S.stages.length := Nat.sub_add_cancel hpos
    have htime : S.prefixTotalTime (S.stages.length - 1 + 1) =
        (S.stages.map ScaffoldStage.h).sum := by
      rw [hsucc]
      simp [prefixTotalTime]
    rw [← htime]
    exact (S.prefix_enclosure_succ (S.stages.length - 1) hm).1

/-- Full-enclosure theorem (`\label{seqAB}`): when `S.m ≥ 1`, `⋃_{i=1}^m Fᵢ` is a
full-enclosure for `(S.E₀, S.t)`. -/
theorem isFullEnclosure_iUnion {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (hne : S.stages ≠ []) :
    IsFullEnclosure f (S.E₀ : Set (EuclideanSpace ℝ (Fin n))) S.totalTime
      (⋃ k : Fin S.stages.length, ((S.stages[k]).F : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hpos : 0 < S.stages.length := List.length_pos_of_ne_nil hne
  have hm : S.stages.length - 1 < S.stages.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hsucc : S.stages.length - 1 + 1 = S.stages.length := Nat.sub_add_cancel hpos
  have htime : S.prefixTotalTime (S.stages.length - 1 + 1) = S.totalTime := by
    rw [hsucc]
    simp [prefixTotalTime, totalTime]
  rw [← htime]
  refine (S.prefix_enclosure_succ (S.stages.length - 1) hm).2.mono ?_
  rintro z hz
  obtain ⟨k, _, hzk⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion.mpr ⟨k, hzk⟩

/-- Extending a scaffold `S` by appending a new admissible stage `(S.E_m, h_{m+1}, F_{m+1},
E_{m+1})` (`S.Extend`, `inc/3-overview.tex`). -/
def extend {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (st : ScaffoldStage n)
    (hadm : IsAdmissibleQuad f S.terminalBox st.h
      (st.F : Set (EuclideanSpace ℝ (Fin n))) (st.E : Set (EuclideanSpace ℝ (Fin n)))) :
    AdmissibleScaffold f where
  E₀ := S.E₀
  stages := S.stages ++ [st]
  admissible k := by
    simp only [Fin.getElem_fin]
    by_cases hk : k.1 < S.stages.length
    · by_cases hk0 : k.1 = 0
      · have hget : (S.stages ++ [st])[k.1] = S.stages[k.1] := List.getElem_append_left hk
        simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        have h0 := S.admissible ⟨k.1, hk⟩
        simpa [hk0] using h0
      · simp only [hk0, ↓reduceDIte]
        have hget : (S.stages ++ [st])[k.1] = S.stages[k.1] := List.getElem_append_left hk
        have hk1 : k.1 - 1 < S.stages.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        have hget1 : (S.stages ++ [st])[k.1 - 1] = S.stages[k.1 - 1] :=
          List.getElem_append_left hk1
        rw [hget, hget1]
        have h0 := S.admissible ⟨k.1, hk⟩
        simpa [hk0] using h0
    · have hk_lt : k.1 < S.stages.length + 1 := by simpa using k.2
      have hkeq : k.1 = S.stages.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk_lt) (not_lt.mp hk)
      by_cases hlen : S.stages.length = 0
      · have hk0 : k.1 = 0 := hkeq.trans hlen
        have hget : (S.stages ++ [st])[k.1] = st := by simp [hkeq]
        simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        have hterm : S.terminalBox = S.E₀ := by
          unfold terminalBox
          simp [hlen]
        rwa [← hterm]
      · have hk0 : ¬ (k.1 = 0) := by omega
        simp only [hk0, ↓reduceDIte]
        have hget : (S.stages ++ [st])[k.1] = st := by simp [hkeq]
        have hk1 : k.1 - 1 < S.stages.length := by omega
        have hget1 : (S.stages ++ [st])[k.1 - 1] = S.stages[S.stages.length - 1] := by
          rw [List.getElem_append_left hk1]
          simp [hkeq]
        rw [hget, hget1]
        have hterm : S.terminalBox = (S.stages[S.stages.length - 1]).E := by
          unfold terminalBox
          simp [hlen]
        rwa [← hterm]

/-- Refining stage `idx` (`\label{refineStage}`): replacing `(E_{idx-1}, h_{idx}, F_{idx},
E_{idx})` with `(E_{idx-1}, h_{idx}, F', E')` where `E' ⊆ E_{idx}` preserves admissibility
of every stage in the scaffold. -/
def refineStage {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    AdmissibleScaffold f where
  E₀ := S.E₀
  stages := S.stages.set idx.1
    { h := (S.stages[idx]).h, F := F', E := E', hh := (S.stages[idx]).hh }
  admissible k := by
    let st' : ScaffoldStage n :=
      { h := (S.stages[idx]).h, F := F', E := E', hh := (S.stages[idx]).hh }
    change IsAdmissibleQuad f
      (if _ : (k : ℕ) = 0 then S.E₀ else (S.stages.set idx.1 st')[(k : ℕ) - 1].E)
      (S.stages.set idx.1 st')[(k : ℕ)].h
      ((S.stages.set idx.1 st')[(k : ℕ)].F : Set (EuclideanSpace ℝ (Fin n)))
      ((S.stages.set idx.1 st')[(k : ℕ)].E : Set (EuclideanSpace ℝ (Fin n)))
    have hk_lt : (k : ℕ) < S.stages.length := by simpa using k.2
    by_cases hk_eq : (k : ℕ) = idx.1
    · by_cases hk0 : (k : ℕ) = 0
      · have hidx0 : idx.1 = 0 := hk_eq.symm.trans hk0
        have hget : (S.stages.set idx.1 st')[(k : ℕ)] = st' := by simp [hk_eq]
        simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        simpa [st', hidx0] using hadm
      · have hidx0 : ¬ (idx.1 = 0) := fun h ↦ hk0 (hk_eq.trans h)
        simp only [hk0, ↓reduceDIte]
        have hget : (S.stages.set idx.1 st')[(k : ℕ)] = st' := by simp [hk_eq]
        have hget1 : (S.stages.set idx.1 st')[(k : ℕ) - 1] = S.stages[idx.1 - 1] := by
          have hb : (k : ℕ) - 1 < (S.stages.set idx.1 st').length := by simp; omega
          rw [List.getElem_set_ne (by omega) hb]
          simp [hk_eq]
        rw [hget, hget1]
        simpa [st', hidx0] using hadm
    · have hb_k : (k : ℕ) < (S.stages.set idx.1 st').length := by simp [hk_lt]
      have hget : (S.stages.set idx.1 st')[(k : ℕ)] = S.stages[(k : ℕ)] :=
        List.getElem_set_ne (by omega) hb_k
      by_cases hk0 : (k : ℕ) = 0
      · simp only [hk0, ↓reduceDIte] at hget ⊢
        rw [hget]
        have h0 := S.admissible ⟨(k : ℕ), hk_lt⟩
        simpa [hk0] using h0
      · simp only [hk0, ↓reduceDIte]
        rw [hget]
        by_cases hprev : (k : ℕ) - 1 = idx.1
        · have hget1 : (S.stages.set idx.1 st')[(k : ℕ) - 1] = st' := by simp [hprev]
          rw [hget1]
          have h0 := S.admissible ⟨(k : ℕ), hk_lt⟩
          simp only [hk0, ↓reduceDIte, hprev] at h0
          exact h0.mono hE' Set.Subset.rfl Set.Subset.rfl
        · have hb1 : (k : ℕ) - 1 < (S.stages.set idx.1 st').length := by simp; omega
          have hget1 : (S.stages.set idx.1 st')[(k : ℕ) - 1] = S.stages[(k : ℕ) - 1] :=
            List.getElem_set_ne (by omega) hb1
          rw [hget1]
          have h0 := S.admissible ⟨(k : ℕ), hk_lt⟩
          simpa [hk0] using h0

/-- Stage refinement shrinks (or preserves) the terminal box (`\label{refineStage}`). -/
theorem refineStage_terminalBox_subset {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (idx : Fin S.stages.length)
    (F' E' : IntervalBox n)
    (hE' : (E' : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ((S.stages[idx]).E : Set (EuclideanSpace ℝ (Fin n))))
    (hadm : IsAdmissibleQuad f
      (if _ : idx.1 = 0 then S.E₀ else (S.stages[idx.1 - 1]).E)
      (S.stages[idx]).h
      (F' : Set (EuclideanSpace ℝ (Fin n)))
      (E' : Set (EuclideanSpace ℝ (Fin n)))) :
    ((S.refineStage idx F' E' hE' hadm).terminalBox : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (S.terminalBox : Set (EuclideanSpace ℝ (Fin n))) := by
  have hpos : 0 < S.stages.length := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.2
  have hlen : ¬ (S.stages.length = 0) := Nat.ne_of_gt hpos
  unfold refineStage terminalBox
  simp only [List.length_set, hlen, ↓reduceDIte]
  by_cases hlast : idx.1 = S.stages.length - 1
  · have hb_last : S.stages.length - 1 <
        (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' }).length := by
      simp; omega
    have hget : (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' })[S.stages.length - 1] =
        { S.stages[idx] with F := F', E := E' } := by
      simp [hlast]
    rw [hget]
    simpa [hlast] using hE'
  · have hb : S.stages.length - 1 <
        (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' }).length := by
      simp; omega
    have hget : (S.stages.set idx.1 { S.stages[idx] with F := F', E := E' })[S.stages.length - 1] =
        S.stages[S.stages.length - 1] :=
      List.getElem_set_ne (by omega) hb
    rw [hget]

/-- Subbox inheritance (`Split(E₀)`, `inc/3-overview.tex`): any subbox `E'₀ ⊆ S.E₀` inherits all
stages of `S` as a valid `AdmissibleScaffold`. -/
def restrictInit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : AdmissibleScaffold f) (E'₀ : IntervalBox n)
    (hsub : (E'₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ (S.E₀ : Set (EuclideanSpace ℝ (Fin n)))) :
    AdmissibleScaffold f where
  E₀ := E'₀
  stages := S.stages
  admissible k := by
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceDIte]
      have h0 := S.admissible k
      simp only [hk, ↓reduceDIte] at h0
      exact h0.mono hsub Set.Subset.rfl Set.Subset.rfl
    · simp only [hk, ↓reduceDIte]
      have h0 := S.admissible k
      simpa [hk] using h0

end AdmissibleScaffold

end Scaffold

end

end Papers.arxiv_2604_19068
