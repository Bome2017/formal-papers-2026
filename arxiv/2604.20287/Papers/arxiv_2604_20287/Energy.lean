module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2604_20287.Construction

/-!
# Elastic, Core, and Total Read--Shockley Energy Bounds

This module formalizes Section 2.4 and Remarks 2--3 of Scardia and Tolotti (`arXiv:2604.20287`):
- the Read--Shockley energy constants `readShockleyE0`, `readShockleyE1`, `readShockleyA`, and
  the classical Read--Shockley comparison constant `readShockleyARS`;
- pointwise indicator domination, measurability, integrability, and integral upper bounds for the
  elastic energy on `\Omega \setminus B_{\lambda\varepsilon}(S)` (Eqs. (17)--(19));
- core energy upper bounds for `(\tau^2 / \lambda^2) \mathcal{L}^2(B_{\lambda\varepsilon}(S))`
  (Eq. (23));
- total semi-discrete dislocation energy bounds in the general Bravais lattice case (Eq. (24)) and
  in the `e_1 \in \{b_1, b_2\}` specialization (Remark 2);
- the square-lattice specialization and comparison with Read and Shockley (Remark 3,
  Eqs. (26)--(28)).

## Main declarations

* `readShockleyE0`, `readShockleyE1`, `readShockleyA`, `readShockleyARS`: Read--Shockley
  constants and their algebraic identities (`readShockleyE0_pos`, `readShockleyA_eq`).
* `distSqSO2_dislocationStrainGen_le_sum`, `integrableOn_distSqSO2_dislocationStrainGen`:
  pointwise indicator upper bound and integrability of `\mathrm{dist}^2(\beta, \mathrm{SO}(2))`.
* `elasticEnergy_le_gen`, `coreEnergy_le_gen`: generic strip-width elastic and core energy bounds.
* `elasticEnergy_le`, `coreEnergy_le`, `dislocationEnergy_le`: general Bravais lattice elastic,
  core, and total Read--Shockley upper bounds (Eqs. (19), (23), (24)).
* `dislocationEnergy_remark3_le`: total energy bound for the `e_1 \in \{b_1, b_2\}` construction
  (Remark 2).
* `squareLattice_rTarget_zero`, `squareLattice_rTarget_one`, `squareLattice_E0_eq`,
  `squareLattice_A_eq`, `squareLattice_A_sub_ARS`: square-lattice formulas (Remark 3).

## Source correspondence

* `main.tex`, Section 2.4 (Eqs. (17)--(28)), Remark 2, and Remark 3.
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set
open scoped ENNReal Matrix

/-! ### Read--Shockley Constants -/

/-- Leading Read--Shockley constant
`E_0 = \tau (\sin\varphi - \sin\eta) / \sin(\varphi - \eta)` (Eq. (20) of `arXiv:2604.20287`). -/
noncomputable def readShockleyE0 (τ φ η : ℝ) : ℝ :=
  τ * ((Real.sin φ - Real.sin η) / Real.sin (φ - η))

/-- Subleading Read--Shockley constant `E_1` (Eq. (21) of `arXiv:2604.20287`). -/
noncomputable def readShockleyE1 (τ lam φ η : ℝ) : ℝ :=
  τ * ((Real.sin φ / Real.sin (φ - η)) *
      Real.logb 2 (τ * Real.sin (φ - η) / (4 * lam * Real.sin φ)) -
    (Real.sin η / Real.sin (φ - η)) *
      Real.logb 2 (-(τ * Real.sin (φ - η) / (4 * lam * Real.sin η))))

/-- Combined lower-order constant `A = E_1 / E_0 + 1` (Eq. (25) of `arXiv:2604.20287`). -/
noncomputable def readShockleyA (τ lam φ η : ℝ) : ℝ :=
  readShockleyE1 τ lam φ η / readShockleyE0 τ φ η + 1

/-- Classical Read--Shockley lower-order constant `A_{\mathrm{RS}}` for the square lattice
(Eq. (28) of `arXiv:2604.20287`). -/
noncomputable def readShockleyARS (τ lam φ : ℝ) : ℝ :=
  1 + Real.logb 2 (τ / (2 * Real.pi * lam)) - Real.sin (2 * φ) / 2 -
    (Real.cos φ * Real.logb 2 (Real.cos φ) + Real.sin φ * Real.logb 2 (Real.sin φ)) /
      (Real.sin φ + Real.cos φ)

theorem readShockleyE0_def (τ φ η : ℝ) :
    readShockleyE0 τ φ η = τ * ((Real.sin φ - Real.sin η) / Real.sin (φ - η)) := rfl

theorem readShockleyE1_def (τ lam φ η : ℝ) :
    readShockleyE1 τ lam φ η =
      τ * ((Real.sin φ / Real.sin (φ - η)) *
          Real.logb 2 (τ * Real.sin (φ - η) / (4 * lam * Real.sin φ)) -
        (Real.sin η / Real.sin (φ - η)) *
          Real.logb 2 (-(τ * Real.sin (φ - η) / (4 * lam * Real.sin η)))) := rfl

theorem readShockleyA_def (τ lam φ η : ℝ) :
    readShockleyA τ lam φ η = readShockleyE1 τ lam φ η / readShockleyE0 τ φ η + 1 := rfl

theorem readShockleyARS_def (τ lam φ : ℝ) :
    readShockleyARS τ lam φ =
      1 + Real.logb 2 (τ / (2 * Real.pi * lam)) - Real.sin (2 * φ) / 2 -
        (Real.cos φ * Real.logb 2 (Real.cos φ) + Real.sin φ * Real.logb 2 (Real.sin φ)) /
          (Real.sin φ + Real.cos φ) := rfl

/-- Positivity of `E_0` under `\tau > 0`, `\sin(\varphi - \eta) > 0`, `\sin\varphi > 0`,
and `\sin\eta < 0`. -/
theorem readShockleyE0_pos {τ φ η : ℝ} (hτ : 0 < τ)
    (hsin_diff : 0 < Real.sin (φ - η)) (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0) :
    0 < readShockleyE0 τ φ η := by
  rw [readShockleyE0_def]
  exact mul_pos hτ (div_pos (by linarith) hsin_diff)

/-- Simplified formula for `A = E_1 / E_0 + 1` (Eq. (25) of `arXiv:2604.20287`). -/
theorem readShockleyA_eq {τ lam φ η : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hsin_diff : 0 < Real.sin (φ - η)) (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0) :
    readShockleyA τ lam φ η =
      1 + Real.logb 2 (τ * Real.sin (φ - η) / (4 * lam)) +
        (Real.sin η * Real.logb 2 (-Real.sin η) - Real.sin φ * Real.logb 2 (Real.sin φ)) /
          (Real.sin φ - Real.sin η) := by
  set c := τ * Real.sin (φ - η) / (4 * lam)
  have hc_ne : c ≠ 0 := by positivity
  have hnegη_ne : -Real.sin η ≠ 0 := ne_of_gt (neg_pos.mpr hsinη)
  have hlog1 : Real.logb 2 (τ * Real.sin (φ - η) / (4 * lam * Real.sin φ)) =
      Real.logb 2 c - Real.logb 2 (Real.sin φ) := by
    rw [show τ * Real.sin (φ - η) / (4 * lam * Real.sin φ) = c / Real.sin φ by simp only [c]; ring,
      Real.logb_div hc_ne (ne_of_gt hsinφ)]
  have hlog2 : Real.logb 2 (-(τ * Real.sin (φ - η) / (4 * lam * Real.sin η))) =
      Real.logb 2 c - Real.logb 2 (-Real.sin η) := by
    have harg : -(τ * Real.sin (φ - η) / (4 * lam * Real.sin η)) = c / (-Real.sin η) := by
      simp only [c]; field_simp [ne_of_gt hlam, ne_of_lt hsinη]
    rw [harg, Real.logb_div hc_ne hnegη_ne]
  have hdiff_ne : Real.sin φ - Real.sin η ≠ 0 := by linarith
  rw [readShockleyA_def, readShockleyE1_def, readShockleyE0_def, hlog1, hlog2]
  field_simp [ne_of_gt hτ, hdiff_ne, ne_of_gt hsin_diff]
  ring

/-! ### Private Definitional Helpers and Measure Lemmas -/

private lemma stripCount_eq_ceil (L ℓ : ℝ) : stripCount L ℓ = Nat.ceil (L / ℓ) := rfl

private lemma rawSingularSetGen_eq (L lam eps r₁ r₂ : ℝ) :
    rawSingularSetGen L lam eps r₁ r₂ =
      (⋃ k ∈ Finset.range (stripCount L r₁),
        (· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps)) ∪
      (⋃ k ∈ Finset.range (stripCount L r₂),
        (· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps)) := rfl

private lemma dislocationStrainGen_eq (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ x : EuclideanSpace ℝ (Fin 2)) :
    dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x =
      if x 0 < -2 * r₁ then rotMat (-θ)
      else if x 0 ≤ 0 then
        strainSquare 0 θ τ eps (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps)
          (activeSquareIndex L r₁ x) b₁ x
      else if x 0 ≤ 2 * r₂ then
        strainSquare 1 θ τ eps (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps)
          (activeSquareIndex L r₂ x) b₂ x
      else rotMat θ := rfl

private lemma strainSquare_eq (i : Fin 2) (θ τ eps r₀ : ℝ) (nBar k : ℕ)
    (b x : EuclideanSpace ℝ (Fin 2)) :
    let ℓ := dyadicRadius r₀ nBar
    let t := transVec i ℓ k
    let y := x - t
    let R := rotMat (grainAngle i θ)
    strainSquare i θ τ eps r₀ nBar k b x =
      if -r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀ then 1
      else if 0 ≤ -sideSign i * y 0 then R
      else if sideSign i * y 0 ≤ y 1 then R
      else if y 1 ≤ -sideSign i * y 0 then R
      else
        let n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
        let rPrev := dyadicRadius r₀ (n - 1)
        let rCurr := dyadicRadius r₀ n
        if 3 * sideSign i * y 0 - 4 * rPrev ≤ y 1 then
          gradDeltaA i θ τ eps rPrev rCurr b t k
        else
          gradDeltaB i θ τ eps rPrev rCurr b t k := rfl

private lemma activeSquareIndex_eq (L ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    activeSquareIndex L ℓ x = min (Nat.floor (-x 1 / (2 * ℓ))) (stripCount L ℓ - 1) := rfl

private lemma dyadicShellIndex_eq (r₀ : ℝ) (nBar : ℕ) (s : ℝ) :
    dyadicShellIndex r₀ nBar s = max 1 (min (Nat.floor (Real.logb 2 (s / r₀)) + 1) nBar) := rfl

private lemma stripCount_cast_le {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    (stripCount L r : ℝ) ≤ 2 * L / r := by
  have h1 : 1 ≤ L / r := (one_le_div hr).mpr hrL
  have hlt : (stripCount L r : ℝ) < L / r + 1 := by
    rw [stripCount_eq_ceil]
    exact Nat.ceil_lt_add_one (le_trans zero_le_one h1)
  linarith [show 2 * L / r = L / r + L / r by ring]

private lemma isClosed_triUnion (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (triA i r₀ n ∪ triB i r₀ n) := by
  rw [triA_union_triB_eq i hr₀ hn]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hneg : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ -sideSign i * x 0 :=
    continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
  have heq :
      {x : EuclideanSpace ℝ (Fin 2) | dyadicRadius r₀ (n - 1) ≤ sideSign i * x 0 ∧
          sideSign i * x 0 ≤ dyadicRadius r₀ n ∧
          -sideSign i * x 0 ≤ x 1 ∧ x 1 ≤ sideSign i * x 0} =
        {x | dyadicRadius r₀ (n - 1) ≤ sideSign i * x 0} ∩
          ({x | sideSign i * x 0 ≤ dyadicRadius r₀ n} ∩
            ({x | -sideSign i * x 0 ≤ x 1} ∩ {x | x 1 ≤ sideSign i * x 0})) := by
    ext x; simp
  rw [heq]
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le hneg h1).inter (isClosed_le h1 h0)))

private lemma measurableSet_translated_triUnion (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    {n : ℕ} (hn : 1 ≤ n) (t : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet ((· + t) '' (triA i r₀ n ∪ triB i r₀ n)) :=
  ((Homeomorph.addRight t).isClosed_image.mpr (isClosed_triUnion i hr₀ hn)).measurableSet

private lemma volume_translated_triUnion_eq (i : Fin 2) (r₀ : ℝ) (n : ℕ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    volume ((· + t) '' (triA i r₀ n ∪ triB i r₀ n)) = volume (triA i r₀ n ∪ triB i r₀ n) := by
  have himg : (· + t) '' (triA i r₀ n ∪ triB i r₀ n) =
      (fun x ↦ x + (-t)) ⁻¹' (triA i r₀ n ∪ triB i r₀ n) := by
    ext x
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, h⟩ ↦ by subst h; simpa using hy, fun hx ↦ ⟨x + (-t), hx, by abel⟩⟩
  rw [himg, measure_preimage_add_right]

private lemma volume_triUnion_lt_top (i : Fin 2) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {n : ℕ} (hn : 1 ≤ n) :
    volume (triA i r₀ n ∪ triB i r₀ n) < ⊤ := by
  have hsub : triA i r₀ n ∪ triB i r₀ n ⊆ coreSquare (dyadicRadius r₀ n) := by
    rw [triA_union_triB_eq i hr₀ hn]
    intro x ⟨h1, h2, h3, h4⟩
    have hrPrev : 0 ≤ dyadicRadius r₀ (n - 1) :=
      le_trans hr₀ (by simpa using dyadicRadius_mono hr₀ (Nat.zero_le (n - 1)))
    rw [mem_coreSquare_iff]
    rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
      simp only [hs, one_mul, neg_mul, neg_neg] at h1 h2 h3 h4 <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact lt_of_le_of_lt (measure_mono hsub) (isCompact_coreSquare _).measure_lt_top

private lemma volume_thickening_coreBoundary_lt_top {r₀ lam eps : ℝ}
    (hr₀_lt : r₀ < 2 * lam * eps) (t : EuclideanSpace ℝ (Fin 2)) :
    volume (Metric.thickening (lam * eps) ((· + t) '' coreBoundary r₀)) < ⊤ := by
  have hsub : Metric.thickening (lam * eps) ((· + t) '' coreBoundary r₀) ⊆
      (· + t) '' coreSquare (3 * lam * eps) := by
    intro x hx
    rw [Metric.mem_thickening_iff] at hx
    rcases hx with ⟨y, ⟨z, hz, rfl⟩, hdist⟩
    rw [mem_coreBoundary_iff, mem_coreSquare_iff] at hz
    rcases hz with ⟨⟨hz0a, hz0b, hz1a, hz1b⟩, _⟩
    have h0 : |x 0 - (z 0 + t 0)| ≤ dist x (z + t) := by
      have hcomp : ‖(x - (z + t)) 0‖ ≤ ‖x - (z + t)‖ := PiLp.norm_apply_le _ (0 : Fin 2)
      simpa [dist_eq_norm, Real.norm_eq_abs] using hcomp
    have h1 : |x 1 - (z 1 + t 1)| ≤ dist x (z + t) := by
      have hcomp : ‖(x - (z + t)) 1‖ ≤ ‖x - (z + t)‖ := PiLp.norm_apply_le _ (1 : Fin 2)
      simpa [dist_eq_norm, Real.norm_eq_abs] using hcomp
    rw [abs_le] at h0 h1
    refine ⟨x - t, ?_, sub_add_cancel x t⟩
    rw [mem_coreSquare_iff]
    simp only [PiLp.sub_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcomp : IsCompact ((· + t) '' coreSquare (3 * lam * eps)) :=
    (isCompact_coreSquare _).image (Homeomorph.addRight t).continuous
  exact lt_of_le_of_lt (measure_mono hsub) hcomp.measure_lt_top

/-! ### Measurability and Pointwise Elastic Energy Bounds -/

private lemma measurable_activeSquareIndex (L ℓ : ℝ) : Measurable (activeSquareIndex L ℓ) := by
  have heq : activeSquareIndex L ℓ =
      fun x ↦ min (Nat.floor (-x 1 / (2 * ℓ))) (stripCount L ℓ - 1) := by
    funext x; exact activeSquareIndex_eq L ℓ x
  rw [heq]
  have harg : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 1 / (2 * ℓ) :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.neg).div_const _
  exact (measurable_from_top (f := fun m : ℕ ↦ min m (stripCount L ℓ - 1))).comp harg.nat_floor

private lemma measurable_comp_strainSquare_active (g : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (i : Fin 2) (L θ τ eps r₀ : ℝ) (nBar : ℕ) (b : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      g (strainSquare i θ τ eps r₀ nBar
        (activeSquareIndex L (dyadicRadius r₀ nBar) x) b x) := by
  let ℓ := dyadicRadius r₀ nBar
  let k : EuclideanSpace ℝ (Fin 2) → ℕ := activeSquareIndex L ℓ
  let y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - transVec i ℓ (k x)
  let n : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦ dyadicShellIndex r₀ nBar (sideSign i * y x 0)
  have hk_meas : Measurable k := measurable_activeSquareIndex L ℓ
  have hy_meas : Measurable y :=
    measurable_id.sub ((measurable_from_top (f := fun m : ℕ ↦ transVec i ℓ m)).comp hk_meas)
  have hy0_meas : Measurable fun x ↦ y x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hy_meas
  have hy1_meas : Measurable fun x ↦ y x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hy_meas
  have hs0_meas : Measurable fun x ↦ sideSign i * y x 0 := measurable_const.mul hy0_meas
  have hlog_meas : Measurable fun x ↦ Real.logb 2 (sideSign i * y x 0 / r₀) :=
    (Real.measurable_log.comp (hs0_meas.div_const r₀)).div_const (Real.log 2)
  have hn_meas : Measurable n := by
    have heq : n = fun x ↦
        max 1 (min (Nat.floor (Real.logb 2 (sideSign i * y x 0 / r₀)) + 1) nBar) := by
      funext x; exact dyadicShellIndex_eq r₀ nBar _
    rw [heq]
    exact (measurable_from_top (f := fun m : ℕ ↦ max 1 (min (m + 1) nBar))).comp hlog_meas.nat_floor
  have hrPrev_meas : Measurable fun x ↦ dyadicRadius r₀ (n x - 1) :=
    (measurable_from_top (f := fun m : ℕ ↦ dyadicRadius r₀ (m - 1))).comp hn_meas
  have hpair_meas : Measurable fun x ↦ (k x, n x) := hk_meas.prodMk hn_meas
  let fA : ℕ × ℕ → ℝ := fun p ↦
    g (gradDeltaA i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1)
  let fB : ℕ × ℕ → ℝ := fun p ↦
    g (gradDeltaB i θ τ eps (dyadicRadius r₀ (p.2 - 1)) (dyadicRadius r₀ p.2)
      b (transVec i ℓ p.1) p.1)
  have hA_meas : Measurable fun x ↦ fA (k x, n x) :=
    (measurable_of_countable fA).comp hpair_meas
  have hB_meas : Measurable fun x ↦ fB (k x, n x) :=
    (measurable_of_countable fB).comp hpair_meas
  have hcore_set : MeasurableSet {x | -r₀ ≤ y x 0 ∧ y x 0 ≤ r₀ ∧ -r₀ ≤ y x 1 ∧ y x 1 ≤ r₀} :=
    (measurableSet_le measurable_const hy0_meas).inter
      ((measurableSet_le hy0_meas measurable_const).inter
        ((measurableSet_le measurable_const hy1_meas).inter
          (measurableSet_le hy1_meas measurable_const)))
  have hneg_set : MeasurableSet {x | 0 ≤ -sideSign i * y x 0} :=
    measurableSet_le measurable_const (measurable_const.mul hy0_meas)
  have htop_set : MeasurableSet {x | sideSign i * y x 0 ≤ y x 1} :=
    measurableSet_le hs0_meas hy1_meas
  have hbot_set : MeasurableSet {x | y x 1 ≤ -sideSign i * y x 0} :=
    measurableSet_le hy1_meas (measurable_const.mul hy0_meas)
  have hdiag_set :
      MeasurableSet {x | 3 * sideSign i * y x 0 - 4 * dyadicRadius r₀ (n x - 1) ≤ y x 1} :=
    measurableSet_le ((measurable_const.mul hy0_meas).sub (measurable_const.mul hrPrev_meas))
      hy1_meas
  have heq :
      (fun x ↦ g (strainSquare i θ τ eps r₀ nBar (k x) b x)) =
      fun x ↦
        if -r₀ ≤ y x 0 ∧ y x 0 ≤ r₀ ∧ -r₀ ≤ y x 1 ∧ y x 1 ≤ r₀ then g 1
        else if 0 ≤ -sideSign i * y x 0 then g (rotMat (grainAngle i θ))
        else if sideSign i * y x 0 ≤ y x 1 then g (rotMat (grainAngle i θ))
        else if y x 1 ≤ -sideSign i * y x 0 then g (rotMat (grainAngle i θ))
        else if 3 * sideSign i * y x 0 - 4 * dyadicRadius r₀ (n x - 1) ≤ y x 1 then
          fA (k x, n x)
        else
          fB (k x, n x) := by
    funext x
    rw [strainSquare_eq]
    dsimp only [ℓ, k, y, n, fA, fB]
    rw [apply_ite g, apply_ite g, apply_ite g, apply_ite g, apply_ite g]
  rw [heq]
  exact Measurable.ite hcore_set measurable_const
    (Measurable.ite hneg_set measurable_const
      (Measurable.ite htop_set measurable_const
        (Measurable.ite hbot_set measurable_const
          (Measurable.ite hdiag_set hA_meas hB_meas))))

private lemma measurable_distSqSO2_dislocationStrainGen (L τ lam eps θ r₁ r₂ : ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x) := by
  have hx0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      distSqSO2 (strainSquare 0 θ τ eps
        (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps)
        (activeSquareIndex L r₁ x) b₁ x) := by
    simpa only [dyadicRadius_adjCoreRadiusOf_depth] using
      measurable_comp_strainSquare_active distSqSO2 0 L θ τ eps
        (adjCoreRadiusOf r₁ lam eps) (dyadicDepthOf r₁ lam eps) b₁
  have h2 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      distSqSO2 (strainSquare 1 θ τ eps
        (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps)
        (activeSquareIndex L r₂ x) b₂ x) := by
    simpa only [dyadicRadius_adjCoreRadiusOf_depth] using
      measurable_comp_strainSquare_active distSqSO2 1 L θ τ eps
        (adjCoreRadiusOf r₂ lam eps) (dyadicDepthOf r₂ lam eps) b₂
  have heq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x)) =
      fun x ↦
        if x 0 < -2 * r₁ then distSqSO2 (rotMat (-θ))
        else if x 0 ≤ 0 then
          distSqSO2 (strainSquare 0 θ τ eps (adjCoreRadiusOf r₁ lam eps)
            (dyadicDepthOf r₁ lam eps) (activeSquareIndex L r₁ x) b₁ x)
        else if x 0 ≤ 2 * r₂ then
          distSqSO2 (strainSquare 1 θ τ eps (adjCoreRadiusOf r₂ lam eps)
            (dyadicDepthOf r₂ lam eps) (activeSquareIndex L r₂ x) b₂ x)
        else distSqSO2 (rotMat θ) := by
    funext x
    rw [dislocationStrainGen_eq, apply_ite distSqSO2, apply_ite distSqSO2, apply_ite distSqSO2]
  rw [heq]
  exact Measurable.ite (measurableSet_lt hx0 measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hx0 measurable_const) h1
      (Measurable.ite (measurableSet_le hx0 measurable_const) h2 measurable_const))

private lemma distSqSO2_strainSquare_le_sum (i : Fin 2) {θ τ eps r₀ : ℝ} (hr₀ : 0 < r₀)
    {nBar k : ℕ} (hnBar : 1 ≤ nBar) {b x : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ = 1)
    (hx : x ∈ translatedSquare i (dyadicRadius r₀ nBar) k) :
    distSqSO2 (strainSquare i θ τ eps r₀ nBar k b x) ≤
      ∑ n ∈ Finset.Icc 1 nBar,
        ((· + transVec i (dyadicRadius r₀ nBar) k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x := by
  classical
  have hsum_nonneg :
      0 ≤ ∑ n ∈ Finset.Icc 1 nBar,
        ((· + transVec i (dyadicRadius r₀ nBar) k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x :=
    Finset.sum_nonneg fun n _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  set ℓ := dyadicRadius r₀ nBar
  set t := transVec i ℓ k
  set y := x - t
  rw [mem_translatedSquare_iff, mem_centeredSquare_iff] at hx
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    one_mem _
  have hwedge :
      ¬ (-r₀ ≤ y 0 ∧ y 0 ≤ r₀ ∧ -r₀ ≤ y 1 ∧ y 1 ≤ r₀) →
      ¬ (0 ≤ -sideSign i * y 0) →
      ¬ (sideSign i * y 0 ≤ y 1) →
      ¬ (y 1 ≤ -sideSign i * y 0) →
      let n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
      dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1) ∧
        2 * (τ * eps / dyadicRadius r₀ n) ^ 2 ≤
          ∑ m ∈ Finset.Icc 1 nBar,
            ((· + t) '' (triA i r₀ m ∪ triB i r₀ m)).indicator
              (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ m) ^ 2) x := by
    intro hcore hneg htop hbot
    have hpos : 0 < sideSign i * y 0 := by linarith
    have hy1_lt : y 1 < sideSign i * y 0 := not_le.mp htop
    have hy1_gt : -sideSign i * y 0 < y 1 := not_le.mp hbot
    have hr₀_le : r₀ ≤ sideSign i * y 0 := by
      by_contra hlt
      push Not at hlt
      apply hcore
      rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        simp only [hs, one_mul, neg_mul, neg_neg] at hpos hy1_lt hy1_gt hlt <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hle_ℓ : sideSign i * y 0 ≤ ℓ := by
      rcases sideSign_eq_one_or_neg_one i with hs | hs <;>
        simp only [hs, one_mul, neg_one_mul] <;> linarith [hx.1, hx.2.1]
    set n := dyadicShellIndex r₀ nBar (sideSign i * y 0)
    have hspec := dyadicShellIndex_spec hr₀ hnBar hr₀_le hle_ℓ
    dsimp only at hspec
    rcases hspec with ⟨hn1, hnnBar, hlow, hhigh⟩
    have hr_rel : dyadicRadius r₀ n = 2 * dyadicRadius r₀ (n - 1) := by
      have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
      conv_lhs => rw [h, dyadicRadius_succ]
    have hy_mem : y ∈ triA i r₀ n ∪ triB i r₀ n := by
      rw [triA_union_triB_eq i (le_of_lt hr₀) hn1]
      exact ⟨hlow, hhigh, le_of_lt hy1_gt, le_of_lt hy1_lt⟩
    have hx_mem : x ∈ (· + t) '' (triA i r₀ n ∪ triB i r₀ n) :=
      ⟨y, hy_mem, sub_add_cancel x t⟩
    refine ⟨hr_rel, ?_⟩
    rw [← indicator_of_mem hx_mem (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2)]
    exact Finset.single_le_sum
      (f := fun m ↦ ((· + t) '' (triA i r₀ m ∪ triB i r₀ m)).indicator
        (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ m) ^ 2) x)
      (fun m _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _)
      (Finset.mem_Icc.mpr ⟨hn1, hnnBar⟩)
  rw [strainSquare_eq]
  dsimp only
  split_ifs with hcore hneg htop hbot hdiag
  · rw [distSqSO2_eq_zero_of_mem_SO2 h1_mem]; exact hsum_nonneg
  · rw [distSqSO2_eq_zero_of_mem_SO2 (rotMat_mem_SO2 _)]; exact hsum_nonneg
  · rw [distSqSO2_eq_zero_of_mem_SO2 (rotMat_mem_SO2 _)]; exact hsum_nonneg
  · rw [distSqSO2_eq_zero_of_mem_SO2 (rotMat_mem_SO2 _)]; exact hsum_nonneg
  · rcases hwedge hcore hneg htop hbot with ⟨hr_rel, hle_sum⟩
    exact le_trans
      (distSqSO2_gradDeltaA_le i θ τ eps (ne_of_gt (dyadicRadius_pos hr₀ _)) hr_rel hb t k) hle_sum
  · rcases hwedge hcore hneg htop hbot with ⟨hr_rel, hle_sum⟩
    exact le_trans
      (distSqSO2_gradDeltaB_le i θ τ eps (ne_of_gt (dyadicRadius_pos hr₀ _)) hr_rel hb t k) hle_sum

/-- Pointwise domination of `\mathrm{dist}^2(\beta(x), \mathrm{SO}(2))` on `\Omega` by the
finite sum of dyadic triangle indicators (Eq. (17) of `arXiv:2604.20287`). -/
theorem distSqSO2_dislocationStrainGen_le_sum {L τ lam eps θ r₁ r₂ : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (heps : 0 < eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ crystalDomain L) :
    let r₀₁ := adjCoreRadiusOf r₁ lam eps
    let n₁ := dyadicDepthOf r₁ lam eps
    let r₀₂ := adjCoreRadiusOf r₂ lam eps
    let n₂ := dyadicDepthOf r₂ lam eps
    distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x) ≤
      (∑ k ∈ Finset.range (stripCount L r₁), ∑ n ∈ Finset.Icc 1 n₁,
        ((· + transVec 0 r₁ k) '' (triA 0 r₀₁ n ∪ triB 0 r₀₁ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀₁ n) ^ 2) x) +
      (∑ k ∈ Finset.range (stripCount L r₂), ∑ n ∈ Finset.Icc 1 n₂,
        ((· + transVec 1 r₂ k) '' (triA 1 r₀₂ n ∪ triB 1 r₀₂ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀₂ n) ^ 2) x) := by
  intro r₀₁ n₁ r₀₂ n₂
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hn₁ : 1 ≤ n₁ := one_le_dyadicDepthOf hle₁ hcore
  have hn₂ : 1 ≤ n₂ := one_le_dyadicDepthOf hle₂ hcore
  have hr₀₁_pos : 0 < r₀₁ := (adjCoreRadiusOf_mem_Ico (by linarith) hcore).1.trans_lt' hcore
  have hr₀₂_pos : 0 < r₀₂ := (adjCoreRadiusOf_mem_Ico (by linarith) hcore).1.trans_lt' hcore
  have hrad₁ : dyadicRadius r₀₁ n₁ = r₁ := dyadicRadius_adjCoreRadiusOf_depth r₁ lam eps
  have hrad₂ : dyadicRadius r₀₂ n₂ = r₂ := dyadicRadius_adjCoreRadiusOf_depth r₂ lam eps
  have hsum1_nn :
      0 ≤ ∑ k ∈ Finset.range (stripCount L r₁), ∑ n ∈ Finset.Icc 1 n₁,
        ((· + transVec 0 r₁ k) '' (triA 0 r₀₁ n ∪ triB 0 r₀₁ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀₁ n) ^ 2) x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      indicator_nonneg (fun _ _ ↦ by positivity) _
  have hsum2_nn :
      0 ≤ ∑ k ∈ Finset.range (stripCount L r₂), ∑ n ∈ Finset.Icc 1 n₂,
        ((· + transVec 1 r₂ k) '' (triA 1 r₀₂ n ∪ triB 1 r₀₂ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀₂ n) ^ 2) x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      indicator_nonneg (fun _ _ ↦ by positivity) _
  rw [mem_crystalDomain_iff] at hx
  rw [dislocationStrainGen_eq]
  split_ifs with hlt hle0 hle2
  · rw [distSqSO2_eq_zero_of_mem_SO2 (rotMat_mem_SO2 _)]; linarith
  · have hx_strip : x ∈ stripInnerLeft L r₁ := by
      rw [mem_stripInnerLeft_iff]
      exact ⟨not_lt.mp hlt, hle0, hx.2.2.1, hx.2.2.2⟩
    have hx_sq : x ∈ translatedSquare 0 (dyadicRadius r₀₁ n₁) (activeSquareIndex L r₁ x) := by
      rw [hrad₁]
      exact mem_translatedSquare_activeSquareIndex_left hL hr₁_pos hx_strip
    have hsq := distSqSO2_strainSquare_le_sum 0 (θ := θ) (τ := τ) (eps := eps)
      hr₀₁_pos hn₁ hb₁ hx_sq
    rw [hrad₁] at hsq
    have hk_mem : activeSquareIndex L r₁ x ∈ Finset.range (stripCount L r₁) :=
      Finset.mem_range.mpr (activeSquareIndex_lt hL hr₁_pos x)
    have hle_sum1 := Finset.single_le_sum
      (f := fun k ↦ ∑ n ∈ Finset.Icc 1 n₁,
        ((· + transVec 0 r₁ k) '' (triA 0 r₀₁ n ∪ triB 0 r₀₁ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀₁ n) ^ 2) x)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) hk_mem
    linarith
  · have hx_strip : x ∈ stripInnerRight L r₂ := by
      rw [mem_stripInnerRight_iff]
      exact ⟨le_of_lt (not_le.mp hle0), hle2, hx.2.2.1, hx.2.2.2⟩
    have hx_sq : x ∈ translatedSquare 1 (dyadicRadius r₀₂ n₂) (activeSquareIndex L r₂ x) := by
      rw [hrad₂]
      exact mem_translatedSquare_activeSquareIndex_right hL hr₂_pos hx_strip
    have hsq := distSqSO2_strainSquare_le_sum 1 (θ := θ) (τ := τ) (eps := eps)
      hr₀₂_pos hn₂ hb₂ hx_sq
    rw [hrad₂] at hsq
    have hk_mem : activeSquareIndex L r₂ x ∈ Finset.range (stripCount L r₂) :=
      Finset.mem_range.mpr (activeSquareIndex_lt hL hr₂_pos x)
    have hle_sum2 := Finset.single_le_sum
      (f := fun k ↦ ∑ n ∈ Finset.Icc 1 n₂,
        ((· + transVec 1 r₂ k) '' (triA 1 r₀₂ n ∪ triB 1 r₀₂ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀₂ n) ^ 2) x)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _) hk_mem
    linarith
  · rw [distSqSO2_eq_zero_of_mem_SO2 (rotMat_mem_SO2 _)]; linarith

private lemma integrable_stripIndicatorSum (i : Fin 2) {L τ eps r r₀ : ℝ} {nBar : ℕ}
    (hr₀ : 0 ≤ r₀) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ k ∈ Finset.range (stripCount L r), ∑ n ∈ Finset.Icc 1 nBar,
        ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x) := by
  refine integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [integrable_indicator_iff (measurableSet_translated_triUnion i hr₀ hn1 (transVec i r k))]
  refine integrableOn_const (hs := ?_)
  rw [volume_translated_triUnion_eq]
  exact ne_of_lt (volume_triUnion_lt_top i hr₀ hn1)

private lemma integral_stripIndicatorSum_le (i : Fin 2) {L τ eps r r₀ : ℝ} {nBar : ℕ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hrL : r ≤ L) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      ∑ k ∈ Finset.range (stripCount L r), ∑ n ∈ Finset.Icc 1 nBar,
        ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x) ≤
      4 * τ ^ 2 * eps ^ 2 * L * ((nBar : ℝ) / r) := by
  have hint_inner : ∀ k ∈ Finset.range (stripCount L r), ∀ n ∈ Finset.Icc 1 nBar,
      Integrable (((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
        (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2)) := by
    intro k _ n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [integrable_indicator_iff
      (measurableSet_translated_triUnion i (le_of_lt hr₀) hn1 (transVec i r k))]
    refine integrableOn_const (hs := ?_)
    rw [volume_translated_triUnion_eq]
    exact ne_of_lt (volume_triUnion_lt_top i (le_of_lt hr₀) hn1)
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ (hint_inner k hk)]
  have hterm : ∀ k ∈ Finset.range (stripCount L r),
      (∫ x, ∑ n ∈ Finset.Icc 1 nBar,
        ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x) ≤
        (nBar : ℝ) * (2 * τ ^ 2 * eps ^ 2) := by
    intro k hk
    rw [integral_finsetSum _ (hint_inner k hk)]
    calc
      ∑ n ∈ Finset.Icc 1 nBar,
          ∫ x, ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
            (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x
          ≤ ∑ _n ∈ Finset.Icc 1 nBar, (2 * τ ^ 2 * eps ^ 2) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hmeas := measurableSet_translated_triUnion i (le_of_lt hr₀) hn1 (transVec i r k)
            rw [integral_indicator_const _ hmeas, smul_eq_mul]
            have hvol :
                volume.real ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)) ≤
                  (dyadicRadius r₀ n) ^ 2 := by
              have heq : volume.real ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)) =
                  volume.real (triA i r₀ n ∪ triB i r₀ n) := by
                simp only [Measure.real, volume_translated_triUnion_eq]
              rw [heq]
              exact volume_triUnion_le i (le_of_lt hr₀) hn1
            have hrad_ne : dyadicRadius r₀ n ≠ 0 := ne_of_gt (dyadicRadius_pos hr₀ n)
            calc
              volume.real ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)) *
                  (2 * (τ * eps / dyadicRadius r₀ n) ^ 2)
                  ≤ (dyadicRadius r₀ n) ^ 2 * (2 * (τ * eps / dyadicRadius r₀ n) ^ 2) := by gcongr
              _ = 2 * τ ^ 2 * eps ^ 2 := by field_simp [hrad_ne]
      _ = (nBar : ℝ) * (2 * τ ^ 2 * eps ^ 2) := by simp [Finset.sum_const, Nat.card_Icc]
  calc
    ∑ k ∈ Finset.range (stripCount L r),
        ∫ x, ∑ n ∈ Finset.Icc 1 nBar,
          ((· + transVec i r k) '' (triA i r₀ n ∪ triB i r₀ n)).indicator
            (fun _ ↦ 2 * (τ * eps / dyadicRadius r₀ n) ^ 2) x
        ≤ ∑ _k ∈ Finset.range (stripCount L r), ((nBar : ℝ) * (2 * τ ^ 2 * eps ^ 2)) :=
          Finset.sum_le_sum hterm
    _ = (stripCount L r : ℝ) * ((nBar : ℝ) * (2 * τ ^ 2 * eps ^ 2)) := by simp [Finset.sum_const]
    _ ≤ (2 * L / r) * ((nBar : ℝ) * (2 * τ ^ 2 * eps ^ 2)) := by
          have hN := stripCount_cast_le hr hrL
          gcongr
    _ = 4 * τ ^ 2 * eps ^ 2 * L * ((nBar : ℝ) / r) := by ring

/-- Integrability of `\mathrm{dist}^2(\beta, \mathrm{SO}(2))` on any subset `s \subseteq \Omega`. -/
theorem integrableOn_distSqSO2_dislocationStrainGen {L τ lam eps θ r₁ r₂ : ℝ}
    (hL : 0 < L) (hlam : 0 < lam) (heps : 0 < eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ⊆ crystalDomain L) :
    IntegrableOn (fun x ↦ distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x)) s := by
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hr₀₁_nn : 0 ≤ adjCoreRadiusOf r₁ lam eps :=
    le_trans (le_of_lt hcore) (adjCoreRadiusOf_mem_Ico (by linarith) hcore).1
  have hr₀₂_nn : 0 ≤ adjCoreRadiusOf r₂ lam eps :=
    le_trans (le_of_lt hcore) (adjCoreRadiusOf_mem_Ico (by linarith) hcore).1
  have hg : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (∑ k ∈ Finset.range (stripCount L r₁), ∑ n ∈ Finset.Icc 1 (dyadicDepthOf r₁ lam eps),
        ((· + transVec 0 r₁ k) '' (triA 0 (adjCoreRadiusOf r₁ lam eps) n ∪
          triB 0 (adjCoreRadiusOf r₁ lam eps) n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius (adjCoreRadiusOf r₁ lam eps) n) ^ 2) x) +
      (∑ k ∈ Finset.range (stripCount L r₂), ∑ n ∈ Finset.Icc 1 (dyadicDepthOf r₂ lam eps),
        ((· + transVec 1 r₂ k) '' (triA 1 (adjCoreRadiusOf r₂ lam eps) n ∪
          triB 1 (adjCoreRadiusOf r₂ lam eps) n)).indicator
          (fun _ ↦ 2 * (τ * eps / dyadicRadius (adjCoreRadiusOf r₂ lam eps) n) ^ 2) x)) :=
    (integrable_stripIndicatorSum 0 hr₀₁_nn).add (integrable_stripIndicatorSum 1 hr₀₂_nn)
  have hΩ : IntegrableOn
      (fun x ↦ distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x)) (crystalDomain L) := by
    refine hg.integrableOn.mono'
      (measurable_distSqSO2_dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isClosed_crystalDomain L).measurableSet] with x hx
    rw [Real.norm_of_nonneg (distSqSO2_nonneg _)]
    exact distSqSO2_dislocationStrainGen_le_sum hL hlam heps hle₁ hle₂ hb₁ hb₂ hx
  exact hΩ.mono_set hs

/-! ### Generic Elastic and Core Energy Bounds -/

/-- Elastic energy upper bound for arbitrary strip half-widths `r_1, r_2` (Eq. (18) of
`arXiv:2604.20287`). -/
theorem elasticEnergy_le_gen {L τ lam eps θ r₁ r₂ : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hr₁L : r₁ ≤ L) (hr₂L : r₂ ≤ L)
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) :
    ∫ x in crystalDomain L \ Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂),
        distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x) ≤
      4 * τ ^ 2 * eps ^ 2 * L *
        ((dyadicDepthOf r₁ lam eps : ℝ) / r₁ + (dyadicDepthOf r₂ lam eps : ℝ) / r₂) := by
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hL : 0 < L := lt_of_lt_of_le hr₁_pos hr₁L
  have hr₀₁_pos : 0 < adjCoreRadiusOf r₁ lam eps :=
    (adjCoreRadiusOf_mem_Ico (by linarith) hcore).1.trans_lt' hcore
  have hr₀₂_pos : 0 < adjCoreRadiusOf r₂ lam eps :=
    (adjCoreRadiusOf_mem_Ico (by linarith) hcore).1.trans_lt' hcore
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ∑ k ∈ Finset.range (stripCount L r₁), ∑ n ∈ Finset.Icc 1 (dyadicDepthOf r₁ lam eps),
      ((· + transVec 0 r₁ k) '' (triA 0 (adjCoreRadiusOf r₁ lam eps) n ∪
        triB 0 (adjCoreRadiusOf r₁ lam eps) n)).indicator
        (fun _ ↦ 2 * (τ * eps / dyadicRadius (adjCoreRadiusOf r₁ lam eps) n) ^ 2) x
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ∑ k ∈ Finset.range (stripCount L r₂), ∑ n ∈ Finset.Icc 1 (dyadicDepthOf r₂ lam eps),
      ((· + transVec 1 r₂ k) '' (triA 1 (adjCoreRadiusOf r₂ lam eps) n ∪
        triB 1 (adjCoreRadiusOf r₂ lam eps) n)).indicator
        (fun _ ↦ 2 * (τ * eps / dyadicRadius (adjCoreRadiusOf r₂ lam eps) n) ^ 2) x
  have hg₁ : Integrable g₁ := integrable_stripIndicatorSum 0 (le_of_lt hr₀₁_pos)
  have hg₂ : Integrable g₂ := integrable_stripIndicatorSum 1 (le_of_lt hr₀₂_pos)
  have hg : Integrable (fun x ↦ g₁ x + g₂ x) := hg₁.add hg₂
  let Ω' := crystalDomain L \ Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂)
  have hΩ'_meas : MeasurableSet Ω' :=
    (isClosed_crystalDomain L).measurableSet.diff Metric.isOpen_thickening.measurableSet
  have hf_int : IntegrableOn (fun x ↦ distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x))
      Ω' :=
    integrableOn_distSqSO2_dislocationStrainGen hL hlam heps hle₁ hle₂ hb₁ hb₂ sdiff_subset
  have hle_set :
      (∫ x in Ω', distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x)) ≤
        ∫ x in Ω', (g₁ x + g₂ x) := by
    refine integral_mono_ae hf_int hg.integrableOn ?_
    filter_upwards [ae_restrict_mem hΩ'_meas] with x hx
    exact distSqSO2_dislocationStrainGen_le_sum hL hlam heps hle₁ hle₂ hb₁ hb₂ hx.1
  have hg_nn : ∀ x, 0 ≤ g₁ x + g₂ x := fun x ↦
    add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        indicator_nonneg (fun _ _ ↦ by positivity) _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        indicator_nonneg (fun _ _ ↦ by positivity) _)
  have hbound₁ := integral_stripIndicatorSum_le 0 hr₀₁_pos hr₁_pos hr₁L
    (τ := τ) (eps := eps) (nBar := dyadicDepthOf r₁ lam eps)
  have hbound₂ := integral_stripIndicatorSum_le 1 hr₀₂_pos hr₂_pos hr₂L
    (τ := τ) (eps := eps) (nBar := dyadicDepthOf r₂ lam eps)
  calc
    (∫ x in Ω', distSqSO2 (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂ x))
        ≤ ∫ x, (g₁ x + g₂ x) := le_trans hle_set (setIntegral_le_integral hg (ae_of_all _ hg_nn))
    _ = (∫ x, g₁ x) + (∫ x, g₂ x) := integral_add hg₁ hg₂
    _ ≤ 4 * τ ^ 2 * eps ^ 2 * L * ((dyadicDepthOf r₁ lam eps : ℝ) / r₁) +
          4 * τ ^ 2 * eps ^ 2 * L * ((dyadicDepthOf r₂ lam eps : ℝ) / r₂) :=
        add_le_add hbound₁ hbound₂
    _ = 4 * τ ^ 2 * eps ^ 2 * L *
          ((dyadicDepthOf r₁ lam eps : ℝ) / r₁ + (dyadicDepthOf r₂ lam eps : ℝ) / r₂) := by ring

/-- Core energy upper bound for arbitrary strip half-widths `r_1, r_2` (Eq. (23) of
`arXiv:2604.20287`). -/
theorem coreEnergy_le_gen {L τ lam eps r₁ r₂ : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps)
    (hle₁ : lam * eps ≤ r₁) (hle₂ : lam * eps ≤ r₂)
    (hr₁L : r₁ ≤ L) (hr₂L : r₂ ≤ L) :
    (τ ^ 2 / lam ^ 2) *
        volume.real (Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂)) ≤
      72 * τ ^ 2 * eps ^ 2 * L * (1 / r₁ + 1 / r₂) := by
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hcore hle₁
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hcore hle₂
  have hr₀₁ := adjCoreRadiusOf_mem_Ico hle₁ hcore
  have hr₀₂ := adjCoreRadiusOf_mem_Ico hle₂ hcore
  have hr₀₁_pos : 0 < adjCoreRadiusOf r₁ lam eps := lt_of_lt_of_le hcore hr₀₁.1
  have hr₀₂_pos : 0 < adjCoreRadiusOf r₂ lam eps := lt_of_lt_of_le hcore hr₀₂.1
  have hsub :
      Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂) ⊆
        Metric.thickening (lam * eps) (rawSingularSetGen L lam eps r₁ r₂) :=
    Metric.thickening_subset_of_subset _ (singularSetGen_subset_rawSingularSetGen _ _ _ _ _)
  have hraw :
      Metric.thickening (lam * eps) (rawSingularSetGen L lam eps r₁ r₂) =
        (⋃ k ∈ Finset.range (stripCount L r₁),
          Metric.thickening (lam * eps)
            ((· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps))) ∪
        (⋃ k ∈ Finset.range (stripCount L r₂),
          Metric.thickening (lam * eps)
            ((· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps))) := by
    rw [rawSingularSetGen_eq, Metric.thickening_union]
    simp only [Metric.thickening_iUnion]
  have hvol_single₁ : ∀ k : ℕ,
      volume (Metric.thickening (lam * eps)
        ((· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps))) ≤
        ENNReal.ofReal (36 * lam ^ 2 * eps ^ 2) := fun k ↦ by
    have hlt := volume_thickening_coreBoundary_lt_top hr₀₁.2 (transVec 0 r₁ k)
    rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
    exact ENNReal.ofReal_le_ofReal (volume_thickening_coreBoundary_le hr₀₁_pos hr₀₁.2 _)
  have hvol_single₂ : ∀ k : ℕ,
      volume (Metric.thickening (lam * eps)
        ((· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps))) ≤
        ENNReal.ofReal (36 * lam ^ 2 * eps ^ 2) := fun k ↦ by
    have hlt := volume_thickening_coreBoundary_lt_top hr₀₂.2 (transVec 1 r₂ k)
    rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
    exact ENNReal.ofReal_le_ofReal (volume_thickening_coreBoundary_le hr₀₂_pos hr₀₂.2 _)
  have hvol_enn :
      volume (Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂)) ≤
        ENNReal.ofReal
          (((stripCount L r₁ : ℝ) + (stripCount L r₂ : ℝ)) * (36 * lam ^ 2 * eps ^ 2)) := by
    calc
      volume (Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂))
          ≤ volume (Metric.thickening (lam * eps) (rawSingularSetGen L lam eps r₁ r₂)) :=
            measure_mono hsub
      _ ≤ volume (⋃ k ∈ Finset.range (stripCount L r₁),
            Metric.thickening (lam * eps)
              ((· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps))) +
          volume (⋃ k ∈ Finset.range (stripCount L r₂),
            Metric.thickening (lam * eps)
              ((· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps))) := by
            rw [hraw]; exact measure_union_le _ _
      _ ≤ (∑ k ∈ Finset.range (stripCount L r₁),
            volume (Metric.thickening (lam * eps)
              ((· + transVec 0 r₁ k) '' coreBoundary (adjCoreRadiusOf r₁ lam eps)))) +
          (∑ k ∈ Finset.range (stripCount L r₂),
            volume (Metric.thickening (lam * eps)
              ((· + transVec 1 r₂ k) '' coreBoundary (adjCoreRadiusOf r₂ lam eps)))) :=
            add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      _ ≤ (∑ _k ∈ Finset.range (stripCount L r₁), ENNReal.ofReal (36 * lam ^ 2 * eps ^ 2)) +
          (∑ _k ∈ Finset.range (stripCount L r₂), ENNReal.ofReal (36 * lam ^ 2 * eps ^ 2)) :=
            add_le_add (Finset.sum_le_sum fun k _ ↦ hvol_single₁ k)
              (Finset.sum_le_sum fun k _ ↦ hvol_single₂ k)
      _ = ENNReal.ofReal
            (((stripCount L r₁ : ℝ) + (stripCount L r₂ : ℝ)) * (36 * lam ^ 2 * eps ^ 2)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← add_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
  have hvol_real :
      volume.real (Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂)) ≤
        ((stripCount L r₁ : ℝ) + (stripCount L r₂ : ℝ)) * (36 * lam ^ 2 * eps ^ 2) := by
    unfold Measure.real
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_enn).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  have hN₁ := stripCount_cast_le hr₁_pos hr₁L
  have hN₂ := stripCount_cast_le hr₂_pos hr₂L
  calc
    (τ ^ 2 / lam ^ 2) *
        volume.real (Metric.thickening (lam * eps) (singularSetGen L lam eps r₁ r₂))
        ≤ (τ ^ 2 / lam ^ 2) *
            (((stripCount L r₁ : ℝ) + (stripCount L r₂ : ℝ)) * (36 * lam ^ 2 * eps ^ 2)) := by
          gcongr
    _ = 36 * τ ^ 2 * eps ^ 2 * ((stripCount L r₁ : ℝ) + (stripCount L r₂ : ℝ)) := by
          field_simp [ne_of_gt hlam]
    _ ≤ 36 * τ ^ 2 * eps ^ 2 * (2 * L / r₁ + 2 * L / r₂) := by gcongr
    _ = 72 * τ ^ 2 * eps ^ 2 * L * (1 / r₁ + 1 / r₂) := by ring

/-! ### General Bravais Lattice Read--Shockley Bounds -/

private lemma rTarget_inv_sum_eq {τ eps θ φ η : ℝ}
    (hτ : 0 < τ) (heps : 0 < eps) (hsinθ : 0 < Real.sin θ)
    (hsin_diff : 0 < Real.sin (φ - η)) :
    1 / rTarget τ eps θ φ η 0 + 1 / rTarget τ eps θ φ η 1 =
      (4 * Real.sin θ / (τ ^ 2 * eps)) * readShockleyE0 τ φ η := by
  rw [rTarget_zero, rTarget_one, readShockleyE0_def]
  field_simp [ne_of_gt hτ, ne_of_gt heps, ne_of_gt hsinθ, ne_of_gt hsin_diff]
  ring

private lemma dyadicDepth_div_rTarget_sum_le {τ lam eps θ φ η : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps) (hsinθ : 0 < Real.sin θ)
    (hsin_diff : 0 < Real.sin (φ - η)) (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0)
    (hle₁ : lam * eps ≤ rTarget τ eps θ φ η 0) (hle₂ : lam * eps ≤ rTarget τ eps θ φ η 1) :
    (dyadicDepthOf (rTarget τ eps θ φ η 0) lam eps : ℝ) / rTarget τ eps θ φ η 0 +
      (dyadicDepthOf (rTarget τ eps θ φ η 1) lam eps : ℝ) / rTarget τ eps θ φ η 1 ≤
      (4 * Real.sin θ / (τ ^ 2 * eps)) *
        (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) := by
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hr₁_pos : 0 < rTarget τ eps θ φ η 0 := rTarget_pos hτ heps hsinθ hsin_diff hsinφ hsinη 0
  have hr₂_pos : 0 < rTarget τ eps θ φ η 1 := rTarget_pos hτ heps hsinθ hsin_diff hsinφ hsinη 1
  have hn₁ := dyadicDepthOf_le_logb hle₁ hcore
  have hn₂ := dyadicDepthOf_le_logb hle₂ hcore
  have hratio₁ :
      rTarget τ eps θ φ η 0 / (lam * eps) =
        (-(τ * Real.sin (φ - η) / (4 * lam * Real.sin η))) / Real.sin θ := by
    rw [rTarget_zero]
    field_simp [ne_of_gt hlam, ne_of_gt heps, ne_of_gt hsinθ, ne_of_lt hsinη]
  have hratio₂ :
      rTarget τ eps θ φ η 1 / (lam * eps) =
        (τ * Real.sin (φ - η) / (4 * lam * Real.sin φ)) / Real.sin θ := by
    rw [rTarget_one]
    field_simp [ne_of_gt hlam, ne_of_gt heps, ne_of_gt hsinθ, ne_of_gt hsinφ]
  have ha₁_ne : -(τ * Real.sin (φ - η) / (4 * lam * Real.sin η)) ≠ 0 := by
    have hden : 4 * lam * Real.sin η < 0 := mul_neg_of_pos_of_neg (by positivity) hsinη
    exact ne_of_gt (neg_pos.mpr (div_neg_of_pos_of_neg (mul_pos hτ hsin_diff) hden))
  have ha₂_ne : τ * Real.sin (φ - η) / (4 * lam * Real.sin φ) ≠ 0 := by positivity
  have hlog₁ :
      Real.logb 2 (rTarget τ eps θ φ η 0 / (lam * eps)) =
        Real.logb 2 (-(τ * Real.sin (φ - η) / (4 * lam * Real.sin η))) -
          Real.logb 2 (Real.sin θ) := by
    rw [hratio₁, Real.logb_div ha₁_ne (ne_of_gt hsinθ)]
  have hlog₂ :
      Real.logb 2 (rTarget τ eps θ φ η 1 / (lam * eps)) =
        Real.logb 2 (τ * Real.sin (φ - η) / (4 * lam * Real.sin φ)) -
          Real.logb 2 (Real.sin θ) := by
    rw [hratio₂, Real.logb_div ha₂_ne (ne_of_gt hsinθ)]
  calc
    (dyadicDepthOf (rTarget τ eps θ φ η 0) lam eps : ℝ) / rTarget τ eps θ φ η 0 +
        (dyadicDepthOf (rTarget τ eps θ φ η 1) lam eps : ℝ) / rTarget τ eps θ φ η 1
        ≤ Real.logb 2 (rTarget τ eps θ φ η 0 / (lam * eps)) / rTarget τ eps θ φ η 0 +
            Real.logb 2 (rTarget τ eps θ φ η 1 / (lam * eps)) / rTarget τ eps θ φ η 1 := by
          gcongr
    _ = (4 * Real.sin θ / (τ ^ 2 * eps)) *
          (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) := by
          rw [hlog₁, hlog₂, rTarget_zero, rTarget_one, readShockleyE0_def, readShockleyE1_def]
          field_simp [ne_of_gt hτ, ne_of_gt heps, ne_of_gt hsinθ, ne_of_gt hsin_diff,
            ne_of_gt hsinφ, ne_of_lt hsinη]
          ring

/-- Elastic energy upper bound for the general Bravais lattice construction (Eq. (19) of
`arXiv:2604.20287`). -/
theorem elasticEnergy_le {L τ lam eps θ φ η : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps) (hsinθ : 0 < Real.sin θ)
    (hsin_diff : 0 < Real.sin (φ - η)) (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0)
    (hle₁ : 2 * lam * eps ≤ rTarget τ eps θ φ η 0)
    (hle₂ : 2 * lam * eps ≤ rTarget τ eps θ φ η 1)
    (hr₁L : rTarget τ eps θ φ η 0 ≤ L) (hr₂L : rTarget τ eps θ φ η 1 ≤ L) :
    ∫ x in crystalDomain L \ Metric.thickening (lam * eps) (singularSet L τ lam eps θ φ η),
        distSqSO2 (dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η) x) ≤
      16 * eps * L * Real.sin θ *
        (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) := by
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hL : 0 < L := lt_of_lt_of_le (by linarith) hr₁L
  have hgen := elasticEnergy_le_gen hlam heps hle₁ hle₂ hr₁L hr₂L
    (θ := θ) (τ := τ) (norm_unitDir φ) (norm_unitDir η)
  have hsum := dyadicDepth_div_rTarget_sum_le hτ hlam heps hsinθ hsin_diff hsinφ hsinη
    (by linarith) (by linarith)
  rw [singularSet_def]
  have hstrain :
      (fun x ↦ distSqSO2 (dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η) x)) =
        fun x ↦ distSqSO2 (dislocationStrainGen L τ lam eps θ
          (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) (unitDir φ) (unitDir η) x) := by
    funext x; rw [dislocationStrain_def]
  rw [hstrain]
  calc
    (∫ x in crystalDomain L \ Metric.thickening (lam * eps)
        (singularSetGen L lam eps (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1)),
        distSqSO2 (dislocationStrainGen L τ lam eps θ
          (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) (unitDir φ) (unitDir η) x))
        ≤ 4 * τ ^ 2 * eps ^ 2 * L *
            ((dyadicDepthOf (rTarget τ eps θ φ η 0) lam eps : ℝ) / rTarget τ eps θ φ η 0 +
              (dyadicDepthOf (rTarget τ eps θ φ η 1) lam eps : ℝ) / rTarget τ eps θ φ η 1) := hgen
    _ ≤ 4 * τ ^ 2 * eps ^ 2 * L *
          ((4 * Real.sin θ / (τ ^ 2 * eps)) *
            (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ))) := by
          gcongr
    _ = 16 * eps * L * Real.sin θ *
          (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) := by
          field_simp [ne_of_gt hτ, ne_of_gt heps]; ring

/-- Core energy upper bound for the general Bravais lattice construction (Eq. (23) of
`arXiv:2604.20287`). -/
theorem coreEnergy_le {L τ lam eps θ φ η : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps) (hsinθ : 0 < Real.sin θ)
    (hsin_diff : 0 < Real.sin (φ - η))
    (hle₁ : lam * eps ≤ rTarget τ eps θ φ η 0) (hle₂ : lam * eps ≤ rTarget τ eps θ φ η 1)
    (hr₁L : rTarget τ eps θ φ η 0 ≤ L) (hr₂L : rTarget τ eps θ φ η 1 ≤ L) :
    (τ ^ 2 / lam ^ 2) *
        volume.real (Metric.thickening (lam * eps) (singularSet L τ lam eps θ φ η)) ≤
      288 * eps * L * readShockleyE0 τ φ η * Real.sin θ := by
  rw [singularSet_def]
  have hgen := coreEnergy_le_gen (τ := τ) hlam heps hle₁ hle₂ hr₁L hr₂L
  have hinv := rTarget_inv_sum_eq hτ heps hsinθ hsin_diff
  calc
    (τ ^ 2 / lam ^ 2) *
        volume.real (Metric.thickening (lam * eps)
          (singularSetGen L lam eps (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1)))
        ≤ 72 * τ ^ 2 * eps ^ 2 * L *
            (1 / rTarget τ eps θ φ η 0 + 1 / rTarget τ eps θ φ η 1) := hgen
    _ = 72 * τ ^ 2 * eps ^ 2 * L *
          ((4 * Real.sin θ / (τ ^ 2 * eps)) * readShockleyE0 τ φ η) := by rw [hinv]
    _ = 288 * eps * L * readShockleyE0 τ φ η * Real.sin θ := by
          field_simp [ne_of_gt hτ, ne_of_gt heps]; ring

/-- Total semi-discrete Read--Shockley energy upper bound (Eq. (24) of `arXiv:2604.20287`). -/
theorem dislocationEnergy_le {L τ lam eps θ φ η : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps) (hsinθ : 0 < Real.sin θ)
    (hsin_diff : 0 < Real.sin (φ - η)) (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0)
    (hle₁ : 2 * lam * eps ≤ rTarget τ eps θ φ η 0)
    (hle₂ : 2 * lam * eps ≤ rTarget τ eps θ φ η 1)
    (hr₁L : rTarget τ eps θ φ η 0 ≤ L) (hr₂L : rTarget τ eps θ φ η 1 ≤ L) :
    dislocationEnergy L τ lam eps
        (dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η))
        (singularSet L τ lam eps θ φ η) ≤
      288 * eps * L * readShockleyE0 τ φ η * Real.sin θ *
        (readShockleyA τ lam φ η - Real.logb 2 (Real.sin θ)) := by
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hL : 0 < L := lt_of_lt_of_le (by linarith) hr₁L
  have hel := elasticEnergy_le hτ hlam heps hsinθ hsin_diff hsinφ hsinη hle₁ hle₂ hr₁L hr₂L
  have hco := coreEnergy_le hτ hlam heps hsinθ hsin_diff (by linarith) (by linarith) hr₁L hr₂L
  have hsum := dyadicDepth_div_rTarget_sum_le hτ hlam heps hsinθ hsin_diff hsinφ hsinη
    (by linarith) (by linarith)
  have hsum_nn :
      0 ≤ (dyadicDepthOf (rTarget τ eps θ φ η 0) lam eps : ℝ) / rTarget τ eps θ φ η 0 +
        (dyadicDepthOf (rTarget τ eps θ φ η 1) lam eps : ℝ) / rTarget τ eps θ φ η 1 := by
    have hr₁_pos : 0 < rTarget τ eps θ φ η 0 := by linarith
    have hr₂_pos : 0 < rTarget τ eps θ φ η 1 := by linarith
    positivity
  have hdiff_nn :
      0 ≤ readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ) :=
    nonneg_of_mul_nonneg_right (le_trans hsum_nn hsum) (by positivity)
  have hE0_ne : readShockleyE0 τ φ η ≠ 0 := ne_of_gt (readShockleyE0_pos hτ hsin_diff hsinφ hsinη)
  rw [dislocationEnergy_def]
  calc
    (∫ x in crystalDomain L \ Metric.thickening (lam * eps) (singularSet L τ lam eps θ φ η),
        distSqSO2 (dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η) x)) +
      (τ ^ 2 / lam ^ 2) *
        volume.real (Metric.thickening (lam * eps) (singularSet L τ lam eps θ φ η))
        ≤ 16 * eps * L * Real.sin θ *
              (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) +
            288 * eps * L * readShockleyE0 τ φ η * Real.sin θ := add_le_add hel hco
    _ ≤ 288 * eps * L * Real.sin θ *
            (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) +
          288 * eps * L * readShockleyE0 τ φ η * Real.sin θ := by
          have hfac : 0 ≤ eps * L * Real.sin θ *
              (readShockleyE1 τ lam φ η - readShockleyE0 τ φ η * Real.logb 2 (Real.sin θ)) :=
            mul_nonneg (by positivity) hdiff_nn
          nlinarith
    _ = 288 * eps * L * readShockleyE0 τ φ η * Real.sin θ *
          (readShockleyA τ lam φ η - Real.logb 2 (Real.sin θ)) := by
          rw [readShockleyA_def]; field_simp [hE0_ne]; ring

/-! ### Remark 2 (`e_1 \in \{b_1, b_2\}`) Energy Bound -/

/-- Total dislocation energy upper bound in the Remark 2 construction (`b_1 = b_2 = e_1` with
`r = \tau\varepsilon / (2 \sin\theta)`). -/
theorem dislocationEnergy_remark3_le {L τ lam eps θ : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps) (hsinθ : 0 < Real.sin θ)
    (hle : 2 * lam * eps ≤ τ * eps / (2 * Real.sin θ))
    (hrL : τ * eps / (2 * Real.sin θ) ≤ L) :
    let r := τ * eps / (2 * Real.sin θ)
    dislocationEnergy L τ lam eps
        (dislocationStrainGen L τ lam eps θ r r e₁ e₁)
        (singularSetGen L lam eps r r) ≤
      288 * eps * L * τ * Real.sin θ *
        (1 + Real.logb 2 (τ / (2 * lam)) - Real.logb 2 (Real.sin θ)) := by
  intro r
  have hcore : 0 < lam * eps := mul_pos hlam heps
  have hr_pos : 0 < r := by linarith
  have hL : 0 < L := lt_of_lt_of_le hr_pos hrL
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [norm_sq_vec]; simp
    nlinarith [norm_nonneg e₁]
  have hel := elasticEnergy_le_gen hlam heps hle hle hrL hrL (θ := θ) (τ := τ) he₁ he₁
  have hco := coreEnergy_le_gen (τ := τ) hlam heps (by linarith) (by linarith) hrL hrL
  have hn := dyadicDepthOf_le_logb (by linarith : lam * eps ≤ r) hcore
  have hratio : r / (lam * eps) = (τ / (2 * lam)) / Real.sin θ := by
    simp only [r]; field_simp [ne_of_gt hlam, ne_of_gt heps, ne_of_gt hsinθ]
  have hlog :
      Real.logb 2 (r / (lam * eps)) =
        Real.logb 2 (τ / (2 * lam)) - Real.logb 2 (Real.sin θ) := by
    rw [hratio, Real.logb_div (by positivity) (ne_of_gt hsinθ)]
  have hlog_nn : 0 ≤ Real.logb 2 (τ / (2 * lam)) - Real.logb 2 (Real.sin θ) := by
    rw [← hlog]
    exact Real.logb_nonneg one_lt_two ((one_le_div hcore).mpr (by linarith))
  have hel' :
      (∫ x in crystalDomain L \ Metric.thickening (lam * eps) (singularSetGen L lam eps r r),
          distSqSO2 (dislocationStrainGen L τ lam eps θ r r e₁ e₁ x)) ≤
        16 * eps * L * τ * Real.sin θ *
          (Real.logb 2 (τ / (2 * lam)) - Real.logb 2 (Real.sin θ)) := by
    calc
      (∫ x in crystalDomain L \ Metric.thickening (lam * eps) (singularSetGen L lam eps r r),
          distSqSO2 (dislocationStrainGen L τ lam eps θ r r e₁ e₁ x))
          ≤ 4 * τ ^ 2 * eps ^ 2 * L *
              ((dyadicDepthOf r lam eps : ℝ) / r + (dyadicDepthOf r lam eps : ℝ) / r) := hel
      _ ≤ 4 * τ ^ 2 * eps ^ 2 * L *
            (Real.logb 2 (r / (lam * eps)) / r + Real.logb 2 (r / (lam * eps)) / r) := by gcongr
      _ = 16 * eps * L * τ * Real.sin θ *
            (Real.logb 2 (τ / (2 * lam)) - Real.logb 2 (Real.sin θ)) := by
            rw [hlog]; simp only [r]
            field_simp [ne_of_gt hτ, ne_of_gt heps, ne_of_gt hsinθ]; ring
  have hco' :
      (τ ^ 2 / lam ^ 2) *
          volume.real (Metric.thickening (lam * eps) (singularSetGen L lam eps r r)) ≤
        288 * eps * L * τ * Real.sin θ := by
    calc
      (τ ^ 2 / lam ^ 2) *
          volume.real (Metric.thickening (lam * eps) (singularSetGen L lam eps r r))
          ≤ 72 * τ ^ 2 * eps ^ 2 * L * (1 / r + 1 / r) := hco
      _ = 288 * eps * L * τ * Real.sin θ := by
            simp only [r]; field_simp [ne_of_gt hτ, ne_of_gt heps, ne_of_gt hsinθ]; ring
  rw [dislocationEnergy_def]
  have hfac :
      0 ≤ eps * L * τ * Real.sin θ *
        (Real.logb 2 (τ / (2 * lam)) - Real.logb 2 (Real.sin θ)) :=
    mul_nonneg (by positivity) hlog_nn
  linarith

/-! ### Remark 3 (Square Lattice Specialization) -/

private lemma sin_add_three_halves_pi (φ : ℝ) :
    Real.sin (φ + 3 * Real.pi / 2) = -Real.cos φ := by
  have h : φ + 3 * Real.pi / 2 = (φ + Real.pi / 2) + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_add_pi_div_two]

private lemma sin_sub_add_three_halves_pi (φ : ℝ) :
    Real.sin (φ - (φ + 3 * Real.pi / 2)) = 1 := by
  have h : φ - (φ + 3 * Real.pi / 2) = -(Real.pi / 2 + Real.pi) := by ring
  rw [h, Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]

/-- Square-lattice first strip half-width
`r_{\bar n_1} = \tau\varepsilon / (4\sin\theta\cos\varphi)` for `\eta = \varphi + 3\pi/2`
(Remark 3 of `arXiv:2604.20287`). -/
theorem squareLattice_rTarget_zero (τ eps θ φ : ℝ) :
    rTarget τ eps θ φ (φ + 3 * Real.pi / 2) 0 =
      τ * eps / (4 * Real.sin θ * Real.cos φ) := by
  rw [rTarget_zero, sin_sub_add_three_halves_pi, sin_add_three_halves_pi]
  ring

/-- Square-lattice second strip half-width
`r_{\bar n_2} = \tau\varepsilon / (4\sin\theta\sin\varphi)` for `\eta = \varphi + 3\pi/2`
(Remark 3 of `arXiv:2604.20287`). -/
theorem squareLattice_rTarget_one (τ eps θ φ : ℝ) :
    rTarget τ eps θ φ (φ + 3 * Real.pi / 2) 1 =
      τ * eps / (4 * Real.sin θ * Real.sin φ) := by
  rw [rTarget_one, sin_sub_add_three_halves_pi]
  ring

/-- Square-lattice leading Read--Shockley constant `E_0 = \tau (\sin\varphi + \cos\varphi)`
(Eq. (26) of `arXiv:2604.20287`). -/
theorem squareLattice_E0_eq (τ φ : ℝ) :
    readShockleyE0 τ φ (φ + 3 * Real.pi / 2) = τ * (Real.sin φ + Real.cos φ) := by
  rw [readShockleyE0_def, sin_sub_add_three_halves_pi, sin_add_three_halves_pi]
  ring

/-- Square-lattice lower-order constant `A` (Eq. (27) of `arXiv:2604.20287`). -/
theorem squareLattice_A_eq {τ lam φ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) :
    readShockleyA τ lam φ (φ + 3 * Real.pi / 2) =
      1 + Real.logb 2 (τ / (4 * lam)) -
        (Real.cos φ * Real.logb 2 (Real.cos φ) + Real.sin φ * Real.logb 2 (Real.sin φ)) /
          (Real.sin φ + Real.cos φ) := by
  have hsinφ : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hcosφ : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin_diff : 0 < Real.sin (φ - (φ + 3 * Real.pi / 2)) := by
    rw [sin_sub_add_three_halves_pi]; norm_num
  have hsinη : Real.sin (φ + 3 * Real.pi / 2) < 0 := by
    rw [sin_add_three_halves_pi]; linarith
  rw [readShockleyA_eq hτ hlam hsin_diff hsinφ hsinη,
    sin_sub_add_three_halves_pi, sin_add_three_halves_pi]
  simp only [mul_one, neg_neg]
  ring

/-- Comparison between the semi-discrete constant `A` and the classical Read--Shockley constant
`A_{\mathrm{RS}}` on the square lattice:
`A - A_{\mathrm{RS}} = \log_2(\pi / 2) + \sin(2\varphi) / 2` (Remark 3, Eqs. (27)--(28) of
`arXiv:2604.20287`). -/
theorem squareLattice_A_sub_ARS {τ lam φ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) :
    readShockleyA τ lam φ (φ + 3 * Real.pi / 2) - readShockleyARS τ lam φ =
      Real.logb 2 (Real.pi / 2) + Real.sin (2 * φ) / 2 := by
  rw [squareLattice_A_eq hτ hlam hφ, readShockleyARS_def]
  have hlog :
      Real.logb 2 (τ / (4 * lam)) - Real.logb 2 (τ / (2 * Real.pi * lam)) =
        Real.logb 2 (Real.pi / 2) := by
    have ha : τ / (4 * lam) ≠ 0 := by positivity
    have hb : τ / (2 * Real.pi * lam) ≠ 0 := by positivity
    rw [← Real.logb_div ha hb]
    congr 1
    field_simp [ne_of_gt hτ, ne_of_gt hlam, ne_of_gt Real.pi_pos]
    ring
  linarith

end Papers.arxiv_2604_20287
