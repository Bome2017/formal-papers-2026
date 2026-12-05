module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01420.PosteriorContrasts
public import Papers.arxiv_2608_01420.StabilityBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling Invariance and Scalar Calibration Obstruction

Formalizes Section 8.5 (`\label{prop:scalar}`, lines 693–705) and Appendix E.5 (lines 1598–1636)
of Ratan Bahadur Thapa, "Local Second-Order Bounds for Aggregation-Order Variation in
Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `leadingRoot_scale`, `tauCoeff_scale`: positive scale invariance of `t_0` and `τ`.
- `subtreeMass_scale`, `subtreeFirstCoeff_scale`, `subtreeSecondCoeff_scale`: positive scale
  equivariance of `G_T` and scale invariance of `H_T`, `B_T`, and tree admissibility.
- `prop_scalar`: persistence of the nonzero three-state second-order obstruction
  `-(3 α^2 / 4)(f'''(1)/f''(1))(1, 0, -1)` under any scalar weight calibration.
- `prop_scalar_protocol`: finite-`ε` protocol witness under any scalar calibration `G_i = g(w_i)`.

## Source correspondence

- `\label{prop:scalar}` (lines 695–705, 1598–1636): `leadingRoot_scale`, `tauCoeff_scale`,
  `subtreeSecondCoeff_scale`, `prop_scalar`, `prop_scalar_protocol`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics BinaryTree

public section

/-! ### Scaling Invariance and Equivariance (Appendix E.5, lines 1600–1619) -/

/-- Positive scaling invariance of the leading balancing root `t_0(λ a, λ b) = t_0(a, b)`
(Appendix E.5, lines 1602–1607). -/
theorem leadingRoot_scale {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) :
    leadingRoot (lam * a) (lam * b) = leadingRoot a b :=
  leadingRoot_rescaled ha hb hlam

/-- Positive scaling invariance of the first-order root shift `τ(λ a, λ b; u_A, u_B)`
(Appendix E.5, lines 1608–1615). -/
theorem tauCoeff_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p : Ω → ℝ) {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam)
    (hA hB : Ω → ℝ) :
    tauCoeff μ f p (lam * a) (lam * b) hA hB = tauCoeff μ f p a b hA hB :=
  tauCoeff_rescaled μ f p ha hb hlam hA hB

/-- Positive homogeneous scaling of `subtreeMass`: `G_{T, c w} = c G_{T, w}`. -/
theorem subtreeMass_scale (T : BinaryTree Unit) {c : ℝ} (G : Fin T.numLeaves → ℝ) :
    subtreeMass T (fun i ↦ c * G i) = c * subtreeMass T G := by
  rw [subtreeMass_eq_sum, subtreeMass_eq_sum, ← Finset.mul_sum]

/-- Positive scaling invariance of `subtreeFirstCoeff` (Appendix E.5, lines 1616–1619). -/
theorem subtreeFirstCoeff_scale {Ω : Type*} (T : BinaryTree Unit) {c : ℝ} (hc : 0 < c)
    {G : Fin T.numLeaves → ℝ} (hG : ∀ i, 0 < G i) (h : Fin T.numLeaves → Ω → ℝ) :
    subtreeFirstCoeff T (fun i ↦ c * G i) h = subtreeFirstCoeff T G h := by
  ext ω
  rw [subtreeFirstCoeff_eq_weighted_avg T (fun i ↦ mul_pos hc (hG i)) h ω,
    subtreeFirstCoeff_eq_weighted_avg T hG h ω]
  have h1 : ∑ i, c * G i * h i ω = c * ∑ i, G i * h i ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i, c * G i = c * ∑ i, G i := (Finset.mul_sum _ _ _).symm
  rw [h1, h2, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Positive scaling invariance of `subtreeSecondCoeff` (Appendix E.5, lines 1616–1620). -/
theorem subtreeSecondCoeff_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℝ → ℝ) (p : Ω → ℝ) :
    ∀ (T : BinaryTree Unit) {c : ℝ} (_ : 0 < c) {G : Fin T.numLeaves → ℝ}
      (_ : ∀ i, 0 < G i) (h B : Fin T.numLeaves → Ω → ℝ),
      subtreeSecondCoeff μ f p T (fun i ↦ c * G i) h B = subtreeSecondCoeff μ f p T G h B
  | .nil, _, _, _, _, _, _ => rfl
  | .node () l r, c, hc, G, hG, h, B => by
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let hL := fun i ↦ h (Fin.castAdd r.numLeaves i)
      let hR := fun j ↦ h (Fin.natAdd l.numLeaves j)
      let BL := fun i ↦ B (Fin.castAdd r.numLeaves i)
      let BR := fun j ↦ B (Fin.natAdd l.numLeaves j)
      have hgL : ∀ i, 0 < gL i := fun i ↦ hG _
      have hgR : ∀ j, 0 < gR j := fun j ↦ hG _
      have hmL : 0 < subtreeMass l gL := subtreeMass_pos hgL
      have hmR : 0 < subtreeMass r gR := subtreeMass_pos hgR
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have ha : 0 < (subtreeMass l gL) ^ 2 := sq_pos_of_pos hmL
      have hb : 0 < (subtreeMass r gR) ^ 2 := sq_pos_of_pos hmR
      have ihL := subtreeSecondCoeff_scale μ f p l hc hgL hL BL
      have ihR := subtreeSecondCoeff_scale μ f p r hc hgR hR BR
      have hHL := subtreeFirstCoeff_scale l hc hgL hL
      have hHR := subtreeFirstCoeff_scale r hc hgR hR
      ext ω
      have hLHS := congrFun
        (subtreeSecondCoeff_node μ f p l r (fun i ↦ c * G i) h B) ω
      have hRHS := congrFun (subtreeSecondCoeff_node μ f p l r G h B) ω
      refine hLHS.trans (Eq.trans ?_ hRHS.symm)
      rw [secondOrderMerge_apply, secondOrderMerge_apply,
        subtreeMass_scale l gL, subtreeMass_scale r gR, mul_pow, mul_pow,
        hHL, hHR, ihL, ihR,
        leadingRoot_scale ha hb hc2, tauCoeff_scale μ f p ha hb hc2]

/-- Positive scaling invariance of tree admissibility `IsAdmissibleTree`. -/
theorem isAdmissibleTree_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : Ω → ℝ) :
    ∀ (T : BinaryTree Unit) {c : ℝ} (_ : 0 < c) {G : Fin T.numLeaves → ℝ}
      (_ : ∀ i, 0 < G i) (h : Fin T.numLeaves → Ω → ℝ),
      IsAdmissibleTree μ p T (fun i ↦ c * G i) h ↔ IsAdmissibleTree μ p T G h
  | .nil, _, _, _, _, _ => Iff.rfl
  | .node () l r, c, hc, G, hG, h => by
      let gL := fun i ↦ G (Fin.castAdd r.numLeaves i)
      let gR := fun j ↦ G (Fin.natAdd l.numLeaves j)
      let hL := fun i ↦ h (Fin.castAdd r.numLeaves i)
      let hR := fun j ↦ h (Fin.natAdd l.numLeaves j)
      have hgL : ∀ i, 0 < gL i := fun i ↦ hG _
      have hgR : ∀ j, 0 < gR j := fun j ↦ hG _
      have hLHS := isAdmissibleTree_node μ p l r (fun i ↦ c * G i) h
      have hRHS := isAdmissibleTree_node μ p l r G h
      refine hLHS.trans (Iff.trans ?_ hRHS.symm)
      rw [isAdmissibleTree_scale μ p l hc hgL hL,
        isAdmissibleTree_scale μ p r hc hgR hR,
        subtreeFirstCoeff_scale l hc hgL hL, subtreeFirstCoeff_scale r hc hgR hR]

/-! ### Scalar Calibration Obstruction (`\label{prop:scalar}`, lines 695–705) -/

/-- Proposition (`\label{prop:scalar}`, Section 8, lines 695–705 and Appendix E.5, lines 1598–1636):
for any scalar weight calibration `G_i = g(w_i) = G_0 > 0` on equal supplied weights `w_i = w_0` and
the equal-weight three-state witness (`p = (1/3, 1/3, 1/3)`, `B_i = 0`, `α ≠ 0`, `f'''(1) ≠ 0`,
`f''(1) ≠ 0`),
`B^{(12)3} - B^{1(23)} = -(3 α^2 / 4) (f'''(1) / f''(1)) (1, 0, -1) ≠ 0`. -/
theorem prop_scalar (f : ℝ → ℝ) (g : ℝ → ℝ) (w₀ α : ℝ)
    (hG₀ : 0 < g w₀) (hα : α ≠ 0)
    (hf2 : secondDerivAtOne f ≠ 0) (hf3 : thirdDerivAtOne f ≠ 0) :
    let w : Fin 3 → ℝ := fun _ ↦ w₀
    let G : Fin 3 → ℝ := fun i ↦ g (w i)
    let h := threeStateDir α
    let B_leaf := threeStateZeroSecond
    let diff : Fin 3 → ℝ := fun ω ↦
      rootSecondCoeff Measure.count f threeStateRef treeLeft3 G h B_leaf ω -
      rootSecondCoeff Measure.count f threeStateRef treeRight3 G h B_leaf ω
    diff = (fun ω ↦ -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
      threeStateContrast ω) ∧
    diff ≠ 0 := by
  intro w G h B_leaf diff
  have hG_eq : (fun i : Fin 3 ↦ g (w i)) = fun i : Fin 3 ↦ g w₀ * threeStateWeights i := by
    ext i; simp only [w, threeStateWeights_apply, mul_one]
  have hdiff_eq : diff = fun ω ↦ -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
      threeStateContrast ω := by
    ext ω
    dsimp only [diff]
    rw [rootSecondCoeff_apply, rootSecondCoeff_apply]
    have hG_L : (fun i ↦ G (Fin.cast treeLeft3.2 i)) =
        fun i ↦ g w₀ * threeStateWeights (Fin.cast treeLeft3.2 i) := by
      ext i; exact congrFun hG_eq _
    have hG_R : (fun i ↦ G (Fin.cast treeRight3.2 i)) =
        fun i ↦ g w₀ * threeStateWeights (Fin.cast treeRight3.2 i) := by
      ext i; exact congrFun hG_eq _
    rw [hG_L, hG_R,
      subtreeSecondCoeff_scale Measure.count f threeStateRef treeLeft3.1 hG₀
        (G := fun i ↦ threeStateWeights (Fin.cast treeLeft3.2 i)) (fun _ ↦ zero_lt_one) _ _,
      subtreeSecondCoeff_scale Measure.count f threeStateRef treeRight3.1 hG₀
        (G := fun i ↦ threeStateWeights (Fin.cast treeRight3.2 i)) (fun _ ↦ zero_lt_one) _ _]
    exact threeStateRotationCurvature_eq hf2 hα ω
  refine ⟨hdiff_eq, fun hzero ↦ ?_⟩
  have h0 := congrFun hzero 0
  rw [hdiff_eq] at h0
  simp only [threeStateContrast_apply, Matrix.cons_val_zero, mul_one, Pi.zero_apply] at h0
  have hneg : -(3 * α ^ 2 / 4) ≠ 0 := neg_ne_zero.mpr (by positivity)
  exact mul_ne_zero hneg (div_ne_zero hf3 hf2) h0

/-- Finite-`ε` protocol corollary of Proposition `\label{prop:scalar}`: under
`SmoothDivergenceGen f` and `f'''(1) ≠ 0`, any scalar calibration `G_i = g(w_i)` on equal weights
leaves the exact nonzero `ε^2` discrepancy on the three-state witness family. -/
theorem prop_scalar_protocol {f : ℝ → ℝ} (hf : SmoothDivergenceGen f)
    (hf3 : thirdDerivAtOne f ≠ 0) (g : ℝ → ℝ) (w₀ α : ℝ)
    (hG₀ : 0 < g w₀) (hα : α ≠ 0) :
    let w : Fin 3 → ℝ := fun _ ↦ w₀
    let G : Fin 3 → ℝ := fun i ↦ g (w i)
    PInfLittleO2 Measure.count threeStateRef (fun ε ω ↦
      protocolOutput Measure.count f treeLeft3 G (threeStateFamily α) ε ω -
      protocolOutput Measure.count f treeRight3 G (threeStateFamily α) ε ω -
      ε ^ 2 * (-(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
        threeStateContrast ω)) ∧
    -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) ≠ 0 := by
  intro w G
  have hf_unpacked := (smoothDivergenceGen_iff f).mp hf
  have hf2_pos : 0 < secondDerivAtOne f := by
    rw [secondDerivAtOne_def]
    exact hf_unpacked.2.2.2.2
  have hf2_ne : secondDerivAtOne f ≠ 0 := ne_of_gt hf2_pos
  have hG_pos : ∀ i : Fin 3, 0 < G i := fun _ ↦ hG₀
  have hG_eq : (fun i : Fin 3 ↦ g (w i)) = fun i : Fin 3 ↦ g w₀ * threeStateWeights i := by
    ext i; simp only [w, threeStateWeights_apply, mul_one]
  have hadmL : IsAdmissibleTree Measure.count threeStateRef treeLeft3.1
      (fun i ↦ G (Fin.cast treeLeft3.2 i)) (fun i ↦ threeStateDir α (Fin.cast treeLeft3.2 i)) := by
    have hGL : (fun i ↦ G (Fin.cast treeLeft3.2 i)) =
        fun i ↦ g w₀ * threeStateWeights (Fin.cast treeLeft3.2 i) := by
      ext i; exact congrFun hG_eq _
    rw [hGL, isAdmissibleTree_scale Measure.count threeStateRef treeLeft3.1 hG₀
      (G := fun i ↦ threeStateWeights (Fin.cast treeLeft3.2 i)) (fun _ ↦ zero_lt_one)]
    exact isAdmissibleTree_treeLeft3 hα
  have hadmR : IsAdmissibleTree Measure.count threeStateRef treeRight3.1
      (fun i ↦ G (Fin.cast treeRight3.2 i))
      (fun i ↦ threeStateDir α (Fin.cast treeRight3.2 i)) := by
    have hGR : (fun i ↦ G (Fin.cast treeRight3.2 i)) =
        fun i ↦ g w₀ * threeStateWeights (Fin.cast treeRight3.2 i) := by
      ext i; exact congrFun hG_eq _
    rw [hGR, isAdmissibleTree_scale Measure.count threeStateRef treeRight3.1 hG₀
      (G := fun i ↦ threeStateWeights (Fin.cast treeRight3.2 i)) (fun _ ↦ zero_lt_one)]
    exact isAdmissibleTree_treeRight3 hα
  have hrot := prop_rotation_diff .nil .nil .nil rfl rfl
    probDensity_threeStateRef hf hG_pos (localChartPerturbation_threeState α) hadmL hadmR
  dsimp only at hrot
  obtain ⟨hdiff, _⟩ := prop_scalar f g w₀ α hG₀ hα hf2_ne hf3
  have hcurv : rotationCurvature Measure.count f threeStateRef .nil .nil .nil rfl rfl
      G (threeStateDir α) threeStateZeroSecond =
      fun ω ↦ -(3 * α ^ 2 / 4) * (thirdDerivAtOne f / secondDerivAtOne f) *
        threeStateContrast ω := by
    ext ω
    change rootSecondCoeff Measure.count f threeStateRef treeLeft3
        G (threeStateDir α) threeStateZeroSecond ω -
      rootSecondCoeff Measure.count f threeStateRef treeRight3
        G (threeStateDir α) threeStateZeroSecond ω = _
    exact congrFun hdiff ω
  refine ⟨?_, ?_⟩
  · rw [hcurv] at hrot
    exact hrot
  · have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    have hneg : -(3 * α ^ 2 / 4) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact mul_ne_zero hneg (div_ne_zero hf3 hf2_ne)

end

end Papers.arxiv_2608_01420
