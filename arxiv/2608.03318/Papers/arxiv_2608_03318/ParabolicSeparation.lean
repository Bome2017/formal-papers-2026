module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Papers.arxiv_2608_03318.Defs
public import Papers.arxiv_2608_03318.ParabolicHull

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Basic.ENNReal.Real

/-!
# Nonconvex Joint-Range Separation and Intersection-Cut Correspondence

Formalization of Section 4.2 of Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `parabolicBowl_isSFree`, `rayStepLength_parabolicBowl_exit`,
  `rayStepLength_parabolicBowl_recession`, `secantHalfSpace_iff_intersectionCut`,
  `recessionSecantHalfSpace_iff_intersectionCut`: $S$-free property of $C_{\mathrm{P}}$, ray exit
  step lengths, and exact correspondence with the secant half-spaces $H_{12}$ and $H_{\tilde{v}}$
  (Remark `rem:parabolic-secant-intersection-cuts`).
- `parabolicProjSqDist`, `parabolic_proj_hasDerivAt`, `parabolic_proj_cubic_iff`,
  `parabolic_proj_cubic_of_isLocalMin`: closest-point projection cubic first-order optimality
  condition onto $\mathrm{bd}(C_{\mathrm{P}})$ (`eq:cubic-proj`).
- `parabolic_tangent_valid`, `parabolic_tangent_tight`,
  `mem_canonJointRangeHull_of_isSparseLifted`, `lifted_nonconvex_jointRange_valid`: supporting
  tangent inequalities of $C_{\mathrm{P}}$ and pullback via $T^{-1} \circ \mathcal{A}_{\mathrm{JR}}$
  (Section 4.2).

## Source correspondence

- `main.tex`, Section 4.2 (`rem:parabolic-secant-intersection-cuts`,
  `eq:cubic-proj`, and the pullback lifting step).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

noncomputable section

public section

/-! ### Section 4.2: Secant Joint-Range Inequalities as Intersection Cuts -/

/-- The parabolic bowl $C_{\mathrm{P}}$ is $\tilde{S}_{\mathrm{JR}}$-free for both
$\tilde{S}_{\mathrm{JR}} = \mathrm{bd}(C_{\mathrm{P}})$ and
$\tilde{S}_{\mathrm{JR}} = \mathrm{cl}(C_{\mathrm{P}}^c)$ when $\Delta < 0$
(Remark `rem:parabolic-secant-intersection-cuts`). -/
theorem parabolicBowl_isSFree {Δ : ℝ} (hΔ : Δ < 0) {S : Set (ℝ × ℝ)}
    (hS : S = parabolicBoundary Δ ∨ S = parabolicExterior Δ) :
    IsSFree (parabolicBowl Δ) S := by
  rw [isSFree_def]
  refine ⟨isClosed_parabolicBowl Δ, convex_parabolicBowl hΔ, ?_⟩
  rw [interior_parabolicBowl, Set.disjoint_left]
  intro y hyInt hyS
  change bowlFn Δ y < 0 at hyInt
  rcases hS with rfl | rfl
  · rw [mem_parabolicBoundary_iff] at hyS
    linarith
  · rw [mem_parabolicExterior_iff] at hyS
    linarith

/-- For an interior apex $q(y') < 0$ and any non-recession unit direction $r$, the intersection-cut
step length `rayStepLength` out of $C_{\mathrm{P}}$ equals the unique positive exit step $\lambda$
where $q(y' + \lambda r) = 0$ (Remark `rem:parabolic-secant-intersection-cuts`). -/
theorem rayStepLength_parabolicBowl_exit {Δ : ℝ} (hΔ : Δ < 0) {y' r : ℝ × ℝ}
    (hr : r.1 ^ 2 + r.2 ^ 2 = 1) (hy' : bowlFn Δ y' < 0) (hnrec : ¬ IsRecessionRay r)
    {lam : ℝ} (hlam : 0 < lam) (hq : rayQuadEval Δ y' r lam = 0) :
    rayStepLength (parabolicBowl Δ) y' r = ENNReal.ofReal lam := by
  obtain ⟨lam₀, hlam₀, _, hneg, hpos⟩ := ray_unique_exit_of_interior_apex hΔ hr hy' hnrec
  have hlam_eq : lam = lam₀ := by
    rcases lt_trichotomy lam lam₀ with hlt | heq | hgt
    · exact absurd hq (hneg lam hlam.le hlt).ne
    · exact heq
    · exact absurd hq (hpos lam hgt).ne'
  rw [rayStepLength_def]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨η, hη, rfl⟩
    have hη_mem : bowlFn Δ (y' + (η : ℝ) • r) ≤ 0 := (mem_parabolicBowl_iff).mp hη
    rw [bowlFn_add_smul_eq_rayQuadEval] at hη_mem
    by_contra hlt
    have h1 : ENNReal.ofReal lam < (η : ENNReal) := not_le.mp hlt
    rw [hlam_eq, ← ENNReal.ofReal_coe_nnreal] at h1
    have hη_gt : lam₀ < (η : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam₀.le).mp h1
    exact absurd hη_mem (not_le_of_gt (hpos (η : ℝ) hη_gt))
  · have hmem : y' + ((Real.toNNReal lam : NNReal) : ℝ) • r ∈ parabolicBowl Δ := by
      rw [Real.coe_toNNReal lam hlam.le, mem_parabolicBowl_iff, bowlFn_add_smul_eq_rayQuadEval]
      exact hq.le
    calc
      ENNReal.ofReal lam = ENNReal.ofReal ((Real.toNNReal lam : NNReal) : ℝ) := by
        rw [Real.coe_toNNReal lam hlam.le]
      _ = ((Real.toNNReal lam : NNReal) : ENNReal) := ENNReal.ofReal_coe_nnreal
      _ ≤ sSup ((fun η : NNReal ↦ (η : ENNReal)) ''
            {η : NNReal | y' + (η : ℝ) • r ∈ parabolicBowl Δ}) :=
          le_sSup ⟨Real.toNNReal lam, hmem, rfl⟩

/-- Along a recession ray $\tilde{r}$ of the parabolic bowl, a ray starting in $C_{\mathrm{P}}$
never exits $C_{\mathrm{P}}$, so its intersection-cut step length is $\infty$
(Remark `rem:parabolic-secant-intersection-cuts`). -/
theorem rayStepLength_parabolicBowl_recession {Δ : ℝ} {y' r : ℝ × ℝ}
    (hy' : bowlFn Δ y' ≤ 0) (hrec : IsRecessionRay r) :
    rayStepLength (parabolicBowl Δ) y' r = ⊤ := by
  rw [isRecessionRay_def] at hrec
  rcases hrec with ⟨hr2, hr1⟩
  have hmem : ∀ η : NNReal, y' + (η : ℝ) • r ∈ parabolicBowl Δ := by
    intro η
    rw [mem_parabolicBowl_iff, bowlFn_def]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      hr2, mul_zero, add_zero]
    rw [bowlFn_def] at hy'
    nlinarith [η.coe_nonneg]
  rw [rayStepLength_def, sSup_eq_top]
  intro b hb
  cases b with
  | top => exact False.elim (lt_irrefl (⊤ : ENNReal) hb)
  | coe c =>
    refine ⟨((c + 1 : NNReal) : ENNReal), ⟨c + 1, hmem (c + 1), rfl⟩, ?_⟩
    exact ENNReal.coe_lt_coe.mpr (lt_add_one c)

/-- In the two-intersection interior-apex case, the secant half-space $H_{12}$ coincides with the
2D intersection cut generated by $(\tilde{K}_{\mathrm{JR}}, C_{\mathrm{P}})$
(Remark `rem:parabolic-secant-intersection-cuts`). -/
theorem secantHalfSpace_iff_intersectionCut {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ lam₁ lam₂ : ℝ}
    (hy' : bowlFn Δ (transformedConeApex d c φ₁ φ₂) < 0)
    (hnrec₁ : ¬ IsRecessionRay (transformedRay1 d))
    (hnrec₂ : ¬ IsRecessionRay (transformedRay2 d))
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hq₁ : rayQuadEval Δ (transformedConeApex d c φ₁ φ₂) (transformedRay1 d) lam₁ = 0)
    (hq₂ : rayQuadEval Δ (transformedConeApex d c φ₁ φ₂) (transformedRay2 d) lam₂ = 0)
    (y : ℝ × ℝ) :
    let y' := transformedConeApex d c φ₁ φ₂
    let r₁ := transformedRay1 d
    let r₂ := transformedRay2 d
    y ∈ secantHalfSpace d c φ₁ φ₂ lam₁ lam₂ ↔
      1 ≤ ((rayStepLength (parabolicBowl Δ) y' r₁)⁻¹).toReal *
            (r₁.1 * (y.1 - y'.1) + r₁.2 * (y.2 - y'.2)) +
          ((rayStepLength (parabolicBowl Δ) y' r₂)⁻¹).toReal *
            (r₂.1 * (y.1 - y'.1) + r₂.2 * (y.2 - y'.2)) := by
  intro y' r₁ r₂
  rcases transformedRay_orthonormal hd with ⟨hr1_u, hr2_u, _⟩
  have hstep₁ := rayStepLength_parabolicBowl_exit hΔ hr1_u hy' hnrec₁ hlam₁ hq₁
  have hstep₂ := rayStepLength_parabolicBowl_exit hΔ hr2_u hy' hnrec₂ hlam₂ hq₂
  rw [mem_secantHalfSpace_iff, hstep₁, hstep₂, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hlam₁.le, ENNReal.toReal_ofReal hlam₂.le]
  simp [y', r₁, r₂, div_eq_inv_mul, mul_comm]

/-- In the recession-ray interior-apex case, the secant half-space $H_{\tilde{v}}$ coincides with
the 2D intersection cut generated by $(\tilde{K}_{\mathrm{JR}}, C_{\mathrm{P}})$, where the
recession ray contributes coefficient $0$ (Remark `rem:parabolic-secant-intersection-cuts`). -/
theorem recessionSecantHalfSpace_iff_intersectionCut {Δ : ℝ} (hΔ : Δ < 0)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) {φ₁ φ₂ : ℝ}
    (hy' : bowlFn Δ (transformedConeApex d c φ₁ φ₂) < 0)
    {r_rec r_nonrec : ℝ × ℝ}
    (hpair : (r_rec = transformedRay1 d ∧ r_nonrec = transformedRay2 d) ∨
             (r_rec = transformedRay2 d ∧ r_nonrec = transformedRay1 d))
    (hrec : IsRecessionRay r_rec) {lam_v : ℝ} (hlam_v : 0 < lam_v)
    (hq : rayQuadEval Δ (transformedConeApex d c φ₁ φ₂) r_nonrec lam_v = 0)
    (y : ℝ × ℝ) :
    let y' := transformedConeApex d c φ₁ φ₂
    y ∈ recessionSecantHalfSpace d c φ₁ φ₂ r_nonrec lam_v ↔
      1 ≤ ((rayStepLength (parabolicBowl Δ) y' r_rec)⁻¹).toReal *
            (r_rec.1 * (y.1 - y'.1) + r_rec.2 * (y.2 - y'.2)) +
          ((rayStepLength (parabolicBowl Δ) y' r_nonrec)⁻¹).toReal *
            (r_nonrec.1 * (y.1 - y'.1) + r_nonrec.2 * (y.2 - y'.2)) := by
  intro y'
  rcases transformedRay_orthonormal hd with ⟨hr1_u, hr2_u, _⟩
  have hnonrec_u : r_nonrec.1 ^ 2 + r_nonrec.2 ^ 2 = 1 := by
    rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hnrec : ¬ IsRecessionRay r_nonrec := by
    intro h
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_both_isRecessionRay hd ⟨hrec, h⟩
    · exact not_both_isRecessionRay hd ⟨h, hrec⟩
  have hstep_rec := rayStepLength_parabolicBowl_recession hy'.le hrec
  have hstep_nonrec := rayStepLength_parabolicBowl_exit hΔ hnonrec_u hy' hnrec hlam_v hq
  rw [mem_recessionSecantHalfSpace_iff, hstep_rec, hstep_nonrec, ENNReal.inv_top,
    ENNReal.toReal_zero, zero_mul, zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofReal hlam_v.le]
  rw [← div_eq_inv_mul, one_le_div hlam_v]

/-! ### Section 4.2: Euclidean Projection Cubic and Supporting Tangents -/

/-- Squared Euclidean distance $f(\tau) = (\tau^2 / \Delta - y_1^*)^2 + (\tau - y_2^*)^2$
from a query point $\tilde{y}^*$ to the boundary point $(\tau^2 / \Delta, \tau) \in
\mathrm{bd}(C_{\mathrm{P}})$ (Section 4.2). -/
def parabolicProjSqDist (Δ : ℝ) (yStar : ℝ × ℝ) (τ : ℝ) : ℝ :=
  (τ ^ 2 / Δ - yStar.1) ^ 2 + (τ - yStar.2) ^ 2

@[simp]
theorem parabolicProjSqDist_apply (Δ : ℝ) (yStar : ℝ × ℝ) (τ : ℝ) :
    parabolicProjSqDist Δ yStar τ = (τ ^ 2 / Δ - yStar.1) ^ 2 + (τ - yStar.2) ^ 2 := by
  delta parabolicProjSqDist; rfl

/-- Derivative $f'(\tau) = \frac{2}{\Delta^2}(2\tau^3 + (\Delta^2 - 2\Delta \tilde{y}_1^*)\tau -
\Delta^2 \tilde{y}_2^*)$ of the squared boundary distance (`eq:cubic-proj`). -/
theorem parabolic_proj_hasDerivAt {Δ : ℝ} (hΔ : Δ ≠ 0) (yStar : ℝ × ℝ) (τ : ℝ) :
    HasDerivAt (parabolicProjSqDist Δ yStar)
      (2 / Δ ^ 2 * (2 * τ ^ 3 + (Δ ^ 2 - 2 * Δ * yStar.1) * τ - Δ ^ 2 * yStar.2)) τ := by
  have h1 := ((((hasDerivAt_id τ).pow 2).div_const Δ).sub (hasDerivAt_const τ yStar.1)).pow 2
  have h2 := ((hasDerivAt_id τ).sub (hasDerivAt_const τ yStar.2)).pow 2
  convert h1.add h2 using 1
  · ext t
    simp [parabolicProjSqDist_apply]
  · simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]
    norm_num
    field_simp [hΔ]
    ring

/-- Vanishing of the derivative $f'(\tau)$ is equivalent to the cubic equation
$2\tau^3 + (\Delta^2 - 2\Delta \tilde{y}_1^*)\tau - \Delta^2 \tilde{y}_2^* = 0$
(`eq:cubic-proj`). -/
theorem parabolic_proj_cubic_iff {Δ : ℝ} (hΔ : Δ ≠ 0) (yStar : ℝ × ℝ) (τ : ℝ) :
    2 / Δ ^ 2 * (2 * τ ^ 3 + (Δ ^ 2 - 2 * Δ * yStar.1) * τ - Δ ^ 2 * yStar.2) = 0 ↔
      2 * τ ^ 3 + (Δ ^ 2 - 2 * Δ * yStar.1) * τ - Δ ^ 2 * yStar.2 = 0 := by
  have hc : (2 : ℝ) / Δ ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hΔ)
  exact mul_eq_zero_iff_left hc

/-- Every local minimizer $\tau$ of $f(\tau)$ satisfies the projection cubic equation
$2\tau^3 + (\Delta^2 - 2\Delta \tilde{y}_1^*)\tau - \Delta^2 \tilde{y}_2^* = 0$
(`eq:cubic-proj`). -/
theorem parabolic_proj_cubic_of_isLocalMin {Δ : ℝ} (hΔ : Δ ≠ 0) (yStar : ℝ × ℝ) {τ : ℝ}
    (hmin : IsLocalMin (parabolicProjSqDist Δ yStar) τ) :
    2 * τ ^ 3 + (Δ ^ 2 - 2 * Δ * yStar.1) * τ - Δ ^ 2 * yStar.2 = 0 :=
  (parabolic_proj_cubic_iff hΔ yStar τ).mp
    (hmin.hasDerivAt_eq_zero (parabolic_proj_hasDerivAt hΔ yStar τ))

/-- Supporting tangent inequality $\tilde{y}_1 - \frac{2\tau}{\Delta}\tilde{y}_2 \le
-\frac{\tau^2}{\Delta}$ for the parabolic bowl $C_{\mathrm{P}}$ ($\Delta < 0$,
Section 4.2). -/
theorem parabolic_tangent_valid {Δ : ℝ} (hΔ : Δ < 0) (τ : ℝ) {y : ℝ × ℝ}
    (hy : y ∈ parabolicBowl Δ) :
    y.1 - (2 * τ / Δ) * y.2 ≤ -τ ^ 2 / Δ := by
  rw [mem_parabolicBowl_iff, bowlFn_def] at hy
  have hsq : (y.2 - τ) ^ 2 / Δ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hΔ.le
  have hid : y.2 ^ 2 / Δ - (2 * τ / Δ) * y.2 - (-τ ^ 2 / Δ) = (y.2 - τ) ^ 2 / Δ := by
    field_simp [hΔ.ne]; ring
  linarith

/-- The boundary point $\tilde{v} = (\tau^2 / \Delta, \tau) \in \mathrm{bd}(C_{\mathrm{P}})$
attains equality in the supporting tangent inequality (Section 4.2). -/
theorem parabolic_tangent_tight {Δ : ℝ} (hΔ : Δ ≠ 0) (τ : ℝ) :
    (τ ^ 2 / Δ, τ) ∈ parabolicBoundary Δ ∧
      τ ^ 2 / Δ - (2 * τ / Δ) * τ = -τ ^ 2 / Δ := by
  refine ⟨?_, by field_simp [hΔ]; ring⟩
  rw [mem_parabolicBoundary_iff, bowlFn_def]
  simp

/-- Membership of $T^{-1}(\mathcal{A}_{\mathrm{JR}}(X, x))$ in the canonical joint-range hull
$\tilde{H}_{\mathrm{JR}} = \mathrm{cl}(\mathrm{conv}(\tilde{S}_{\mathrm{JR}} \cap
\tilde{K}_{\mathrm{JR}}))$ for sparsely lifted feasible points (Section 4.2). -/
theorem mem_canonJointRangeHull_of_isSparseLifted {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ X : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    {θ₁ θ₂ x : EuclideanSpace ℝ (Fin n)} (hX : IsSparseLifted E X x)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    {φ₁ φ₂ : ℝ} (hcone : affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) ∈ coneJR φ₁ φ₂)
    {S_canon K_canon : Set (ℝ × ℝ)}
    (hS_canon : jointRange Θ₁ Θ₂ θ₁ θ₂ = canonTransform d c '' S_canon)
    (hK_canon : canonTransformInv d c '' coneJR φ₁ φ₂ = K_canon) :
    canonTransformInv d c (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)) ∈
      closedConvexHull ℝ (S_canon ∩ K_canon) := by
  have hy_jr : affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) ∈ jointRange Θ₁ Θ₂ θ₁ θ₂ := by
    rw [affineJR_eq_quadMap_of_isSparseLifted hΘ₁ hΘ₂ θ₁ θ₂ hX, mem_jointRange_iff]; exact ⟨x, rfl⟩
  rw [hS_canon] at hy_jr
  rcases hy_jr with ⟨y_canon, hy_S, hy_map⟩
  have hinv_eq : canonTransformInv d c (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)) = y_canon := by
    rw [← hy_map]; exact canonTransformInv_canonTransform hd c y_canon
  rw [hinv_eq]
  refine subset_closedConvexHull ⟨hy_S, ?_⟩
  rw [← hK_canon, ← hinv_eq]; exact ⟨affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x), hcone, rfl⟩

/-- Pullback of a valid canonical-space supporting inequality $\mu^\top \tilde{y} \le \mu_0$
to the extended QCQP space via $\mu^\top T^{-1}(\mathcal{A}_{\mathrm{JR}}(X, x)) \le \mu_0$
(Section 4.2). -/
theorem lifted_nonconvex_jointRange_valid {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ X : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    {θ₁ θ₂ x : EuclideanSpace ℝ (Fin n)} (hX : IsSparseLifted E X x)
    {d c : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    {φ₁ φ₂ : ℝ} (hcone : affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) ∈ coneJR φ₁ φ₂)
    {S_canon K_canon : Set (ℝ × ℝ)}
    (hS_canon : jointRange Θ₁ Θ₂ θ₁ θ₂ = canonTransform d c '' S_canon)
    (hK_canon : canonTransformInv d c '' coneJR φ₁ φ₂ = K_canon)
    {μ : ℝ × ℝ} {μ₀ : ℝ}
    (hvalid : ∀ y ∈ closedConvexHull ℝ (S_canon ∩ K_canon), μ.1 * y.1 + μ.2 * y.2 ≤ μ₀) :
    μ.1 * (canonTransformInv d c (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x))).1 +
      μ.2 * (canonTransformInv d c (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x))).2 ≤ μ₀ :=
  hvalid _ (mem_canonJointRangeHull_of_isSparseLifted hΘ₁ hΘ₂ hX hd hcone hS_canon hK_canon)

end

end

end Papers.arxiv_2608_03318
