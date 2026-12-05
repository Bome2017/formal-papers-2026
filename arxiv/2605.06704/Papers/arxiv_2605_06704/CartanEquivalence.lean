module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.CanonicalForms

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cartan Equivalence Method, Structure Reductions, and Prolonged e-Structure

This module formalizes Section 2 and Section 2.1 of Abuloha, Aloqeili, Al-Dweik, and Mahomed
(`arXiv:2605.06704v1`):

1. **Prolongation of contact transformations (eqs. `(2.4)`–`(2.5)`)**: explicit structure-group
   matrix `prolongContactMat` for the first prolongation $\Phi = (\varphi, \psi, \chi, \eta)$ of a
   contact transformation on $J^1$ to $J^2$, the Jacobian determinant identity
   $a_3 \lambda \hat{D}_x \varphi = \det \frac{\partial(\varphi, \psi, \chi)}{\partial(x, u, p)}$,
   and the coframe pullback identity $\Phi^* \bar{\omega} = S \omega$ with $S \in G$
   (`prolongContact_pullback_baseCoframe`).
2. **Structure group reductions `G → G₁ → G₂ → G₃ → G₄ → G₅` (eqs. `(2.7)`–`(2.34)`)**: the
   fourteen essential torsion coefficients $T^1_{24}, T^2_{34}, T^3_{34}, T^3_{24}, T^3_{14},
   T^2_{23}, T^2_{24}, T^3_{23}, T^2_{13}, T^4_{23}, T^2_{14}, T^4_{12}, T^4_{14}, T^3_{12}$
   and the exact equivalence between each reduction step and torsion normalization.
3. **Five-dimensional prolonged `e`-structure (eqs. `(2.35)`–`(2.36)`)**: the prolonged coframe
   `prolongedCoframeMat` on $M^{(1)} = J^2 \times G_5$ and its Maurer–Cartan structure equations.
4. **Dual vector fields, sub-branch conditions, and overlap relations (eqs. `(2.42)`–`(2.46)`)**:
   the dual frame `prolongedDualVecMat`, exact duality `prolongedCoframeMat_mul_dualVecMat_eq_one`,
   equivalence of $\partial_{\theta^1} K = \partial_{\theta^2} K = \partial_{\theta^3} K =
   \partial_{\pi'^1} K = 0$ with $I_{13} = I_{14} = I_{15} = 0$, and the overlap equations
   `(2.46)` for the four-symmetry canonical form $L_{4;1}$.

## Main declarations

- `Papers.arxiv_2605_06704.prolongContactMat`,
  `Papers.arxiv_2605_06704.prolongContact_pullback_baseCoframe`
- `Papers.arxiv_2605_06704.inStructureGroupG1_iff_torsion`,
  `Papers.arxiv_2605_06704.inStructureGroupG2_iff_torsion`,
  `Papers.arxiv_2605_06704.inStructureGroupG3_iff_torsion`,
  `Papers.arxiv_2605_06704.inStructureGroupG4_iff_torsion`,
  `Papers.arxiv_2605_06704.inStructureGroupG5_iff_torsion`
- `Papers.arxiv_2605_06704.prolongedCoframeMat`,
  `Papers.arxiv_2605_06704.prolongedDualVecMat`,
  `Papers.arxiv_2605_06704.prolongedCoframeMat_mul_dualVecMat_eq_one`
- `Papers.arxiv_2605_06704.invDerivK_vanishing_iff`,
  `Papers.arxiv_2605_06704.branch41_overlap_relations`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 2 and Section 2.1, equations `(2.4)`–`(2.46)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Prolongation of contact transformations and Cartan equivalence `(2.4)`–`(2.5)` -/

/-- Explicit structure group matrix $S \in G$ of equation `(2.5)` associated with the first
prolongation of a contact transformation $(\varphi, \psi, \chi)$ with contact multiplier
$\lambda$ from $u''' = f$ to $\bar{u}''' = \bar{f}$. -/
def prolongContactMat (f fbar : Jet2 → ℝ) (φ ψ χ lam : Jet1 → ℝ) (z : Jet2) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let φt : Jet2 → ℝ := fun y ↦ φ (projJet1 y)
  let χt : Jet2 → ℝ := fun y ↦ χ (projJet1 y)
  let η : Jet2 → ℝ := fun y ↦ totalDeriv f χt y / totalDeriv f φt y
  let Φz : Jet2 := prolongContact f φt (fun y ↦ ψ (projJet1 y)) χt z
  let a1 := lam (projJet1 z)
  let a2 := partialU χt z - η z * partialU φt z
  let a3 := partialP χt z - η z * partialP φt z
  let a4 := partialU η z - fbar Φz * partialU φt z
  let a5 := partialP η z - fbar Φz * partialP φt z
  let a6 := partialQ η z
  let a7 := partialU φt z
  let a8 := partialP φt z
  let a9 := totalDeriv f φt z
  !![a1, 0,  0,  0;
     a2, a3, 0,  0;
     a4, a5, a6, 0;
     a7, a8, 0,  a9]

private theorem jet1Partial_eq_deriv (i : Fin 3) (h : Jet1 → ℝ) (w : Jet1) :
    jet1Partial i h w = deriv (fun t : ℝ ↦ h (Function.update w i (w i + t))) 0 := rfl

private theorem projJet1_jet2Line_zero (z : Jet2) (t : ℝ) :
    projJet1 (jet2Line z 0 t) = Function.update (projJet1 z) 0 (projJet1 z 0 + t) := by
  funext k; fin_cases k <;> rfl

private theorem projJet1_jet2Line_one (z : Jet2) (t : ℝ) :
    projJet1 (jet2Line z 1 t) = Function.update (projJet1 z) 1 (projJet1 z 1 + t) := by
  funext k; fin_cases k <;> rfl

private theorem projJet1_jet2Line_two (z : Jet2) (t : ℝ) :
    projJet1 (jet2Line z 2 t) = Function.update (projJet1 z) 2 (projJet1 z 2 + t) := by
  funext k; fin_cases k <;> rfl

private theorem projJet1_jet2Line_three (z : Jet2) (t : ℝ) :
    projJet1 (jet2Line z 3 t) = projJet1 z := by
  funext k; fin_cases k <;> rfl

private theorem partialX_comp_projJet1 (h : Jet1 → ℝ) (z : Jet2) :
    partialX (fun y ↦ h (projJet1 y)) z = jet1Partial 0 h (projJet1 z) := by
  rw [partialX_def, jet2Partial_eq_deriv, jet1Partial_eq_deriv]
  congr 1; funext t; rw [projJet1_jet2Line_zero]

private theorem partialU_comp_projJet1 (h : Jet1 → ℝ) (z : Jet2) :
    partialU (fun y ↦ h (projJet1 y)) z = jet1Partial 1 h (projJet1 z) := by
  rw [partialU_def, jet2Partial_eq_deriv, jet1Partial_eq_deriv]
  congr 1; funext t; rw [projJet1_jet2Line_one]

private theorem partialP_comp_projJet1 (h : Jet1 → ℝ) (z : Jet2) :
    partialP (fun y ↦ h (projJet1 y)) z = jet1Partial 2 h (projJet1 z) := by
  rw [partialP_def, jet2Partial_eq_deriv, jet1Partial_eq_deriv]
  congr 1; funext t; rw [projJet1_jet2Line_two]

private theorem partialQ_comp_projJet1 (h : Jet1 → ℝ) (z : Jet2) :
    partialQ (fun y ↦ h (projJet1 y)) z = 0 := by
  rw [partialQ_def, jet2Partial_eq_deriv]
  have hf : (fun t : ℝ ↦ h (projJet1 (jet2Line z 3 t))) = fun _ ↦ h (projJet1 z) := by
    funext t; rw [projJet1_jet2Line_three]
  rw [hf]; simp

private theorem totalDeriv_comp_projJet1 (f : Jet2 → ℝ) (h : Jet1 → ℝ) (z : Jet2) :
    totalDeriv f (fun y ↦ h (projJet1 y)) z =
      jet1Partial 0 h (projJet1 z) + pCoord z * jet1Partial 1 h (projJet1 z) +
        qCoord z * jet1Partial 2 h (projJet1 z) := by
  rw [totalDeriv_def, partialX_comp_projJet1, partialU_comp_projJet1,
    partialP_comp_projJet1, partialQ_comp_projJet1]
  ring

private theorem hasDerivAt_totalDeriv_jet2Line3 (f : Jet2 → ℝ) (h : Jet1 → ℝ) (z : Jet2) :
    HasDerivAt (fun t : ℝ ↦ totalDeriv f (fun y ↦ h (projJet1 y)) (jet2Line z 3 t))
      (partialP (fun y ↦ h (projJet1 y)) z) 0 := by
  let c0 := jet1Partial 0 h (projJet1 z) + pCoord z * jet1Partial 1 h (projJet1 z) +
    qCoord z * jet1Partial 2 h (projJet1 z)
  have hf : (fun t : ℝ ↦ totalDeriv f (fun y ↦ h (projJet1 y)) (jet2Line z 3 t)) =
      fun t ↦ c0 + t * jet1Partial 2 h (projJet1 z) := by
    funext t
    rw [totalDeriv_comp_projJet1, projJet1_jet2Line_three]
    have hp : pCoord (jet2Line z 3 t) = pCoord z := rfl
    have hq : qCoord (jet2Line z 3 t) = qCoord z + t := rfl
    rw [hp, hq]; dsimp only [c0]; ring
  rw [hf, partialP_comp_projJet1]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (jet1Partial 2 h (projJet1 z))).const_add c0

/-- Entry `a₆ = ∂_q η` of `prolongContactMat` equals `a₃ / D̂_x φ̃`. -/
theorem prolongContactMat_a6_eq (f fbar : Jet2 → ℝ) (φ ψ χ lam : Jet1 → ℝ) {z : Jet2}
    (hdφ : totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0) :
    prolongContactMat f fbar φ ψ χ lam z 2 2 =
      prolongContactMat f fbar φ ψ χ lam z 1 1 /
        totalDeriv f (fun y ↦ φ (projJet1 y)) z := by
  let φt : Jet2 → ℝ := fun y ↦ φ (projJet1 y)
  let χt : Jet2 → ℝ := fun y ↦ χ (projJet1 y)
  have hdφt : totalDeriv f φt z ≠ 0 := hdφ
  have hd0 : (fun t : ℝ ↦ totalDeriv f φt (jet2Line z 3 t)) 0 ≠ 0 := by
    simpa only [jet2Line_zero] using hdφt
  have hdiv : deriv (fun t : ℝ ↦ totalDeriv f χt (jet2Line z 3 t) /
      totalDeriv f φt (jet2Line z 3 t)) 0 =
      (partialP χt z * totalDeriv f φt z - totalDeriv f χt z * partialP φt z) /
        totalDeriv f φt z ^ 2 := by
    simpa only [jet2Line_zero] using
      ((hasDerivAt_totalDeriv_jet2Line3 f χ z).fun_div
        (hasDerivAt_totalDeriv_jet2Line3 f φ z) hd0).deriv
  change partialQ (fun y ↦ totalDeriv f χt y / totalDeriv f φt y) z =
    (partialP χt z - (totalDeriv f χt z / totalDeriv f φt z) * partialP φt z) /
      totalDeriv f φt z
  rw [partialQ_def, jet2Partial_eq_deriv, hdiv]
  field_simp

/-- Jacobian determinant identity $a_3 \lambda \hat{D}_x \varphi =
\det \frac{\partial(\varphi, \psi, \chi)}{\partial(x, u, p)}$ for a contact transformation. -/
theorem prolongContactMat_det_identity {U₁ : Set Jet1} {φ ψ χ lam : Jet1 → ℝ}
    (hct : IsContactTransOn U₁ φ ψ χ lam) (f fbar : Jet2 → ℝ) {z : Jet2}
    (hzU₁ : projJet1 z ∈ U₁) (hdφ : totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0) :
    prolongContactMat f fbar φ ψ χ lam z 1 1 * lam (projJet1 z) *
        totalDeriv f (fun y ↦ φ (projJet1 y)) z =
      (Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ, ψ, χ] i) (projJet1 z)).det := by
  let w := projJet1 z
  have hdx := hct.contact_dx w hzU₁
  have hdu := hct.contact_du w hzU₁
  have hdp := hct.contact_dp w hzU₁
  have hp : w 2 = pCoord z := rfl
  have hφd := totalDeriv_comp_projJet1 f φ z
  have hχd := totalDeriv_comp_projJet1 f χ z
  have ha3 : prolongContactMat f fbar φ ψ χ lam z 1 1 =
      jet1Partial 2 χ w -
        (totalDeriv f (fun y ↦ χ (projJet1 y)) z / totalDeriv f (fun y ↦ φ (projJet1 y)) z) *
          jet1Partial 2 φ w := by
    change partialP (fun y ↦ χ (projJet1 y)) z -
      (totalDeriv f (fun y ↦ χ (projJet1 y)) z / totalDeriv f (fun y ↦ φ (projJet1 y)) z) *
        partialP (fun y ↦ φ (projJet1 y)) z = _
    rw [partialP_comp_projJet1, partialP_comp_projJet1]
  rw [ha3]
  have hmul : (jet1Partial 2 χ w -
      (totalDeriv f (fun y ↦ χ (projJet1 y)) z / totalDeriv f (fun y ↦ φ (projJet1 y)) z) *
        jet1Partial 2 φ w) * lam w * totalDeriv f (fun y ↦ φ (projJet1 y)) z =
      (jet1Partial 2 χ w * totalDeriv f (fun y ↦ φ (projJet1 y)) z -
        totalDeriv f (fun y ↦ χ (projJet1 y)) z * jet1Partial 2 φ w) * lam w := by
    field_simp
  rw [hmul, hφd, hχd, Matrix.det_fin_three]
  change (jet1Partial 2 χ w *
      (jet1Partial 0 φ w + pCoord z * jet1Partial 1 φ w + qCoord z * jet1Partial 2 φ w) -
      (jet1Partial 0 χ w + pCoord z * jet1Partial 1 χ w + qCoord z * jet1Partial 2 χ w) *
        jet1Partial 2 φ w) * lam w =
    jet1Partial 0 φ w * jet1Partial 1 ψ w * jet1Partial 2 χ w -
    jet1Partial 0 φ w * jet1Partial 2 ψ w * jet1Partial 1 χ w -
    jet1Partial 1 φ w * jet1Partial 0 ψ w * jet1Partial 2 χ w +
    jet1Partial 1 φ w * jet1Partial 2 ψ w * jet1Partial 0 χ w +
    jet1Partial 2 φ w * jet1Partial 0 ψ w * jet1Partial 1 χ w -
    jet1Partial 2 φ w * jet1Partial 1 ψ w * jet1Partial 0 χ w
  dsimp only [w] at *
  linear_combination
    (jet1Partial 1 φ (projJet1 z) * jet1Partial 2 χ (projJet1 z) -
      jet1Partial 2 φ (projJet1 z) * jet1Partial 1 χ (projJet1 z)) * hdx +
    (jet1Partial 2 φ (projJet1 z) * jet1Partial 0 χ (projJet1 z) -
      jet1Partial 0 φ (projJet1 z) * jet1Partial 2 χ (projJet1 z)) * hdu +
    (jet1Partial 0 φ (projJet1 z) * jet1Partial 1 χ (projJet1 z) -
      jet1Partial 1 φ (projJet1 z) * jet1Partial 0 χ (projJet1 z)) * hdp -
    (lam (projJet1 z) * (jet1Partial 1 φ (projJet1 z) * jet1Partial 2 χ (projJet1 z) -
      jet1Partial 2 φ (projJet1 z) * jet1Partial 1 χ (projJet1 z))) * hp

/-- Non-vanishing of `a₃` and membership `prolongContactMat ... ∈ G` (`inStructureGroupG`). -/
theorem prolongContactMat_inStructureGroupG {U₁ : Set Jet1} {φ ψ χ lam : Jet1 → ℝ}
    (hct : IsContactTransOn U₁ φ ψ χ lam) (f fbar : Jet2 → ℝ) {z : Jet2}
    (hzU₁ : projJet1 z ∈ U₁) (hdφ : totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0) :
    prolongContactMat f fbar φ ψ χ lam z 1 1 ≠ 0 ∧
      inStructureGroupG (prolongContactMat f fbar φ ψ χ lam z) := by
  have hdet := prolongContactMat_det_identity hct f fbar hzU₁ hdφ
  have hdet_ne :
      (Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ, ψ, χ] i) (projJet1 z)).det ≠ 0 :=
    hct.det_ne_zero (projJet1 z) hzU₁
  have ha3_ne : prolongContactMat f fbar φ ψ χ lam z 1 1 ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hdet; exact hdet_ne hdet.symm
  have hlam_ne : lam (projJet1 z) ≠ 0 := hct.lam_ne_zero (projJet1 z) hzU₁
  have ha6 := prolongContactMat_a6_eq f fbar φ ψ χ lam hdφ
  refine ⟨ha3_ne, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change lam (projJet1 z) * prolongContactMat f fbar φ ψ χ lam z 1 1 *
    prolongContactMat f fbar φ ψ χ lam z 2 2 * totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0
  rw [ha6]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam_ne ha3_ne) (div_ne_zero ha3_ne hdφ)) hdφ

private theorem jet2Partial_eq_fderiv_single {g : Jet2 → ℝ} {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    jet2Partial i g z = fderiv ℝ g z (Pi.single i 1) := by
  rw [jet2Partial_eq_deriv]
  have hline : HasDerivAt (jet2Line z i) (Pi.single i (1 : ℝ)) 0 := by
    have hfn : jet2Line z i = fun t : ℝ ↦ z + t • Pi.single i (1 : ℝ) := by
      funext t j
      by_cases hji : j = i
      · subst hji; simp [jet2Line_apply_self]
      · simp [hji]
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z
  have hg0 : HasFDerivAt g (fderiv ℝ g z) (jet2Line z i 0) := by
    simpa only [jet2Line_zero] using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt (0 : ℝ) hline).deriv

private theorem fderiv_eq_sum_baseCoframe (f g : Jet2 → ℝ) {z : Jet2}
    (hg : DifferentiableAt ℝ g z) (v : Jet2) :
    fderiv ℝ g z v =
      partialU g z * baseCoframe f 0 z (fun _ ↦ v) +
      partialP g z * baseCoframe f 1 z (fun _ ↦ v) +
      partialQ g z * baseCoframe f 2 z (fun _ ↦ v) +
      totalDeriv f g z * baseCoframe f 3 z (fun _ ↦ v) := by
  have hv : v = ∑ k : Fin 4, v k • Pi.single k (1 : ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hfd : fderiv ℝ g z v = ∑ k : Fin 4, v k * jet2Partial k g z := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, jet2Partial_eq_fderiv_single hg k]
  rw [hfd, Fin.sum_univ_four]
  simp only [baseCoframe_apply_vec, totalDeriv_def, partialX_def, partialU_def,
    partialP_def, partialQ_def]
  ring

private theorem contDiffAt_projJet1 (z : Jet2) : ContDiffAt ℝ ∞ projJet1 z := by
  refine contDiff_pi.mpr (fun i ↦ ?_) |>.contDiffAt
  fin_cases i <;>
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) _).contDiff

private theorem contDiffAt_jet2Partial {g : Jet2 → ℝ} {z : Jet2}
    (hg : ContDiffAt ℝ ∞ g z) (i : Fin 4) :
    ContDiffAt ℝ ∞ (jet2Partial i g) z := by
  rw [contDiffAt_infty]
  intro k
  have hg_k : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) g z :=
    hg.of_le (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
  obtain ⟨U, hU, hgon⟩ := hg_k.contDiffOn (m := ((k + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp hU
  have hgonV : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) g V := hgon.mono hVsub
  have hev : (fun y ↦ fderiv ℝ g y (Pi.single i 1)) =ᶠ[𝓝 z] jet2Partial i g := by
    filter_upwards [hVopen.mem_nhds hzV] with y hy
    have hd : DifferentiableAt ℝ g y :=
      (hgonV.differentiableOn (by norm_cast)).differentiableAt (hVopen.mem_nhds hy)
    exact (jet2Partial_eq_fderiv_single hd i).symm
  have hfd : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ g) V :=
    hgonV.fderiv_of_isOpen hVopen (m := k) (by norm_cast)
  have hcomp : ContDiffAt ℝ (k : ℕ∞ω) (fun y ↦ fderiv ℝ g y (Pi.single i 1)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Jet2)).contDiff.comp_contDiffOn
      hfd).contDiffAt (hVopen.mem_nhds hzV)
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Fundamental Cartan pullback identity $\Phi^* \bar{\omega}^i = \sum_j S_{ij} \omega^j$
(equation `(2.5)`) for the first prolongation $\Phi$ of a contact transformation
$(\varphi, \psi, \chi)$ along $u''' = f \mapsto \bar{u}''' = \bar{f}$. -/
theorem prolongContact_pullback_baseCoframe {U₁ : Set Jet1} {φ ψ χ lam : Jet1 → ℝ}
    (hct : IsContactTransOn U₁ φ ψ χ lam) {f : Jet2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (fbar : Jet2 → ℝ) {z : Jet2} (hzU₁ : projJet1 z ∈ U₁)
    (hdφ : totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0)
    (hfbar :
      let φt : Jet2 → ℝ := fun y ↦ φ (projJet1 y)
      let χt : Jet2 → ℝ := fun y ↦ χ (projJet1 y)
      let η : Jet2 → ℝ := fun y ↦ totalDeriv f χt y / totalDeriv f φt y
      fbar (prolongContact f φt (fun y ↦ ψ (projJet1 y)) χt z) =
        totalDeriv f η z / totalDeriv f φt z) :
    let φt : Jet2 → ℝ := fun y ↦ φ (projJet1 y)
    let ψt : Jet2 → ℝ := fun y ↦ ψ (projJet1 y)
    let χt : Jet2 → ℝ := fun y ↦ χ (projJet1 y)
    let Φ : Jet2 → Jet2 := prolongContact f φt ψt χt
    let S : Matrix (Fin 4) (Fin 4) ℝ := prolongContactMat f fbar φ ψ χ lam z
    S 2 2 = S 1 1 / totalDeriv f φt z ∧
    S 1 1 * lam (projJet1 z) * totalDeriv f φt z =
      (Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ, ψ, χ] i) (projJet1 z)).det ∧
    S 1 1 ≠ 0 ∧
    inStructureGroupG S ∧
    ∀ (i : Fin 4) (v : Jet2),
      baseCoframe fbar i (Φ z) (fun _ ↦ fderiv ℝ Φ z v) =
        ∑ j : Fin 4, S i j * baseCoframe f j z (fun _ ↦ v) := by
  let φt : Jet2 → ℝ := fun y ↦ φ (projJet1 y)
  let ψt : Jet2 → ℝ := fun y ↦ ψ (projJet1 y)
  let χt : Jet2 → ℝ := fun y ↦ χ (projJet1 y)
  let η : Jet2 → ℝ := fun y ↦ totalDeriv f χt y / totalDeriv f φt y
  let Φ : Jet2 → Jet2 := prolongContact f φt ψt χt
  let S : Matrix (Fin 4) (Fin 4) ℝ := prolongContactMat f fbar φ ψ χ lam z
  obtain ⟨ha3_ne, hG⟩ := prolongContactMat_inStructureGroupG hct f fbar hzU₁ hdφ
  refine ⟨prolongContactMat_a6_eq f fbar φ ψ χ lam hdφ,
    prolongContactMat_det_identity hct f fbar hzU₁ hdφ, ha3_ne, hG, ?_⟩
  have hcd_φ : ContDiffAt ℝ ∞ φt z :=
    (hct.smooth_φ.contDiffAt (hct.open_domain.mem_nhds hzU₁)).comp z (contDiffAt_projJet1 z)
  have hcd_ψ : ContDiffAt ℝ ∞ ψt z :=
    (hct.smooth_ψ.contDiffAt (hct.open_domain.mem_nhds hzU₁)).comp z (contDiffAt_projJet1 z)
  have hcd_χ : ContDiffAt ℝ ∞ χt z :=
    (hct.smooth_χ.contDiffAt (hct.open_domain.mem_nhds hzU₁)).comp z (contDiffAt_projJet1 z)
  have hcd_td : ∀ {g : Jet2 → ℝ}, ContDiffAt ℝ ∞ g z → ContDiffAt ℝ ∞ (totalDeriv f g) z := by
    intro g hg
    have hpc : ContDiffAt ℝ ∞ pCoord z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.contDiffAt
    have hqc : ContDiffAt ℝ ∞ qCoord z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff.contDiffAt
    exact (((contDiffAt_jet2Partial hg 0).add (hpc.mul (contDiffAt_jet2Partial hg 1))).add
      (hqc.mul (contDiffAt_jet2Partial hg 2))).add (hf.contDiffAt.mul (contDiffAt_jet2Partial hg 3))
  have hcd_η : ContDiffAt ℝ ∞ η z := (hcd_td hcd_χ).div (hcd_td hcd_φ) hdφ
  have hdiff_φ : DifferentiableAt ℝ φt z := hcd_φ.differentiableAt (by decide)
  have hdiff_ψ : DifferentiableAt ℝ ψt z := hcd_ψ.differentiableAt (by decide)
  have hdiff_χ : DifferentiableAt ℝ χt z := hcd_χ.differentiableAt (by decide)
  have hdiff_η : DifferentiableAt ℝ η z := hcd_η.differentiableAt (by decide)
  have hdiff_comp : ∀ k : Fin 4, DifferentiableAt ℝ (fun y ↦ Φ y k) z := by
    intro k; fin_cases k <;> assumption
  have hfd_Φ : ∀ (v : Jet2) (k : Fin 4),
      fderiv ℝ Φ z v k = fderiv ℝ (fun y ↦ Φ y k) z v := fun v k ↦ by
    rw [fderiv_pi hdiff_comp, ContinuousLinearMap.pi_apply]
  have hfd_Φ0 : ∀ v : Jet2,
      fderiv ℝ (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
        (fun y ↦ χ (projJet1 y))) z v 0 = fderiv ℝ φt z v := fun v ↦ hfd_Φ v 0
  have hfd_Φ1 : ∀ v : Jet2,
      fderiv ℝ (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
        (fun y ↦ χ (projJet1 y))) z v 1 = fderiv ℝ ψt z v := fun v ↦ hfd_Φ v 1
  have hfd_Φ2 : ∀ v : Jet2,
      fderiv ℝ (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
        (fun y ↦ χ (projJet1 y))) z v 2 = fderiv ℝ χt z v := fun v ↦ hfd_Φ v 2
  have hfd_Φ3 : ∀ v : Jet2,
      fderiv ℝ (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
        (fun y ↦ χ (projJet1 y))) z v 3 = fderiv ℝ η z v := fun v ↦ hfd_Φ v 3
  have hc_du : partialU ψt z - χt z * partialU φt z = lam (projJet1 z) := by
    rw [partialU_comp_projJet1, partialU_comp_projJet1]
    exact hct.contact_du (projJet1 z) hzU₁
  have hc_dp : partialP ψt z - χt z * partialP φt z = 0 := by
    rw [partialP_comp_projJet1, partialP_comp_projJet1]
    exact hct.contact_dp (projJet1 z) hzU₁
  have hc_td : totalDeriv f ψt z - χt z * totalDeriv f φt z = 0 := by
    rw [totalDeriv_comp_projJet1, totalDeriv_comp_projJet1]
    have hdx := hct.contact_dx (projJet1 z) hzU₁
    have hdu := hct.contact_du (projJet1 z) hzU₁
    have hdp := hct.contact_dp (projJet1 z) hzU₁
    have hp : projJet1 z 2 = pCoord z := rfl
    have hχ : χt z = χ (projJet1 z) := rfl
    rw [hχ]
    linear_combination hdx + pCoord z * hdu + qCoord z * hdp - lam (projJet1 z) * hp
  have hdφt : totalDeriv f φt z ≠ 0 := hdφ
  have hη_td : totalDeriv f χt z - η z * totalDeriv f φt z = 0 := by
    change totalDeriv f χt z - (totalDeriv f χt z / totalDeriv f φt z) * totalDeriv f φt z = 0
    field_simp; ring
  have hfbar_td : totalDeriv f η z - fbar (Φ z) * totalDeriv f φt z = 0 := by
    change totalDeriv f η z - fbar (prolongContact f φt ψt χt z) * totalDeriv f φt z = 0
    rw [hfbar]; field_simp; ring
  intro i v
  rw [Fin.sum_univ_four]
  fin_cases i
  · simp only [baseCoframe_apply_vec, hfd_Φ1, hfd_Φ0]
    have hpΦ : pCoord (Φ z) = χt z := rfl
    rw [hpΦ, fderiv_eq_sum_baseCoframe f ψt hdiff_ψ v, fderiv_eq_sum_baseCoframe f φt hdiff_φ v,
      partialQ_comp_projJet1, partialQ_comp_projJet1]
    change (partialU ψt z * baseCoframe f 0 z (fun _ ↦ v) +
        partialP ψt z * baseCoframe f 1 z (fun _ ↦ v) +
        0 * baseCoframe f 2 z (fun _ ↦ v) +
        totalDeriv f ψt z * baseCoframe f 3 z (fun _ ↦ v)) -
      χt z * (partialU φt z * baseCoframe f 0 z (fun _ ↦ v) +
        partialP φt z * baseCoframe f 1 z (fun _ ↦ v) +
        0 * baseCoframe f 2 z (fun _ ↦ v) +
        totalDeriv f φt z * baseCoframe f 3 z (fun _ ↦ v)) =
      lam (projJet1 z) * baseCoframe f 0 z (fun _ ↦ v) +
      0 * baseCoframe f 1 z (fun _ ↦ v) + 0 * baseCoframe f 2 z (fun _ ↦ v) +
      0 * baseCoframe f 3 z (fun _ ↦ v)
    linear_combination baseCoframe f 0 z (fun _ ↦ v) * hc_du +
      baseCoframe f 1 z (fun _ ↦ v) * hc_dp + baseCoframe f 3 z (fun _ ↦ v) * hc_td
  · simp only [baseCoframe_apply_vec, hfd_Φ2, hfd_Φ0]
    have hqΦ : qCoord (Φ z) = η z := rfl
    rw [hqΦ, fderiv_eq_sum_baseCoframe f χt hdiff_χ v, fderiv_eq_sum_baseCoframe f φt hdiff_φ v,
      partialQ_comp_projJet1, partialQ_comp_projJet1]
    change (partialU χt z * baseCoframe f 0 z (fun _ ↦ v) +
        partialP χt z * baseCoframe f 1 z (fun _ ↦ v) +
        0 * baseCoframe f 2 z (fun _ ↦ v) +
        totalDeriv f χt z * baseCoframe f 3 z (fun _ ↦ v)) -
      η z * (partialU φt z * baseCoframe f 0 z (fun _ ↦ v) +
        partialP φt z * baseCoframe f 1 z (fun _ ↦ v) +
        0 * baseCoframe f 2 z (fun _ ↦ v) +
        totalDeriv f φt z * baseCoframe f 3 z (fun _ ↦ v)) =
      (partialU χt z - η z * partialU φt z) * baseCoframe f 0 z (fun _ ↦ v) +
      (partialP χt z - η z * partialP φt z) * baseCoframe f 1 z (fun _ ↦ v) +
      0 * baseCoframe f 2 z (fun _ ↦ v) + 0 * baseCoframe f 3 z (fun _ ↦ v)
    linear_combination baseCoframe f 3 z (fun _ ↦ v) * hη_td
  · simp only [baseCoframe_apply_vec, hfd_Φ3, hfd_Φ0]
    rw [fderiv_eq_sum_baseCoframe f η hdiff_η v, fderiv_eq_sum_baseCoframe f φt hdiff_φ v,
      partialQ_comp_projJet1]
    change (partialU η z * baseCoframe f 0 z (fun _ ↦ v) +
        partialP η z * baseCoframe f 1 z (fun _ ↦ v) +
        partialQ η z * baseCoframe f 2 z (fun _ ↦ v) +
        totalDeriv f η z * baseCoframe f 3 z (fun _ ↦ v)) -
      fbar (Φ z) * (partialU φt z * baseCoframe f 0 z (fun _ ↦ v) +
        partialP φt z * baseCoframe f 1 z (fun _ ↦ v) +
        0 * baseCoframe f 2 z (fun _ ↦ v) +
        totalDeriv f φt z * baseCoframe f 3 z (fun _ ↦ v)) =
      (partialU η z - fbar (Φ z) * partialU φt z) * baseCoframe f 0 z (fun _ ↦ v) +
      (partialP η z - fbar (Φ z) * partialP φt z) * baseCoframe f 1 z (fun _ ↦ v) +
      partialQ η z * baseCoframe f 2 z (fun _ ↦ v) + 0 * baseCoframe f 3 z (fun _ ↦ v)
    linear_combination baseCoframe f 3 z (fun _ ↦ v) * hfbar_td
  · simp only [baseCoframe_apply_vec, hfd_Φ0]
    rw [fderiv_eq_sum_baseCoframe f φt hdiff_φ v, partialQ_comp_projJet1]
    change partialU φt z * baseCoframe f 0 z (fun _ ↦ v) +
      partialP φt z * baseCoframe f 1 z (fun _ ↦ v) +
      0 * baseCoframe f 2 z (fun _ ↦ v) +
      totalDeriv f φt z * baseCoframe f 3 z (fun _ ↦ v) =
      partialU φt z * baseCoframe f 0 z (fun _ ↦ v) +
      partialP φt z * baseCoframe f 1 z (fun _ ↦ v) +
      0 * baseCoframe f 2 z (fun _ ↦ v) +
      totalDeriv f φt z * baseCoframe f 3 z (fun _ ↦ v)
    rfl

/-! ### 2. Structure group reductions `G → G₁ → G₂ → G₃ → G₄ → G₅` & torsion `(2.7)`–`(2.34)` -/

/-- Essential torsion $T^1_{24} = -a_1 / (a_3 a_9)$ of Iteration 1 (eq. `(2.7)`). -/
def torsionT1_24 (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(S 0 0 / (S 1 1 * S 3 3))

/-- Essential torsion $T^2_{34} = -a_3 / (a_6 a_9)$ of Iteration 1 (eq. `(2.7)`). -/
def torsionT2_34 (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(S 1 1 / (S 2 2 * S 3 3))

/-- Essential torsion $T^3_{34} = (a_3^2 I_1 - 3 a_1 a_5 + 3 a_2 a_3) / (a_1 a_3)$ of
Iteration 2. -/
def torsionT3_34 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (S 1 1 ^ 2 * invI1 f z - 3 * S 0 0 * S 2 1 + 3 * S 1 0 * S 1 1) / (S 0 0 * S 1 1)

/-- Essential torsion $T^3_{24} = (a_3^2 I_2 - 2 a_1 a_4 + a_2^2) / a_1^2$ of Iteration 3. -/
def torsionT3_24 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (S 1 1 ^ 2 * invI2 f z - 2 * S 0 0 * S 2 0 + S 1 0 ^ 2) / S 0 0 ^ 2

/-- Essential torsion $T^3_{14} = (a_3^3 / a_1^3) I_3$ of Iteration 4 (eq. `(2.18)`). -/
def torsionT3_14 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (S 1 1 ^ 3 / S 0 0 ^ 3) * invI3 f z

/-- Essential torsion $T^2_{23} = J_3 (I_4 - a_8) / a_1$ of Iteration 5 (eq. `(2.23)`). -/
def torsionT2_23 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  invJ3 f z * (invI4 f z - S 3 1) / S 0 0

/-- Essential torsion $T^2_{24} = (a_1 I_5 - a_2) / a_1$ of Iteration 5 (eq. `(2.23)`). -/
def torsionT2_24 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (S 0 0 * invI5 f z - S 1 0) / S 0 0

/-- Essential torsion $T^3_{23} = I_6 / a_1$ (mod $T^2_{23}$) of Iteration 5 (eq. `(2.23)`). -/
def torsionT3_23 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / S 0 0) * invI6 f z

/-- Essential torsion $T^2_{13} = (I_7 - a_7) / a_1$ of Iteration 6 (eq. `(2.27)`). -/
def torsionT2_13 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (invI7 f z - S 3 0) / S 0 0

/-- Essential torsion $T^4_{23} = -(J_3^3 / a_1^2) I_8$ of Iteration 6 (eq. `(2.27)`). -/
def torsionT4_23 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(invJ3 f z ^ 3 / S 0 0 ^ 2) * invI8 f z

/-- Essential torsion $T^2_{14} = -I_9 / (2 J_3^2)$ of eq. `(2.33)`. -/
def torsionT2_14 (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  -(1 / (2 * invJ3 f z ^ 2)) * invI9 f z

/-- Essential torsion $T^4_{12} = I_{10} / a_1^2$ of eq. `(2.33)`. -/
def torsionT4_12 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / S 0 0 ^ 2) * invI10 f z

/-- Essential torsion $T^4_{14} = I_{11} / (a_1 J_3)$ of eq. `(2.33)`. -/
def torsionT4_14 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / (S 0 0 * invJ3 f z)) * invI11 f z

/-- Essential torsion $T^3_{12} = I_{12} / (18 a_1 J_3^2)$ of eq. `(2.33)`. -/
def torsionT3_12 (f : Jet2 → ℝ) (z : Jet2) (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / (18 * S 0 0 * invJ3 f z ^ 2)) * invI12 f z

private theorem diag_ne_zero_of_inG {S : Matrix (Fin 4) (Fin 4) ℝ} (hG : inStructureGroupG S) :
    S 0 0 ≠ 0 ∧ S 1 1 ≠ 0 ∧ S 2 2 ≠ 0 ∧ S 3 3 ≠ 0 := by
  have hprod : S 0 0 * S 1 1 * S 2 2 * S 3 3 ≠ 0 := hG.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [h, zero_mul, zero_mul, zero_mul] at hprod; exact hprod rfl
  · intro h; rw [h, mul_zero, zero_mul, zero_mul] at hprod; exact hprod rfl
  · intro h; rw [h, mul_zero, zero_mul] at hprod; exact hprod rfl
  · intro h; rw [h, mul_zero] at hprod; exact hprod rfl

private theorem eq_of_pow_three_eq {x y : ℝ} (h : x ^ 3 = y ^ 3) : x = y := by
  have hc := congrArg realCbrt h
  simpa only [realCbrt_pow_three_left] using hc

/-- Reduction `G → G₁` (eq. `(2.8)`): `S ∈ G₁` iff $T^1_{24} = -1$ and $T^2_{34} = -1$. -/
theorem inStructureGroupG1_iff_torsion {S : Matrix (Fin 4) (Fin 4) ℝ} (hG : inStructureGroupG S) :
    inStructureGroupG1 S ↔ torsionT1_24 S = -1 ∧ torsionT2_34 S = -1 := by
  obtain ⟨ha1, ha3, ha6, ha9⟩ := diag_ne_zero_of_inG hG
  refine ⟨fun ⟨_, h6, h9⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · change -(S 0 0 / (S 1 1 * S 3 3)) = -1; rw [h9]; field_simp
    · change -(S 1 1 / (S 2 2 * S 3 3)) = -1; rw [h6, h9]; field_simp
  · change -(S 0 0 / (S 1 1 * S 3 3)) = -1 at ht1
    change -(S 1 1 / (S 2 2 * S 3 3)) = -1 at ht2
    have h9 : S 3 3 = S 0 0 / S 1 1 := by
      have h1 : S 0 0 = S 1 1 * S 3 3 := by
        have := neg_inj.mp ht1; field_simp at this; linarith
      rw [h1]; field_simp
    have h6 : S 2 2 = S 1 1 ^ 2 / S 0 0 := by
      have h2 : S 1 1 = S 2 2 * S 3 3 := by
        have := neg_inj.mp ht2; field_simp at this; linarith
      rw [h9] at h2; field_simp at h2 ⊢; linarith
    exact ⟨hG, h6, h9⟩

/-- Reduction `G₁ → G₂` (eq. `(2.12)`): for `S ∈ G₁`, `S ∈ G₂` iff $T^3_{34} = 0$. -/
theorem inStructureGroupG2_iff_torsion (f : Jet2 → ℝ) (z : Jet2) {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hG1 : inStructureGroupG1 S) :
    inStructureGroupG2 (invI1 f z) S ↔ torsionT3_34 f z S = 0 := by
  obtain ⟨ha1, ha3, _, _⟩ := diag_ne_zero_of_inG hG1.1
  have ha13 : S 0 0 * S 1 1 ≠ 0 := mul_ne_zero ha1 ha3
  refine ⟨fun ⟨_, h5⟩ ↦ ?_, fun ht ↦ ⟨hG1, ?_⟩⟩
  · change (S 1 1 ^ 2 * invI1 f z - 3 * S 0 0 * S 2 1 + 3 * S 1 0 * S 1 1) / (S 0 0 * S 1 1) = 0
    rw [h5]; field_simp; ring
  · change (S 1 1 ^ 2 * invI1 f z - 3 * S 0 0 * S 2 1 + 3 * S 1 0 * S 1 1) / (S 0 0 * S 1 1) = 0
      at ht
    rw [div_eq_zero_iff] at ht
    have hnum : S 1 1 ^ 2 * invI1 f z - 3 * S 0 0 * S 2 1 + 3 * S 1 0 * S 1 1 = 0 :=
      ht.resolve_right ha13
    field_simp; linarith

/-- Reduction `G₂ → G₃` (eq. `(2.16)`): for `S ∈ G₂`, `S ∈ G₃` iff $T^3_{24} = 0$. -/
theorem inStructureGroupG3_iff_torsion (f : Jet2 → ℝ) (z : Jet2) {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hG2 : inStructureGroupG2 (invI1 f z) S) :
    inStructureGroupG3 (invI1 f z) (invI2 f z) S ↔ torsionT3_24 f z S = 0 := by
  obtain ⟨ha1, _, _, _⟩ := diag_ne_zero_of_inG hG2.1.1
  refine ⟨fun ⟨_, h4⟩ ↦ ?_, fun ht ↦ ⟨hG2, ?_⟩⟩
  · change (S 1 1 ^ 2 * invI2 f z - 2 * S 0 0 * S 2 0 + S 1 0 ^ 2) / S 0 0 ^ 2 = 0
    rw [h4]; field_simp; ring
  · change (S 1 1 ^ 2 * invI2 f z - 2 * S 0 0 * S 2 0 + S 1 0 ^ 2) / S 0 0 ^ 2 = 0 at ht
    rw [div_eq_zero_iff] at ht
    have hnum : S 1 1 ^ 2 * invI2 f z - 2 * S 0 0 * S 2 0 + S 1 0 ^ 2 = 0 :=
      ht.resolve_right (pow_ne_zero 2 ha1)
    field_simp; linarith

/-- Reduction `G₃ → G₄` on the branch $I_3 \neq 0$ (eqs. `(2.18)`, `(2.23)`, `(2.25)`): for
`S ∈ G₃`, `S ∈ G₄` iff $T^3_{14} = 1$, $T^2_{23} = 0$, and $T^2_{24} = 0$. -/
theorem inStructureGroupG4_iff_torsion (f : Jet2 → ℝ) (z : Jet2) {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hG3 : inStructureGroupG3 (invI1 f z) (invI2 f z) S) :
    inStructureGroupG4 (invI1 f z) (invI2 f z) (invJ3 f z) (invI4 f z) (invI5 f z) S ↔
      torsionT3_14 f z S = 1 ∧ torsionT2_23 f z S = 0 ∧ torsionT2_24 f z S = 0 := by
  obtain ⟨ha1, ha3, _, _⟩ := diag_ne_zero_of_inG hG3.1.1.1
  refine ⟨fun ⟨_, hj3, h3, h2, h8⟩ ↦ ?_, fun ⟨ht1, ht2, ht3⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change (S 1 1 ^ 3 / S 0 0 ^ 3) * invI3 f z = 1
      rw [← invJ3_pow_three f z, h3]; field_simp
    · change invJ3 f z * (invI4 f z - S 3 1) / S 0 0 = 0; rw [h8]; simp
    · change (S 0 0 * invI5 f z - S 1 0) / S 0 0 = 0; rw [h2]; simp
  · change (S 1 1 ^ 3 / S 0 0 ^ 3) * invI3 f z = 1 at ht1
    change invJ3 f z * (invI4 f z - S 3 1) / S 0 0 = 0 at ht2
    change (S 0 0 * invI5 f z - S 1 0) / S 0 0 = 0 at ht3
    have hi3 : invI3 f z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ht1; norm_num at ht1
    have hj3 : invJ3 f z ≠ 0 := (invJ3_ne_zero_iff f z).mpr hi3
    have hcube : (S 1 1 * invJ3 f z) ^ 3 = S 0 0 ^ 3 := by
      have hi3j : invI3 f z = invJ3 f z ^ 3 := (invJ3_pow_three f z).symm
      rw [hi3j] at ht1; field_simp at ht1; linear_combination ht1
    have h3 : S 1 1 = S 0 0 / invJ3 f z := by
      have hlin := eq_of_pow_three_eq hcube; field_simp; linarith
    have h8 : S 3 1 = invI4 f z := by
      rw [div_eq_zero_iff, mul_eq_zero] at ht2
      linarith [(ht2.resolve_right ha1).resolve_left hj3]
    have h2 : S 1 0 = S 0 0 * invI5 f z := by
      rw [div_eq_zero_iff] at ht3; linarith [ht3.resolve_right ha1]
    exact ⟨hG3, hj3, h3, h2, h8⟩

/-- Reduction `G₄ → G₅` (eq. `(2.30)`): for `S ∈ G₄`, `S ∈ G₅` iff $T^2_{13} = 0$. -/
theorem inStructureGroupG5_iff_torsion (f : Jet2 → ℝ) (z : Jet2) {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hG4 : inStructureGroupG4 (invI1 f z) (invI2 f z) (invJ3 f z) (invI4 f z) (invI5 f z) S) :
    inStructureGroupG5 (invI1 f z) (invI2 f z) (invJ3 f z) (invI4 f z) (invI5 f z)
      (invI7 f z) S ↔ torsionT2_13 f z S = 0 := by
  obtain ⟨ha1, _, _, _⟩ := diag_ne_zero_of_inG hG4.1.1.1.1
  refine ⟨fun ⟨_, h7⟩ ↦ ?_, fun ht ↦ ⟨hG4, ?_⟩⟩
  · change (invI7 f z - S 3 0) / S 0 0 = 0; rw [h7]; simp
  · change (invI7 f z - S 3 0) / S 0 0 = 0 at ht
    rw [div_eq_zero_iff] at ht; linarith [ht.resolve_right ha1]

/-- Vanishing of the unabsorbable torsions $(T^3_{23}, T^4_{23}, T^4_{12}, T^4_{14}, T^3_{12})$
on `G₅` is equivalent to $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$. -/
theorem subbranch_torsion_vanishing_iff (f : Jet2 → ℝ) (z : Jet2) {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hG5 : inStructureGroupG5 (invI1 f z) (invI2 f z) (invJ3 f z) (invI4 f z) (invI5 f z)
      (invI7 f z) S) :
    (torsionT3_23 f z S = 0 ∧ torsionT4_23 f z S = 0 ∧ torsionT4_12 f z S = 0 ∧
      torsionT4_14 f z S = 0 ∧ torsionT3_12 f z S = 0) ↔
      invI6 f z = 0 ∧ invI8 f z = 0 ∧ invI10 f z = 0 ∧ invI11 f z = 0 ∧ invI12 f z = 0 := by
  obtain ⟨ha1, _, _, _⟩ := diag_ne_zero_of_inG hG5.1.1.1.1.1
  have hj3 : invJ3 f z ≠ 0 := hG5.1.2.1
  simp only [torsionT3_23, torsionT4_23, torsionT4_12, torsionT4_14, torsionT3_12,
    mul_eq_zero, div_eq_zero_iff, neg_eq_zero, one_ne_zero, false_or, ha1, hj3,
    pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]

/-! ### 3. Five-dimensional prolonged `e`-structure `(2.35)` and structure equations `(2.36)` -/

/-- Change-of-coframe matrix expressing $(\omega^1, \omega^2, \omega^3, \omega^4, da_1)^T$ in
terms of the coordinate differentials $(dx, du, dp, dq, da_1)^T$ at `z : Jet2`. -/
def baseCoframe5ChangeMat (f : Jet2 → ℝ) (z : Jet2) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-pCoord z, 1, 0, 0, 0;
     -qCoord z, 0, 1, 0, 0;
     -f z,      0, 0, 1, 0;
     1,         0, 0, 0, 0;
     0,         0, 0, 0, 1]

/-- Five-dimensional prolonged `e`-structure coframe matrix of equation `(2.35)` expressing
$(\theta^1, \theta^2, \theta^3, \theta^4, \pi'^1)^T$ in terms of
$(\omega^1, \omega^2, \omega^3, \omega^4, da_1)^T$. -/
def prolongedCoframeMat (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a₁, 0, 0, 0, 0;
     a₁ * invI5 f z, a₁ / invJ3 f z, 0, 0, 0;
     (invI5 f z ^ 2 / 2 + invI2 f z / (2 * invJ3 f z ^ 2)) * a₁,
       (invI5 f z / invJ3 f z + invI1 f z / (3 * invJ3 f z ^ 2)) * a₁,
       a₁ / invJ3 f z ^ 2, 0, 0;
     invI7 f z, invI4 f z, 0, invJ3 f z, 0;
     invQ f z, invI7 f z / invJ3 f z - invI4 f z * invI5 f z, 0,
       -invI5 f z * invJ3 f z, 1 / a₁]

/-- Project a prolonged point `(x, u, p, q, a₁) : Fin 5 → ℝ` onto `Jet2`. -/
def projProlongedJet2 (y : Fin 5 → ℝ) : Jet2 :=
  mkJet2 (y 0) (y 1) (y 2) (y 3)

/-- The `i`-th 1-form of the prolonged `e`-structure `(2.35)` on `Fin 5 → ℝ`. -/
def prolongedForm (f : Jet2 → ℝ) (i : Fin 5) (y : Fin 5 → ℝ) :
    (Fin 5 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  let M := prolongedCoframeMat f (projProlongedJet2 y) (y 4) *
    baseCoframe5ChangeMat f (projProlongedJet2 y)
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 5 → ℝ) ℝ (0 : Fin 1)
    (∑ k : Fin 5, M i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k)

/-- Right-hand side of the Maurer–Cartan structure equations `(2.36)` evaluated on a pair of
tangent vectors `![v, w]` on `Fin 5 → ℝ`. -/
def prolongedStructureRHS (K : ℝ)
    (θ : Fin 5 → (Fin 5 → ℝ) → (Fin 5 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)
    (i : Fin 5) (y : Fin 5 → ℝ) (v w : Fin 5 → ℝ) : ℝ :=
  let wedge (α β : (Fin 5 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) : ℝ :=
    α (fun _ ↦ v) * β (fun _ ↦ w) - α (fun _ ↦ w) * β (fun _ ↦ v)
  match i with
  | 0 => wedge (θ 4 y) (θ 0 y) - wedge (θ 1 y) (θ 3 y)
  | 1 => wedge (θ 4 y) (θ 1 y) - (K / 2) * wedge (θ 0 y) (θ 3 y) - wedge (θ 2 y) (θ 3 y)
  | 2 => wedge (θ 4 y) (θ 2 y) + wedge (θ 0 y) (θ 3 y) - (K / 2) * wedge (θ 1 y) (θ 3 y)
  | 3 => 0
  | 4 => 0

private def ofSubsingletonCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ContinuousAlternatingMap.opNorm_le_iff (norm_nonneg f)]
      intro v
      rw [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact f.le_opNorm (v 0))

private theorem fderiv_proj5 (k : Fin 5) (y : Fin 5 → ℝ) :
    fderiv ℝ (fun q : Fin 5 → ℝ ↦ q k) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k).fderiv

private theorem ofSubsingleton_apply_zero (f : (Fin 5 → ℝ) →L[ℝ] ℝ)
    (v : Fin 1 → Fin 5 → ℝ) :
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 5 → ℝ) ℝ (0 : Fin 1) f v = f (v 0) := rfl

/-- First Maurer–Cartan structure equation $d\theta^1 = \pi'^1 \wedge \theta^1 - \theta^2 \wedge
\theta^4$ of `(2.36)` holds on `Fin 5 → ℝ` whenever $J_3 \neq 0$ and $a_1 \neq 0$. -/
theorem extDeriv_prolongedForm_zero (f : Jet2 → ℝ) {y : Fin 5 → ℝ}
    (hj3 : invJ3 f (projProlongedJet2 y) ≠ 0) (ha1 : y 4 ≠ 0) (v w : Fin 5 → ℝ) :
    extDeriv (prolongedForm f 0) y ![v, w] =
      prolongedStructureRHS (invK f (projProlongedJet2 y)) (prolongedForm f) 0 y v w := by
  have h0 : prolongedForm f 0 = fun q : Fin 5 → ℝ ↦
      ofSubsingletonCLM (Fin 5 → ℝ)
        ((-q 4 * q 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 +
          q 4 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1) := by
    funext q
    simp only [prolongedForm, ofSubsingletonCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five, prolongedCoframeMat,
      baseCoframe5ChangeMat, projProlongedJet2, mkJet2_p, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ext u; simp
  rw [h0, TauCeti.extDeriv_apply_pair_of_differentiableAt]
  · simp only [prolongedStructureRHS, prolongedForm, ofSubsingletonCLM,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ofSubsingleton_apply_zero,
      Fin.sum_univ_five, prolongedCoframeMat, baseCoframe5ChangeMat, projProlongedJet2, mkJet2_p,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    have hd_a1 : ∀ k : Fin 5, DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ q k) y :=
      fun k ↦ (differentiable_apply k).differentiableAt
    have hfderiv : ∀ u : Fin 5 → ℝ,
        fderiv ℝ (fun q : Fin 5 → ℝ ↦ (-q 4 * q 2) * u 0 + q 4 * u 1) y =
          ((-y 2 * u 0 + u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 +
            (-y 4 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) := by
      intro u
      have h1 := (hd_a1 4).hasFDerivAt.mul (hd_a1 2).hasFDerivAt
      rw [fderiv_proj5, fderiv_proj5] at h1
      have h2 := ((h1.neg.mul_const (u 0)).add ((hd_a1 4).hasFDerivAt.mul_const (u 1))).fderiv
      rw [fderiv_proj5] at h2
      have hfn : (fun q : Fin 5 → ℝ ↦ (-q 4 * q 2) * u 0 + q 4 * u 1) =
          ((fun q : Fin 5 → ℝ ↦
              (-((fun q : Fin 5 → ℝ ↦ q 4) * (fun q : Fin 5 → ℝ ↦ q 2))) q * u 0) +
            (fun q : Fin 5 → ℝ ↦ q 4 * u 1)) := by
        funext q; simp
      rw [hfn, h2]
      ext z; simp; ring
    change (fderiv ℝ (fun q : Fin 5 → ℝ ↦ (-q 4 * q 2) * w 0 + q 4 * w 1) y) v -
      (fderiv ℝ (fun q : Fin 5 → ℝ ↦ (-q 4 * q 2) * v 0 + q 4 * v 1) y) w = _
    rw [hfderiv w, hfderiv v]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hj3' : invJ3 f (mkJet2 (y 0) (y 1) (y 2) (y 3)) ≠ 0 := hj3
    field_simp; ring
  · refine (ofSubsingletonCLM (Fin 5 → ℝ)).differentiableAt.comp y ?_
    exact (((((differentiable_apply 4).differentiableAt.neg).mul
      (differentiable_apply 2).differentiableAt).smul_const _).add
      ((differentiable_apply 4).differentiableAt.smul_const _))

/-- Complete Maurer–Cartan structure equations `(2.36)` on the five-symmetry canonical form
$L_{5;1}$ ($\bar{u}''' = s\bar{u}' + \bar{u}$) for `a₁ ≠ 0`. -/
theorem extDeriv_prolongedForm_canonicalL51 (s : ℝ) {y : Fin 5 → ℝ} (ha1 : y 4 ≠ 0)
    (v w : Fin 5 → ℝ) :
    ∀ i : Fin 5,
      extDeriv (prolongedForm (canonicalL51 s) i) y ![v, w] =
        prolongedStructureRHS (invK (canonicalL51 s) (projProlongedJet2 y))
          (prolongedForm (canonicalL51 s)) i y v w := by
  intro i
  fin_cases i
  · exact extDeriv_prolongedForm_zero (canonicalL51 s)
      (by rw [invJ3_canonicalL51]; exact neg_ne_zero.mpr one_ne_zero) ha1 v w
  · change extDeriv (prolongedForm (canonicalL51 s) 1) y ![v, w] =
      prolongedStructureRHS (invK (canonicalL51 s) (projProlongedJet2 y))
        (prolongedForm (canonicalL51 s)) 1 y v w
    have h1 : prolongedForm (canonicalL51 s) 1 = fun q : Fin 5 → ℝ ↦
        ofSubsingletonCLM (Fin 5 → ℝ)
          ((q 4 * q 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 -
            q 4 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) := by
      funext q
      simp only [prolongedForm, ofSubsingletonCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five, prolongedCoframeMat,
        baseCoframe5ChangeMat, invI5_canonicalL51, invJ3_canonicalL51, projProlongedJet2,
        mkJet2_q, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      congr 1; ext u
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [h1, TauCeti.extDeriv_apply_pair_of_differentiableAt]
    · simp only [prolongedStructureRHS, prolongedForm, ofSubsingletonCLM,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ofSubsingleton_apply_zero,
        invK_canonicalL51, Fin.sum_univ_five, prolongedCoframeMat, baseCoframe5ChangeMat,
        invI1_canonicalL51, invI2_canonicalL51, invI4_canonicalL51, invI5_canonicalL51,
        invI7_canonicalL51, invJ3_canonicalL51, invQ_canonicalL51, canonicalL51_def,
        projProlongedJet2, mkJet2_u, mkJet2_p, mkJet2_q, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hd_a1 : ∀ k : Fin 5, DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ q k) y :=
        fun k ↦ (differentiable_apply k).differentiableAt
      have hfderiv : ∀ u : Fin 5 → ℝ,
          fderiv ℝ (fun q : Fin 5 → ℝ ↦ q 4 * q 3 * u 0 - q 4 * u 2) y =
            ((y 3 * u 0 - u 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 +
              (y 4 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3) := by
        intro u
        have h1d := (hd_a1 4).hasFDerivAt.mul (hd_a1 3).hasFDerivAt
        rw [fderiv_proj5, fderiv_proj5] at h1d
        have h2 := ((h1d.mul_const (u 0)).sub ((hd_a1 4).hasFDerivAt.mul_const (u 2))).fderiv
        rw [fderiv_proj5] at h2
        have hfn : (fun q : Fin 5 → ℝ ↦ q 4 * q 3 * u 0 - q 4 * u 2) =
            ((fun q : Fin 5 → ℝ ↦
                ((fun q : Fin 5 → ℝ ↦ q 4) * (fun q : Fin 5 → ℝ ↦ q 3)) q * u 0) -
              (fun q : Fin 5 → ℝ ↦ q 4 * u 2)) := by
          funext q; simp
        rw [hfn, h2]; ext z; simp; ring
      change (fderiv ℝ (fun q : Fin 5 → ℝ ↦ q 4 * q 3 * w 0 - q 4 * w 2) y) v -
        (fderiv ℝ (fun q : Fin 5 → ℝ ↦ q 4 * q 3 * v 0 - q 4 * v 2) y) w = _
      rw [hfderiv w, hfderiv v]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp; ring
    · refine (ofSubsingletonCLM (Fin 5 → ℝ)).differentiableAt.comp y ?_
      exact ((((differentiable_apply 4).differentiableAt.mul
        (differentiable_apply 3).differentiableAt).smul_const _).sub
        ((differentiable_apply 4).differentiableAt.smul_const _))
  · change extDeriv (prolongedForm (canonicalL51 s) 2) y ![v, w] =
      prolongedStructureRHS (invK (canonicalL51 s) (projProlongedJet2 y))
        (prolongedForm (canonicalL51 s)) 2 y v w
    have h2 : prolongedForm (canonicalL51 s) 2 = fun q : Fin 5 → ℝ ↦
        ofSubsingletonCLM (Fin 5 → ℝ)
          ((q 4 * (-s * q 2 / 2 - q 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0 -
            (s * q 4 / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 +
            q 4 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 3) := by
      funext q
      simp only [prolongedForm, ofSubsingletonCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five, prolongedCoframeMat,
        baseCoframe5ChangeMat, invI1_canonicalL51, invI2_canonicalL51, invI5_canonicalL51,
        invJ3_canonicalL51, canonicalL51_def, projProlongedJet2, mkJet2_u, mkJet2_p,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons]
      congr 1; ext u
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [h2, TauCeti.extDeriv_apply_pair_of_differentiableAt]
    · simp only [prolongedStructureRHS, prolongedForm, ofSubsingletonCLM,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ofSubsingleton_apply_zero,
        invK_canonicalL51, Fin.sum_univ_five, prolongedCoframeMat, baseCoframe5ChangeMat,
        invI1_canonicalL51, invI2_canonicalL51, invI4_canonicalL51, invI5_canonicalL51,
        invI7_canonicalL51, invJ3_canonicalL51, invQ_canonicalL51, canonicalL51_def,
        projProlongedJet2, mkJet2_u, mkJet2_p, mkJet2_q, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hd_a1 : ∀ k : Fin 5, DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ q k) y :=
        fun k ↦ (differentiable_apply k).differentiableAt
      have hfderiv : ∀ u : Fin 5 → ℝ,
          fderiv ℝ (fun q : Fin 5 → ℝ ↦
              q 4 * (-s * q 2 / 2 - q 1) * u 0 - s * q 4 / 2 * u 1 + q 4 * u 3) y =
            (((-s * y 2 / 2 - y 1) * u 0 - s / 2 * u 1 + u 3) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 +
              (-y 4 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 1 +
              (-(s / 2) * y 4 * u 0) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) := by
        intro u
        have h1d := (hd_a1 4).hasFDerivAt.mul
          ((((hd_a1 2).hasFDerivAt.const_mul (-s)).mul_const (2 : ℝ)⁻¹).sub (hd_a1 1).hasFDerivAt)
        rw [fderiv_proj5, fderiv_proj5, fderiv_proj5] at h1d
        have h2 := (((h1d.mul_const (u 0)).sub
          ((((hd_a1 4).hasFDerivAt.const_mul s).mul_const (2 : ℝ)⁻¹).mul_const (u 1))).add
          ((hd_a1 4).hasFDerivAt.mul_const (u 3))).fderiv
        rw [fderiv_proj5] at h2
        have hfn : (fun q : Fin 5 → ℝ ↦
            q 4 * (-s * q 2 / 2 - q 1) * u 0 - s * q 4 / 2 * u 1 + q 4 * u 3) =
            (((fun q : Fin 5 → ℝ ↦
                ((fun q : Fin 5 → ℝ ↦ q 4) *
                  ((fun q : Fin 5 → ℝ ↦ -s * q 2 * (2 : ℝ)⁻¹) -
                    (fun q : Fin 5 → ℝ ↦ q 1))) q * u 0) -
              (fun q : Fin 5 → ℝ ↦ s * q 4 * (2 : ℝ)⁻¹ * u 1)) +
              (fun q : Fin 5 → ℝ ↦ q 4 * u 3)) := by
          funext q; simp; ring
        rw [hfn, h2]; ext z; simp; ring
      change (fderiv ℝ (fun q : Fin 5 → ℝ ↦
          q 4 * (-s * q 2 / 2 - q 1) * w 0 - s * q 4 / 2 * w 1 + q 4 * w 3) y) v -
        (fderiv ℝ (fun q : Fin 5 → ℝ ↦
          q 4 * (-s * q 2 / 2 - q 1) * v 0 - s * q 4 / 2 * v 1 + q 4 * v 3) y) w = _
      rw [hfderiv w, hfderiv v]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp; ring
    · refine (ofSubsingletonCLM (Fin 5 → ℝ)).differentiableAt.comp y ?_
      have hd_a1 : ∀ k : Fin 5, DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ q k) y :=
        fun k ↦ (differentiable_apply k).differentiableAt
      have hterm1 : DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ -s * q 2 / 2 - q 1) y := by
        have : (fun q : Fin 5 → ℝ ↦ -s * q 2 / 2 - q 1) =
            fun q ↦ (-s * q 2) * (2 : ℝ)⁻¹ - q 1 := by funext q; ring
        rw [this]
        exact (((hd_a1 (2 : Fin 5)).const_mul (-s)).mul_const (2 : ℝ)⁻¹).sub (hd_a1 (1 : Fin 5))
      have hterm2 : DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ s * q 4 / 2) y := by
        have : (fun q : Fin 5 → ℝ ↦ s * q 4 / 2) =
            fun q ↦ (s * q 4) * (2 : ℝ)⁻¹ := by funext q; ring
        rw [this]
        exact ((hd_a1 (4 : Fin 5)).const_mul s).mul_const (2 : ℝ)⁻¹
      exact (((((hd_a1 (4 : Fin 5)).mul hterm1).smul_const _).sub
        (hterm2.smul_const _)).add ((hd_a1 (4 : Fin 5)).smul_const _))
  · change extDeriv (prolongedForm (canonicalL51 s) 3) y ![v, w] =
      prolongedStructureRHS (invK (canonicalL51 s) (projProlongedJet2 y))
        (prolongedForm (canonicalL51 s)) 3 y v w
    have h3 : prolongedForm (canonicalL51 s) 3 = fun _ : Fin 5 → ℝ ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 5 → ℝ) ℝ (0 : Fin 1)
          ((-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0) := by
      funext q
      simp only [prolongedForm, Fin.sum_univ_five, prolongedCoframeMat, baseCoframe5ChangeMat,
        invI4_canonicalL51, invI7_canonicalL51, invJ3_canonicalL51, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      congr 1; ext u; simp
    rw [h3]; simp [prolongedStructureRHS, TauCeti.extDeriv_apply_pair]
  · change extDeriv (prolongedForm (canonicalL51 s) 4) y ![v, w] =
      prolongedStructureRHS (invK (canonicalL51 s) (projProlongedJet2 y))
        (prolongedForm (canonicalL51 s)) 4 y v w
    have h4 : prolongedForm (canonicalL51 s) 4 =ᶠ[𝓝 y] fun q : Fin 5 → ℝ ↦
        ofSubsingletonCLM (Fin 5 → ℝ)
          ((1 / q 4) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4) := by
      filter_upwards [(continuous_apply 4).continuousAt.eventually_ne ha1] with q _
      simp only [prolongedForm, ofSubsingletonCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five, prolongedCoframeMat,
        baseCoframe5ChangeMat, invI4_canonicalL51, invI5_canonicalL51, invI7_canonicalL51,
        invJ3_canonicalL51, invQ_canonicalL51, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four]
      congr 1; ext u; simp
    rw [h4.extDeriv_eq, TauCeti.extDeriv_apply_pair_of_differentiableAt]
    · simp only [prolongedStructureRHS, ofSubsingletonCLM, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hd4 : DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ q 4) y :=
        (differentiable_apply (4 : Fin 5)).differentiableAt
      have hproj4 : fderiv ℝ (fun q : Fin 5 → ℝ ↦ q 4) y =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4).fderiv
      have hfderiv : ∀ u : Fin 5 → ℝ,
          fderiv ℝ (fun q : Fin 5 → ℝ ↦ (1 / q 4) * u 4) y =
            (-(y 4 ^ 2)⁻¹ * u 4) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 4 := by
        intro u
        have h1d : HasDerivAt (fun t : ℝ ↦ (1 / t) * u 4) (-(y 4 ^ 2)⁻¹ * u 4) (y 4) := by
          simpa [one_div] using (hasDerivAt_inv ha1).mul_const (u 4)
        have h2 := (h1d.comp_hasFDerivAt y hd4.hasFDerivAt).fderiv
        exact h2.trans (by rw [hproj4])
      change (fderiv ℝ (fun q : Fin 5 → ℝ ↦ (1 / q 4) * w 4) y) v -
        (fderiv ℝ (fun q : Fin 5 → ℝ ↦ (1 / q 4) * v 4) y) w = 0
      rw [hfderiv w, hfderiv v]
      simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    · refine (ofSubsingletonCLM (Fin 5 → ℝ)).differentiableAt.comp y ?_
      have hd4 : DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ q 4) y :=
        (differentiable_apply (4 : Fin 5)).differentiableAt
      have hinv : DifferentiableAt ℝ (fun q : Fin 5 → ℝ ↦ 1 / q 4) y := by
        simpa only [one_div, Function.comp_def] using
          (hasDerivAt_inv ha1).differentiableAt.comp y hd4
      exact hinv.smul_const _

/-! ### 4. Dual vector fields `(2.42)`, sub-branch `(2.44)`, and overlap `(2.46)` -/

/-- Dual vector field matrix of equation `(2.42)` whose columns are the five vector fields
$(\partial_{\theta^1}, \partial_{\theta^2}, \partial_{\theta^3}, \partial_{\theta^4},
\partial_{\pi'^1})$ in coordinates $(dx, du, dp, dq, da_1)$, using
$\hat{D}_x = \partial_x + p\partial_u + q\partial_p + f\partial_q$. -/
def prolongedDualVecMat (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let c0 := (invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / (invJ3 f z * a₁)
  let c1 := -invI4 f z / a₁
  let c3 := 1 / invJ3 f z
  let dq0 := (3 * invJ3 f z ^ 3 * invI5 f z ^ 2 +
    2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z - 3 * invI2 f z * invJ3 f z) /
    (6 * a₁ * invJ3 f z)
  let dq1 := -(3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / (3 * a₁)
  !![c0,                        c1,                      0,                c3,             0;
     c0 * pCoord z + 1 / a₁,    c1 * pCoord z,           0,                c3 * pCoord z,  0;
     c0 * qCoord z - invJ3 f z * invI5 f z / a₁,
       c1 * qCoord z + invJ3 f z / a₁,                   0,                c3 * qCoord z,  0;
     c0 * f z + dq0,            c1 * f z + dq1,          invJ3 f z ^ 2 / a₁, c3 * f z,     0;
     -invQ f z,                 -invI7 f z,              0,                invI5 f z * a₁, a₁]

private theorem fin5_mat_mul_apply (A B : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (A * B) i j =
      A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_five]

private theorem base_dual_row0 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) (j : Fin 5) :
    (baseCoframe5ChangeMat f z * prolongedDualVecMat f z a₁) 0 j =
      (![1 / a₁, 0, 0, 0, 0] : Fin 5 → ℝ) j := by
  rw [fin5_mat_mul_apply]
  fin_cases j <;> simp [baseCoframe5ChangeMat, prolongedDualVecMat] <;> ring

private theorem base_dual_row1 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) (j : Fin 5) :
    (baseCoframe5ChangeMat f z * prolongedDualVecMat f z a₁) 1 j =
      (![-invJ3 f z * invI5 f z / a₁, invJ3 f z / a₁, 0, 0, 0] : Fin 5 → ℝ) j := by
  rw [fin5_mat_mul_apply]
  fin_cases j <;> simp [baseCoframe5ChangeMat, prolongedDualVecMat] <;> ring

private theorem base_dual_row2 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) (j : Fin 5) :
    (baseCoframe5ChangeMat f z * prolongedDualVecMat f z a₁) 2 j =
      (![(3 * invJ3 f z ^ 3 * invI5 f z ^ 2 + 2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z -
          3 * invI2 f z * invJ3 f z) / (6 * a₁ * invJ3 f z),
        -(3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / (3 * a₁),
        invJ3 f z ^ 2 / a₁, 0, 0] : Fin 5 → ℝ) j := by
  rw [fin5_mat_mul_apply]
  fin_cases j <;> simp [baseCoframe5ChangeMat, prolongedDualVecMat] <;> ring

private theorem base_dual_row3 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) (j : Fin 5) :
    (baseCoframe5ChangeMat f z * prolongedDualVecMat f z a₁) 3 j =
      (![(invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / (invJ3 f z * a₁),
        -invI4 f z / a₁, 0, 1 / invJ3 f z, 0] : Fin 5 → ℝ) j := by
  rw [fin5_mat_mul_apply]
  fin_cases j <;> simp [baseCoframe5ChangeMat, prolongedDualVecMat]

private theorem base_dual_row4 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) (j : Fin 5) :
    (baseCoframe5ChangeMat f z * prolongedDualVecMat f z a₁) 4 j =
      (![-invQ f z, -invI7 f z, 0, invI5 f z * a₁, a₁] : Fin 5 → ℝ) j := by
  rw [fin5_mat_mul_apply]
  fin_cases j <;> simp [baseCoframe5ChangeMat, prolongedDualVecMat]

private theorem prolonged_dual_entry (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) (i j : Fin 5) :
    ((prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁) i j =
      prolongedCoframeMat f z a₁ i 0 * (![1 / a₁, 0, 0, 0, 0] : Fin 5 → ℝ) j +
      prolongedCoframeMat f z a₁ i 1 *
        (![-invJ3 f z * invI5 f z / a₁, invJ3 f z / a₁, 0, 0, 0] : Fin 5 → ℝ) j +
      prolongedCoframeMat f z a₁ i 2 *
        (![(3 * invJ3 f z ^ 3 * invI5 f z ^ 2 + 2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z -
            3 * invI2 f z * invJ3 f z) / (6 * a₁ * invJ3 f z),
          -(3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / (3 * a₁),
          invJ3 f z ^ 2 / a₁, 0, 0] : Fin 5 → ℝ) j +
      prolongedCoframeMat f z a₁ i 3 *
        (![(invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / (invJ3 f z * a₁),
          -invI4 f z / a₁, 0, 1 / invJ3 f z, 0] : Fin 5 → ℝ) j +
      prolongedCoframeMat f z a₁ i 4 *
        (![-invQ f z, -invI7 f z, 0, invI5 f z * a₁, a₁] : Fin 5 → ℝ) j := by
  rw [Matrix.mul_assoc, fin5_mat_mul_apply, base_dual_row0, base_dual_row1, base_dual_row2,
    base_dual_row3, base_dual_row4]

private theorem prolonged_dual_row0 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (ha1 : a₁ ≠ 0) (j : Fin 5) :
    ((prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁) 0 j = (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 j := by
  rw [prolonged_dual_entry]; fin_cases j <;> simp only [prolongedCoframeMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> (field_simp; ring)

private theorem prolonged_dual_row1 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (hj3 : invJ3 f z ≠ 0) (ha1 : a₁ ≠ 0) (j : Fin 5) :
    ((prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁) 1 j = (1 : Matrix (Fin 5) (Fin 5) ℝ) 1 j := by
  rw [prolonged_dual_entry]; fin_cases j <;> simp only [prolongedCoframeMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> (field_simp; ring)

private theorem prolonged_dual_row2 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (hj3 : invJ3 f z ≠ 0) (ha1 : a₁ ≠ 0) (j : Fin 5) :
    ((prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁) 2 j = (1 : Matrix (Fin 5) (Fin 5) ℝ) 2 j := by
  rw [prolonged_dual_entry]; fin_cases j <;> simp only [prolongedCoframeMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> (field_simp; ring)

private theorem prolonged_dual_row3 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (hj3 : invJ3 f z ≠ 0) (ha1 : a₁ ≠ 0) (j : Fin 5) :
    ((prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁) 3 j = (1 : Matrix (Fin 5) (Fin 5) ℝ) 3 j := by
  rw [prolonged_dual_entry]; fin_cases j <;> simp only [prolongedCoframeMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> (field_simp; ring)

private theorem prolonged_dual_row4 (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (hj3 : invJ3 f z ≠ 0) (ha1 : a₁ ≠ 0) (j : Fin 5) :
    ((prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁) 4 j = (1 : Matrix (Fin 5) (Fin 5) ℝ) 4 j := by
  rw [prolonged_dual_entry]; fin_cases j <;> simp only [prolongedCoframeMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> (field_simp; ring)

/-- Exact duality between the prolonged coframe `(2.35)` and the dual vector fields `(2.42)`
whenever $J_3 \neq 0$ and $a_1 \neq 0$. -/
theorem prolongedCoframeMat_mul_dualVecMat_eq_one (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (hj3 : invJ3 f z ≠ 0) (ha1 : a₁ ≠ 0) :
    (prolongedCoframeMat f z a₁ * baseCoframe5ChangeMat f z) *
      prolongedDualVecMat f z a₁ = 1 := by
  ext i j
  fin_cases i
  · exact prolonged_dual_row0 f z a₁ ha1 j
  · exact prolonged_dual_row1 f z a₁ hj3 ha1 j
  · exact prolonged_dual_row2 f z a₁ hj3 ha1 j
  · exact prolonged_dual_row3 f z a₁ hj3 ha1 j
  · exact prolonged_dual_row4 f z a₁ hj3 ha1 j

/-- Invariant derivative $\partial_{\theta^1} K$ along the first dual vector field of `(2.42)`. -/
def invDerivTheta1K (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) : ℝ :=
  ((invJ3 f z * invI4 f z * invI5 f z - invI7 f z) / (invJ3 f z * a₁)) *
    totalDeriv f (invK f) z + (1 / a₁) * partialU (invK f) z -
    (invJ3 f z * invI5 f z / a₁) * partialP (invK f) z +
    ((3 * invJ3 f z ^ 3 * invI5 f z ^ 2 +
      2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z - 3 * invI2 f z * invJ3 f z) /
      (6 * a₁ * invJ3 f z)) * partialQ (invK f) z

/-- Invariant derivative $\partial_{\theta^2} K$ along the second dual vector field of `(2.42)`. -/
def invDerivTheta2K (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) : ℝ :=
  (-invI4 f z / a₁) * totalDeriv f (invK f) z + (invJ3 f z / a₁) * partialP (invK f) z -
    ((3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / (3 * a₁)) * partialQ (invK f) z

/-- Invariant derivative $\partial_{\theta^3} K$ along the third dual vector field of `(2.42)`. -/
def invDerivTheta3K (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ) : ℝ :=
  (invJ3 f z ^ 2 / a₁) * partialQ (invK f) z

/-- Invariant derivative $\partial_{\theta^4} K = J_3^{-1} \hat{D}_x K$ along the fourth dual
vector field of `(2.42)`. -/
def invDerivTheta4K (f : Jet2 → ℝ) (z : Jet2) : ℝ :=
  (1 / invJ3 f z) * totalDeriv f (invK f) z

/-- Invariant derivative $\partial_{\pi'^1} K$ along the fifth dual vector field of `(2.42)`. -/
def invDerivPi1K (_f : Jet2 → ℝ) (_z : Jet2) (_a₁ : ℝ) : ℝ := 0

/-- Equivalence `(2.44)`: vanishing of $\partial_{\theta^1} K, \partial_{\theta^2} K,
\partial_{\theta^3} K, \partial_{\pi'^1} K$ is equivalent to $I_{13} = I_{14} = I_{15} = 0$
whenever $J_3 \neq 0$ and $a_1 \neq 0$. -/
theorem invDerivK_vanishing_iff (f : Jet2 → ℝ) (z : Jet2) (a₁ : ℝ)
    (hj3 : invJ3 f z ≠ 0) (ha1 : a₁ ≠ 0) :
    (invDerivTheta1K f z a₁ = 0 ∧ invDerivTheta2K f z a₁ = 0 ∧
      invDerivTheta3K f z a₁ = 0 ∧ invDerivPi1K f z a₁ = 0) ↔
      invI13 f z = 0 ∧ invI14 f z = 0 ∧ invI15 f z = 0 := by
  have h1 : invDerivTheta1K f z a₁ = invI13 f z / (invJ3 f z * a₁) +
      ((3 * invJ3 f z ^ 3 * invI5 f z ^ 2 +
        2 * invJ3 f z ^ 2 * invI1 f z * invI5 f z - 3 * invI2 f z * invJ3 f z) /
        (6 * a₁ * invJ3 f z)) * invI14 f z := by
    rw [invDerivTheta1K, invI13_def, invI14_def]; field_simp
  have h2 : invDerivTheta2K f z a₁ = -invI15 f z / a₁ -
      ((3 * invJ3 f z ^ 2 * invI5 f z + invJ3 f z * invI1 f z) / (3 * a₁)) * invI14 f z := by
    rw [invDerivTheta2K, invI15_def, invI14_def]; field_simp; ring
  have h3 : invDerivTheta3K f z a₁ = (invJ3 f z ^ 2 / a₁) * invI14 f z := by
    rw [invDerivTheta3K, invI14_def]
  have hp : invDerivPi1K f z a₁ = 0 := rfl
  refine ⟨fun ⟨hd1, hd2, hd3, _⟩ ↦ ?_, fun ⟨hi13, hi14, hi15⟩ ↦ ?_⟩
  · rw [h3, mul_eq_zero, div_eq_zero_iff] at hd3
    have hi14 : invI14 f z = 0 := hd3.resolve_left (by simp [hj3, ha1])
    rw [h2, hi14, mul_zero, sub_zero, div_eq_zero_iff, neg_eq_zero] at hd2
    have hi15 : invI15 f z = 0 := hd2.resolve_right ha1
    rw [h1, hi14, mul_zero, add_zero, div_eq_zero_iff] at hd1
    have hi13 : invI13 f z = 0 := hd1.resolve_right (mul_ne_zero hj3 ha1)
    exact ⟨hi13, hi14, hi15⟩
  · rw [h1, h2, h3, hp, hi13, hi14, hi15]
    simp

/-- Classifying-set overlap relations `(2.46)` for the four-symmetry canonical form $L_{4;1}$
($\bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$ with $\bar{a}(\bar{x}) \neq 0$). -/
theorem branch41_overlap_relations (f : Jet2 → ℝ) {abar : ℝ → ℝ} (ha : ContDiff ℝ ∞ abar)
    {z zbar : Jet2} (hane : abar (xCoord zbar) ≠ 0)
    (hK : invK f z = invK (canonicalL41 abar) zbar)
    (hdK : invDerivTheta4K f z = invDerivTheta4K (canonicalL41 abar) zbar) :
    invK f z =
      (2 * abar (xCoord zbar) * deriv (deriv abar) (xCoord zbar) -
        3 * deriv abar (xCoord zbar) ^ 2) / abar (xCoord zbar) ^ 4 ∧
    (1 / invJ3 f z) * totalDeriv f (invK f) z =
      -(1 / abar (xCoord zbar)) *
        totalDeriv (canonicalL41 abar) (invK (canonicalL41 abar)) zbar := by
  refine ⟨?_, ?_⟩
  · rw [hK, invK_canonicalL41 ha hane]
  · change invDerivTheta4K f z = _
    rw [hdK, invDerivTheta4K, invJ3_canonicalL41]
    field_simp

end Papers.arxiv_2605_06704
