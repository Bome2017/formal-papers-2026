module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.FluxDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Balance, Godunov Divergence Correction, and Source Discrepancies 2–3

Formalization of the exact entropy-flux chain-rule identities (`\eqref{eq:ent_def_glm}` repaired),
Lemma 3.1 (`\eqref{eq:ent_eql_glm_withdiv}` repaired and `\eqref{eq:ent_eql_glm}`), the
entropy conservation law for the Godunov-symmetrized GLM-CGL system `\eqref{eq:glm_cgl_mhd}`,
and standard-Lean-axiom counterexamples refuting the printed sign in Lemma 3.1 (Erratum 2) and the
uncorrected chain rule `\eqref{eq:ent_def_glm}` (Erratum 3) on a real Kato Regime 3 smooth
solution of `\eqref{eq:glm_cgl_con}` (`cas-sc-main.tex:350-385, 471-473, 557`).

## Main declarations

* `hasFDerivAt_entropyFluxX_repaired`, `hasFDerivAt_entropyFluxY_repaired`, and the `v · B = 0`
  specializations `hasFDerivAt_entropyFluxX_of_vDotB_zero`,
  `hasFDerivAt_entropyFluxY_of_vDotB_zero`.
* `hasDerivAt_entropyFluxX_comp_repaired`, `hasDerivAt_entropyFluxY_comp_repaired`,
  `lemma_ent_eq_glm_repaired`, `lemma_ent_eq_glm_div_free`.
* `SatisfiesGlmCglMhd` and `satisfiesGlmCglMhd_entropy_balance` (entropy conservation of
  `\eqref{eq:glm_cgl_mhd}` with arbitrary magnetic divergence).
* `erratumSol`, `erratumSol_isKatoRegime3`, `erratumSol_satisfiesGlmCglCon`,
  `erratum_lemma_ent_eq_glm_plus_sign_false` (Erratum 2), and
  `erratum_ent_flux_chain_false` (Erratum 3).

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Lemma 3.1 (`\label{lemma:ent_eq_Glm}`, `\eqref{eq:ent_eql_glm_withdiv}`,
  `\eqref{eq:ent_eql_glm}`), Eq. `\eqref{eq:ent_def_glm}`, and Eq. `\eqref{eq:glm_cgl_mhd}`.
  Specifically, `erratum_lemma_ent_eq_glm_plus_sign_false` refutes the printed
  `+ 2 ρ (v · B) / p_⊥ (∇ · B) = 0` sign in Lemma 3.1 (`L354, L378, L383`), and
  `erratum_ent_flux_chain_false` refutes `q_d'(U) = V f_d'(U)` (`L472`) omitting `+ Φ(U) e_{6+d}^T`
  whenever `v · B ≠ 0`.
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix Topology

section RepairedEntropyFluxChainRule

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

/-- Repaired Eq. `\eqref{eq:ent_def_glm}` in `x`: exact Fréchet derivative of `entropyFluxX` is
`V^T f_x'(U) + Φ(U) e_6^T` (`cas-sc-main.tex:472`). -/
theorem hasFDerivAt_entropyFluxX_repaired (ch : ℝ) {U : Fin 10 → ℝ}
    (hU : IsPositiveState U) :
    HasFDerivAt entropyFluxX
      ((dotProductCLM (entropyVar U)).comp (fluxXDerivCLM ch U) + phiGodunov U • projCLM 6) U := by
  obtain ⟨hρ_pos, _, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  have hq : HasFDerivAt entropyFluxX
      (vx U • dotProductCLM (entropyVar U) +
        entropyFun U • ((1 / U 0) • projCLM 1 - (vx U / U 0) • projCLM 0)) U := by
    have hm := (hasFDerivAt_vx hρ).mul (hasFDerivAt_entropyFun hU)
    refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [entropyFluxX_apply]; rfl
    · ext v; simp [add_comm]
  refine hq.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply,
    dotProductCLM_apply, projCLM_apply, smul_eq_mul, fluxXDerivCLM_apply, dotProduct, sum_fin10,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6,
    fin10_val_7, fin10_val_8, fin10_val_9]
  simp only [entropyVar_zero, entropyVar_one, entropyVar_two, entropyVar_three, entropyVar_four,
    entropyVar_five, entropyVar_six, entropyVar_seven, entropyVar_eight, entropyVar_nine,
    entropyFun_apply, phiGodunov_apply, betaPerp_apply, betaPar_apply, cglEnergy_eq,
    totalEnergy_sub_half_psi_sq, vDotB_apply, vx_apply, vy_apply, vz_apply, velSq_apply,
    magSq_apply]
  set pp := pPerp U
  field_simp [hρ, hp]
  ring

/-- Repaired Eq. `\eqref{eq:ent_def_glm}` in `y`: exact Fréchet derivative of `entropyFluxY` is
`V^T f_y'(U) + Φ(U) e_7^T` (`cas-sc-main.tex:472`). -/
theorem hasFDerivAt_entropyFluxY_repaired (ch : ℝ) {U : Fin 10 → ℝ}
    (hU : IsPositiveState U) :
    HasFDerivAt entropyFluxY
      ((dotProductCLM (entropyVar U)).comp (fluxYDerivCLM ch U) + phiGodunov U • projCLM 7) U := by
  obtain ⟨hρ_pos, _, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U 0 ≠ 0 := hρ_pos.ne'
  have hp : pPerp U ≠ 0 := hp_pos.ne'
  have hq : HasFDerivAt entropyFluxY
      (vy U • dotProductCLM (entropyVar U) +
        entropyFun U • ((1 / U 0) • projCLM 2 - (vy U / U 0) • projCLM 0)) U := by
    have hm := (hasFDerivAt_vy hρ).mul (hasFDerivAt_entropyFun hU)
    refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)).congr_fderiv ?_
    · rw [entropyFluxY_apply]; rfl
    · ext v; simp [add_comm]
  refine hq.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply,
    dotProductCLM_apply, projCLM_apply, smul_eq_mul, fluxYDerivCLM_apply, dotProduct, sum_fin10,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6,
    fin10_val_7, fin10_val_8, fin10_val_9]
  simp only [entropyVar_zero, entropyVar_one, entropyVar_two, entropyVar_three, entropyVar_four,
    entropyVar_five, entropyVar_six, entropyVar_seven, entropyVar_eight, entropyVar_nine,
    entropyFun_apply, phiGodunov_apply, betaPerp_apply, betaPar_apply, cglEnergy_eq,
    totalEnergy_sub_half_psi_sq, vDotB_apply, vx_apply, vy_apply, vz_apply, velSq_apply,
    magSq_apply]
  set pp := pPerp U
  field_simp [hρ, hp]
  ring

/-- When `v · B = 0`, the printed identity `q_x'(U) = V^T f_x'(U)` holds. -/
theorem hasFDerivAt_entropyFluxX_of_vDotB_zero (ch : ℝ) {U : Fin 10 → ℝ}
    (hU : IsPositiveState U) (hvb : vDotB U = 0) :
    HasFDerivAt entropyFluxX ((dotProductCLM (entropyVar U)).comp (fluxXDerivCLM ch U)) U := by
  have hphi : phiGodunov U = 0 := by rw [phiGodunov_apply, hvb, mul_zero, zero_div]
  have hrep := hasFDerivAt_entropyFluxX_repaired ch hU
  rwa [hphi, zero_smul, add_zero] at hrep

/-- When `v · B = 0`, the printed identity `q_y'(U) = V^T f_y'(U)` holds. -/
theorem hasFDerivAt_entropyFluxY_of_vDotB_zero (ch : ℝ) {U : Fin 10 → ℝ}
    (hU : IsPositiveState U) (hvb : vDotB U = 0) :
    HasFDerivAt entropyFluxY ((dotProductCLM (entropyVar U)).comp (fluxYDerivCLM ch U)) U := by
  have hphi : phiGodunov U = 0 := by rw [phiGodunov_apply, hvb, mul_zero, zero_div]
  have hrep := hasFDerivAt_entropyFluxY_repaired ch hU
  rwa [hphi, zero_smul, add_zero] at hrep

/-- Directional chain rule for `entropyFluxX` along `ξ ↦ U t ξ y`:
`∂_x q_x = V · ∂_x f_x + Φ(U) ∂_x B_x`. -/
theorem hasDerivAt_entropyFluxX_comp_repaired {ch : ℝ} {U : ℝ → ℝ → ℝ → Fin 10 → ℝ}
    {t x y : ℝ} (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hU : IsPositiveState (U t x y)) :
    deriv (fun ξ ↦ entropyFluxX (U t ξ y)) x =
      entropyVar (U t x y) ⬝ᵥ deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        phiGodunov (U t x y) * deriv (fun ξ ↦ U t ξ y 6) x := by
  have hρ : U t x y 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  have hx' := hx.hasDerivAt
  have hqx := ((hasFDerivAt_entropyFluxX_repaired ch hU).comp_hasDerivAt x hx').deriv
  have hfx := ((hasFDerivAt_fluxX ch hρ).comp_hasDerivAt x hx').deriv
  have hb6 := ((hasFDerivAt_proj 6 (U t x y)).comp_hasDerivAt x hx').deriv
  simp only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
    dotProductCLM_apply, smul_apply, smul_eq_mul, projCLM_apply] at hqx hfx hb6
  rw [hqx, hfx, hb6]

/-- Directional chain rule for `entropyFluxY` along `η ↦ U t x η`:
`∂_y q_y = V · ∂_y f_y + Φ(U) ∂_y B_y`. -/
theorem hasDerivAt_entropyFluxY_comp_repaired {ch : ℝ} {U : ℝ → ℝ → ℝ → Fin 10 → ℝ}
    {t x y : ℝ} (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hU : IsPositiveState (U t x y)) :
    deriv (fun η ↦ entropyFluxY (U t x η)) y =
      entropyVar (U t x y) ⬝ᵥ deriv (fun η ↦ fluxY ch (U t x η)) y +
        phiGodunov (U t x y) * deriv (fun η ↦ U t x η 7) y := by
  have hρ : U t x y 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  have hy' := hy.hasDerivAt
  have hqy := ((hasFDerivAt_entropyFluxY_repaired ch hU).comp_hasDerivAt y hy').deriv
  have hfy := ((hasFDerivAt_fluxY ch hρ).comp_hasDerivAt y hy').deriv
  have hb7 := ((hasFDerivAt_proj 7 (U t x y)).comp_hasDerivAt y hy').deriv
  simp only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
    dotProductCLM_apply, smul_apply, smul_eq_mul, projCLM_apply] at hqy hfy hb7
  rw [hqy, hfy, hb7]

end RepairedEntropyFluxChainRule

section Lemma31AndGodunovBalance

/-- Repaired Lemma 3.1 (`\eqref{eq:ent_eql_glm_withdiv}` with corrected `- Φ(U) (∇ · B)` sign):
any smooth solution of `\eqref{eq:glm_cgl_con}` satisfies
`∂_t ℰ + ∂_x q_x + ∂_y q_y - Φ(U)(∂_x B_x + ∂_y B_y) = 0`. -/
theorem lemma_ent_eq_glm_repaired {ch : ℝ} {U : ℝ → ℝ → ℝ → Fin 10 → ℝ} {t x y : ℝ}
    (hsol : SatisfiesGlmCglCon ch U t x y) (hU : IsPositiveState (U t x y))
    (hB : 0 < magSq (U t x y))
    (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y) :
    deriv (fun τ ↦ entropyFun (U τ x y)) t +
      deriv (fun ξ ↦ entropyFluxX (U t ξ y)) x +
      deriv (fun η ↦ entropyFluxY (U t x η)) y -
      phiGodunov (U t x y) *
        (deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y) = 0 := by
  have hρ : U t x y 0 ≠ 0 := (isPositiveState_iff.mp hU).1.ne'
  have href := (satisfiesGlmCglCon_iff_refNoncons hx hy hρ hB).mp hsol
  rw [satisfiesGlmCglRefNoncons_iff] at href
  have hdot : entropyVar (U t x y) ⬝ᵥ
      (deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxY ch (U t x η)) y +
        etaGlm (U t) x y +
        (ncMatX (U t x y) *ᵥ deriv (fun ξ ↦ U t ξ y) x +
          ncMatY (U t x y) *ᵥ deriv (fun η ↦ U t x η) y)) = 0 := by
    rw [href, dotProduct_zero]
  have hncX : entropyVar (U t x y) ⬝ᵥ (ncMatX (U t x y) *ᵥ deriv (fun ξ ↦ U t ξ y) x) = 0 := by
    rw [Matrix.dotProduct_mulVec, entropyVar_vecMul_ncMatX hU hB, zero_dotProduct]
  have hncY : entropyVar (U t x y) ⬝ᵥ (ncMatY (U t x y) *ᵥ deriv (fun η ↦ U t x η) y) = 0 := by
    rw [Matrix.dotProduct_mulVec, entropyVar_vecMul_ncMatY hU hB, zero_dotProduct]
  have heta : entropyVar (U t x y) ⬝ᵥ etaGlm (U t) x y = 0 := entropyVar_dot_etaGlm (U t) x y
  simp only [dotProduct_add] at hdot
  rw [hncX, hncY, heta, add_zero, add_zero] at hdot
  have het : deriv (fun τ ↦ entropyFun (U τ x y)) t =
      entropyVar (U t x y) ⬝ᵥ deriv (fun τ ↦ U τ x y) t :=
    (hasDerivAt_entropyFun_comp ht.hasDerivAt hU).deriv
  have hqx := hasDerivAt_entropyFluxX_comp_repaired (ch := ch) hx hU
  have hqy := hasDerivAt_entropyFluxY_comp_repaired (ch := ch) hy hU
  linarith

/-- Divergence-free part `\eqref{eq:ent_eql_glm}` of Lemma 3.1: when `∂_x B_x + ∂_y B_y = 0`,
smooth solutions satisfy `∂_t ℰ + ∂_x q_x + ∂_y q_y = 0`. -/
theorem lemma_ent_eq_glm_div_free {ch : ℝ} {U : ℝ → ℝ → ℝ → Fin 10 → ℝ} {t x y : ℝ}
    (hsol : SatisfiesGlmCglCon ch U t x y) (hU : IsPositiveState (U t x y))
    (hB : 0 < magSq (U t x y))
    (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y)
    (hdiv : deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y = 0) :
    deriv (fun τ ↦ entropyFun (U τ x y)) t +
      deriv (fun ξ ↦ entropyFluxX (U t ξ y)) x +
      deriv (fun η ↦ entropyFluxY (U t x η)) y = 0 := by
  have hrep := lemma_ent_eq_glm_repaired hsol hU hB ht hx hy
  rw [hdiv, mul_zero, sub_zero] at hrep
  exact hrep

/-- Smooth solution predicate for the Godunov-symmetrized GLM-CGL PDE `\eqref{eq:glm_cgl_mhd}`
(`cas-sc-main.tex:557`). -/
def SatisfiesGlmCglMhd (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) : Prop :=
  deriv (fun τ ↦ U τ x y) t +
    deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
    deriv (fun η ↦ fluxY ch (U t x η)) y +
    (deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y) • phiDerivAt (U t x y) +
    etaGlm (U t) x y = 0

theorem satisfiesGlmCglMhd_def (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) :
    SatisfiesGlmCglMhd ch U t x y =
      (deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxY ch (U t x η)) y +
        (deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y) • phiDerivAt (U t x y) +
        etaGlm (U t) x y = 0) := by rfl

theorem satisfiesGlmCglMhd_iff (ch : ℝ) (U : ℝ → ℝ → ℝ → Fin 10 → ℝ) (t x y : ℝ) :
    SatisfiesGlmCglMhd ch U t x y ↔
      deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxY ch (U t x η)) y +
        (deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y) • phiDerivAt (U t x y) +
        etaGlm (U t) x y = 0 := by exact Iff.rfl

/-- Exact entropy conservation `∂_t ℰ + ∂_x q_x + ∂_y q_y = 0` for the Godunov-symmetrized
GLM-CGL PDE `\eqref{eq:glm_cgl_mhd}`, valid without assuming `∇ · B = 0`. -/
theorem satisfiesGlmCglMhd_entropy_balance {ch : ℝ} {U : ℝ → ℝ → ℝ → Fin 10 → ℝ} {t x y : ℝ}
    (hsol : SatisfiesGlmCglMhd ch U t x y) (hU : IsPositiveState (U t x y))
    (ht : DifferentiableAt ℝ (fun τ ↦ U τ x y) t)
    (hx : DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x)
    (hy : DifferentiableAt ℝ (fun η ↦ U t x η) y) :
    deriv (fun τ ↦ entropyFun (U τ x y)) t +
      deriv (fun ξ ↦ entropyFluxX (U t ξ y)) x +
      deriv (fun η ↦ entropyFluxY (U t x η)) y = 0 := by
  obtain ⟨hρ_pos, _, hp_pos⟩ := isPositiveState_iff.mp hU
  have hρ : U t x y 0 ≠ 0 := hρ_pos.ne'
  have hp : pPerp (U t x y) ≠ 0 := hp_pos.ne'
  rw [satisfiesGlmCglMhd_iff] at hsol
  have hdot : entropyVar (U t x y) ⬝ᵥ
      (deriv (fun τ ↦ U τ x y) t +
        deriv (fun ξ ↦ fluxX ch (U t ξ y)) x +
        deriv (fun η ↦ fluxY ch (U t x η)) y +
        (deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y) • phiDerivAt (U t x y) +
        etaGlm (U t) x y) = 0 := by
    rw [hsol, dotProduct_zero]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  rw [entropyVar_dot_etaGlm, add_zero, ← phiGodunov_eq_dot_phiDerivAt (U t x y) hρ hp] at hdot
  have het : deriv (fun τ ↦ entropyFun (U τ x y)) t =
      entropyVar (U t x y) ⬝ᵥ deriv (fun τ ↦ U τ x y) t :=
    (hasDerivAt_entropyFun_comp ht.hasDerivAt hU).deriv
  have hqx := hasDerivAt_entropyFluxX_comp_repaired (ch := ch) hx hU
  have hqy := hasDerivAt_entropyFluxY_comp_repaired (ch := ch) hy hU
  linarith

end Lemma31AndGodunovBalance

section ErrataTwoAndThree

/-- Explicit smooth polynomial witness solving `\eqref{eq:glm_cgl_con}` on `{|t|, |x| < 1/4}` with
`B_x(t, x) = 2 + x - t`, `Ψ(t, x) = (2 + x - t)/c_h - c_h t`, `p_∥ = 2 + B_x²/2`,
`p_⊥ = 1 - t(2 + x - t)`, `ρ = 1`, and `v = (1, 0, 0)`. -/
noncomputable def erratumSol (ch t x _y : ℝ) : Fin 10 → ℝ := fun i ↦
  let bx := 2 + x - t
  let psi := bx / ch - ch * t
  let pq := 2 + bx ^ 2 / 2
  let pp := 1 - t * bx
  match i.1 with
  | 0 => 1
  | 1 => 1
  | 4 => pq
  | 5 => (1 + bx ^ 2 + pq + psi ^ 2) / 2 + pp
  | 6 => bx
  | 9 => psi
  | _ => 0

@[simp] theorem erratumSol_apply (ch t x y : ℝ) (i : Fin 10) :
    erratumSol ch t x y i =
      let bx := 2 + x - t
      let psi := bx / ch - ch * t
      let pq := 2 + bx ^ 2 / 2
      let pp := 1 - t * bx
      match i.1 with
      | 0 => 1
      | 1 => 1
      | 4 => pq
      | 5 => (1 + bx ^ 2 + pq + psi ^ 2) / 2 + pp
      | 6 => bx
      | 9 => psi
      | _ => 0 := by rfl

theorem erratumSol_isKatoRegime3 (ch : ℝ) : IsKatoRegime3 (erratumSol ch 0 0 0) := by
  have hp0 : pPerp (erratumSol ch 0 0 0) = 1 := by
    rw [pPerp_apply]
    simp [erratumSol_apply]
    ring
  have hm0 : magSq (erratumSol ch 0 0 0) = 4 := by
    rw [magSq_apply]; simp [erratumSol_apply]; norm_num
  have hpos : IsPositiveState (erratumSol ch 0 0 0) := by
    rw [isPositiveState_iff, hp0]
    simp [erratumSol_apply]
    norm_num
  have hmin : pMin (erratumSol ch 0 0 0) = 1 / 18 := by
    rw [pMin_apply, hp0, hm0]
    norm_num
  have hmax : pMax (erratumSol ch 0 0 0) = 5 := by
    rw [pMax_apply, hp0, hm0]
    norm_num
  have h4 : erratumSol ch 0 0 0 4 = 4 := by simp [erratumSol_apply]; norm_num
  rw [isKatoRegime3_iff, isAdmissibleDomain_iff, hmin, hmax, h4]
  refine ⟨⟨hpos, by norm_num, by norm_num⟩, by norm_num⟩

theorem erratumSol_differentiableAt (ch t x y : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ erratumSol ch τ x y) t ∧
      DifferentiableAt ℝ (fun ξ ↦ erratumSol ch t ξ y) x ∧
      DifferentiableAt ℝ (fun η ↦ erratumSol ch t x η) y := by
  refine ⟨?_, ?_, differentiableAt_const _⟩
  · rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp only [erratumSol_apply] <;>
      first | exact differentiableAt_const _ | fun_prop
  · rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp only [erratumSol_apply] <;>
      first | exact differentiableAt_const _ | fun_prop

private lemma hasDerivAt_erratumSol_t (ch t x y : ℝ) :
    HasDerivAt (fun τ ↦ erratumSol ch τ x y)
      (fun i ↦
        let bx := 2 + x - t
        let psi := bx / ch - ch * t
        match i.1 with
        | 4 => -bx
        | 5 => -(3 / 2) * bx + (2 * t - x - 2) + psi * (-(1 / ch) - ch)
        | 6 => -1
        | 9 => -(1 / ch) - ch
        | _ => 0) t := by
  have hid : HasDerivAt (fun τ : ℝ ↦ τ) (1 : ℝ) t := hasDerivAt_id t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simp only [erratumSol_apply]; exact hasDerivAt_const t (1 : ℝ)
  · simp only [erratumSol_apply]; exact hasDerivAt_const t (1 : ℝ)
  · simp only [erratumSol_apply]; exact hasDerivAt_const t (0 : ℝ)
  · simp only [erratumSol_apply]; exact hasDerivAt_const t (0 : ℝ)
  · have hbx : HasDerivAt (fun τ ↦ 2 + x - τ) (-1 : ℝ) t := by
      convert hid.const_sub (2 + x) using 1
    have h4 : HasDerivAt (fun τ ↦ 2 + (2 + x - τ) ^ 2 / 2) (-(2 + x - t)) t := by
      convert (hasDerivAt_const t (2 : ℝ)).fun_add ((hbx.pow 2).div_const 2) using 1
      norm_num; ring
    simpa [erratumSol_apply] using h4
  · have hbx : HasDerivAt (fun τ ↦ 2 + x - τ) (-1 : ℝ) t := by
      convert hid.const_sub (2 + x) using 1
    have hpsi : HasDerivAt (fun τ ↦ (2 + x - τ) / ch - ch * τ) (-(1 / ch) - ch) t := by
      convert (hbx.div_const ch).fun_sub (hid.const_mul ch) using 1
      ring
    have hpp : HasDerivAt (fun τ ↦ 1 - τ * (2 + x - τ)) (2 * t - x - 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hid.fun_mul hbx) using 1
      ring
    have he : HasDerivAt (fun τ ↦ (1 + (2 + x - τ) ^ 2 + (2 + (2 + x - τ) ^ 2 / 2) +
        ((2 + x - τ) / ch - ch * τ) ^ 2) / 2 + (1 - τ * (2 + x - τ)))
        (-(3 / 2) * (2 + x - t) + (2 * t - x - 2) +
          ((2 + x - t) / ch - ch * t) * (-(1 / ch) - ch)) t := by
      have hp1 := (hasDerivAt_const t (1 : ℝ)).fun_add (hbx.pow 2)
      have hp2 := hp1.fun_add ((hasDerivAt_const t (2 : ℝ)).fun_add ((hbx.pow 2).div_const 2))
      have hp3 := hp2.fun_add (hpsi.pow 2)
      convert (hp3.div_const 2).fun_add hpp using 1
      norm_num; ring
    simpa [erratumSol_apply] using he
  · have hbx : HasDerivAt (fun τ ↦ 2 + x - τ) (-1 : ℝ) t := by
      convert hid.const_sub (2 + x) using 1
    simpa [erratumSol_apply] using hbx
  · simp only [erratumSol_apply]; exact hasDerivAt_const t (0 : ℝ)
  · simp only [erratumSol_apply]; exact hasDerivAt_const t (0 : ℝ)
  · have hbx : HasDerivAt (fun τ ↦ 2 + x - τ) (-1 : ℝ) t := by
      convert hid.const_sub (2 + x) using 1
    have hpsi : HasDerivAt (fun τ ↦ (2 + x - τ) / ch - ch * τ) (-(1 / ch) - ch) t := by
      convert (hbx.div_const ch).fun_sub (hid.const_mul ch) using 1
      ring
    simpa [erratumSol_apply] using hpsi

theorem erratumSol_satisfiesGlmCglCon {ch : ℝ} (hch : ch ≠ 0) {t x y : ℝ}
    (hbx_pos : 0 < 2 + x - t) :
    SatisfiesGlmCglCon ch (erratumSol ch) t x y := by
  have hid : HasDerivAt (fun ξ : ℝ ↦ ξ) (1 : ℝ) x := hasDerivAt_id x
  have hbx : HasDerivAt (fun ξ ↦ 2 + ξ - t) (1 : ℝ) x := by
    convert ((hasDerivAt_const x (2 : ℝ)).fun_add hid).fun_sub (hasDerivAt_const x t) using 1
    ring
  have hdt := (hasDerivAt_erratumSol_t ch t x y).deriv
  have hnbhd : ∀ᶠ ξ in 𝓝 x, 0 < 2 + ξ - t :=
    hbx.continuousAt.eventually (lt_mem_nhds hbx_pos)
  have hfluxEq :
      (fun ξ ↦ fluxCglX (erratumSol ch t ξ y) + fluxGlmX ch (erratumSol ch t ξ y)) =ᶠ[𝓝 x]
        fun ξ i ↦
        let bx := 2 + ξ - t
        match i.1 with
        | 0 => 1
        | 1 => 3
        | 4 => 2 + bx ^ 2 / 2
        | 5 => 7 / 2 + 7 / 4 * bx ^ 2 + (1 - t * bx) - ch ^ 2 * t * bx
        | 6 => bx - ch ^ 2 * t
        | 9 => ch * bx
        | _ => 0 := by
    filter_upwards [hnbhd] with ξ hξ
    rw [fluxCglX_add_fluxGlmX_eq]
    have hbx1 : unitBX (erratumSol ch t ξ y) = 1 := by
      rw [unitBX_apply, magNorm_apply]
      simp [erratumSol_apply, Real.sqrt_sq hξ.le, hξ.ne']
    have hby0 : unitBY (erratumSol ch t ξ y) = 0 := by
      rw [unitBY_apply]; simp [erratumSol_apply]
    have hbz0 : unitBZ (erratumSol ch t ξ y) = 0 := by
      rw [unitBZ_apply]; simp [erratumSol_apply]
    have hpp : pPerp (erratumSol ch t ξ y) = 1 - t * (2 + ξ - t) := by
      rw [pPerp_apply]; simp [erratumSol_apply]; ring
    have hbv : vDotUnitB (erratumSol ch t ξ y) = 1 := by
      rw [vDotUnitB_apply, hbx1, hby0, hbz0]; simp [erratumSol_apply]
    rw [fluxX_def]
    ext i
    fin_cases i
    · dsimp; simp [deltaPFluxX_apply, vx_apply, erratumSol_apply]
    · dsimp
      rw [deltaPFluxX_apply, deltaP_apply, vx_apply, magSq_apply, hbx1, hpp]
      simp [erratumSol_apply]; ring
    · dsimp
      rw [deltaPFluxX_apply, vy_apply, hby0]
      simp [erratumSol_apply]
    · dsimp
      rw [deltaPFluxX_apply, vz_apply, hbz0]
      simp [erratumSol_apply]
    · dsimp; simp [deltaPFluxX_apply, vx_apply, erratumSol_apply]
    · dsimp
      rw [deltaPFluxX_apply, deltaP_apply, cglEnergy_eq, vDotB_apply, vx_apply, vy_apply, vz_apply,
        magSq_apply, hbx1, hpp, hbv]
      simp [erratumSol_apply]
      field_simp [hch]; ring
    · dsimp; simp [deltaPFluxX_apply, erratumSol_apply]; field_simp [hch]
    · dsimp; simp [deltaPFluxX_apply, vy_apply, erratumSol_apply]
    · dsimp; simp [deltaPFluxX_apply, vz_apply, erratumSol_apply]
    · dsimp; simp [deltaPFluxX_apply, erratumSol_apply]
  have hfluxDeriv : HasDerivAt
      (fun ξ ↦ fluxCglX (erratumSol ch t ξ y) + fluxGlmX ch (erratumSol ch t ξ y))
      (fun i ↦
        let bx := 2 + x - t
        match i.1 with
        | 4 => bx
        | 5 => 7 / 2 * bx - t - ch ^ 2 * t
        | 6 => 1
        | 9 => ch
        | _ => 0) x := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hfluxEq
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const x (1 : ℝ)
    · exact hasDerivAt_const x (3 : ℝ)
    · exact hasDerivAt_const x (0 : ℝ)
    · exact hasDerivAt_const x (0 : ℝ)
    · convert (hasDerivAt_const x (2 : ℝ)).fun_add ((hbx.pow 2).div_const 2) using 1
      dsimp; norm_num
    · have h1 := (hasDerivAt_const x (7 / 2 : ℝ)).fun_add ((hbx.pow 2).const_mul (7 / 4 : ℝ))
      have h2 := h1.fun_add ((hasDerivAt_const x (1 : ℝ)).fun_sub (hbx.const_mul t))
      have h3 := h2.fun_sub (hbx.const_mul (ch ^ 2 * t))
      convert h3 using 1
      dsimp; norm_num; ring
    · convert hbx.fun_sub (hasDerivAt_const x (ch ^ 2 * t)) using 1
      change (1 : ℝ) = 1 - 0; norm_num
    · exact hasDerivAt_const x (0 : ℝ)
    · exact hasDerivAt_const x (0 : ℝ)
    · convert hbx.const_mul ch using 1
      change ch = ch * 1; ring
  have hfx := hfluxDeriv.deriv
  have hfy : deriv (fun η ↦ fluxCglY (erratumSol ch t x η) + fluxGlmY ch (erratumSol ch t x η)) y =
      0 :=
    deriv_const y (fluxCglY (erratumSol ch t x 0) + fluxGlmY ch (erratumSol ch t x 0))
  have hψy : deriv (fun η ↦ erratumSol ch t x η 9) y = 0 :=
    deriv_const y (erratumSol ch t x 0 9)
  have hψx : deriv (fun ξ ↦ erratumSol ch t ξ y 9) x = 1 / ch := by
    have hd : HasDerivAt (fun ξ ↦ erratumSol ch t ξ y 9) (1 / ch) x := by
      have hd0 : HasDerivAt (fun ξ ↦ (2 + ξ - t) / ch - ch * t) (1 / ch) x := by
        convert (hbx.div_const ch).fun_sub (hasDerivAt_const x (ch * t)) using 1
        ring
      refine hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp [erratumSol_apply]
    exact hd.deriv
  have hvxc : deriv (fun ξ ↦ vx (erratumSol ch t ξ y)) x = 0 := by
    have hconst : (fun ξ ↦ vx (erratumSol ch t ξ y)) = fun _ ↦ 1 := by
      ext ξ; simp [vx_apply, erratumSol_apply]
    rw [hconst, deriv_const]
  have hvyc : deriv (fun ξ ↦ vy (erratumSol ch t ξ y)) x = 0 := by
    have hconst : (fun ξ ↦ vy (erratumSol ch t ξ y)) = fun _ ↦ 0 := by
      ext ξ; simp [vy_apply, erratumSol_apply]
    rw [hconst, deriv_const]
  have hvzc : deriv (fun ξ ↦ vz (erratumSol ch t ξ y)) x = 0 := by
    have hconst : (fun ξ ↦ vz (erratumSol ch t ξ y)) = fun _ ↦ 0 := by
      ext ξ; simp [vz_apply, erratumSol_apply]
    rw [hconst, deriv_const]
  have hvyc' : deriv (fun η ↦ vy (erratumSol ch t x η)) y = 0 := by
    have hconst : (fun η ↦ vy (erratumSol ch t x η)) = fun _ ↦ 0 := by
      ext η; simp [vy_apply, erratumSol_apply]
    rw [hconst, deriv_const]
  have hvxc' : deriv (fun η ↦ vx (erratumSol ch t x η)) y = 0 := by
    have hconst : (fun η ↦ vx (erratumSol ch t x η)) = fun _ ↦ 1 := by
      ext η; simp [vx_apply, erratumSol_apply]
    rw [hconst, deriv_const]
  have hvzc' : deriv (fun η ↦ vz (erratumSol ch t x η)) y = 0 := by
    have hconst : (fun η ↦ vz (erratumSol ch t x η)) = fun _ ↦ 0 := by
      ext η; simp [vz_apply, erratumSol_apply]
    rw [hconst, deriv_const]
  have heta : etaGlm (erratumSol ch t) x y = fun i ↦
      match i.1 with
      | 5 => (1 / ch) * (((2 + x - t) / ch - ch * t) * 1)
      | 9 => 1 / ch
      | _ => 0 := by
    ext i
    rw [etaGlm_apply, hψx, hψy, zero_mul, add_zero]
    fin_cases i <;> simp [upsilonX_apply, vx_apply, erratumSol_apply]
  rw [satisfiesGlmCglCon_iff, hdt, hfx, hfy, heta]
  ext i
  fin_cases i
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply,
      hvxc, hvyc, hvzc, hvxc', hvyc', hvzc']
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    field_simp [hch]; ring
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, ncEtaCgl_apply]
    norm_num

/-- **Erratum 2** (`cas-sc-main.tex:354, 378, 383`, Lemma 3.1): refutation under all standing
hypotheses (`SatisfiesGlmCglCon`, `IsKatoRegime3`, `0 < magSq`, smoothness) of the printed `+`
sign in `∂_t ℰ + ∂_x q_x + ∂_y q_y + Φ(U)(∇ · B) = 0`. -/
theorem erratum_lemma_ent_eq_glm_plus_sign_false {ch : ℝ} (hch : ch ≠ 0) :
    ¬ (∀ U : ℝ → ℝ → ℝ → Fin 10 → ℝ, ∀ t x y : ℝ,
      SatisfiesGlmCglCon ch U t x y → IsKatoRegime3 (U t x y) →
        0 < magSq (U t x y) →
        DifferentiableAt ℝ (fun τ ↦ U τ x y) t →
        DifferentiableAt ℝ (fun ξ ↦ U t ξ y) x →
        DifferentiableAt ℝ (fun η ↦ U t x η) y →
        deriv (fun τ ↦ entropyFun (U τ x y)) t +
          deriv (fun ξ ↦ entropyFluxX (U t ξ y)) x +
          deriv (fun η ↦ entropyFluxY (U t x η)) y +
          phiGodunov (U t x y) *
            (deriv (fun ξ ↦ U t ξ y 6) x + deriv (fun η ↦ U t x η 7) y) = 0) := by
  intro hclaim
  have hk3 := erratumSol_isKatoRegime3 ch
  have hpos := (isKatoRegime3_iff.mp hk3).1.isPositiveState
  have hB : 0 < magSq (erratumSol ch 0 0 0) := by
    rw [magSq_apply]; simp [erratumSol_apply]
  have hdif := erratumSol_differentiableAt ch 0 0 0
  have hsol : SatisfiesGlmCglCon ch (erratumSol ch) 0 0 0 :=
    erratumSol_satisfiesGlmCglCon hch (by norm_num)
  have hplus := hclaim (erratumSol ch) 0 0 0 hsol hk3 hB hdif.1 hdif.2.1 hdif.2.2
  have hrep := lemma_ent_eq_glm_repaired hsol hpos hB hdif.1 hdif.2.1 hdif.2.2
  have hphi : phiGodunov (erratumSol ch 0 0 0) = 4 := by
    have hp0 : pPerp (erratumSol ch 0 0 0) = 1 := by
      rw [pPerp_apply]; simp [erratumSol_apply]; ring
    rw [phiGodunov_apply, vDotB_apply, hp0]
    simp [erratumSol_apply]; norm_num
  have hbx : deriv (fun ξ ↦ erratumSol ch 0 ξ 0 6) 0 = 1 := by
    have hid : HasDerivAt (fun ξ : ℝ ↦ ξ) (1 : ℝ) 0 := hasDerivAt_id 0
    have hd : HasDerivAt (fun ξ ↦ erratumSol ch 0 ξ 0 6) 1 0 := by
      have hd0 : HasDerivAt (fun ξ ↦ (2 + ξ - 0 : ℝ)) 1 0 := by
        convert ((hasDerivAt_const 0 (2 : ℝ)).fun_add hid).fun_sub
          (hasDerivAt_const 0 (0 : ℝ)) using 1
        ring
      refine hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp [erratumSol_apply]
    exact hd.deriv
  have hby : deriv (fun η ↦ erratumSol ch 0 0 η 7) 0 = 0 :=
    deriv_const 0 (erratumSol ch 0 0 0 7)
  rw [hphi, hbx, hby] at hplus hrep
  linarith

/-- **Erratum 3** (`cas-sc-main.tex:472`, Eq. `\eqref{eq:ent_def_glm}`): refutation of
`q_x'(U) = V f_x'(U)` and `q_y'(U) = V f_y'(U)` at `erratumSol ch 0 0 0 ∈ IsKatoRegime3`. -/
theorem erratum_ent_flux_chain_false (ch : ℝ) :
    ∃ U : Fin 10 → ℝ, IsKatoRegime3 U ∧ 0 < magSq U ∧
      fderiv ℝ entropyFluxX U ≠ (dotProductCLM (entropyVar U)).comp (fluxXDerivCLM ch U) ∧
      fderiv ℝ entropyFluxY U ≠ (dotProductCLM (entropyVar U)).comp (fluxYDerivCLM ch U) := by
  refine ⟨erratumSol ch 0 0 0, erratumSol_isKatoRegime3 ch, ?_, ?_, ?_⟩
  · rw [magSq_apply]; simp [erratumSol_apply]
  · have hpos := (isKatoRegime3_iff.mp (erratumSol_isKatoRegime3 ch)).1.isPositiveState
    have hfx := (hasFDerivAt_entropyFluxX_repaired ch hpos).fderiv
    intro heq
    rw [heq] at hfx
    have h6 : (((dotProductCLM (entropyVar (erratumSol ch 0 0 0))).comp
        (fluxXDerivCLM ch (erratumSol ch 0 0 0)) +
        phiGodunov (erratumSol ch 0 0 0) • projCLM 6) (Pi.single 6 (1 : ℝ))) =
        (((dotProductCLM (entropyVar (erratumSol ch 0 0 0))).comp
          (fluxXDerivCLM ch (erratumSol ch 0 0 0))) (Pi.single 6 (1 : ℝ))) :=
      congrArg (fun L ↦ L (Pi.single (6 : Fin 10) (1 : ℝ))) hfx.symm
    have hphi : phiGodunov (erratumSol ch 0 0 0) = 4 := by
      have hp0 : pPerp (erratumSol ch 0 0 0) = 1 := by
        rw [pPerp_apply]; simp [erratumSol_apply]; ring
      rw [phiGodunov_apply, vDotB_apply, hp0]
      simp [erratumSol_apply]; norm_num
    simp only [add_apply, smul_apply, smul_eq_mul, projCLM_apply, Pi.single_eq_same,
      mul_one] at h6
    linarith
  · have hpos := (isKatoRegime3_iff.mp (erratumSol_isKatoRegime3 ch)).1.isPositiveState
    have hfy := (hasFDerivAt_entropyFluxY_repaired ch hpos).fderiv
    intro heq
    rw [heq] at hfy
    have h7 : (((dotProductCLM (entropyVar (erratumSol ch 0 0 0))).comp
        (fluxYDerivCLM ch (erratumSol ch 0 0 0)) +
        phiGodunov (erratumSol ch 0 0 0) • projCLM 7) (Pi.single 7 (1 : ℝ))) =
        (((dotProductCLM (entropyVar (erratumSol ch 0 0 0))).comp
          (fluxYDerivCLM ch (erratumSol ch 0 0 0))) (Pi.single 7 (1 : ℝ))) :=
      congrArg (fun L ↦ L (Pi.single (7 : Fin 10) (1 : ℝ))) hfy.symm
    have hphi : phiGodunov (erratumSol ch 0 0 0) = 4 := by
      have hp0 : pPerp (erratumSol ch 0 0 0) = 1 := by
        rw [pPerp_apply]; simp [erratumSol_apply]; ring
      rw [phiGodunov_apply, vDotB_apply, hp0]
      simp [erratumSol_apply]; norm_num
    simp only [add_apply, smul_apply, smul_eq_mul, projCLM_apply, Pi.single_eq_same,
      mul_one] at h7
    linarith

end ErrataTwoAndThree

end Papers.arxiv_2602_20757
