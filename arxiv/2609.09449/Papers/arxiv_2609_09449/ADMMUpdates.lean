module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09449.MoorePenrose

/-!
# ADMM and sGS-ADMM Primal–Dual Updates and Shared Auxiliary $z$-Dynamics

Primal–dual splitting iterations and auxiliary $z$-variable reductions for the Alternating Direction
Method of Multipliers (ADMM) and symmetric Gauss–Seidel ADMM (sGS-ADMM) on linear conic programming
(`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Shared auxiliary $z$-operator `admmMap` and residual field**:
   $T_\theta(z) = z - P_{\mathcal{A}}[\Pi_K(z) - \mathcal{A}^\dagger b] -
   \tau P_{\mathcal{A}}^\perp[-\Pi_{K^*}(-z) + \sigma c]$ and its residual `residualMap_admmMap`.
2. **Classical three-step ADMM and four-step sGS-ADMM primal–dual updates**:
   `admmYUpdate`, `admmPrimalDualStep`, `sgsAdmmPrimalDualStep`, auxiliary state encoding
   `admmAuxState`, primal and dual-slack recovery formulas (`admmPrimalDualStep_fst`,
   `admmPrimalDualStep_snd_snd`, `sgsAdmmPrimalDualStep_fst`, `sgsAdmmPrimalDualStep_snd_snd`),
   and proof that both algorithms induce the exact same one-step $z$-update `admmMap`.
3. **Distinct primal–dual iterate recovery on a shared $z$-orbit**:
   explicit cone-feasible 2D LP witness `exists_admmPrimalDualStep_ne_sgsAdmmPrimalDualStep`
   demonstrating that ADMM and sGS-ADMM share $z^{(1)}$ while producing distinct $(x^{(1)},
   y^{(1)})$ iterates.

## Main declarations

- Shared $z$-operator & primal–dual updates: `admmMap`, `admmMap_def`, `residualMap_admmMap`,
  `admmYUpdate`, `admmPrimalDualStep`, `admmAuxState`, `sgsAdmmPrimalDualStep`.
- Variable recovery & shared $z$-dynamics: `admmPrimalDualStep_snd_snd`, `admmPrimalDualStep_fst`,
  `admmAuxState_admmPrimalDualStep`, `sgsAdmmPrimalDualStep_snd_snd`, `sgsAdmmPrimalDualStep_fst`,
  `admmAuxState_sgsAdmmPrimalDualStep`, `admmAuxState_sgsAdmmPrimalDualStep_eq_admmPrimalDualStep`.
- Distinct recovery witness: `exists_admmPrimalDualStep_ne_sgsAdmmPrimalDualStep`.

## Source correspondence

Anchored to `tables/fom.tex` and
`sections/appendix.tex`:
- `\label{tab:fom}`,
  `\label{eq:app:fom:admm-recover}`: `admmMap`, `admmPrimalDualStep`, `admmAuxState`,
  `admmPrimalDualStep_fst`, `admmPrimalDualStep_snd_snd`, `admmAuxState_admmPrimalDualStep`.
- `\label{eq:app:fom:sgs}`, `\label{eq:app:fom:sgs-recover}`:
  `sgsAdmmPrimalDualStep`, `sgsAdmmPrimalDualStep_fst`, `sgsAdmmPrimalDualStep_snd_snd`,
  `admmAuxState_sgsAdmmPrimalDualStep`, `admmAuxState_sgsAdmmPrimalDualStep_eq_admmPrimalDualStep`,
  `exists_admmPrimalDualStep_ne_sgsAdmmPrimalDualStep`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2609_09449

section ADMMAndSGSADMMUpdates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma proj_sub_innerDual_proj_neg_aux (K : ProperCone ℝ X) (z : X) :
    K.proj z - (ProperCone.innerDual (K : Set X)).proj (-z) = z := by
  have h := K.add_polar_proj_eq_self z
  rwa [K.polar_proj_eq_neg_innerDual_proj_neg, ← sub_eq_add_neg] at h

private lemma innerDual_proj_neg_eq_sub_aux (K : ProperCone ℝ X) (z : X) :
    (ProperCone.innerDual (K : Set X)).proj (-z) = K.proj z - z := by
  have h := proj_sub_innerDual_proj_neg_aux K z
  calc (ProperCone.innerDual (K : Set X)).proj (-z)
      = K.proj z - (K.proj z - (ProperCone.innerDual (K : Set X)).proj (-z)) := by abel
    _ = K.proj z - z := by rw [h]

/-- Fixed-point operator $T_\theta : X \to X$ shared by ADMM and sGS-ADMM in the auxiliary
$z$-variable:
$T_\theta(z) = z - P_{\mathcal{A}}[\Pi_K(z) - \mathcal{A}^\dagger b] -
\tau P_{\mathcal{A}}^\perp[-\Pi_{K^*}(-z) + \sigma c]$. -/
noncomputable def admmMap (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y) (z : X) : X :=
  z - rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) -
    τ • kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost)

/-- Definitional unfolding of `admmMap`. -/
theorem admmMap_def (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y) (z : X) :
    admmMap K σ τ θ z =
      z - rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) -
        τ • kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost) := rfl

/-- Spatial residual map $\delta_\theta(z) = T_\theta(z) - z$ of `admmMap`. -/
theorem residualMap_admmMap (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y) (z : X) :
    residualMap (admmMap K σ τ) θ z =
      -rangeAdjProj θ.op (K.proj z - moorePenrose θ.op θ.rhs) -
        τ • kerOpProj θ.op (-(ProperCone.innerDual (K : Set X)).proj (-z) + σ • θ.cost) := by
  rw [residualMap_apply, admmMap_def]; abel

/-- Multiplier update $(\mathcal{A}\mathcal{A}^*)^{-1}[\sigma^{-1} b -
\mathcal{A}(\sigma^{-1} x + s - c)]$ used by ADMM and sGS-ADMM. -/
noncomputable def admmYUpdate (σ : ℝ) (θ : ConicLPParam X Y) (x s : X) : Y :=
  gramInv θ.op (σ⁻¹ • θ.rhs - θ.op (σ⁻¹ • x + s - θ.cost))

/-- Definitional unfolding of `admmYUpdate`. -/
theorem admmYUpdate_def (σ : ℝ) (θ : ConicLPParam X Y) (x s : X) :
    admmYUpdate σ θ x s = gramInv θ.op (σ⁻¹ • θ.rhs - θ.op (σ⁻¹ • x + s - θ.cost)) := rfl

/-- Classical three-step primal–dual ADMM iteration $(x^{(k)}, y^{(k)}, s^{(k)}) \mapsto
(x^{(k+1)}, y^{(k+1)}, s^{(k+1)})$ with penalty parameter $\sigma$ and multiplier step length
$\tau$. -/
noncomputable def admmPrimalDualStep (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y)
    (p : X × Y × X) : X × Y × X :=
  let yNext := admmYUpdate σ θ p.1 p.2.2
  let sNext := (ProperCone.innerDual (K : Set X)).proj
    (θ.cost - ContinuousLinearMap.adjoint θ.op yNext - σ⁻¹ • p.1)
  let xNext := p.1 + (τ * σ) • (ContinuousLinearMap.adjoint θ.op yNext + sNext - θ.cost)
  (xNext, yNext, sNext)

/-- Definitional unfolding of `admmPrimalDualStep`. -/
theorem admmPrimalDualStep_def (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y)
    (p : X × Y × X) :
    admmPrimalDualStep K σ τ θ p =
      let yNext := admmYUpdate σ θ p.1 p.2.2
      let sNext := (ProperCone.innerDual (K : Set X)).proj
        (θ.cost - ContinuousLinearMap.adjoint θ.op yNext - σ⁻¹ • p.1)
      let xNext := p.1 + (τ * σ) • (ContinuousLinearMap.adjoint θ.op yNext + sNext - θ.cost)
      (xNext, yNext, sNext) := rfl

/-- Auxiliary state encoding
$z = P_{\mathcal{A}}^\perp x + \mathcal{A}^\dagger b - \sigma P_{\mathcal{A}} s -
\sigma P_{\mathcal{A}}^\perp c$ mapping primal–dual triples $(x, y, s)$ into $X$. -/
noncomputable def admmAuxState (σ : ℝ) (θ : ConicLPParam X Y) (p : X × Y × X) : X :=
  kerOpProj θ.op p.1 + moorePenrose θ.op θ.rhs - σ • rangeAdjProj θ.op p.2.2 -
    σ • kerOpProj θ.op θ.cost

/-- Definitional unfolding of `admmAuxState`. -/
theorem admmAuxState_def (σ : ℝ) (θ : ConicLPParam X Y) (p : X × Y × X) :
    admmAuxState σ θ p =
      kerOpProj θ.op p.1 + moorePenrose θ.op θ.rhs - σ • rangeAdjProj θ.op p.2.2 -
        σ • kerOpProj θ.op θ.cost := rfl

/-- Four-step symmetric Gauss–Seidel ADMM (sGS-ADMM) iteration
$(x^{(k)}, y^{(k)}, s^{(k)}) \mapsto (x^{(k+1)}, y^{(k+1)}, s^{(k+1)})$, inserting an extra
multiplier update $y^{(k+1)}$ after $s^{(k+1)}$. -/
noncomputable def sgsAdmmPrimalDualStep (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y)
    (p : X × Y × X) : X × Y × X :=
  let yHalf := admmYUpdate σ θ p.1 p.2.2
  let sNext := (ProperCone.innerDual (K : Set X)).proj
    (θ.cost - ContinuousLinearMap.adjoint θ.op yHalf - σ⁻¹ • p.1)
  let yNext := admmYUpdate σ θ p.1 sNext
  let xNext := p.1 + (τ * σ) • (ContinuousLinearMap.adjoint θ.op yNext + sNext - θ.cost)
  (xNext, yNext, sNext)

/-- Definitional unfolding of `sgsAdmmPrimalDualStep`. -/
theorem sgsAdmmPrimalDualStep_def (K : ProperCone ℝ X) (σ τ : ℝ) (θ : ConicLPParam X Y)
    (p : X × Y × X) :
    sgsAdmmPrimalDualStep K σ τ θ p =
      let yHalf := admmYUpdate σ θ p.1 p.2.2
      let sNext := (ProperCone.innerDual (K : Set X)).proj
        (θ.cost - ContinuousLinearMap.adjoint θ.op yHalf - σ⁻¹ • p.1)
      let yNext := admmYUpdate σ θ p.1 sNext
      let xNext := p.1 + (τ * σ) • (ContinuousLinearMap.adjoint θ.op yNext + sNext - θ.cost)
      (xNext, yNext, sNext) := rfl

private lemma adjoint_admmYUpdate (σ : ℝ) (θ : ConicLPParam X Y) (x w : X) :
    ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ x w) =
      σ⁻¹ • moorePenrose θ.op θ.rhs - rangeAdjProj θ.op (σ⁻¹ • x + w - θ.cost) := by
  change moorePenrose θ.op (σ⁻¹ • θ.rhs - θ.op (σ⁻¹ • x + w - θ.cost)) = _
  rw [map_sub, map_smul]; rfl

private lemma cost_sub_adjoint_admmYUpdate_sub_inv_smul {σ : ℝ} (hσ : 0 < σ)
    (θ : ConicLPParam X Y) (p : X × Y × X) :
    θ.cost - ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 p.2.2) - σ⁻¹ • p.1 =
      σ⁻¹ • (-admmAuxState σ θ p) := by
  rw [adjoint_admmYUpdate, admmAuxState_def, kerOpProj_apply, kerOpProj_apply]
  simp only [map_sub, map_add, map_smul, smul_neg, smul_sub, smul_add, smul_smul,
    inv_mul_cancel₀ hσ.ne', one_smul]
  abel

/-- Dual-slack recovery formula for ADMM:
$s^{(k+1)} = \sigma^{-1} \Pi_{K^*}(-z^{(k)})$ for $\sigma > 0$. -/
theorem admmPrimalDualStep_snd_snd (K : ProperCone ℝ X) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ)
    (θ : ConicLPParam X Y) (p : X × Y × X) :
    (admmPrimalDualStep K σ τ θ p).2.2 =
      σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-admmAuxState σ θ p) := by
  change (ProperCone.innerDual (K : Set X)).proj
    (θ.cost - ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 p.2.2) - σ⁻¹ • p.1) = _
  rw [cost_sub_adjoint_admmYUpdate_sub_inv_smul hσ,
    ProperCone.proj_smul_of_nonneg (inv_nonneg.mpr hσ.le)]

/-- Primal recovery formula for ADMM:
$x^{(k+1)} = (1 - \tau) x^{(k)} + \tau \Pi_K(z^{(k)})$ for $\sigma > 0$. -/
theorem admmPrimalDualStep_fst (K : ProperCone ℝ X) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ)
    (θ : ConicLPParam X Y) (p : X × Y × X) :
    (admmPrimalDualStep K σ τ θ p).1 =
      (1 - τ) • p.1 + τ • K.proj (admmAuxState σ θ p) := by
  set z := admmAuxState σ θ p
  have hs := admmPrimalDualStep_snd_snd K hσ τ θ p
  have hy := cost_sub_adjoint_admmYUpdate_sub_inv_smul hσ θ p
  change p.1 + (τ * σ) • (ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 p.2.2) +
    (admmPrimalDualStep K σ τ θ p).2.2 - θ.cost) = (1 - τ) • p.1 + τ • K.proj z
  have hinner : ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 p.2.2) +
      (admmPrimalDualStep K σ τ θ p).2.2 - θ.cost =
      σ⁻¹ • (K.proj z - p.1) := by
    have hsum : z + (ProperCone.innerDual (K : Set X)).proj (-z) = K.proj z := by
      have hm := proj_sub_innerDual_proj_neg_aux K z
      calc z + (ProperCone.innerDual (K : Set X)).proj (-z)
          = (K.proj z - (ProperCone.innerDual (K : Set X)).proj (-z)) +
              (ProperCone.innerDual (K : Set X)).proj (-z) := by rw [hm]
        _ = K.proj z := sub_add_cancel _ _
    calc ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 p.2.2) +
            (admmPrimalDualStep K σ τ θ p).2.2 - θ.cost
        = -(θ.cost - ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 p.2.2) - σ⁻¹ • p.1) +
            (admmPrimalDualStep K σ τ θ p).2.2 - σ⁻¹ • p.1 := by abel
      _ = -(σ⁻¹ • (-z)) + σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z) - σ⁻¹ • p.1 := by
            rw [hy, hs]
      _ = σ⁻¹ • ((z + (ProperCone.innerDual (K : Set X)).proj (-z)) - p.1) := by
            rw [smul_neg, neg_neg, smul_sub, smul_add]
      _ = σ⁻¹ • (K.proj z - p.1) := by rw [hsum]
  rw [hinner, smul_smul, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one, smul_sub, sub_smul, one_smul]
  abel

private lemma kerOpProj_admmAuxState {κ : ℝ} {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op)
    (σ : ℝ) (p : X × Y × X) :
    kerOpProj θ.op (admmAuxState σ θ p) = kerOpProj θ.op p.1 - σ • kerOpProj θ.op θ.cost := by
  rw [admmAuxState_def]
  simp only [map_sub, map_add, map_smul]
  rw [kerOpProj_kerOpProj hθ, kerOpProj_moorePenrose hθ, kerOpProj_rangeAdjProj hθ,
    kerOpProj_kerOpProj hθ, smul_zero, add_zero, sub_zero]

/-- One step of classical three-step ADMM evolves `admmAuxState` by `admmMap`:
$z^{(k+1)} = T_\theta(z^{(k)})$ under row coercivity and $\sigma > 0$. -/
theorem admmAuxState_admmPrimalDualStep (K : ProperCone ℝ X) {κ σ : ℝ} (τ : ℝ)
    {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hσ : 0 < σ) (p : X × Y × X) :
    admmAuxState σ θ (admmPrimalDualStep K σ τ θ p) =
      admmMap K σ τ θ (admmAuxState σ θ p) := by
  set z := admmAuxState σ θ p
  have hx := admmPrimalDualStep_fst K hσ τ θ p
  have hs := admmPrimalDualStep_snd_snd K hσ τ θ p
  have hkz : kerOpProj θ.op p.1 = kerOpProj θ.op z + σ • kerOpProj θ.op θ.cost :=
    eq_add_of_sub_eq (kerOpProj_admmAuxState hθ σ p).symm
  have hterm1 : kerOpProj θ.op (K.proj z) =
      kerOpProj θ.op (z + (ProperCone.innerDual (K : Set X)).proj (-z)) := by
    congr 1; rw [innerDual_proj_neg_eq_sub_aux]; abel
  have hterm2 : rangeAdjProj θ.op ((ProperCone.innerDual (K : Set X)).proj (-z)) =
      rangeAdjProj θ.op (K.proj z - z) := by
    rw [innerDual_proj_neg_eq_sub_aux]
  rw [admmAuxState_def, hx, hs]
  change kerOpProj θ.op ((1 - τ) • p.1 + τ • K.proj z) + moorePenrose θ.op θ.rhs -
    σ • rangeAdjProj θ.op (σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)) -
    σ • kerOpProj θ.op θ.cost = admmMap K σ τ θ z
  rw [map_add, map_smul, map_smul, map_smul, smul_inv_smul₀ hσ.ne', hkz, hterm1, hterm2,
    admmMap_def]
  simp only [kerOpProj_apply, map_add, map_sub, map_smul, map_neg, rangeAdjProj_moorePenrose hθ,
    smul_add, smul_sub, smul_neg, sub_smul, one_smul]
  abel

/-- Dual-slack recovery formula for sGS-ADMM:
$s^{(k+1)} = \sigma^{-1} \Pi_{K^*}(-z^{(k)})$ for $\sigma > 0$. -/
theorem sgsAdmmPrimalDualStep_snd_snd (K : ProperCone ℝ X) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ)
    (θ : ConicLPParam X Y) (p : X × Y × X) :
    (sgsAdmmPrimalDualStep K σ τ θ p).2.2 =
      σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-admmAuxState σ θ p) :=
  admmPrimalDualStep_snd_snd K hσ τ θ p

/-- Primal recovery formula for sGS-ADMM:
$x^{(k+1)} = (\mathrm{Id} - \tau P_{\mathcal{A}}) x^{(k)} +
\tau P_{\mathcal{A}}^\perp(\Pi_{K^*}(-z^{(k)}) - \sigma c) + \tau \mathcal{A}^\dagger b$
for $\sigma > 0$. -/
theorem sgsAdmmPrimalDualStep_fst (K : ProperCone ℝ X) {σ : ℝ} (hσ : 0 < σ) (τ : ℝ)
    (θ : ConicLPParam X Y) (p : X × Y × X) :
    (sgsAdmmPrimalDualStep K σ τ θ p).1 =
      (ContinuousLinearMap.id ℝ X - τ • rangeAdjProj θ.op) p.1 +
        τ • kerOpProj θ.op ((ProperCone.innerDual (K : Set X)).proj (-admmAuxState σ θ p) -
          σ • θ.cost) +
        τ • moorePenrose θ.op θ.rhs := by
  set z := admmAuxState σ θ p
  set sNext := (sgsAdmmPrimalDualStep K σ τ θ p).2.2
  have hs : σ • sNext = (ProperCone.innerDual (K : Set X)).proj (-z) := by
    dsimp only [sNext]
    rw [sgsAdmmPrimalDualStep_snd_snd K hσ τ θ p, smul_inv_smul₀ hσ.ne']
  change p.1 + (τ * σ) • (ContinuousLinearMap.adjoint θ.op (admmYUpdate σ θ p.1 sNext) +
    sNext - θ.cost) = _
  rw [adjoint_admmYUpdate, mul_smul]
  have hσ_term : σ • (σ⁻¹ • moorePenrose θ.op θ.rhs -
      rangeAdjProj θ.op (σ⁻¹ • p.1 + sNext - θ.cost) + sNext - θ.cost) =
      -rangeAdjProj θ.op p.1 + kerOpProj θ.op (σ • sNext - σ • θ.cost) +
        moorePenrose θ.op θ.rhs := by
    simp only [kerOpProj_apply, map_sub, map_add, map_smul, smul_sub, smul_add,
      smul_inv_smul₀ hσ.ne']
    abel
  rw [hσ_term, hs]
  simp only [FunLike.coe_sub, ContinuousLinearMap.id_apply, Pi.sub_apply,
    smul_apply, smul_add, smul_neg]
  abel

/-- One step of four-step sGS-ADMM also evolves `admmAuxState` by the exact same operator
`admmMap`: $z^{(k+1)} = T_\theta(z^{(k)})$ under row coercivity and $\sigma > 0$. -/
theorem admmAuxState_sgsAdmmPrimalDualStep (K : ProperCone ℝ X) {κ σ : ℝ} (τ : ℝ)
    {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hσ : 0 < σ) (p : X × Y × X) :
    admmAuxState σ θ (sgsAdmmPrimalDualStep K σ τ θ p) =
      admmMap K σ τ θ (admmAuxState σ θ p) := by
  set z := admmAuxState σ θ p
  have hx := sgsAdmmPrimalDualStep_fst K hσ τ θ p
  have hs := sgsAdmmPrimalDualStep_snd_snd K hσ τ θ p
  have hkz : kerOpProj θ.op p.1 = kerOpProj θ.op z + σ • kerOpProj θ.op θ.cost :=
    eq_add_of_sub_eq (kerOpProj_admmAuxState hθ σ p).symm
  have hkx : kerOpProj θ.op (sgsAdmmPrimalDualStep K σ τ θ p).1 =
      kerOpProj θ.op p.1 +
        τ • kerOpProj θ.op ((ProperCone.innerDual (K : Set X)).proj (-z) - σ • θ.cost) := by
    rw [hx]
    simp only [FunLike.coe_sub, ContinuousLinearMap.id_apply, Pi.sub_apply,
      smul_apply, map_add, map_sub, map_smul, kerOpProj_rangeAdjProj hθ, kerOpProj_kerOpProj hθ,
      kerOpProj_moorePenrose hθ, smul_zero, sub_zero, add_zero]
    rfl
  have hterm2 : rangeAdjProj θ.op ((ProperCone.innerDual (K : Set X)).proj (-z)) =
      rangeAdjProj θ.op (K.proj z - z) := by
    rw [innerDual_proj_neg_eq_sub_aux]
  rw [admmAuxState_def, hkx, hs]
  change kerOpProj θ.op p.1 +
      τ • kerOpProj θ.op ((ProperCone.innerDual (K : Set X)).proj (-z) - σ • θ.cost) +
      moorePenrose θ.op θ.rhs -
      σ • rangeAdjProj θ.op (σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-z)) -
      σ • kerOpProj θ.op θ.cost = admmMap K σ τ θ z
  rw [map_smul, smul_inv_smul₀ hσ.ne', hkz, hterm2, admmMap_def]
  simp only [kerOpProj_apply, map_sub, map_add, map_smul, map_neg, rangeAdjProj_moorePenrose hθ,
    smul_sub, smul_add, smul_neg]
  abel

/-- Equality of the auxiliary $z^{(k+1)}$ states produced by sGS-ADMM and ADMM from any shared
triple $p = (x^{(k)}, y^{(k)}, s^{(k)})$ under row coercivity and $\sigma > 0$. -/
theorem admmAuxState_sgsAdmmPrimalDualStep_eq_admmPrimalDualStep (K : ProperCone ℝ X)
    {κ σ : ℝ} (τ : ℝ) {θ : ConicLPParam X Y} (hθ : IsRowCoercive κ θ.op) (hσ : 0 < σ)
    (p : X × Y × X) :
    admmAuxState σ θ (sgsAdmmPrimalDualStep K σ τ θ p) =
      admmAuxState σ θ (admmPrimalDualStep K σ τ θ p) := by
  rw [admmAuxState_sgsAdmmPrimalDualStep K τ hθ hσ p, admmAuxState_admmPrimalDualStep K τ hθ hσ p]

end ADMMAndSGSADMMUpdates

section SGSRecoveryWitness

/-- Concrete cone-feasible 2D linear program witness showing that, although ADMM and sGS-ADMM share
the same one-step auxiliary state $z^{(1)}$, their recovered primal–dual iterates
$(x^{(1)}, y^{(1)}, s^{(1)})$ differ on a solvable row-coercive problem. -/
theorem exists_admmPrimalDualStep_ne_sgsAdmmPrimalDualStep :
    ∃ (θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ)
      (p : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)),
      let K := ProperCone.nonnegOrthant (Fin 2)
      IsRowCoercive 2 θ.op ∧
      θ ∈ kktDomain K ∧
      p.1 ∈ K ∧ p.2.2 ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      admmAuxState 1 θ (sgsAdmmPrimalDualStep K 1 1 θ p) =
        admmAuxState 1 θ (admmPrimalDualStep K 1 1 θ p) ∧
      (admmPrimalDualStep K 1 1 θ p).1 ≠ (sgsAdmmPrimalDualStep K 1 1 θ p).1 ∧
      (admmPrimalDualStep K 1 1 θ p).2.1 ≠ (sgsAdmmPrimalDualStep K 1 1 θ p).2.1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let K := ProperCone.nonnegOrthant (Fin 2)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let θ : ConicLPParam (EuclideanSpace ℝ (Fin 2)) ℝ := ⟨A, 0, 0⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0)
  let p : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) := (x₀, 0, 0)
  have hA_adj : ∀ y : ℝ, ContinuousLinearMap.adjoint A y = WithLp.toLp 2 (fun _ : Fin 2 ↦ y) := by
    intro y
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [A, add_apply, PiLp.proj_apply, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hA_gram : ∀ y : ℝ, A (ContinuousLinearMap.adjoint A y) = 2 * y := by
    intro y
    rw [hA_adj]
    simp only [A, add_apply, PiLp.proj_apply]
    ring
  have hcoerc : IsRowCoercive 2 θ.op := by
    refine ⟨zero_lt_two, fun y ↦ ?_⟩
    change 2 * ‖y‖ ^ 2 ≤ ⟪y, A (ContinuousLinearMap.adjoint A y)⟫_ℝ
    rw [hA_gram, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real]
    linarith
  have hginv : ∀ y : ℝ, gramInv A y = y / 2 := by
    intro y
    have h := DFunLike.congr_fun (comp_adjoint_comp_gramInv hcoerc) y
    change A (ContinuousLinearMap.adjoint A (gramInv A y)) = y at h
    rw [hA_gram] at h
    linarith
  have hkkt : θ ∈ kktDomain K := by
    rw [mem_kktDomain_iff]
    refine ⟨(0, 0, 0), ?_⟩
    rw [mem_kktSet_iff, isKKTPoint_iff]
    exact ⟨by simp [θ], by simp [θ], by simp, K.zero_mem,
      (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2)))).zero_mem⟩
  have hx₀_mem : x₀ ∈ K := by
    rw [ProperCone.mem_nonnegOrthant_iff]
    intro i; fin_cases i <;> simp [x₀, h10]
  have hs₀_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    (ProperCone.innerDual _).zero_mem
  have hy_admm : (admmPrimalDualStep K 1 1 θ p).2.1 = -1 := by
    change admmYUpdate 1 θ x₀ 0 = -1
    rw [admmYUpdate_def]
    have h1 : (1 : ℝ)⁻¹ • θ.rhs - θ.op ((1 : ℝ)⁻¹ • x₀ + 0 - θ.cost) = -2 := by
      simp [θ, A, x₀, h10]
    rw [h1]
    change gramInv A (-2) = -1
    rw [hginv]; norm_num
  have hs_next : (admmPrimalDualStep K 1 1 θ p).2.2 =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) := by
    change (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 2)))).proj
      (θ.cost - ContinuousLinearMap.adjoint θ.op (admmPrimalDualStep K 1 1 θ p).2.1 -
        (1 : ℝ)⁻¹ • x₀) = _
    rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, hy_admm]
    apply PiLp.ext; intro i
    rw [ProperCone.nonnegOrthant_proj_apply]
    change max ((0 - ContinuousLinearMap.adjoint A (-1) - (1 : ℝ)⁻¹ • x₀).ofLp i) 0 = _
    rw [hA_adj]
    fin_cases i
    · change max ((0 : ℝ) - (-1) - 1⁻¹ * 2) 0 = 0; norm_num
    · change max ((0 : ℝ) - (-1) - 1⁻¹ * 0) 0 = 1; norm_num
  have hy_sgs : (sgsAdmmPrimalDualStep K 1 1 θ p).2.1 = -(3 / 2 : ℝ) := by
    change admmYUpdate 1 θ x₀ (admmPrimalDualStep K 1 1 θ p).2.2 = -(3 / 2 : ℝ)
    rw [hs_next, admmYUpdate_def]
    have h1 : (1 : ℝ)⁻¹ • θ.rhs -
        θ.op ((1 : ℝ)⁻¹ • x₀ + WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) -
          θ.cost) = -3 := by
      simp only [θ, A, x₀, inv_one, one_smul, sub_zero, add_apply, PiLp.proj_apply, PiLp.add_apply,
        ↓reduceIte, h10]
      norm_num
    rw [h1]
    change gramInv A (-3) = -(3 / 2 : ℝ)
    rw [hginv]; norm_num
  have hx_neq : (admmPrimalDualStep K 1 1 θ p).1 ≠ (sgsAdmmPrimalDualStep K 1 1 θ p).1 := by
    intro hxeq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hxeq
    change (x₀ + ((1 : ℝ) * 1) • (ContinuousLinearMap.adjoint A (admmPrimalDualStep K 1 1 θ p).2.1 +
      (admmPrimalDualStep K 1 1 θ p).2.2 - 0)).ofLp 0 =
      (x₀ + ((1 : ℝ) * 1) • (ContinuousLinearMap.adjoint A (sgsAdmmPrimalDualStep K 1 1 θ p).2.1 +
        (admmPrimalDualStep K 1 1 θ p).2.2 - 0)).ofLp 0 at h0
    rw [hy_admm, hy_sgs, hs_next, hA_adj, hA_adj] at h0
    simp only [x₀, mul_one, one_smul, sub_zero, PiLp.add_apply, ↓reduceIte] at h0
    norm_num at h0
  exact ⟨θ, p, hcoerc, hkkt, hx₀_mem, hs₀_mem,
    admmAuxState_sgsAdmmPrimalDualStep_eq_admmPrimalDualStep K 1 hcoerc zero_lt_one p,
    hx_neq, by rw [hy_admm, hy_sgs]; norm_num⟩

end SGSRecoveryWitness

end Papers.arxiv_2609_09449
