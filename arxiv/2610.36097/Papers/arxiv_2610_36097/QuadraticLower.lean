module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.QuadraticUpper

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lower Bound on the Quadratic Stability Constant and Uniform Asymptotics

Formalization of `prop:quad-constant-lower` and the sharp asymptotic limit of `thm:quadratic-log`
for the least `(2, κ)`-shifted-loss stability constant `leastQuadStabConst d p` (`κ*_{p,d}`)
from `arXiv:2610.36097v1` (`olo_paper_quadratic_proof.tex:365-433`), under standard Lean axioms
only.
-/

public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

section LowerConstantDefs

/-- Witness coordinate `t = 1 / (p * (log p)^2)` for `prop:quad-constant-lower`. -/
def lowerWitnessT (p : ℝ) : ℝ :=
  1 / (p * Real.log p ^ 2)

/-- Unfolding of `lowerWitnessT`. -/
theorem lowerWitnessT_apply (p : ℝ) : lowerWitnessT p = 1 / (p * Real.log p ^ 2) := by rfl

/-- Witness Hessian entry `J_11 = 1 + p * log p * t^((p-2)/(p-1)) + (p - p * log p) * t^2`. -/
def lowerWitnessJ11 (p : ℝ) : ℝ :=
  1 + p * Real.log p * lowerWitnessT p ^ ((p - 2) / (p - 1)) +
    (p - p * Real.log p) * lowerWitnessT p ^ 2

/-- Unfolding of `lowerWitnessJ11`. -/
theorem lowerWitnessJ11_apply (p : ℝ) :
    lowerWitnessJ11 p =
      1 + p * Real.log p * lowerWitnessT p ^ ((p - 2) / (p - 1)) +
        (p - p * Real.log p) * lowerWitnessT p ^ 2 := by rfl

/-- Lower-bound constant `underline{κ}_p` from `prop:quad-constant-lower`. -/
def lowerKappa (p : ℝ) : ℝ :=
  1 / (2 * lowerWitnessJ11 p * (1 - (1 - 1 / p) * lowerWitnessT p ^ (1 / (p - 1))))

/-- Unfolding of `lowerKappa`. -/
theorem lowerKappa_apply (p : ℝ) :
    lowerKappa p =
      1 / (2 * lowerWitnessJ11 p * (1 - (1 - 1 / p) * lowerWitnessT p ^ (1 / (p - 1)))) := by
  rfl

/-- Least `(2, κ)`-shifted-loss stability constant `κ*_{p,d}` of `regF2 p` on `lpBall d p`. -/
def leastQuadStabConst (d : ℕ) (p : ℝ) : ℝ :=
  sInf {κ : ℝ | IsShiftedLossStable (d := d) p 2 κ (regF2 p)}

/-- Unfolding of `leastQuadStabConst`. -/
theorem leastQuadStabConst_def (d : ℕ) (p : ℝ) :
    leastQuadStabConst d p = sInf {κ : ℝ | IsShiftedLossStable (d := d) p 2 κ (regF2 p)} := by
  rfl

end LowerConstantDefs

section MatrixAndTaylorHelpers

private lemma inv_entry_mul_entry_ge_one {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.PosDef) (i₀ : Fin d) :
    1 ≤ (J i₀ i₀) * (J⁻¹ i₀ i₀) := by
  let e : Fin d → ℝ := Pi.single i₀ 1
  let z : Fin d → ℝ := J⁻¹ *ᵥ e
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.det_pos.ne'
  have hJz : J *ᵥ z = e := by
    dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have heJe : e ⬝ᵥ (J *ᵥ e) = J i₀ i₀ := by
    simp [e, single_dotProduct, Matrix.mulVec_single]
  have hez : e ⬝ᵥ z = J⁻¹ i₀ i₀ := by
    simp [e, z, single_dotProduct, Matrix.mulVec_single]
  have hze : z ⬝ᵥ e = J⁻¹ i₀ i₀ := by
    rw [dotProduct_comm, hez]
  have hquad : ∀ α : ℝ, 0 ≤ J i₀ i₀ - 2 * α + α ^ 2 * J⁻¹ i₀ i₀ := by
    intro α
    let w : Fin d → ℝ := e - α • z
    have hnn : 0 ≤ w ⬝ᵥ (J *ᵥ w) := by
      rcases eq_or_ne w 0 with hw0 | hwnz
      · simp [hw0]
      · exact (hJ.dotProduct_mulVec_pos hwnz).le
    have hwJ : J *ᵥ w = J *ᵥ e - α • e := by
      dsimp [w]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hJz]
    have hdot_sym : z ⬝ᵥ (J *ᵥ e) = e ⬝ᵥ e := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, hJ.isHermitian.eq, hJz]
    have hee : e ⬝ᵥ e = 1 := by simp [e]
    have hcalc : w ⬝ᵥ (J *ᵥ w) = J i₀ i₀ - 2 * α + α ^ 2 * J⁻¹ i₀ i₀ := by
      dsimp [w]
      rw [hwJ, dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, heJe, hdot_sym, hee, hze]
      simp only [smul_eq_mul]
      ring
    linarith
  have hc_pos : 0 < J⁻¹ i₀ i₀ := by
    have hne : e ≠ 0 := by
      intro h0
      have := congrFun h0 i₀
      simp [e] at this
    simpa [z, hez] using hJ.inv.dotProduct_mulVec_pos hne
  have hval := hquad (J⁻¹ i₀ i₀)⁻¹
  have halg : 2 * (J⁻¹ i₀ i₀)⁻¹ - ((J⁻¹ i₀ i₀)⁻¹) ^ 2 * J⁻¹ i₀ i₀ = (J⁻¹ i₀ i₀)⁻¹ := by
    field_simp [hc_pos.ne']
    ring
  have hinv_le : (J⁻¹ i₀ i₀)⁻¹ ≤ J i₀ i₀ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hinv_le hc_pos.le
  rwa [inv_mul_cancel₀ hc_pos.ne'] at hmul

private lemma hasDerivWithinAt_bregman_second_lower {φ φ' : ℝ → ℝ} {φ''0 : ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hderiv : HasDerivAt (fun t ↦ φ' t) φ''0 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ ϑ ∈ Set.Ioo (0 : ℝ) δ,
      ((φ''0 - ε) / 2) * ϑ ^ 2 ≤ φ ϑ - φ 0 - φ' 0 * ϑ := by
  intro ε hε
  have htend := hasDerivAt_iff_tendsto_slope.1 hderiv
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := htend ε hε
  refine ⟨δ, hδ_pos, fun ϑ hϑ ↦ ?_⟩
  let k : ℝ → ℝ := fun s ↦ φ s - φ 0 - φ' 0 * s - ((φ''0 - ε) / 2) * s ^ 2
  have hk_cont : Continuous k := by
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
    fun_prop
  have hk_deriv : ∀ s : ℝ, HasDerivAt k (φ' s - φ' 0 - (φ''0 - ε) * s) s := fun s ↦ by
    have hd1 := (hφ s).sub_const (φ 0)
    have hd2 := (hasDerivAt_id s).mul_const (φ' 0)
    have hd3 := (hasDerivAt_pow 2 s).const_mul ((φ''0 - ε) / 2)
    have hkeq : k = fun x ↦ φ x - φ 0 - id x * φ' 0 - ((φ''0 - ε) / 2) * x ^ 2 := by
      ext x; simp [k]; ring
    rw [hkeq]
    exact (((hd1.sub hd2).sub hd3).congr_deriv (by simp; ring))
  have hk_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) ϑ, 0 ≤ φ' s - φ' 0 - (φ''0 - ε) * s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hs_mem : s ∈ ({0}ᶜ : Set ℝ) := hs_pos.ne'
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact hs.2.trans hϑ.2
    have hball := hδ hs_mem hs_dist
    rw [Real.dist_eq, slope_def_field, sub_zero, abs_lt] at hball
    have hlow : φ''0 - ε < (φ' s - φ' 0) / s := by linarith
    have hmul := (lt_div_iff₀ hs_pos).1 hlow
    linarith
  have hk_mono : MonotoneOn k (Set.Icc 0 ϑ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ϑ) hk_cont.continuousOn
      (fun s _ ↦ (hk_deriv s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    exact hk_nonneg s hs
  have hk0 : k 0 = 0 := by simp [k]
  have hle := hk_mono (left_mem_Icc.2 hϑ.1.le) (right_mem_Icc.2 hϑ.1.le) hϑ.1.le
  rw [hk0] at hle
  dsimp [k] at hle
  linarith

end MatrixAndTaylorHelpers

section QuadConstantLowerProof

/-- Lower bound of `prop:quad-constant-lower`: any `(2, κ)`-shifted-loss stability constant of
`regF2 p` for `exp 1 < p` and `2 ≤ d` satisfies `lowerKappa p ≤ κ`. -/
theorem lowerKappa_le_of_isShiftedLossStable {d : ℕ} {p κ : ℝ} (hp : Real.exp 1 < p)
    (hd : 2 ≤ d) (hstab : IsShiftedLossStable (d := d) p 2 κ (regF2 p)) :
    lowerKappa p ≤ κ := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hp2 : 2 ≤ p := (hexp2.trans hp).le
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp2
  have hr_pos : 0 < dualExp p := zero_lt_one.trans hr1
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  set t := lowerWitnessT p
  have hlog_gt1 : 1 < Real.log p := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log p := Real.log_lt_log (Real.exp_pos 1) hp
  have ht_pos : 0 < t := by
    rw [show t = lowerWitnessT p from rfl, lowerWitnessT_apply]
    positivity
  have ht_lt1 : t < 1 := by
    rw [show t = lowerWitnessT p from rfl, lowerWitnessT_apply, div_lt_one (by positivity)]
    nlinarith
  set r := dualExp p
  have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht_pos r
  have htr_lt1 : t ^ r < 1 := Real.rpow_lt_one ht_pos.le ht_lt1 hr_pos
  have h1tr_pos : 0 < 1 - t ^ r := sub_pos.2 htr_lt1
  let c₁ : ℝ := (1 - t ^ r) ^ (1 / r)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos h1tr_pos _
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i ↦ if i = i₀ then t else if i = i₁ then c₁ else 0)
  have hv_norm : supportFun p v = 1 := by
    rw [supportFun_apply, Convex.lpVecNorm_apply]
    have hsum : ∑ i : Fin d, |v.ofLp i| ^ r = 1 := by
      have hterm0 : |v.ofLp i₀| ^ r = t ^ r := by
        simp [v, abs_of_pos ht_pos]
      have hterm1 : |v.ofLp i₁| ^ r = 1 - t ^ r := by
        simp only [v, hi_ne.symm, ↓reduceIte, abs_of_pos hc₁_pos]
        dsimp [c₁]
        rw [← Real.rpow_mul h1tr_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      have hsplit : ∑ i : Fin d, |v.ofLp i| ^ r =
          |v.ofLp i₀| ^ r + |v.ofLp i₁| ^ r := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.2 ⟨hi_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hi₁_mem]
        have hzero : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, |v.ofLp i| ^ r = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne1 : i ≠ i₁ := (Finset.mem_erase.1 hi).1
          have hne0 : i ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          simp [v, hne0, hne1, hr_pos.ne']
        rw [hzero, add_zero]
      rw [hsplit, hterm0, hterm1]
      ring
    rw [hsum, Real.one_rpow]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, supportFun_zero hp1] at hv_norm
    norm_num at hv_norm
  let u : EuclideanSpace ℝ (Fin d) := ftlSelect p v
  have hu_norm : primalNorm p u = 1 := primalNorm_ftlSelect_eq_one hp1 hv_ne
  have hu_i₀ : u.ofLp i₀ = t ^ (1 / (p - 1)) := by
    have hr_sub : r - 1 = 1 / (p - 1) := by
      dsimp [r]; rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
    dsimp [u]
    rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply, hv_norm,
      Real.one_rpow, div_one, show v.ofLp i₀ = t by simp [v], Convex.lpPowerDeriv_of_pos ht_pos,
      hr_sub]
  have hu_i₁ : u.ofLp i₁ = (1 - t ^ r) ^ (1 / p) := by
    have hexp : (1 / r) * (r - 1) = 1 / p := by
      dsimp [r]; rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith, hp0.ne']; ring
    dsimp [u]
    rw [ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply, hv_norm,
      Real.one_rpow, div_one, show v.ofLp i₁ = c₁ by simp [v, hi_ne.symm],
      Convex.lpPowerDeriv_of_pos hc₁_pos, show c₁ = (1 - t ^ r) ^ (1 / r) from rfl,
      ← Real.rpow_mul h1tr_pos.le, hexp]
  have hu_other : ∀ i, i ≠ i₀ → i ≠ i₁ → u.ofLp i = 0 := fun i h0 h1 ↦ by
    simp [u, ftlSelect_apply, Convex.lpVecNormGrad_apply, v, h0, h1]
  have hu_nonneg : ∀ i, 0 ≤ u.ofLp i := fun i ↦ by
    by_cases h0 : i = i₀
    · subst h0; rw [hu_i₀]; positivity
    · by_cases h1 : i = i₁
      · subst h1; rw [hu_i₁]; positivity
      · rw [hu_other i h0 h1]
  set ρ : ℝ := 1 - 1 / p
  have hρ_pos : 0 < ρ := by dsimp [ρ]; rw [sub_pos, div_lt_one hp0]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [one_div_pos.2 hp0]
  have h1mρ : 1 - ρ = 1 / p := by dsimp [ρ]; ring
  let x : EuclideanSpace ℝ (Fin d) := ρ • u
  have hx_norm : primalNorm p x = ρ := by
    rw [show x = ρ • u from rfl, primalNorm_smul hp0, abs_of_pos hρ_pos, hu_norm, mul_one]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, primalNorm_zero hp0.ne'] at hx_norm
    linarith
  have hx_mem : x ∈ interior (lpBall d p) := by
    rw [mem_interior_lpBall_iff hp0, hx_norm]
    exact hρ_lt1
  have hgradx : primalNormGrad p x = v := by
    ext i
    rw [primalNormGrad_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← primalNorm_apply,
      hx_norm]
    have hx_i : x.ofLp i = ρ * u.ofLp i := by simp [x]
    rw [hx_i]
    by_cases h0 : i = i₀
    · subst h0
      have hpos_i : 0 < ρ * u.ofLp i₀ := by rw [hu_i₀]; positivity
      rw [Convex.lpPowerDeriv_of_pos hpos_i,
        Real.mul_rpow hρ_pos.le (hu_nonneg i₀),
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hρ_pos _).ne',
        hu_i₀, ← Real.rpow_mul ht_pos.le,
        one_div_mul_cancel (show p - 1 ≠ 0 by linarith), Real.rpow_one]
      simp [v]
    · by_cases h1 : i = i₁
      · subst h1
        have hpos_i : 0 < ρ * u.ofLp i₁ := by rw [hu_i₁]; positivity
        have hexp : (1 / p) * (p - 1) = 1 / r := by
          dsimp [r]; rw [dualExp_apply]; field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
        rw [Convex.lpPowerDeriv_of_pos hpos_i,
          Real.mul_rpow hρ_pos.le (hu_nonneg i₁),
          mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hρ_pos _).ne',
          hu_i₁, ← Real.rpow_mul h1tr_pos.le, hexp]
        simp [v, hi_ne.symm, c₁]
      · simp [hu_other i h0 h1, v, h0, h1]
  let y : EuclideanSpace ℝ (Fin d) := gradF2 p x
  have hlog_x : -Real.log (1 - primalNorm p x) = Real.log p := by
    rw [hx_norm, h1mρ, one_div, Real.log_inv, neg_neg]
  have hy_eq : y = Real.log p • v + x := by
    dsimp [y]; rw [gradF2_apply, hgradx, hlog_x]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i₀) h0
    have hyi : y.ofLp i₀ = Real.log p * t + ρ * t ^ (1 / (p - 1)) := by
      rw [hy_eq]
      simp [v, x, hu_i₀]
    rw [hyi] at hi
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at hi
    have hpos : 0 < Real.log p * t + ρ * t ^ (1 / (p - 1)) := by positivity
    linarith
  have hy_min_x : y - (1 : ℝ) • x = Real.log p • v := by
    rw [hy_eq, one_smul]; abel
  have hsupp_yx : supportFun p (y - (1 : ℝ) • x) = Real.log p := by
    rw [hy_min_x, supportFun_smul hp1, hv_norm, abs_of_pos (by linarith), mul_one]
  have hftl_yx : ftlSelect p (y - (1 : ℝ) • x) = u := by
    rw [hy_min_x, ftlSelect_smul_pos hp1 (by linarith)]
  have hrad_fix : x = radialAction p 1 (y - (1 : ℝ) • x) := by
    rw [radialAction_apply, hsupp_yx, hftl_yx, div_one, Real.exp_neg, Real.exp_log hp0]
    dsimp [x, ρ]; rw [one_div]
  have hg_eq : gradient (potential (regF2 p) 1) y = x := by
    rw [potential_regF2 p one_pos]
    exact ((potBQ_effective_dual_point hp1 one_pos zero_le_one y).2.2.1 x hrad_fix).symm
  have hJ11 : quadHessianF2 p x i₀ i₀ = lowerWitnessJ11 p := by
    have hb_eq : hessianWeightB p x = p * Real.log p := by
      rw [hessianWeightB_apply, hx_norm, h1mρ, one_div_one_div]
      dsimp [ρ]
      field_simp [hp0.ne', show p - 1 ≠ 0 by linarith]
    have hPi_eq : hessianDiagPi p x i₀ = t ^ ((p - 2) / (p - 1)) := by
      rw [hessianDiagPi_apply, hx_norm]
      have hx_i₀ : x.ofLp i₀ / ρ = t ^ (1 / (p - 1)) := by
        simp [x, hu_i₀, hρ_pos.ne']
      rw [hx_i₀, abs_of_nonneg (by positivity), ← Real.rpow_mul ht_pos.le]
      congr 1
      field_simp [show p - 1 ≠ 0 by linarith]
    have h1mρ_inv : (1 - primalNorm p x)⁻¹ = p := by
      rw [hx_norm, h1mρ, one_div, inv_inv]
    have hv_i₀ : (primalNormGrad p x).ofLp i₀ = t := by
      rw [hgradx]; simp [v]
    rw [quadHessianF2_def, quadBarJ_def, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.vecMulVec_apply,
      hb_eq, hPi_eq, h1mρ_inv, hv_i₀, smul_eq_mul, smul_eq_mul, lowerWitnessJ11_apply]
    ring
  have hJ_pd := quadHessianF2_posDef hp2 hx_ne hx_mem
  have hJ11_pos : 0 < lowerWitnessJ11 p := by
    rw [← hJ11]
    have he_ne : (Pi.single i₀ (1 : ℝ) : Fin d → ℝ) ≠ 0 := fun h ↦ by
      have := congrFun h i₀; simp at this
    simpa [single_dotProduct, Matrix.mulVec_single] using hJ_pd.dotProduct_mulVec_pos he_ne
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ 1)
  have he_norm : supportFun p e = 1 := by
    rw [supportFun_apply, Convex.lpVecNorm_apply]
    have hsum : ∑ i : Fin d, |e.ofLp i| ^ r = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : |e.ofLp i₀| ^ r = 1 := by simp [e]
      have hrst : ∑ i ∈ Finset.univ.erase i₀, |e.ofLp i| ^ r = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [e, (Finset.mem_erase.1 hi).1, hr_pos.ne']
      rw [h0, hrst, add_zero]
    rw [hsum, Real.one_rpow]
  have hshift_val : shiftedLoss p x (-e) = 1 - (1 - 1 / p) * t ^ (1 / (p - 1)) := by
    rw [shiftedLoss_apply, supportFun_neg, he_norm, inner_neg_right]
    have hin : ⟪x, e⟫_ℝ = ρ * t ^ (1 / (p - 1)) := by
      simp [PiLp.inner_apply, e, x, hu_i₀]
    rw [hin]
    dsimp [ρ]; ring
  have hshift_pos : 0 < 1 - (1 - 1 / p) * t ^ (1 / (p - 1)) := by
    have h1 : t ^ (1 / (p - 1)) < 1 :=
      Real.rpow_lt_one ht_pos.le ht_lt1 (one_div_pos.2 (by linarith))
    nlinarith
  obtain ⟨Jinv, hJinv_eq, hg_deriv⟩ := hasFDerivAt_gradient_potential_regF2 hp2 one_pos hy_ne
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := potential (regF2 p) 1
  let φ : ℝ → ℝ := fun s ↦ Φ (y + s • e)
  let φ' : ℝ → ℝ := fun s ↦ ⟪gradient Φ (y + s • e), e⟫_ℝ
  have hΦ_diff : Differentiable ℝ Φ :=
    ((isBoundedRegulariser_def _ _ _).1 (isBoundedRegulariser_regF2 hp2)).2.2.2.2.2 1 one_pos
  have hline : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ y + τ • e) e s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const e).const_add y
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hd := (hasGradientAt_iff_hasFDerivAt.1 (hΦ_diff (y + s • e)).hasGradientAt).comp_hasDerivAt
      s (hline s)
    refine hd.congr_deriv ?_
    simp [φ']
  have hφ'_deriv0 : HasDerivAt φ' ((quadHessianF2 p x)⁻¹ i₀ i₀) 0 := by
    have hg_at0 : HasFDerivAt (gradient Φ) ((1 : ℝ)⁻¹ • Jinv) (y + (0 : ℝ) • e) := by
      simpa using hg_deriv
    have hg0 := hg_at0.comp_hasDerivAt 0 (hline 0)
    have hc := ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 hg0)
    have hfun : (⇑(innerSL ℝ e) ∘ gradient Φ ∘ fun τ : ℝ ↦ y + τ • e) = φ' := by
      ext s
      simp only [Function.comp_apply, innerSL_apply_apply]
      exact real_inner_comm _ _
    rw [hfun] at hc
    refine hc.congr_deriv ?_
    rw [innerSL_apply_apply, inv_one, one_smul, hJinv_eq, hg_eq]
    simp [PiLp.inner_apply, e, Matrix.mulVec_single]
  have hinv_le : (quadHessianF2 p x)⁻¹ i₀ i₀ ≤ 2 * κ * (1 - (1 - 1 / p) * t ^ (1 / (p - 1))) := by
    by_contra hlt
    push Not at hlt
    set A := (quadHessianF2 p x)⁻¹ i₀ i₀
    set B := 2 * κ * (1 - (1 - 1 / p) * t ^ (1 / (p - 1)))
    have hAB : 0 < A - B := sub_pos.2 hlt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      hasDerivWithinAt_bregman_second_lower hφ_deriv hφ'_deriv0 ((A - B) / 2) (half_pos hAB)
    set ϑ : ℝ := δ / 2
    have hϑ_pos : 0 < ϑ := half_pos hδ_pos
    have hϑ_mem : ϑ ∈ Set.Ioo (0 : ℝ) δ := ⟨hϑ_pos, half_lt_self hδ_pos⟩
    have hlow := hδ ϑ hϑ_mem
    have hupp := (isShiftedLossStable_def p 2 κ (regF2 p)).1 hstab 1 one_pos y ((-ϑ) • e)
    have hdiv_eq : bregmanDiv Φ (y - (-ϑ) • e) y = φ ϑ - φ 0 - φ' 0 * ϑ := by
      rw [bregmanDiv_apply, show y - (-ϑ) • e = y + ϑ • e by module,
        show y + ϑ • e - y = ϑ • e by module, inner_smul_right]
      simp [φ, φ']; ring
    have hrhs_eq : κ * (supportFun p ((-ϑ) • e) / 1) ^ (2 - 1 : ℝ) *
        shiftedLoss p (gradient Φ y) ((-ϑ) • e) = (B / 2) * ϑ ^ 2 := by
      rw [div_one, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one,
        supportFun_smul hp1, abs_neg, abs_of_pos hϑ_pos, he_norm, mul_one,
        show (-ϑ) • e = ϑ • (-e) by module, shiftedLoss_apply, supportFun_smul hp1,
        abs_of_pos hϑ_pos, inner_smul_right,
        show gradient Φ y = x from hg_eq,
        ← mul_add, ← shiftedLoss_apply, hshift_val]
      dsimp [B]; ring
    rw [hdiv_eq, hrhs_eq] at hupp
    have hle : ((A + B) / 4) * ϑ ^ 2 ≤ (B / 2) * ϑ ^ 2 := by linarith
    have hpos_diff : 0 < ((A + B) / 4 - B / 2) * ϑ ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos hϑ_pos)
    linarith
  have h1_le := inv_entry_mul_entry_ge_one hJ_pd i₀
  rw [hJ11] at h1_le
  have hinv_ge : (lowerWitnessJ11 p)⁻¹ ≤ (quadHessianF2 p x)⁻¹ i₀ i₀ := by
    rw [inv_le_iff_one_le_mul₀ hJ11_pos]; exact h1_le.trans_eq (mul_comm _ _)
  have hκ_low : (lowerWitnessJ11 p)⁻¹ ≤ 2 * κ * (1 - (1 - 1 / p) * t ^ (1 / (p - 1))) :=
    hinv_ge.trans hinv_le
  rw [lowerKappa_apply, div_le_iff₀ (by positivity)]
  calc 1 = lowerWitnessJ11 p * (lowerWitnessJ11 p)⁻¹ := (mul_inv_cancel₀ hJ11_pos.ne').symm
    _ ≤ lowerWitnessJ11 p * (2 * κ * (1 - (1 - 1 / p) * t ^ (1 / (p - 1)))) :=
        mul_le_mul_of_nonneg_left hκ_low hJ11_pos.le
    _ = κ * (2 * lowerWitnessJ11 p * (1 - (1 - 1 / p) * t ^ (1 / (p - 1)))) := by ring

/-- Proposition `prop:quad-constant-lower` (bound): for `exp 1 < p` and `2 ≤ d`,
`lowerKappa p ≤ leastQuadStabConst d p ≤ barKappa p`. -/
theorem lowerKappa_le_leastQuadStabConst_le_barKappa {d : ℕ} {p : ℝ} (hp : Real.exp 1 < p)
    (hd : 2 ≤ d) :
    lowerKappa p ≤ leastQuadStabConst d p ∧ leastQuadStabConst d p ≤ barKappa p := by
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hp2 : 2 ≤ p := (hexp2.trans hp).le
  rw [leastQuadStabConst_def]
  refine ⟨le_csInf ⟨barKappa p, isShiftedLossStable_regF2 hp2⟩ ?_,
    csInf_le ⟨lowerKappa p, fun κ hκ ↦ lowerKappa_le_of_isShiftedLossStable hp hd hκ⟩
      (isShiftedLossStable_regF2 hp2)⟩
  intro κ hκ
  exact lowerKappa_le_of_isShiftedLossStable hp hd hκ

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hmul := mul_lt_mul_of_pos_right
      (by linarith : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹) (Real.exp_pos (1 / 2 : ℝ))
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  calc Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ < 2 ^ 2 := pow_lt_pow_left₀ h2 (Real.exp_pos _).le two_ne_zero
    _ = 4 := by norm_num

private lemma lowerWitnessT_lt_one_of_ge4 {p : ℝ} (hp : 4 ≤ p) :
    lowerWitnessT p < 1 := by
  rw [lowerWitnessT_apply, div_lt_one (by have := Real.log_pos (by linarith : 1 < p); positivity)]
  have h1 : 1 < Real.log p :=
    (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_four.trans_le hp)
  nlinarith

private lemma tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hle : ∀ x : ℝ, 1 ≤ x → 0 ≤ Real.log x / x ∧ Real.log x / x ≤ 2 * (Real.sqrt x)⁻¹ :=
    fun x hx ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      have hq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos] at hq
      have hlog_bd : Real.log x ≤ 2 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]; linarith
      refine ⟨div_nonneg (Real.log_nonneg hx) hx_pos.le, ?_⟩
      have hsp : 0 < Real.sqrt x := Real.sqrt_pos.2 hx_pos
      rw [div_le_iff₀ hx_pos]
      calc Real.log x ≤ 2 * Real.sqrt x := hlog_bd
        _ = 2 * (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by field_simp [hsp.ne']
        _ = 2 * (Real.sqrt x)⁻¹ * x := by rw [Real.mul_self_sqrt hx_pos.le]
  have hup : Tendsto (fun x : ℝ ↦ 2 * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  · exact (hle x hx).1
  · exact (hle x hx).2

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun p : ℝ ↦ Real.log (Real.log p) / Real.log p) atTop (𝓝 0) :=
  tendsto_log_div_id_atTop.comp Real.tendsto_log_atTop

/-- Asymptotic limit of `lowerKappa p` (`prop:quad-constant-lower`):
`lowerKappa p / (p / (2 * log p)) → 1` as `p → ∞`. -/
theorem lowerKappa_asymptotic :
    Tendsto (fun p : ℝ ↦ lowerKappa p / (p / (2 * Real.log p))) atTop (𝓝 1) := by
  have hlog_atTop : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hlog_inv : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹) atTop (𝓝 0) := hlog_atTop.inv_tendsto_atTop
  have hp_inv : Tendsto (fun p : ℝ ↦ p⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlog_div_sub1 : Tendsto (fun p : ℝ ↦ Real.log p / (p - 1)) atTop (𝓝 0) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        Real.log p / (p - 1) = (Real.log p / p) * (p / (p - 1)) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
      field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]
    have hp_div : Tendsto (fun p : ℝ ↦ p / (p - 1)) atTop (𝓝 1) := by
      have heq2 : ∀ᶠ p : ℝ in atTop, p / (p - 1) = (1 - p⁻¹)⁻¹ := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]
      rw [tendsto_congr' heq2]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_inv).inv₀ (by norm_num)
    rw [tendsto_congr' heq]
    simpa using tendsto_log_div_id_atTop.mul hp_div
  have hneg_logt_ratio :
      Tendsto (fun p : ℝ ↦ (-Real.log (lowerWitnessT p)) / Real.log p) atTop (𝓝 1) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        (-Real.log (lowerWitnessT p)) / Real.log p =
          1 + 2 * (Real.log (Real.log p) / Real.log p) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : 0 < Real.log p := Real.log_pos (by linarith)
      rw [lowerWitnessT_apply, one_div, Real.log_inv, neg_neg,
        Real.log_mul (by linarith) (pow_ne_zero 2 hlp.ne'), Real.log_pow, Nat.cast_ofNat]
      field_simp [hlp.ne']
    rw [tendsto_congr' heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_log_div_log_atTop)
  have hu_tend :
      Tendsto (fun p : ℝ ↦ (p - 1)⁻¹ * (-Real.log (lowerWitnessT p))) atTop (𝓝 0) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        (p - 1)⁻¹ * (-Real.log (lowerWitnessT p)) =
          (Real.log p / (p - 1)) * ((-Real.log (lowerWitnessT p)) / Real.log p) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlp]
    rw [tendsto_congr' heq]
    simpa using hlog_div_sub1.mul hneg_logt_ratio
  have ht_rpow_tend :
      Tendsto (fun p : ℝ ↦ lowerWitnessT p ^ (1 / (p - 1))) atTop (𝓝 1) := by
    have hneg : Tendsto (fun p : ℝ ↦ -((p - 1)⁻¹ * (-Real.log (lowerWitnessT p))))
        atTop (𝓝 0) := by
      simpa [neg_zero] using hu_tend.neg
    have hexp : Tendsto (fun p : ℝ ↦ Real.exp (-((p - 1)⁻¹ * (-Real.log (lowerWitnessT p)))))
        atTop (𝓝 1) := by
      have hexp0 := (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
      rw [Real.exp_zero] at hexp0
      exact hexp0
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
    have hlp : 0 < Real.log p := Real.log_pos (by linarith)
    have ht_pos : 0 < lowerWitnessT p := by rw [lowerWitnessT_apply]; positivity
    rw [Real.rpow_def_of_pos ht_pos]
    congr 1; ring
  have hJ11_tend : Tendsto lowerWitnessJ11 atTop (𝓝 1) := by
    have heq : ∀ᶠ p : ℝ in atTop,
        lowerWitnessJ11 p =
          1 + (Real.log p)⁻¹ * (lowerWitnessT p ^ (1 / (p - 1)))⁻¹ +
            (1 - Real.log p) / (p * Real.log p ^ 4) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : 0 < Real.log p := Real.log_pos (by linarith)
      have ht_pos : 0 < lowerWitnessT p := by rw [lowerWitnessT_apply]; positivity
      have hexp1 : lowerWitnessT p ^ ((p - 2) / (p - 1)) =
          lowerWitnessT p * (lowerWitnessT p ^ (1 / (p - 1)))⁻¹ := by
        have hnz : (1 : ℝ) + -(1 / (p - 1)) ≠ 0 := by
          rw [show (1 : ℝ) + -(1 / (p - 1)) = (p - 2) / (p - 1) by
            field_simp [(by linarith : p - 1 ≠ 0)]; ring]
          exact div_ne_zero (by linarith) (by linarith)
        rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_one_add' ht_pos.le hnz]
        congr 1; field_simp [(by linarith : p - 1 ≠ 0)]; ring
      rw [lowerWitnessJ11_apply, hexp1, lowerWitnessT_apply]
      field_simp [hlp.ne', (by linarith : p ≠ 0)]
    have hterm2 : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹ * (lowerWitnessT p ^ (1 / (p - 1)))⁻¹)
        atTop (𝓝 0) := by
      simpa using hlog_inv.mul (ht_rpow_tend.inv₀ one_ne_zero)
    have hterm3 : Tendsto (fun p : ℝ ↦ (1 - Real.log p) / (p * Real.log p ^ 4)) atTop (𝓝 0) := by
      have heq3 : ∀ᶠ p : ℝ in atTop,
          (1 - Real.log p) / (p * Real.log p ^ 4) =
            ((Real.log p)⁻¹ - 1) * (p⁻¹ * (Real.log p ^ 3)⁻¹) := by
        filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
        have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp [hlp, (by linarith : p ≠ 0)]
      rw [tendsto_congr' heq3]
      simpa using (hlog_inv.sub_const 1).mul (hp_inv.mul (hlog_inv.pow 3))
    rw [tendsto_congr' heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hterm2).add hterm3
  have hsub_u_div : Tendsto
      (fun p : ℝ ↦ (1 - lowerWitnessT p ^ (1 / (p - 1))) /
        ((p - 1)⁻¹ * (-Real.log (lowerWitnessT p))))
      atTop (𝓝 1) := by
    have hlow : ∀ᶠ p : ℝ in atTop,
        (1 + (p - 1)⁻¹ * (-Real.log (lowerWitnessT p)))⁻¹ ≤
          (1 - lowerWitnessT p ^ (1 / (p - 1))) /
            ((p - 1)⁻¹ * (-Real.log (lowerWitnessT p))) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : 0 < Real.log p := Real.log_pos (by linarith)
      have ht_pos : 0 < lowerWitnessT p := by rw [lowerWitnessT_apply]; positivity
      have ht_lt1 : lowerWitnessT p < 1 := lowerWitnessT_lt_one_of_ge4 hp
      set u := (p - 1)⁻¹ * (-Real.log (lowerWitnessT p))
      have hu_pos : 0 < u :=
        mul_pos (inv_pos.2 (by linarith)) (neg_pos.2 (Real.log_neg ht_pos ht_lt1))
      have hrp : lowerWitnessT p ^ (1 / (p - 1)) = Real.exp (-u) := by
        rw [Real.rpow_def_of_pos ht_pos]; congr 1; dsimp [u]; ring
      rw [hrp, le_div_iff₀ hu_pos]
      have hexp : Real.exp (-u) ≤ (1 + u)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      have h1 : (1 + u)⁻¹ * u = 1 - (1 + u)⁻¹ := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
      linarith
    have hupp : ∀ᶠ p : ℝ in atTop,
        (1 - lowerWitnessT p ^ (1 / (p - 1))) /
          ((p - 1)⁻¹ * (-Real.log (lowerWitnessT p))) ≤ 1 := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : 0 < Real.log p := Real.log_pos (by linarith)
      have ht_pos : 0 < lowerWitnessT p := by rw [lowerWitnessT_apply]; positivity
      have ht_lt1 : lowerWitnessT p < 1 := lowerWitnessT_lt_one_of_ge4 hp
      set u := (p - 1)⁻¹ * (-Real.log (lowerWitnessT p))
      have hu_pos : 0 < u :=
        mul_pos (inv_pos.2 (by linarith)) (neg_pos.2 (Real.log_neg ht_pos ht_lt1))
      have hrp : lowerWitnessT p ^ (1 / (p - 1)) = Real.exp (-u) := by
        rw [Real.rpow_def_of_pos ht_pos]; congr 1; dsimp [u]; ring
      rw [hrp, div_le_one hu_pos]
      linarith [Real.add_one_le_exp (-u)]
    have hlim_low :
        Tendsto (fun p : ℝ ↦ (1 + (p - 1)⁻¹ * (-Real.log (lowerWitnessT p)))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu_tend).inv₀ (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hupp
  have hden_ratio :
      Tendsto (fun p : ℝ ↦ (1 - (1 - 1 / p) * lowerWitnessT p ^ (1 / (p - 1))) /
        (Real.log p / p)) atTop (𝓝 1) := by
    have hpm1_div : Tendsto (fun p : ℝ ↦ p / (p - 1)) atTop (𝓝 1) := by
      have heq : ∀ᶠ p : ℝ in atTop, p / (p - 1) = (1 - p⁻¹)⁻¹ := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
        field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]
      rw [tendsto_congr' heq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_inv).inv₀ (by norm_num)
    have heq : ∀ᶠ p : ℝ in atTop,
        (1 - (1 - 1 / p) * lowerWitnessT p ^ (1 / (p - 1))) / (Real.log p / p) =
          (Real.log p)⁻¹ + ((1 - 1 / p) * (p / (p - 1))) *
            (((1 - lowerWitnessT p ^ (1 / (p - 1))) /
              ((p - 1)⁻¹ * (-Real.log (lowerWitnessT p)))) *
              ((-Real.log (lowerWitnessT p)) / Real.log p)) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hp0 : p ≠ 0 := by linarith
      have hpm1 : p - 1 ≠ 0 := by linarith
      have ht_pos : 0 < lowerWitnessT p := by rw [lowerWitnessT_apply]; positivity
      have ht_lt1 : lowerWitnessT p < 1 := lowerWitnessT_lt_one_of_ge4 hp
      have hlogt : Real.log (lowerWitnessT p) ≠ 0 := (Real.log_neg ht_pos ht_lt1).ne
      field_simp [hlp, hp0, hpm1, hlogt]
      ring
    rw [tendsto_congr' heq]
    have h1mp : Tendsto (fun p : ℝ ↦ 1 - 1 / p) atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_inv
    simpa using hlog_inv.add ((h1mp.mul hpm1_div).mul (hsub_u_div.mul hneg_logt_ratio))
  have heq_main : ∀ᶠ p : ℝ in atTop,
      lowerKappa p / (p / (2 * Real.log p)) =
        (lowerWitnessJ11 p * ((1 - (1 - 1 / p) * lowerWitnessT p ^ (1 / (p - 1))) /
          (Real.log p / p)))⁻¹ := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hp0 : p ≠ 0 := by linarith
    rw [lowerKappa_apply]
    field_simp [hlp, hp0]
  rw [tendsto_congr' heq_main]
  simpa using (hJ11_tend.mul hden_ratio).inv₀ (by norm_num)

/-- Uniform limit of Theorem `thm:quadratic-log` (`prop:quad-constant-lower`):
`sup_{d ≥ 2} |κ*_{p,d} * (2 * log p) / p - 1| → 0` as `p → ∞`. -/
theorem uniform_quadStabConst_tendsto :
    Tendsto (fun p : ℝ ↦
      sSup {v : ℝ | ∃ d : ℕ, 2 ≤ d ∧ v = |leastQuadStabConst d p * (2 * Real.log p) / p - 1|})
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun p ↦
    max |lowerKappa p * (2 * Real.log p) / p - 1| |barKappa p * (2 * Real.log p) / p - 1|
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have hlow : Tendsto (fun p : ℝ ↦ |lowerKappa p * (2 * Real.log p) / p - 1|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ ↦ lowerKappa p * (2 * Real.log p) / p - 1) atTop (𝓝 0) := by
        simpa [sub_self] using (lowerKappa_asymptotic.congr' (by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
          field_simp [(Real.log_pos hp).ne', (zero_lt_one.trans hp).ne'])).sub_const 1
      simpa using h1.abs
    have hupp : Tendsto (fun p : ℝ ↦ |barKappa p * (2 * Real.log p) / p - 1|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun p : ℝ ↦ barKappa p * (2 * Real.log p) / p - 1) atTop (𝓝 0) := by
        simpa [sub_self] using (barKappa_asymptotic.congr' (by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
          field_simp [(Real.log_pos hp).ne', (zero_lt_one.trans hp).ne'])).sub_const 1
      simpa using h1.abs
    simpa [g] using hlow.max hupp
  have hbound : ∀ {p : ℝ}, Real.exp 1 < p → ∀ d : ℕ, 2 ≤ d →
      |leastQuadStabConst d p * (2 * Real.log p) / p - 1| ≤ g p := by
    intro p hp d hd
    obtain ⟨hl, hu⟩ := lowerKappa_le_leastQuadStabConst_le_barKappa hp hd
    have hexp1 : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hfac : 0 ≤ (2 * Real.log p) / p := by
      have hlp : 0 < Real.log p := Real.log_pos (hexp1.trans hp)
      have hp0 : 0 < p := (Real.exp_pos 1).trans hp
      positivity
    have hlow_r : lowerKappa p * (2 * Real.log p) / p - 1 ≤
        leastQuadStabConst d p * (2 * Real.log p) / p - 1 := by
      have h1 : lowerKappa p * (2 * Real.log p / p) - 1 ≤
          leastQuadStabConst d p * (2 * Real.log p / p) - 1 := by gcongr
      simpa only [mul_div_assoc] using h1
    have hupp_r : leastQuadStabConst d p * (2 * Real.log p) / p - 1 ≤
        barKappa p * (2 * Real.log p) / p - 1 := by
      have h1 : leastQuadStabConst d p * (2 * Real.log p / p) - 1 ≤
          barKappa p * (2 * Real.log p / p) - 1 := by gcongr
      simpa only [mul_div_assoc] using h1
    rw [abs_le]
    refine ⟨le_trans (neg_le_neg (le_max_left _ _)) ?_,
      le_trans ?_ (le_max_right _ _)⟩
    · linarith [neg_le_abs (lowerKappa p * (2 * Real.log p) / p - 1)]
    · linarith [le_abs_self (barKappa p * (2 * Real.log p) / p - 1)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with p hp
    exact (abs_nonneg _).trans
      (le_csSup ⟨g p, by rintro _ ⟨d, hd, rfl⟩; exact hbound hp d hd⟩ ⟨2, le_rfl, rfl⟩)
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with p hp
    refine csSup_le ⟨_, 2, le_rfl, rfl⟩ ?_
    rintro _ ⟨d, hd, rfl⟩
    exact hbound hp d hd

end QuadConstantLowerProof

end Papers.arxiv_2610_36097

