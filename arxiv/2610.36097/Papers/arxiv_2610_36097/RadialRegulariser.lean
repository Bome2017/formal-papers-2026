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

public import Papers.arxiv_2610_36097.RadialCore
public import Papers.arxiv_2610_36097.SupportCurvature

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Radial Regularisation and Effective Dual Point

Formalization of `lem:power` and `lem:effective-dual-point` (together with its specialization
`eq:effective-radial-action` and monotonicity/deficit bounds for `Φ^{b,q}`) from
`arXiv:2610.36097v1`, under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Properties of `radialProfile` and `regF1` (`lem:power`) -/

section RadialRegulariser

/-- On `(-∞, 1]`, `radialProfile ρ` coincides with `ρ + (1 - ρ) * Real.log (1 - ρ)`. -/
theorem radialProfile_eq_of_le_one {ρ : ℝ} (hρ : ρ ≤ 1) :
    radialProfile ρ = ρ + (1 - ρ) * Real.log (1 - ρ) := by
  rw [radialProfile_apply]
  rcases eq_or_lt_of_le hρ with rfl | hlt <;> simp [*]

/-- Nonnegativity of `radialProfile ρ` for `0 ≤ ρ`. -/
theorem radialProfile_nonneg {ρ : ℝ} (_hρ : 0 ≤ ρ) : 0 ≤ radialProfile ρ := by
  rw [radialProfile_apply]; split_ifs with h1
  · linarith [Real.self_sub_one_le_mul_log (sub_nonneg.2 h1.le)]
  · exact zero_le_one

/-- Upper bound `radialProfile ρ ≤ 1` for `0 ≤ ρ`. -/
theorem radialProfile_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) : radialProfile ρ ≤ 1 := by
  rw [radialProfile_apply]; split_ifs with h1
  · linarith [Real.mul_log_nonpos (sub_nonneg.2 h1.le) (by linarith : 1 - ρ ≤ 1)]
  · exact le_rfl

/-- `radialProfile` is continuous on `Set.Iic 1`. -/
theorem continuousOn_radialProfile : ContinuousOn radialProfile (Set.Iic 1) := by
  have hc : Continuous (fun ρ : ℝ ↦ ρ + (1 - ρ) * Real.log (1 - ρ)) :=
    continuous_id.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  exact hc.continuousOn.congr fun _ hρ ↦ radialProfile_eq_of_le_one hρ

/-- `radialProfile` is monotone on `Set.Icc 0 1`. -/
theorem monotoneOn_radialProfile : MonotoneOn radialProfile (Set.Icc 0 1) := by
  let g : ℝ → ℝ := fun ρ ↦ ρ + (1 - ρ) * Real.log (1 - ρ)
  have hg_cont : Continuous g :=
    continuous_id.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have hIco : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hg_cont.continuousOn (fun x hx ↦ ?_)
      fun x hx ↦ ?_
    · rw [interior_Ico] at hx
      exact (differentiableAt_id.add ((Real.hasDerivAt_mul_log
        (sub_pos.2 hx.2).ne').differentiableAt.comp x
        (differentiableAt_const 1 |>.sub differentiableAt_id))).differentiableWithinAt
    · rw [interior_Ico] at hx
      have hd : HasDerivAt g (-Real.log (1 - x)) x := by
        have h1 := (Real.hasDerivAt_mul_log (sub_pos.2 hx.2).ne').comp x
          ((hasDerivAt_id' x).const_sub 1)
        exact ((hasDerivAt_id' x).fun_add h1).congr_deriv (by ring)
      rw [hd.deriv, neg_nonneg]
      exact Real.log_nonpos (sub_pos.2 hx.2).le (by linarith [hx.1])
  intro a ha b hb hab
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · rw [radialProfile_one]; exact radialProfile_le_one ha.1
  · have ha1 : a < 1 := hab.trans_lt hb1
    rw [radialProfile_eq_of_le_one ha1.le, radialProfile_eq_of_le_one hb1.le]
    exact hIco ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ hab

/-- `radialProfile` is convex on `Set.Icc 0 1`. -/
theorem convexOn_radialProfile : ConvexOn ℝ (Set.Icc 0 1) radialProfile := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ≤ 1 := by nlinarith [hx.2, hy.2]
  simp only [smul_eq_mul]
  rw [radialProfile_eq_of_le_one hxy, radialProfile_eq_of_le_one hx.2,
    radialProfile_eq_of_le_one hy.2]
  have hcv := Real.convexOn_mul_log.2 (show (1 - x) ∈ Set.Ici 0 by simp [hx.2])
    (show (1 - y) ∈ Set.Ici 0 by simp [hy.2]) ha hb hab
  simp only [smul_eq_mul] at hcv
  have hlin : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  rw [hlin] at hcv
  linarith

/-- Continuity of `primalNorm p` for `0 < p`. -/
theorem continuous_primalNorm {d : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (primalNorm (d := d) p) := by
  rw [primalNorm_def]; simp only [Convex.lpVecNorm_def]
  refine Continuous.rpow ?_ continuous_const (fun _ ↦ Or.inr (by positivity))
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, |x.ofLp i| ^ p) := by
    intro s
    refine Finset.induction_on s continuous_const fun i s hi hs ↦ ?_
    simp_rw [Finset.sum_insert hi]
    have hterm : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ |x.ofLp i| ^ p) :=
      (continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).rpow
        continuous_const fun _ ↦ Or.inr hp
    exact continuous_add.comp (hterm.prodMk hs)
  exact hsum Finset.univ

/-- Convexity of `primalNorm p` for `1 ≤ p`. -/
theorem convexOn_primalNorm {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (primalNorm (d := d) p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 := primalNorm_add_le hp (a • x) (b • y)
  rw [primalNorm_smul hp0, primalNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  simpa [smul_eq_mul] using h1

private lemma isGammaZero_smul_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → EReal} (hF : VariationalAnalysis.IsGammaZero F)
    (hF_nn : ∀ x, (0 : EReal) ≤ F x) {b : ℝ} (hb : 0 < b) :
    VariationalAnalysis.IsGammaZero (fun x ↦ (b : EReal) * F x) := by
  obtain ⟨hprop, hconv, hlsc⟩ := hF
  obtain ⟨hbot, x₀, htop⟩ := TauCeti.isProper_iff.1 hprop
  have htop_b : ∀ {x} {t : ℝ}, (b : EReal) * F x ≤ (t : EReal) → F x ≠ ⊤ := by
    intro x t hle hx
    rw [hx, EReal.coe_mul_top_of_pos hb] at hle
    exact (EReal.coe_lt_top t).not_ge hle
  have hle_iff : ∀ (x : H) (t : ℝ),
      (b : EReal) * F x ≤ (t : EReal) ↔ F x ≤ ((t / b : ℝ) : EReal) := by
    intro x t
    constructor
    · intro hle
      have hx := htop_b hle
      have hxb := hbot x
      rw [← EReal.coe_toReal hx hxb] at hle ⊢
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
      rw [EReal.coe_le_coe_iff]
      exact (le_div_iff₀' hb).2 hle
    · intro hle
      have hx : F x ≠ ⊤ := fun e ↦ by rw [e] at hle; exact (EReal.coe_lt_top _).not_ge hle
      have hxb := hbot x
      rw [← EReal.coe_toReal hx hxb] at hle ⊢
      rw [EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact (le_div_iff₀' hb).1 hle
  refine ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
      (mul_nonneg (EReal.coe_nonneg.2 hb.le) (hF_nn x))), x₀, ?_⟩, ?_, ?_⟩
  · rw [← EReal.coe_toReal htop (hbot x₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  · rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b' ha hb' hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx₁ hx₂ ⊢
    rw [hle_iff] at hx₁ hx₂ ⊢
    have hx₁' : (x₁, t₁ / b) ∈ {p : H × ℝ | F p.1 ≤ ↑p.2} := hx₁
    have hx₂' : (x₂, t₂ / b) ∈ {p : H × ℝ | F p.1 ≤ ↑p.2} := hx₂
    have hm := hconv hx₁' hx₂' ha hb' hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hm
    exact hm.trans_eq (by congr 1; ring)
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    cases r with
    | bot =>
      convert isClosed_empty
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le EReal.bot_lt_zero (mul_nonneg (EReal.coe_nonneg.2 hb.le) (hF_nn x))
    | top =>
      convert isClosed_univ
      ext x; simp
    | coe t =>
      have hcl := (lowerSemicontinuous_iff_isClosed_preimage.1 hlsc) ((t / b : ℝ) : EReal)
      convert hcl using 1
      ext x; exact hle_iff x t

/-- For `1 ≤ p`, `regF1 p` belongs to `Γ₀`. -/
theorem isGammaZero_regF1 {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    VariationalAnalysis.IsGammaZero (regF1 (d := d) p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have h_le_iff : ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      regF1 p x ≤ (t : EReal) ↔ x ∈ lpBall d p ∧ radialProfile (primalNorm p x) ≤ t := by
    intro x t; rw [regF1_apply]; split_ifs with hx
    · simp [mem_lpBall_iff, hx]
    · simp only [mem_lpBall_iff, hx, false_and, iff_false, not_le]; exact EReal.coe_lt_top t
  refine ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (h_nn x)),
      0, ?_⟩, ?_, ?_⟩
  · simp [regF1_apply, primalNorm_zero hp0.ne']
  · rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx₁ hx₂ ⊢
    rw [h_le_iff] at hx₁ hx₂ ⊢
    have hxm : a • x₁ + b • x₂ ∈ lpBall d p := (convex_lpBall hp) hx₁.1 hx₂.1 ha hb hab
    refine ⟨hxm, ?_⟩
    have hn_le : primalNorm p (a • x₁ + b • x₂) ≤ a * primalNorm p x₁ + b * primalNorm p x₂ :=
      (convexOn_primalNorm hp).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hmono := monotoneOn_radialProfile ⟨primalNorm_nonneg p _, mem_lpBall_iff.1 hxm⟩
      ⟨add_nonneg (mul_nonneg ha (primalNorm_nonneg p _)) (mul_nonneg hb (primalNorm_nonneg p _)),
        by nlinarith [mem_lpBall_iff.1 hx₁.1, mem_lpBall_iff.1 hx₂.1]⟩ hn_le
    have hconv := convexOn_radialProfile.2
      ⟨primalNorm_nonneg p _, mem_lpBall_iff.1 hx₁.1⟩
      ⟨primalNorm_nonneg p _, mem_lpBall_iff.1 hx₂.1⟩ ha hb hab
    simp only [smul_eq_mul] at hconv
    exact (hmono.trans hconv).trans (by nlinarith [hx₁.2, hx₂.2])
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    cases r with
    | bot =>
      convert isClosed_empty
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le EReal.bot_lt_zero (h_nn x)
    | top =>
      convert isClosed_univ
      ext x; simp
    | coe t =>
      have heq : regF1 (d := d) p ⁻¹' Set.Iic (t : EReal) =
          {x : EuclideanSpace ℝ (Fin d) | x ∈ lpBall d p ∧
            radialProfile (primalNorm p x) ≤ t} := by
        ext x; exact h_le_iff x t
      rw [heq]
      have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ radialProfile (primalNorm p x))
          (lpBall d p) :=
        continuousOn_radialProfile.comp (continuous_primalNorm hp0).continuousOn
          fun _ hx ↦ mem_lpBall_iff.1 hx
      exact hc.preimage_isClosed_of_isClosed (isClosed_lpBall hp0) isClosed_Iic

private lemma scalar_radial_fenchel {ρ S : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ * S - radialProfile ρ ≤ scalarPsi 1 S := by
  rw [scalarPsi_apply, div_one, one_mul, radialProfile_eq_of_le_one hρ1]
  rcases eq_or_lt_of_le hρ1 with rfl | hlt
  · simp only [sub_self, zero_mul, add_zero, one_mul]
    linarith [Real.exp_pos (-S)]
  · set t := 1 - ρ
    have ht : 0 < t := sub_pos.2 hlt
    have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-S)) ht)
    rw [Real.log_div (Real.exp_pos _).ne' ht.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ht.le
    rw [mul_sub_one, mul_div_cancel₀ _ ht.ne'] at hmul
    have key : 0 ≤ t * S + t * Real.log t + Real.exp (-S) - t := by linarith
    dsimp [t] at key
    linarith

/-- Explicit Fenchel conjugate of `β * F_1`: `(β F_1)^*(y) = ψ_β(h(y))`. -/
theorem fenchelConjugate_regF1 {d : ℕ} {p : ℝ} (hp : 1 < p) {β : ℝ} (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (β : EReal) * regF1 p x) y = (radialPot p β y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_
    rw [innerₗ_apply_apply]
    by_cases hx : x ∈ lpBall d p
    · have hxn : primalNorm p x ≤ 1 := mem_lpBall_iff.1 hx
      rw [regF1_apply]
      simp only [hxn, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hinner : ⟪x, y⟫_ℝ ≤ primalNorm p x * supportFun p y :=
        (le_abs_self _).trans (abs_inner_le_primalNorm_mul_supportFun hp x y)
      have hsc := scalar_radial_fenchel (primalNorm_nonneg p x) hxn (S := supportFun p y / β)
      rw [scalarPsi_apply] at hsc
      rw [radialPot_apply, scalarPsi_apply]
      have hsc_m := mul_le_mul_of_nonneg_left hsc hβ.le
      calc ⟪x, y⟫_ℝ - β * radialProfile (primalNorm p x)
          ≤ primalNorm p x * supportFun p y - β * radialProfile (primalNorm p x) := by linarith
        _ = β * (primalNorm p x * (supportFun p y / β) - radialProfile (primalNorm p x)) := by
            field_simp [hβ.ne']
        _ ≤ β * (supportFun p y / β + 1 * Real.exp (-(supportFun p y / β) / 1) - 1) := hsc_m
        _ = supportFun p y + β * Real.exp (-supportFun p y / β) - β := by
            rw [div_one, one_mul, neg_div]
            field_simp [hβ.ne']
    · have hxn : ¬primalNorm p x ≤ 1 := fun h ↦ hx (mem_lpBall_iff.2 h)
      rw [regF1_apply]
      simp only [hxn, ↓reduceIte, EReal.coe_mul_top_of_pos hβ, EReal.sub_top]
      exact bot_le
  · set R := supportFun p y
    have hR : 0 ≤ R := supportFun_nonneg p y
    set ρ := 1 - Real.exp (-R / β)
    have hρ0 : 0 ≤ ρ := sub_nonneg.2 (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hR) hβ.le))
    have hρ1 : ρ < 1 := sub_lt_self _ (Real.exp_pos _)
    let x₀ : EuclideanSpace ℝ (Fin d) := if y = 0 then 0 else ρ • ftlSelect p y
    have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp
    have hx₀_norm : primalNorm p x₀ = ρ := by
      dsimp only [x₀]; split_ifs with hy
      · subst hy; rw [primalNorm_zero hp0.ne']
        have hR0 : R = 0 := supportFun_zero hp
        simp [ρ, hR0]
      · rw [primalNorm_smul hp0, abs_of_nonneg hρ0, primalNorm_ftlSelect_eq_one hp hy, mul_one]
    have hx₀_in : ⟪x₀, y⟫_ℝ = ρ * R := by
      dsimp only [x₀]; split_ifs with hy
      · subst hy; simp [R, supportFun_zero hp]
      · rw [inner_smul_left, RCLike.conj_to_real, inner_ftlSelect_self hp y]
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (β : EReal) * regF1 p x) x₀ y
    refine le_trans ?_ hsub
    rw [innerₗ_apply_apply, regF1_apply, hx₀_norm]
    simp only [hρ1.le, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      hx₀_in, radialProfile_apply, hρ1, radialPot_apply, scalarPsi_apply]
    have h1ρ : 1 - ρ = Real.exp (-R / β) := by dsimp [ρ]; ring
    rw [h1ρ, Real.log_exp]
    have h_alg : ρ * R - β * (ρ + Real.exp (-R / β) * (-R / β)) =
        (R + β * Real.exp (-R / β) - β) := by
      have : β * (ρ + Real.exp (-R / β) * (-R / β)) = β * ρ - Real.exp (-R / β) * R := by
        field_simp [hβ.ne']; ring
      rw [this]
      dsimp [ρ]; ring
    exact le_of_eq h_alg.symm

/-- Function-level equality `potential (regF1 p) β = radialPot p β` for `1 < p`, `0 < β`. -/
theorem potential_regF1 {d : ℕ} {p : ℝ} (hp : 1 < p) {β : ℝ} (hβ : 0 < β) :
    potential (d := d) (regF1 p) β = radialPot p β := by
  ext y
  rw [potential_apply, fenchelConjugate_regF1 hp hβ y, EReal.toReal_coe]

private lemma inner_ftlSelect_le_supportFun_sub {d : ℕ} {p : ℝ} (hp : 1 < p)
    (y z : EuclideanSpace ℝ (Fin d)) :
    supportFun p z ≥ supportFun p y + ⟪ftlSelect p y, z - y⟫_ℝ := by
  have h1 := (le_abs_self _).trans (abs_inner_le_primalNorm_mul_supportFun hp (ftlSelect p y) z)
  have hfn : primalNorm p (ftlSelect p y) ≤ 1 := by
    by_cases hy : y = 0
    · subst hy; rw [ftlSelect_zero, primalNorm_zero (zero_lt_one.trans hp).ne']; exact zero_le_one
    · exact le_of_eq (primalNorm_ftlSelect_eq_one hp hy)
  have h2 : ⟪ftlSelect p y, z⟫_ℝ ≤ supportFun p z :=
    h1.trans (mul_le_of_le_one_left (supportFun_nonneg p z) hfn)
  rw [inner_sub_right, inner_ftlSelect_self hp y]
  linarith

/-- `radialPot p β` is `C^1` everywhere with gradient `radialAction p β`. -/
theorem hasGradientAt_radialPot {d : ℕ} {p : ℝ} (hp : 1 < p) {β : ℝ} (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (radialPot p β) (radialAction p β y) y := by
  have hc1 : ContDiffOn ℝ 1 (scalarPsi β) (Set.Ici 0) :=
    (contDiff_scalarPsi β).contDiffOn
  have h0 : derivWithin (scalarPsi β) (Set.Ici 0) 0 = 0 := by
    have hd : HasDerivWithinAt (scalarPsi β) (1 - Real.exp (-0 / β)) (Set.Ici 0) 0 :=
      (hasDerivAt_scalarPsi hβ.ne' 0).hasDerivWithinAt
    rw [neg_zero, zero_div, Real.exp_zero, sub_self] at hd
    exact hd.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hcomp := contDiff_comp_norm_of_deriv_zero
    (supportFun_nonneg (d := d) p) (fun x hx ↦ (supportFun_eq_zero_iff hp x).1 hx)
    (supportFun_smul hp) (supportFun_add_le hp)
    (fun x hx ↦ (hasGradientAt_supportFun hp hx).differentiableAt)
    (inner_ftlSelect_le_supportFun_sub hp) hc1 h0
  have hfun : radialPot (d := d) p β = scalarPsi β ∘ supportFun p :=
    funext fun z ↦ radialPot_apply p β z
  rw [hfun]
  simpa [deriv_scalarPsi hβ.ne', radialAction_apply] using hcomp.2.1 y

/-- Differentiability of `radialPot p β` for `1 < p`, `0 < β`. -/
theorem differentiable_radialPot {d : ℕ} {p : ℝ} (hp : 1 < p) {β : ℝ} (hβ : 0 < β) :
    Differentiable ℝ (radialPot (d := d) p β) := fun y ↦
  (hasGradientAt_radialPot hp hβ y).differentiableAt

/-- Explicit gradient `gradient (radialPot p β) y = radialAction p β y`. -/
theorem gradient_radialPot {d : ℕ} {p : ℝ} (hp : 1 < p) {β : ℝ} (hβ : 0 < β)
    (y : EuclideanSpace ℝ (Fin d)) :
    gradient (radialPot p β) y = radialAction p β y :=
  (hasGradientAt_radialPot hp hβ y).gradient

/-- Lemma `lem:power` (part 1): `regF1 p` is a bounded regulariser on `lpBall d p` with cap `1`
for all `1 < p`. -/
theorem isBoundedRegulariser_regF1 {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsBoundedRegulariser (lpBall d p) 1 (regF1 p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [isBoundedRegulariser_def]
  refine ⟨fun x ↦ ?_, isGammaZero_regF1 hp.le, fun x ↦ ?_, ?_, fun x hx ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  · rw [regF1_apply, mem_lpBall_iff]; split_ifs with h <;> simp [h]
  · simp [regF1_apply, primalNorm_zero hp0.ne']
  · rw [regF1_apply]
    simp only [mem_lpBall_iff.1 hx, ↓reduceIte, EReal.coe_le_coe_iff]
    exact radialProfile_le_one (primalNorm_nonneg p x)
  · rw [potential_regF1 hp hβ]
    exact differentiable_radialPot hp hβ

private lemma radial_ang_scalar_bound {R s β r α τ z zf : ℝ}
    (hR_pos : 0 < R) (hs_pos : 0 < s) (hβ : 0 < β) (hr1 : 1 < r) (hr2 : r ≤ 2)
    (hα_nn : 0 ≤ α) (hα_lt : α < 1) (hα_le : α ≤ R / β) (hzf_nn : 0 ≤ zf)
    (hz_eq : z = (1 - α) * s + α * zf) (hzf_le : zf ≤ 2 * s)
    (hτ : τ ≤ 2 ^ (2 - r) * (s / (R + s)) ^ (r - 1) * zf) :
    α * τ ≤ 2 * (s / β) ^ (r - 1) * z := by
  have hz_ge_half : (1 + α) * zf ≤ 2 * z := by nlinarith
  have hz_pos : 0 < z := by nlinarith
  have hmin_le : min (2 * R / β) 1 ≤ (2 * R / β) ^ (r - 1) := by
    rcases le_or_gt (2 * R / β) 1 with hv | hv
    · rw [min_eq_left hv]
      nth_rw 1 [← Real.rpow_one (2 * R / β)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hv (by linarith)
    · rw [min_eq_right hv.le]
      exact Real.one_le_rpow hv.le (sub_nonneg.2 hr1.le)
  have hα_frac : 2 * α / (1 + α) ≤ (2 * R / β) ^ (r - 1) := by
    have h1α : 0 < 1 + α := by linarith
    have h2α : 2 * α ≤ 2 * R / β := by rw [mul_div_assoc]; linarith
    have hmin_bnd : 2 * α / (1 + α) ≤ min (2 * R / β) 1 :=
      le_min ((div_le_iff₀ h1α).2 (by nlinarith)) ((div_le_iff₀ h1α).2 (by nlinarith))
    exact hmin_bnd.trans hmin_le
  have ht_le : (s / (R + s)) ^ (r - 1) ≤ (s / R) ^ (r - 1) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hs_pos.le hR_pos (by linarith))
      (sub_nonneg.2 hr1.le)
  have hτ_le : τ ≤ 2 ^ (2 - r) * (s / R) ^ (r - 1) * zf :=
    hτ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity)) hzf_nn)
  have hpow_comb : (s / R) ^ (r - 1) * (2 * R / β) ^ (r - 1) =
      2 ^ (r - 1) * (s / β) ^ (r - 1) := by
    have h1 := Real.mul_rpow (div_nonneg hs_pos.le hR_pos.le)
      (div_nonneg (mul_nonneg zero_le_two hR_pos.le) hβ.le) (z := r - 1)
    have h2 := Real.mul_rpow zero_le_two (div_nonneg hs_pos.le hβ.le) (z := r - 1)
    have h3 : (s / R) * (2 * R / β) = 2 * (s / β) := by field_simp [hR_pos.ne', hβ.ne']
    rw [← h1, ← h2, h3]
  have hzf_le_z : α * zf ≤ (2 * R / β) ^ (r - 1) * z := by
    have h1α : 0 < 1 + α := by linarith
    calc α * zf = (2 * α / (1 + α)) * ((1 + α) * zf / 2) := by field_simp [h1α.ne']
      _ ≤ (2 * R / β) ^ (r - 1) * z :=
          mul_le_mul hα_frac (by linarith)
            (div_nonneg (mul_nonneg (by linarith) hzf_nn) zero_le_two) (by positivity)
  calc α * τ ≤ α * (2 ^ (2 - r) * (s / R) ^ (r - 1) * zf) := mul_le_mul_of_nonneg_left hτ_le hα_nn
    _ = 2 ^ (2 - r) * (s / R) ^ (r - 1) * (α * zf) := by ring
    _ ≤ 2 ^ (2 - r) * (s / R) ^ (r - 1) * ((2 * R / β) ^ (r - 1) * z) := by gcongr
    _ = (2 ^ (2 - r) * 2 ^ (r - 1)) * (s / β) ^ (r - 1) * z := by
        rw [← mul_assoc (2 ^ (2 - r) * (s / R) ^ (r - 1)), mul_assoc (2 ^ (2 - r)), hpow_comb]
        ring
    _ = 2 * (s / β) ^ (r - 1) * z := by
        rw [← Real.rpow_add zero_lt_two, show (2 - r) + (r - 1) = 1 by ring, Real.rpow_one]

/-- Lemma `lem:power` (part 2): `regF1 p` is `(dualExp p, 5 / 2)`-shifted-loss stable for
`2 ≤ p`. -/
theorem isShiftedLossStable_regF1 {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    IsShiftedLossStable (d := d) p (dualExp p) (5 / 2) (regF1 p) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  rw [isShiftedLossStable_def]
  intro β hβ y θ
  rw [potential_regF1 hp1 hβ, gradient_radialPot hp1 hβ]
  set s := supportFun p θ
  set R := supportFun p y
  set x := radialAction p β y
  set z := shiftedLoss p x θ
  have hs_nn : 0 ≤ s := supportFun_nonneg p θ
  have hR_nn : 0 ≤ R := supportFun_nonneg p y
  have hα_eq : 1 - Real.exp (-R / β) = deriv (scalarPsi β) R := (deriv_scalarPsi hβ.ne' R).symm
  have hx_eq : x = (1 - Real.exp (-R / β)) • ftlSelect p y := by dsimp [x]; rw [radialAction_apply]
  have hx_deriv : x = deriv (scalarPsi β) R • ftlSelect p y := by
    dsimp [x]; rw [radialAction_apply, hα_eq]
  have hz_eq : z = supportFun p θ + ⟪x, θ⟫_ℝ := by dsimp [z]; rw [shiftedLoss_apply]
  have hctrl := radial_control_general (supportFun_nonneg p) (supportFun_smul hp1)
    (supportFun_add_le hp1) (fun t _ ↦ (hasDerivAt_scalarPsi hβ.ne' t).hasDerivWithinAt)
    (fun t ht ↦ ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 ht) hβ.le)), sub_le_self _ (Real.exp_pos _).le⟩)
    (inner_ftlSelect_le_supportFun_sub hp1 (d := d) y) (θ := θ)
  dsimp only at hctrl
  rw [← hx_eq, ← hz_eq] at hctrl
  have hz_nn : 0 ≤ z := hctrl.1
  have hD_le_z : bregmanDiv (radialPot p β) (y - θ) y ≤ z := by
    rw [bregmanDiv_apply, gradient_radialPot hp1 hβ, radialPot_apply, radialPot_apply,
      show y - θ - y = -θ by abel, show radialAction p β y = x from rfl]
    exact hctrl.2.2
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hθ0 : θ = 0 := (supportFun_eq_zero_iff hp1 θ).1 hs0.symm
    subst hθ0
    simp only [sub_zero, bregmanDiv_apply, inner_zero_right, sub_self]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hs_nn hβ.le) _)) hz_nn
  · rcases lt_or_ge β s with hs_gt | hs_le
    · have hpow_ge : 1 ≤ (s / β) ^ (dualExp p - 1) :=
        Real.one_le_rpow ((one_le_div hβ).2 hs_gt.le) (sub_nonneg.2 hr1.le)
      calc bregmanDiv (radialPot p β) (y - θ) y ≤ z := hD_le_z
        _ ≤ (5 / 2 : ℝ) * (s / β) ^ (dualExp p - 1) * z := by
            nlinarith [mul_le_mul_of_nonneg_left hpow_ge hz_nn]
    · have hmono_psi : MonotoneOn (scalarPsi β) (Set.Ici 0) := by
        have hcont : Continuous (scalarPsi β) :=
          continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_scalarPsi hβ.ne' t).continuousAt
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          (fun t _ ↦ (hasDerivAt_scalarPsi hβ.ne' t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        have ht0 : 0 ≤ t := interior_subset ht
        rw [deriv_scalarPsi hβ.ne' t]
        exact sub_nonneg.2 (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht0) hβ.le))
      have hdecomp := radial_bregman_composition (supportFun_nonneg p)
        ((convexOn_scalarPsi hβ).subset (Set.subset_univ _) (convex_Ici 0)) hmono_psi
        (inner_ftlSelect_le_supportFun_sub hp1 y)
        ((hasDerivAt_scalarPsi hβ.ne' R).hasDerivWithinAt)
      have hdecomp_a := hdecomp.2.2 (y - θ)
      have hrad := radial_control_exp (supportFun_nonneg p) (supportFun_smul hp1)
        (supportFun_add_le hp1) hβ (inner_ftlSelect_le_supportFun_sub hp1 y) (θ := θ)
      dsimp only at hrad
      rw [show deriv (scalarPsi β) (supportFun p y) • ftlSelect p y = x from hx_deriv.symm,
        ← hz_eq] at hrad
      have hrad_bound : scalarBregman (scalarPsi β) (supportFun p (y - θ)) R ≤
          (1 / 2 : ℝ) * (s / β) ^ (dualExp p - 1) * z := by
        have hpow_le : s / β ≤ (s / β) ^ (dualExp p - 1) := by
          rw [← Real.rpow_one (s / β)]
          simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hs_pos hβ)
            ((div_le_one hβ).2 hs_le) (by linarith : dualExp p - 1 ≤ 1)
        calc scalarBregman (scalarPsi β) (supportFun p (y - θ)) R
            ≤ s * z / (2 * β) := hrad
          _ = (1 / 2 : ℝ) * (s / β) * z := by ring
          _ ≤ (1 / 2 : ℝ) * (s / β) ^ (dualExp p - 1) * z := by gcongr
      set α := 1 - Real.exp (-R / β)
      set τ := supportFun p (y - θ) - ⟪ftlSelect p y, y - θ⟫_ℝ
      have hD_split : bregmanDiv (radialPot p β) (y - θ) y =
          scalarBregman (scalarPsi β) (supportFun p (y - θ)) R + α * τ := by
        rw [bregmanDiv_apply, gradient_radialPot hp1 hβ, radialPot_apply, radialPot_apply,
          radialAction_apply, hdecomp_a, scalarBregman_apply, deriv_scalarPsi hβ.ne' R,
          show y - θ - y = -θ by abel]
        have hτ_rew : supportFun p (y - θ) - supportFun p y - ⟪ftlSelect p y, -θ⟫_ℝ = τ := by
          rw [show -θ = (y - θ) - y by abel, inner_sub_right, inner_ftlSelect_self hp1 y]
          dsimp [τ, R]; ring
        rw [hτ_rew]
      have hα_nn : 0 ≤ α := hdecomp.1
      have hang_bound : α * τ ≤ 2 * (s / β) ^ (dualExp p - 1) * z := by
        rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
        · have hy0 : y = 0 := (supportFun_eq_zero_iff hp1 y).1 hR0.symm
          subst hy0
          simp only [α, R, supportFun_zero hp1, neg_zero, zero_div, Real.exp_zero, sub_self,
            zero_mul]
          exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg hs_nn hβ.le) _))
            hz_nn
        · set u := R⁻¹ • y
          set v := (-s⁻¹) • θ
          set t := s / (R + s)
          set m := (1 - t) • u + t • v
          set r := dualExp p
          have ht0 : 0 ≤ t := div_nonneg hs_nn (add_pos hR_pos hs_pos).le
          have ht1 : t ≤ 1 := (div_le_one (add_pos hR_pos hs_pos)).2 (by linarith)
          have hP_eq : ∀ w : EuclideanSpace ℝ (Fin d),
              supportFun p w ^ r / r = Convex.lpPowerSum r w.ofLp := fun w ↦ by
            rw [supportFun_apply, Convex.lpVecNorm_rpow (by linarith : r ≠ 0),
              Convex.lpPowerSum_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (Convex.lpPower_apply r (w.ofLp i)).symm
          have hgrad_u : ∀ w : EuclideanSpace ℝ (Fin d),
              supportFun p w ^ r / r - supportFun p u ^ r / r -
                ⟪ftlSelect p y, w - u⟫_ℝ =
                Convex.lpPowerSumBregman r w.ofLp u.ofLp := fun w ↦ by
            rw [hP_eq w, hP_eq u, Convex.lpPowerSumBregman_apply, Convex.lpPowerSum_apply,
              Convex.lpPowerSum_apply]
            have hfu : ftlSelect p y = ftlSelect p u :=
              (ftlSelect_smul_pos hp1 (inv_pos.2 hR_pos) y).symm
            have hu_n : Convex.lpVecNorm r u.ofLp = 1 := by
              rw [← supportFun_apply, supportFun_smul hp1, abs_of_pos (inv_pos.2 hR_pos),
                inv_mul_cancel₀ hR_pos.ne']
            rw [hfu, PiLp.inner_apply]
            have hin : ∑ i : Fin d, ⟪(ftlSelect p u).ofLp i, (w - u).ofLp i⟫_ℝ =
                ∑ i : Fin d, Convex.lpPowerDeriv r (u.ofLp i) * (w.ofLp i - u.ofLp i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ftlSelect_apply]
              change (w.ofLp i - u.ofLp i) * Convex.lpVecNormGrad (dualExp p) u.ofLp i = _
              rw [Convex.lpVecNormGrad_apply, hu_n, Real.one_rpow, div_one, mul_comm]
            rw [hin, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Convex.lpPowerBregman_apply]
          have hm_vec : m.ofLp = u.ofLp + t • (v.ofLp - u.ofLp) := by
            ext i; simp only [m, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul]; ring
          have hsub_vec : u.ofLp + (v.ofLp - u.ofLp) = v.ofLp := by abel
          have hcontract : supportFun p m ^ r / r - supportFun p u ^ r / r -
                ⟪ftlSelect p y, m - u⟫_ℝ ≤
              2 ^ (2 - r) * t ^ r *
                (supportFun p v ^ r / r - supportFun p u ^ r / r -
                  ⟪ftlSelect p y, v - u⟫_ℝ) := by
            rw [hgrad_u m, hgrad_u v]
            simpa [hm_vec, hsub_vec] using
              lpPowerSumBregman_dilation_le hr1 hr2 u.ofLp (v.ofLp - u.ofLp) ⟨ht0, ht1⟩
          have hnc := norm_increment_part_c (supportFun_nonneg p) (supportFun_smul hp1) hr1.le
            hR_pos hs_pos (inner_ftlSelect_le_supportFun_sub hp1 y) hcontract
          set zf := s + ⟪ftlSelect p y, θ⟫_ℝ
          have hzf_le : zf ≤ 2 * s := by
            have hle := inner_subgrad_le_of_smul (supportFun_smul hp1)
              (inner_ftlSelect_le_supportFun_sub hp1 y) θ
            dsimp [zf]; linarith
          have hzf_nn : 0 ≤ zf := by
            have := inner_subgrad_le_of_smul (supportFun_smul hp1)
              (inner_ftlSelect_le_supportFun_sub hp1 y) (-θ)
            rw [supportFun_neg, inner_neg_right] at this; dsimp [zf]; linarith
          have hz_eq' : z = (1 - α) * s + α * zf := by
            rw [hz_eq, hx_eq, inner_smul_left, RCLike.conj_to_real]
            dsimp [zf]; ring
          have hα_lt : α < 1 := by dsimp [α]; linarith [Real.exp_pos (-R / β)]
          have hα_le_div : α ≤ R / β := by
            have h1 := Real.add_one_le_exp (-R / β)
            have h2 : (-R) / β = -(R / β) := by ring
            dsimp [α]; linarith
          exact radial_ang_scalar_bound hR_pos hs_pos hβ hr1 hr2 hα_nn hα_lt hα_le_div hzf_nn
            hz_eq' hzf_le hnc
      rw [hD_split]
      exact (add_le_add hrad_bound hang_bound).trans_eq (by ring)

/-- Complete combined statement of `lem:power`: `regF1 p` is bounded with cap `1` (`1 < p`) and
`(dualExp p, 5 / 2)`-shifted-loss stable (`2 ≤ p`). -/
theorem radialRegulariser_spec {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    IsBoundedRegulariser (lpBall d p) 1 (regF1 p) ∧
      IsShiftedLossStable (d := d) p (dualExp p) (5 / 2) (regF1 p) :=
  ⟨isBoundedRegulariser_regF1 (by linarith), isShiftedLossStable_regF1 hp⟩

end RadialRegulariser

/-! ### 2. Effective Dual Point and Moreau Envelope (`lem:effective-dual-point`) -/

section EffectiveDualPoint

/-- General Moreau-envelope and quadratic-augmentation characterization (`lem:effective-dual-point`)
specialized to `EuclideanSpace ℝ (Fin d)`. -/
theorem effective_dual_point_general {d : ℕ} {Ω₀ : EuclideanSpace ℝ (Fin d) → EReal}
    (hΩ : VariationalAnalysis.IsGammaZero Ω₀)
    (hP_fin : ∀ u : EuclideanSpace ℝ (Fin d),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) Ω₀ u ≠ ⊤)
    (hP_diff : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) Ω₀ u).toReal))
    {q : ℝ} (hq : 0 ≤ q) (y : EuclideanSpace ℝ (Fin d)) :
    let Φq := fun z ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
      (VariationalAnalysis.quadAugment Ω₀ q) z).toReal
    let P := fun u ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) Ω₀ u).toReal
    let x := gradient Φq y
    let w := y - q • x
    Differentiable ℝ Φq ∧ x = gradient P w ∧
      (0 < q → Φq y = P w + ‖y - w‖ ^ 2 / (2 * q) ∧
        IsMinOn (fun u ↦ P u + ‖y - u‖ ^ 2 / (2 * q)) Set.univ w ∧
        ∀ u, u ≠ w → P w + ‖y - w‖ ^ 2 / (2 * q) < P u + ‖y - u‖ ^ 2 / (2 * q)) := by
  intro Φq P x w
  refine ⟨VariationalAnalysis.differentiable_fenchelConjugate_quadAugment hΩ hP_diff hq,
    VariationalAnalysis.gradient_fenchelConjugate_quadAugment_eq hΩ hP_fin hP_diff hq y,
    fun hqp ↦ VariationalAnalysis.isMin_unique_quadAugment_moreau hΩ hP_fin hqp y⟩

/-- For `1 ≤ p`, `0 < b`, and `0 ≤ q`, `regBQ p b q` belongs to `Γ₀`. -/
theorem isGammaZero_regBQ {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    VariationalAnalysis.IsGammaZero (regBQ (d := d) p b q) := by
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  rw [show regBQ (d := d) p b q =
      VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q from
    funext fun z ↦ regBQ_apply p b q z]
  exact VariationalAnalysis.isGammaZero_quadAugment
    (isGammaZero_smul_pos (isGammaZero_regF1 hp) hF1_nn hb) hq

/-- At `q = 0`, `potBQ p b 0 = radialPot p b` for `1 < p` and `0 < b`. -/
theorem potBQ_zero_right {d : ℕ} {p : ℝ} (hp : 1 < p) {b : ℝ} (hb : 0 < b) :
    potBQ (d := d) p b 0 = radialPot p b := by
  ext y
  rw [potBQ_apply, show regBQ (d := d) p b 0 =
      VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) 0 from
    funext fun z ↦ regBQ_apply p b 0 z,
    VariationalAnalysis.quadAugment_zero, fenchelConjugate_regF1 hp hb y, EReal.toReal_coe]

/-- `potBQ p b q` is everywhere differentiable for `1 < p`, `0 < b`, `0 ≤ q`. -/
theorem differentiable_potBQ {d : ℕ} {p : ℝ} (hp : 1 < p) {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    Differentiable ℝ (potBQ (d := d) p b q) := by
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hΩ := isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb
  have hP_diff : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (b : EReal) * regF1 p z) u).toReal) := by
    rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun z ↦ (b : EReal) * regF1 p z) u).toReal) = radialPot p b from
      funext fun u ↦ by rw [fenchelConjugate_regF1 hp hb u, EReal.toReal_coe]]
    exact differentiable_radialPot hp hb
  have heq : potBQ (d := d) p b q = fun z ↦ (TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin d)))
      (VariationalAnalysis.quadAugment (fun x ↦ (b : EReal) * regF1 p x) q) z).toReal :=
    funext fun z ↦ by rw [potBQ_apply]; congr 2; exact funext fun x ↦ regBQ_apply p b q x
  rw [heq]
  exact VariationalAnalysis.differentiable_fenchelConjugate_quadAugment hΩ hP_diff hq

/-- Specialization of `lem:effective-dual-point` to `Φ^{b,q}` (`eq:effective-radial-action`):
`gradient (potBQ p b q) y = radialAction p b w` for `w = y - q • x`, `x ∈ interior (lpBall d p)`,
and Moreau envelope uniqueness when `0 < q`. -/
theorem potBQ_effective_dual_point {d : ℕ} {p : ℝ} (hp : 1 < p) {b q : ℝ}
    (hb : 0 < b) (hq : 0 ≤ q) (y : EuclideanSpace ℝ (Fin d)) :
    let x := gradient (potBQ p b q) y
    let w := y - q • x
    x = radialAction p b w ∧ x ∈ interior (lpBall d p) ∧
      (∀ x', x' = radialAction p b (y - q • x') → x' = x) ∧
      (0 < q → potBQ p b q y = radialPot p b w + ‖y - w‖ ^ 2 / (2 * q) ∧
        IsMinOn (fun u ↦ radialPot p b u + ‖y - u‖ ^ 2 / (2 * q)) Set.univ w ∧
        ∀ u, u ≠ w → radialPot p b w + ‖y - w‖ ^ 2 / (2 * q) <
          radialPot p b u + ‖y - u‖ ^ 2 / (2 * q)) := by
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hΩ := isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb
  have hP_fin : ∀ u : EuclideanSpace ℝ (Fin d),
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (b : EReal) * regF1 p z) u ≠ ⊤ := fun u ↦ by
    rw [fenchelConjugate_regF1 hp hb u]; exact EReal.coe_ne_top _
  have hP_at : ∀ u : EuclideanSpace ℝ (Fin d),
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (b : EReal) * regF1 p z) u).toReal = radialPot p b u := fun u ↦ by
    rw [fenchelConjugate_regF1 hp hb u, EReal.toReal_coe]
  have hP_eq : (fun u : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (b : EReal) * regF1 p z) u).toReal) = radialPot p b := funext hP_at
  have hP_diff : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (b : EReal) * regF1 p z) u).toReal) := by
    rw [hP_eq]; exact differentiable_radialPot hp hb
  have hpot_at : ∀ z : EuclideanSpace ℝ (Fin d),
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (VariationalAnalysis.quadAugment (fun x ↦ (b : EReal) * regF1 p x) q) z).toReal =
        potBQ p b q z := fun z ↦ by
    rw [potBQ_apply]; congr 2; exact funext fun x ↦ (regBQ_apply p b q x).symm
  have hpot_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
        (VariationalAnalysis.quadAugment (fun x ↦ (b : EReal) * regF1 p x) q) z).toReal) =
      potBQ p b q := funext hpot_at
  have heff := effective_dual_point_general hΩ hP_fin hP_diff hq y
  dsimp only at heff
  simp only [hpot_at, hP_at] at heff
  have hgrad_rad : ∀ u : EuclideanSpace ℝ (Fin d),
      gradient (radialPot p b) u = radialAction p b u := fun u ↦ gradient_radialPot hp hb u
  intro x w
  have hx_eq : x = radialAction p b w := by rw [← hgrad_rad w]; exact heff.2.1
  have hx_mem : x ∈ interior (lpBall d p) := by
    rw [mem_interior_lpBall_iff (zero_lt_one.trans hp), hx_eq, radialAction_apply]
    have hexp : 0 < Real.exp (-supportFun p w / b) := Real.exp_pos _
    have hcoeff_nn : 0 ≤ 1 - Real.exp (-supportFun p w / b) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (supportFun_nonneg p w)) hb.le))
    have hcoeff_lt : 1 - Real.exp (-supportFun p w / b) < 1 := sub_lt_self 1 hexp
    by_cases hw : w = 0
    · rw [hw, ftlSelect_zero, smul_zero, primalNorm_zero (zero_lt_one.trans hp).ne']
      exact zero_lt_one
    · rw [primalNorm_smul (zero_lt_one.trans hp), abs_of_nonneg hcoeff_nn,
        primalNorm_ftlSelect_eq_one hp hw, mul_one]
      exact hcoeff_lt
  have huniq : ∀ x', x' = radialAction p b (y - q • x') → x' = x := fun x' hx' ↦ by
    have hiff := VariationalAnalysis.gradient_fenchelConjugate_quadAugment_iff hΩ hP_fin hP_diff
      hq y x'
    simp only [hP_eq, hpot_eq, hgrad_rad] at hiff
    exact hiff.2 hx'
  exact ⟨hx_eq, hx_mem, huniq, heff.2.2⟩

/-- Characterization of `potBQ p b q 0 = 0` for `1 < p`, `0 < b`, `0 ≤ q`. -/
theorem potBQ_zero {d : ℕ} {p : ℝ} (hp : 1 < p) {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    potBQ (d := d) p b q 0 = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hreg_nn : ∀ x, (0 : EReal) ≤ regBQ (d := d) p b q x := fun x ↦ by
    rw [regBQ_apply, VariationalAnalysis.quadAugment_apply]
    refine add_nonneg (mul_nonneg (EReal.coe_nonneg.2 hb.le) ?_)
      (EReal.coe_nonneg.2 (by positivity))
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hreg0 : regBQ (d := d) p b q 0 = 0 := by
    simp [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply, primalNorm_zero hp0.ne']
  have hle : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p b q) 0 ≤ 0 :=
    TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ by
      simp only [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, EReal.neg_le_zero]
      exact hreg_nn x
  have hge : (0 : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p b q) 0 := by
    have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d))) (regBQ p b q) 0 0
    simpa [hreg0] using h
  rw [potBQ_apply, le_antisymm hle hge, EReal.toReal_zero]

/-- At `y = 0`, `gradient (potBQ p b q) 0 = 0` for `1 < p`, `0 < b`, `0 ≤ q`. -/
theorem gradient_potBQ_zero {d : ℕ} {p : ℝ} (hp : 1 < p) {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    gradient (potBQ (d := d) p b q) 0 = 0 := by
  have heff := potBQ_effective_dual_point hp hb hq (0 : EuclideanSpace ℝ (Fin d))
  symm; apply heff.2.2.1
  simp [radialAction_apply, ftlSelect_zero]

/-- Antitonicity of `potBQ` in `b`: larger radial weight gives a smaller potential. -/
theorem potBQ_anti_b {d : ℕ} {p : ℝ} (hp : 1 < p) {b₁ b₂ q : ℝ}
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hq : 0 ≤ q) (y : EuclideanSpace ℝ (Fin d)) :
    potBQ p b₂ q y ≤ potBQ p b₁ q y := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hle_reg : ∀ x, regBQ (d := d) p b₁ q x ≤ regBQ (d := d) p b₂ q x := fun x ↦ by
    rw [regBQ_apply, regBQ_apply, VariationalAnalysis.quadAugment_apply,
      VariationalAnalysis.quadAugment_apply]
    refine add_le_add ?_ le_rfl
    by_cases htop : regF1 p x = ⊤
    · rw [htop, EReal.coe_mul_top_of_pos hb₁, EReal.coe_mul_top_of_pos hb₂]
    · have hbot : regF1 p x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hF1_nn x))
      have hx0 : 0 ≤ (regF1 p x).toReal := EReal.toReal_nonneg (hF1_nn x)
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_right hb hx0
  have hfc := TauCeti.fenchelConjugate_antitone (innerₗ (EuclideanSpace ℝ (Fin d))) hle_reg y
  have hbot2 := VariationalAnalysis.fenchelConjugate_quadAugment_ne_bot
    (isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb₂) q y
  have htop1 := VariationalAnalysis.fenchelConjugate_quadAugment_ne_top
    (isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb₁) (fun u ↦ by
      rw [fenchelConjugate_regF1 hp hb₁ u]; exact EReal.coe_ne_top _) hq y
  rw [show VariationalAnalysis.quadAugment (fun z ↦ (b₂ : EReal) * regF1 p z) q = regBQ p b₂ q from
    funext fun z ↦ (regBQ_apply p b₂ q z).symm] at hbot2
  rw [show VariationalAnalysis.quadAugment (fun z ↦ (b₁ : EReal) * regF1 p z) q = regBQ p b₁ q from
    funext fun z ↦ (regBQ_apply p b₁ q z).symm] at htop1
  simpa [potBQ_apply] using EReal.toReal_le_toReal hfc hbot2 htop1

/-- Antitonicity of `potBQ` in `q`: larger quadratic weight gives a smaller potential. -/
theorem potBQ_anti_q {d : ℕ} {p : ℝ} (hp : 1 < p) {b q₁ q₂ : ℝ}
    (hb : 0 < b) (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) (y : EuclideanSpace ℝ (Fin d)) :
    potBQ p b q₂ y ≤ potBQ p b q₁ y := by
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hle_reg : ∀ x, regBQ (d := d) p b q₁ x ≤ regBQ (d := d) p b q₂ x := fun x ↦ by
    rw [regBQ_apply, regBQ_apply, VariationalAnalysis.quadAugment_apply,
      VariationalAnalysis.quadAugment_apply]
    refine add_le_add le_rfl ?_
    rw [EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ‖x‖]
  have hfc := TauCeti.fenchelConjugate_antitone (innerₗ (EuclideanSpace ℝ (Fin d))) hle_reg y
  have hbot2 := VariationalAnalysis.fenchelConjugate_quadAugment_ne_bot
    (isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb) q₂ y
  have htop1 := VariationalAnalysis.fenchelConjugate_quadAugment_ne_top
    (isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb) (fun u ↦ by
      rw [fenchelConjugate_regF1 hp hb u]; exact EReal.coe_ne_top _) hq₁ y
  rw [show VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q₂ = regBQ p b q₂ from
    funext fun z ↦ (regBQ_apply p b q₂ z).symm] at hbot2
  rw [show VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q₁ = regBQ p b q₁ from
    funext fun z ↦ (regBQ_apply p b q₁ z).symm] at htop1
  simpa [potBQ_apply] using EReal.toReal_le_toReal hfc hbot2 htop1

/-- Support deficit bounds for `potBQ p b q` (`2 ≤ p`, `0 < b`, `0 ≤ q`):
`0 ≤ h(y) - Φ^{b,q}(y) ≤ b + (q / 2) * d ^ (1 - 2 / p)`. -/
theorem supportFun_sub_potBQ_bounds {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {b q : ℝ}
    (hb : 0 < b) (hq : 0 ≤ q) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportFun p y - potBQ p b q y ∧
      supportFun p y - potBQ p b q y ≤ b + (q / 2) * (d : ℝ) ^ (1 - 2 / p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hΩ := isGammaZero_smul_pos (isGammaZero_regF1 hp1.le) hF1_nn hb
  have htop := VariationalAnalysis.fenchelConjugate_quadAugment_ne_top hΩ
    (fun u ↦ by rw [fenchelConjugate_regF1 hp1 hb u]; exact EReal.coe_ne_top _) hq y
  rw [show VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q = regBQ p b q from
    funext fun z ↦ (regBQ_apply p b q z).symm] at htop
  have hle_h : potBQ p b q y ≤ supportFun p y :=
    (potBQ_anti_q hp1 hb le_rfl hq y).trans (by
      rw [potBQ_zero_right hp1 hb, radialPot_apply, scalarPsi_apply]
      have : b * Real.exp (-supportFun p y / b) - b ≤ 0 := by
        nlinarith [Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (supportFun_nonneg p y)) hb.le)]
      linarith)
  refine ⟨sub_nonneg.2 hle_h, ?_⟩
  rw [supportFun_eq_sSup_lpBall hp1 y]
  refine sub_le_iff_le_add'.2 (csSup_le ⟨⟪0, y⟫_ℝ, ⟨0, zero_mem_lpBall hp0.ne', rfl⟩⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hxn := mem_lpBall_iff.1 hx
  have hx2 : ‖x‖ ^ 2 ≤ (d : ℝ) ^ (1 - 2 / p) := by
    have hn := norm_le_dim_mul_primalNorm hp x
    have hn1 : ‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) :=
      hn.trans (mul_le_of_le_one_right (by positivity) hxn)
    calc ‖x‖ ^ 2 ≤ ((d : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg x) hn1 2
      _ = (d : ℝ) ^ (1 - 2 / p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
  have hreg_top : regBQ p b q x ≠ ⊤ := by
    rw [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply]
    simp only [hxn, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hreg_le : (regBQ p b q x).toReal ≤ b + (q / 2) * (d : ℝ) ^ (1 - 2 / p) := by
    rw [regBQ_apply, VariationalAnalysis.quadAugment_apply, regF1_apply]
    simp only [hxn, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_add, EReal.toReal_coe]
    have hg1 := radialProfile_le_one (primalNorm_nonneg p x)
    nlinarith [mul_le_mul_of_nonneg_left hg1 hb.le,
      mul_le_mul_of_nonneg_left hx2 (div_nonneg hq zero_le_two)]
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (f := regBQ p b q) (x := x) (y := y) hreg_top htop
  rw [innerₗ_apply_apply, ← potBQ_apply] at hfy
  linarith

/-- Convexity of `potBQ p b q` on `EuclideanSpace ℝ (Fin d)` for `1 < p`, `0 < b`, `0 ≤ q`. -/
theorem convexOn_potBQ {d : ℕ} {p : ℝ} (hp : 1 < p) {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    ConvexOn ℝ Set.univ (potBQ (d := d) p b q) := by
  have hF1_nn : ∀ x : EuclideanSpace ℝ (Fin d), (0 : EReal) ≤ regF1 p x := fun x ↦ by
    rw [regF1_apply]; split_ifs
    · exact EReal.coe_nonneg.2 (radialProfile_nonneg (primalNorm_nonneg p x))
    · exact le_top
  have hΩ := isGammaZero_smul_pos (isGammaZero_regF1 hp.le) hF1_nn hb
  have hbot := VariationalAnalysis.fenchelConjugate_quadAugment_ne_bot hΩ q
  have htop := VariationalAnalysis.fenchelConjugate_quadAugment_ne_top hΩ
    (fun u ↦ by rw [fenchelConjugate_regF1 hp hb u]; exact EReal.coe_ne_top _) hq
  rw [show VariationalAnalysis.quadAugment (fun z ↦ (b : EReal) * regF1 p z) q = regBQ p b q from
    funext fun z ↦ (regBQ_apply p b q z).symm] at hbot htop
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin d)))
    (regBQ p b q)
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have hx_mem : (x, potBQ p b q x) ∈
      {q' : EuclideanSpace ℝ (Fin d) × ℝ |
        TauCeti.fenchelConjugate (innerₗ _) (regBQ p b q) q'.1 ≤ (q'.2 : EReal)} := by
    change TauCeti.fenchelConjugate (innerₗ _) (regBQ p b q) x ≤ (potBQ p b q x : EReal)
    rw [potBQ_apply, EReal.coe_toReal (htop x) (hbot x)]
  have hy_mem : (y, potBQ p b q y) ∈
      {q' : EuclideanSpace ℝ (Fin d) × ℝ |
        TauCeti.fenchelConjugate (innerₗ _) (regBQ p b q) q'.1 ≤ (q'.2 : EReal)} := by
    change TauCeti.fenchelConjugate (innerₗ _) (regBQ p b q) y ≤ (potBQ p b q y : EReal)
    rw [potBQ_apply, EReal.coe_toReal (htop y) (hbot y)]
  have hmem := hepi hx_mem hy_mem ha hc hac
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hmem
  have hle := EReal.toReal_le_toReal hmem (hbot _) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe, ← potBQ_apply] at hle
  exact hle

end EffectiveDualPoint

end Papers.arxiv_2610_36097
