module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.LinearEstimates
public import Papers.arxiv_2607_23431.Multilinear
public import Papers.arxiv_2607_23431.KimKwak
public import Papers.arxiv_2607_23431.MildSolutions
public import Papers.arxiv_2607_23431.NonlinearWellPosedness

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Real-Valuedness, Linearized Error Equation, and Decay Estimates for Damped BBM

Automatic real-valuedness of generalized damped BBM mild solutions, the linearized damped BBM
error equation and its uniqueness, Lemma 4.1 a priori estimates for all $\ell \ge 0$, and
exponential decay for linearized solutions and differences of small nonlinear solutions on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$, proved under standard Lean axioms.

## Main declarations

* `conjHPerZero`, `conjHPerZero_eq_self_iff`, `IsGenBBMMildSol.isReal`.
* `IsLinearizedBBMMildSolOn`, `IsLinearizedBBMMildSol`, `linearizedBBMDeriv`,
  `isLinearizedBBMMildSolOn_unique`, `isLinearizedBBMMildSol_unique`.
* `genBBM_sub_eq`, `bbmNonlin_two_sub_eq_bbmBilin`, `isLinearizedBBMMildSol_of_bbm_sub`.
* `lemma4_1_w_l1`, `lemma4_1_w_shifted`, `lemma4_1_wt_shifted`.
* `exp_decay_of_step_bound`, `linearizedBBM_exp_decay`, `genBBM_diff_exp_decay`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology

/-! ### Section 1: Automatic Real-Valuedness via Conjugate Involution -/

section RealValuedness

/-- Complex-conjugation involution on `HPerZero ℓ`, acting on Fourier coefficients by
$k \mapsto \overline{\hat u(-k)}$. -/
def conjHPerZero (ℓ : ℝ) (u : HPerZero ℓ) : HPerZero ℓ :=
  HPerZero.mkOfCoeff (fun k ↦ star (u.1.coeff (-k)))
    (by simp only [neg_zero, HPerZero.coeff_zero_mode, star_zero])
    (((hPer_hasSum_norm_sq_bessel u.1).summable.comp_injective neg_injective).congr fun k ↦ by
      simp only [Function.comp_apply, besselWeight_neg, norm_star])

@[simp, grind =] theorem conjHPerZero_coeff (ℓ : ℝ) (u : HPerZero ℓ) (k : ℤ) :
    (conjHPerZero ℓ u).1.coeff k = star (u.1.coeff (-k)) :=
  HPerZero.coeff_mkOfCoeff _ _ _ k

/-- Fixed points of `conjHPerZero ℓ` are precisely the real-valued elements of `HPerZero ℓ`. -/
theorem conjHPerZero_eq_self_iff {ℓ : ℝ} (u : HPerZero ℓ) :
    conjHPerZero ℓ u = u ↔ u.IsReal := by
  rw [HPerZero.isReal_iff]
  constructor
  · intro h k
    have hk := congrArg (fun v : HPerZero ℓ ↦ v.1.coeff (-k)) h
    simpa only [conjHPerZero_coeff, neg_neg] using hk.symm
  · intro h
    refine HPerZero.ext fun k ↦ ?_
    rw [conjHPerZero_coeff, h k, star_star]

private theorem norm_conjHPerZero (ℓ : ℝ) (u : HPerZero ℓ) :
    ‖conjHPerZero ℓ u‖ = ‖u‖ := by
  have hsq : ‖conjHPerZero ℓ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [HPerZero.norm_eq, HPerZero.norm_eq,
      ← (hPer_hasSum_norm_sq_bessel (conjHPerZero ℓ u).1).tsum_eq,
      ← (hPer_hasSum_norm_sq_bessel u.1).tsum_eq]
    refine (tsum_congr fun k ↦ ?_).trans
      ((Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖u.1.coeff k‖ ^ 2))
    simp only [Equiv.neg_apply, conjHPerZero_coeff, besselWeight_neg, norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

private def conjHPerZeroRealCLM (ℓ : ℝ) : HPerZero ℓ →L[ℝ] HPerZero ℓ :=
  LinearMap.mkContinuous
    { toFun := conjHPerZero ℓ
      map_add' := fun u v ↦ HPerZero.ext fun k ↦ by
        simp only [conjHPerZero_coeff, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
          star_add]
      map_smul' := fun r u ↦ HPerZero.ext fun k ↦ by
        have h1 : (r • u).1 = (r : ℂ) • u.1 := rfl
        have h2 : (r • conjHPerZero ℓ u).1 = (r : ℂ) • (conjHPerZero ℓ u).1 := rfl
        simp only [RingHom.id_apply, conjHPerZero_coeff, h1, h2, PeriodicSobolev.coeff_smul,
          Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal] }
    1 fun u ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_conjHPerZero, le_rfl]

private theorem continuous_conjHPerZero (ℓ : ℝ) : Continuous (conjHPerZero ℓ) :=
  (conjHPerZeroRealCLM ℓ).continuous

private theorem conjHPerZero_bbmSemigroupOp (β γ ℓ t : ℝ) (u : HPerZero ℓ) :
    conjHPerZero ℓ (bbmSemigroupOp β γ ℓ t u) = bbmSemigroupOp β γ ℓ t (conjHPerZero ℓ u) := by
  refine HPerZero.ext fun k ↦ ?_
  simp only [conjHPerZero_coeff, coeff_bbmSemigroupOp, bbmSymbol_neg, Complex.star_def, map_mul,
    ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_conj]

private theorem conjHPerZero_invHelmholtzSubTwo (ℓ : ℝ) (g : HPerZero (ℓ - 2)) :
    conjHPerZero ℓ (invHelmholtzSubTwo ℓ g) = invHelmholtzSubTwo ℓ (conjHPerZero (ℓ - 2) g) := by
  refine HPerZero.ext fun k ↦ ?_
  simp only [conjHPerZero_coeff, coeff_invHelmholtzSubTwo, besselWeight_neg, Complex.star_def,
    map_mul, map_inv₀, Complex.conj_ofReal]

private theorem hPerToL2_conjHPerZero_ae {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u : HPerZero ℓ) :
    (hPerToL2 hℓ (conjHPerZero ℓ u).1 : UnitAddCircle → ℂ)
      =ᵐ[AddCircle.haarAddCircle]
      fun x : UnitAddCircle ↦ star ((hPerToL2 hℓ u.1 : UnitAddCircle → ℂ) x) := by
  let g := hPerToL2 hℓ u.1
  have hconj : MemLp (fun x : UnitAddCircle ↦ star (g x)) 2 AddCircle.haarAddCircle :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp g)
  have heq : hPerToL2 hℓ (conjHPerZero ℓ u).1 = hconj.toLp _ := by
    refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_hPerToL2,
      fourierCoeff_congr_ae hconj.coeFn_toLp]
    have hsc : fourierCoeff (fun x : UnitAddCircle ↦ star (g x)) k =
        star (fourierCoeff (g : UnitAddCircle → ℂ) (-k)) := by
      simp only [fourierCoeff, neg_neg, smul_eq_mul, Complex.star_def, ← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
    rw [hsc, fourierCoeff_hPerToL2, conjHPerZero_coeff]
  exact (by rw [heq] : hPerToL2 hℓ (conjHPerZero ℓ u).1 = hconj.toLp _) ▸ hconj.coeFn_toLp

private theorem conjHPerZero_bbmNonlin (p : ℕ) (hp : 2 ≤ p) {ℓ : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ) (u : HPerZero ℓ) :
    conjHPerZero ℓ (bbmNonlin p hp hℓ u) = bbmNonlin p hp hℓ (conjHPerZero ℓ u) := by
  have hℓ0 : 0 ≤ ℓ := nonneg_of_kimKwak_exp hp hℓ
  have hprod_ae :
      (fun x : UnitAddCircle ↦
        ∏ _j : Fin p, (hPerToL2 hℓ0 (conjHPerZero ℓ u).1 : UnitAddCircle → ℂ) x)
        =ᵐ[AddCircle.haarAddCircle]
      (fun x : UnitAddCircle ↦
        star (∏ _j : Fin p, (hPerToL2 hℓ0 u.1 : UnitAddCircle → ℂ) x)) := by
    filter_upwards [hPerToL2_conjHPerZero_ae hℓ0 u] with x hx
    rw [star_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ hx
  refine HPerZero.ext fun k ↦ ?_
  rw [conjHPerZero_coeff, bbmNonlin_def, bbmNonlin_def, Submodule.coe_smul, Submodule.coe_smul,
    PeriodicSobolev.coeff_smul, PeriodicSobolev.coeff_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, bbmMultilin_coeff, bbmMultilin_coeff]
  have hfc : fourierCoeff
        (fun x : UnitAddCircle ↦
          ∏ _j : Fin p, (hPerToL2 hℓ0 (conjHPerZero ℓ u).1 : UnitAddCircle → ℂ) x) k =
      star (fourierCoeff
        (fun x : UnitAddCircle ↦
          ∏ _j : Fin p, (hPerToL2 hℓ0 u.1 : UnitAddCircle → ℂ) x) (-k)) := by
    rw [congr_fun (fourierCoeff_congr_ae hprod_ae) k]
    simp only [fourierCoeff, neg_neg, smul_eq_mul, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [hfc]
  simp only [besselWeight_neg, Int.cast_neg, Complex.ofReal_neg, mul_neg, map_neg, map_mul,
    map_div₀, map_inv₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  ring

private theorem conjHPerZero_duhamelInt {β γ ℓ τ t : ℝ} (hτt : τ ≤ t) {g : ℝ → HPerZero ℓ}
    (hg : ContinuousOn g (Set.Icc τ t)) :
    conjHPerZero ℓ (duhamelInt β γ ℓ τ g t) =
      duhamelInt β γ ℓ τ (fun s ↦ conjHPerZero ℓ (g s)) t := by
  have hint : IntervalIntegrable (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (g s)) volume τ t :=
    ((((continuous_bbmSemigroupOp β γ ℓ).comp
      (continuous_const.sub continuous_id)).continuousOn).clm_apply hg).intervalIntegrable_of_Icc
        hτt
  rw [duhamelInt_def, duhamelInt_def]
  change conjHPerZeroRealCLM ℓ (∫ s in τ..t, bbmSemigroupOp β γ ℓ (t - s) (g s)) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (conjHPerZeroRealCLM ℓ) hint]
  congr 1; funext s
  exact conjHPerZero_bbmSemigroupOp β γ ℓ (t - s) (g s)

/-- Automatic real-valuedness of generalized damped BBM mild solutions: if the initial datum and
forcing are real-valued, then every mild solution is real-valued for all $t \ge 0$. -/
theorem IsGenBBMMildSol.isReal {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ : ℝ} {ϕ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u : ℝ → HPerZero ℓ}
    (hu : IsGenBBMMildSol p hp hℓ β γ ϕ f u) (hf : ContinuousOn f (Set.Ici 0))
    (hϕ : ϕ.IsReal) (hf_r : ∀ t : ℝ, 0 ≤ t → (f t).IsReal) :
    ∀ t : ℝ, 0 ≤ t → (u t).IsReal := by
  obtain ⟨hu_c, hu_eq⟩ := (isGenBBMMildSol_iff ..).1 hu
  have hconj_sol : IsGenBBMMildSol p hp hℓ β γ ϕ f (fun t ↦ conjHPerZero ℓ (u t)) := by
    refine (isGenBBMMildSol_iff ..).2 ⟨(continuous_conjHPerZero ℓ).comp_continuousOn hu_c,
      fun t ht ↦ ?_⟩
    have h0t : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
    have hg : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u s))
        (Set.Icc 0 t) :=
      (continuousOn_invHelmholtzSubTwo (hf.mono h0t)).sub
        (continuousOn_bbmNonlin p hp hℓ (hu_c.mono h0t))
    have hadd : ∀ a b : HPerZero ℓ,
        conjHPerZero ℓ (a + b) = conjHPerZero ℓ a + conjHPerZero ℓ b :=
      (conjHPerZeroRealCLM ℓ).map_add
    have hsub : ∀ a b : HPerZero ℓ,
        conjHPerZero ℓ (a - b) = conjHPerZero ℓ a - conjHPerZero ℓ b :=
      (conjHPerZeroRealCLM ℓ).map_sub
    rw [hu_eq t ht, hadd, conjHPerZero_bbmSemigroupOp, (conjHPerZero_eq_self_iff ϕ).2 hϕ,
      conjHPerZero_duhamelInt ht hg]
    congr 1
    exact duhamelInt_congr ht fun s hs ↦ by
      rw [hsub, conjHPerZero_invHelmholtzSubTwo, (conjHPerZero_eq_self_iff (f s)).2 (hf_r s hs.1),
        conjHPerZero_bbmNonlin]
  intro t ht
  exact (conjHPerZero_eq_self_iff (u t)).1 (isGenBBMMildSol_unique hf hconj_sol hu t ht)

end RealValuedness

/-! ### Section 2: Linearized Error Equation, Lemma 4.1, and Exponential Decay -/

section LinearizedEquationAndDecay

/-- Mild solution predicate on $[\tau, \tau + T]$ for the linearized damped BBM error equation
$w_t - w_{xxt} + w_x + (a w)_x + \beta w - \gamma w_{xx} = 0$. -/
def IsLinearizedBBMMildSolOn {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ τ T : ℝ) (ψ : HPerZero ℓ)
    (a w : ℝ → HPerZero ℓ) : Prop :=
  ContinuousOn w (Set.Icc τ (τ + T)) ∧
    ∀ t ∈ Set.Icc τ (τ + T), w t = bbmSemigroupOp β γ ℓ (t - τ) ψ -
      duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (w s)) t

@[simp, grind =] theorem isLinearizedBBMMildSolOn_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ τ T : ℝ)
    (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ) :
    IsLinearizedBBMMildSolOn hℓ β γ τ T ψ a w ↔
      ContinuousOn w (Set.Icc τ (τ + T)) ∧
        ∀ t ∈ Set.Icc τ (τ + T), w t = bbmSemigroupOp β γ ℓ (t - τ) ψ -
          duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (w s)) t :=
  Iff.rfl

/-- Global mild solution predicate on $[0, \infty)$ for the linearized damped BBM error equation
$w_t - w_{xxt} + w_x + (a w)_x + \beta w - \gamma w_{xx} = 0$. -/
def IsLinearizedBBMMildSol {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) (ψ : HPerZero ℓ)
    (a w : ℝ → HPerZero ℓ) : Prop :=
  ContinuousOn w (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → w t = bbmSemigroupOp β γ ℓ t ψ -
      duhamelInt β γ ℓ 0 (fun s ↦ bbmBilin hℓ (a s) (w s)) t

@[simp, grind =] theorem isLinearizedBBMMildSol_iff {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ)
    (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ) :
    IsLinearizedBBMMildSol hℓ β γ ψ a w ↔
      ContinuousOn w (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → w t = bbmSemigroupOp β γ ℓ t ψ -
          duhamelInt β γ ℓ 0 (fun s ↦ bbmBilin hℓ (a s) (w s)) t :=
  Iff.rfl

/-- Formal time derivative $A w(t) - (I - \Delta)^{-1}\partial_x(a(t) w(t))$ of a linearized damped
BBM mild solution. -/
def linearizedBBMDeriv {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) (a w : ℝ → HPerZero ℓ) (t : ℝ) :
    HPerZero ℓ :=
  bbmLinearOp β γ ℓ (w t) - bbmBilin hℓ (a t) (w t)

theorem linearizedBBMDeriv_def {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ) (a w : ℝ → HPerZero ℓ) :
    linearizedBBMDeriv hℓ β γ a w = fun t ↦ bbmLinearOp β γ ℓ (w t) - bbmBilin hℓ (a t) (w t) := by
  rfl

@[simp, grind =] theorem linearizedBBMDeriv_apply {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (β γ : ℝ)
    (a w : ℝ → HPerZero ℓ) (t : ℝ) :
    linearizedBBMDeriv hℓ β γ a w t = bbmLinearOp β γ ℓ (w t) - bbmBilin hℓ (a t) (w t) := by rfl

/-- Continuity on `s` of `r ↦ bbmBilin hℓ (a r) (w r)` for continuous trajectories `a, w`. -/
theorem continuousOn_bbmBilin {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {s : Set ℝ} {a w : ℝ → HPerZero ℓ}
    (ha : ContinuousOn a s) (hw : ContinuousOn w s) :
    ContinuousOn (fun r ↦ bbmBilin hℓ (a r) (w r)) s := by
  have hfs : ∀ j : Fin 2, ContinuousOn (fun r ↦ (![(a r).1, (w r).1] : Fin 2 → HPer ℓ) j) s :=
    fun j ↦ by
      fin_cases j
      · exact continuous_subtype_val.comp_continuousOn ha
      · exact continuous_subtype_val.comp_continuousOn hw
  have hc := (continuous_bbmMultilin 2 le_rfl (kimKwakExp_two_le hℓ)).comp_continuousOn
    (continuousOn_pi.2 hfs)
  simpa only [Function.comp_def, bbmBilin_def] using hc

theorem IsLinearizedBBMMildSolOn.at_left {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T : ℝ} {ψ : HPerZero ℓ}
    {a w : ℝ → HPerZero ℓ} (hw : IsLinearizedBBMMildSolOn hℓ β γ τ T ψ a w) (hT : 0 ≤ T) :
    w τ = ψ := by
  simpa only [sub_self, bbmSemigroupOp_zero_apply, duhamelInt_self, sub_zero] using
    hw.2 τ ⟨le_rfl, by linarith⟩

theorem IsLinearizedBBMMildSol.at_zero {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ : ℝ} {ψ : HPerZero ℓ}
    {a w : ℝ → HPerZero ℓ} (hw : IsLinearizedBBMMildSol hℓ β γ ψ a w) : w 0 = ψ := by
  simpa only [bbmSemigroupOp_zero_apply, duhamelInt_self, sub_zero] using hw.2 0 le_rfl

/-- Restriction of a global linearized damped BBM mild solution to any shifted window
$[\tau, \tau + T]$ with $\tau \ge 0$. -/
theorem IsLinearizedBBMMildSol.toOn {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T : ℝ} {ψ : HPerZero ℓ}
    {a w : ℝ → HPerZero ℓ} (hw : IsLinearizedBBMMildSol hℓ β γ ψ a w)
    (ha : ContinuousOn a (Set.Ici 0)) (hτ : 0 ≤ τ) :
    IsLinearizedBBMMildSolOn hℓ β γ τ T (w τ) a w := by
  refine ⟨hw.1.mono fun _ hs ↦ hτ.trans hs.1, fun t ht ↦ ?_⟩
  have h0t : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have hg : ContinuousOn (fun s ↦ bbmBilin hℓ (a s) (w s)) (Set.Icc 0 t) :=
    continuousOn_bbmBilin hℓ (ha.mono h0t) (hw.1.mono h0t)
  rw [hw.2 t (hτ.trans ht.1), hw.2 τ hτ, duhamelInt_split hτ ht.1 hg, map_sub,
    ← bbmSemigroupOp_add_apply, show t - τ + τ = t by ring, sub_sub]

/-- Differentiability of a linearized damped BBM mild solution on $(\tau, \tau + T)$. -/
theorem IsLinearizedBBMMildSolOn.hasDerivAt {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T t : ℝ} {ψ : HPerZero ℓ}
    {a w : ℝ → HPerZero ℓ} (hw : IsLinearizedBBMMildSolOn hℓ β γ τ T ψ a w)
    (ha : ContinuousOn a (Set.Icc τ (τ + T))) (ht : t ∈ Set.Ioo τ (τ + T)) :
    HasDerivAt w (linearizedBBMDeriv hℓ β γ a w t) t := by
  have hg : ContinuousOn (fun s ↦ bbmBilin hℓ (a s) (w s)) (Set.Icc τ (τ + T)) :=
    continuousOn_bbmBilin hℓ ha hw.1
  have hS : HasDerivAt (fun r ↦ bbmSemigroupOp β γ ℓ (r - τ) ψ)
      (bbmLinearOp β γ ℓ (bbmSemigroupOp β γ ℓ (t - τ) ψ)) t := by
    have h1 := (hasDerivAt_bbmSemigroupOp_apply β γ ℓ ψ (t - τ)).scomp t
      ((hasDerivAt_id' t).sub_const τ)
    simpa only [Function.comp_def, one_smul] using h1
  have hD := duhamelInt_hasDerivAt (β := β) (γ := γ) (a := τ) (b := τ + T)
    ⟨le_rfl, (ht.1.trans ht.2).le⟩ ht hg
  have hsub := (hS.sub hD).congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hw.2 s (Set.Ioo_subset_Icc_self hs)
  refine hsub.congr_deriv ?_
  rw [linearizedBBMDeriv_apply, hw.2 t (Set.Ioo_subset_Icc_self ht), map_sub]; abel

/-- Differentiability of a global linearized damped BBM mild solution on $(0, \infty)$. -/
theorem IsLinearizedBBMMildSol.hasDerivAt {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ t : ℝ} {ψ : HPerZero ℓ}
    {a w : ℝ → HPerZero ℓ} (hw : IsLinearizedBBMMildSol hℓ β γ ψ a w)
    (ha : ContinuousOn a (Set.Ici 0)) (ht : 0 < t) :
    HasDerivAt w (linearizedBBMDeriv hℓ β γ a w t) t :=
  (hw.toOn (τ := 0) (T := t + 1) ha le_rfl).hasDerivAt (ha.mono fun _ hs ↦ hs.1) ⟨ht, by linarith⟩

/-- Unconditional uniqueness of linearized damped BBM mild solutions on $[\tau, \tau + T]$. -/
theorem isLinearizedBBMMildSolOn_unique {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ τ T : ℝ} (hT : 0 ≤ T)
    {ψ : HPerZero ℓ} {a w₁ w₂ : ℝ → HPerZero ℓ} (ha : ContinuousOn a (Set.Icc τ (τ + T)))
    (hw₁ : IsLinearizedBBMMildSolOn hℓ β γ τ T ψ a w₁)
    (hw₂ : IsLinearizedBBMMildSolOn hℓ β γ τ T ψ a w₂) :
    ∀ t ∈ Set.Icc τ (τ + T), w₁ t = w₂ t := by
  set d : ℝ → HPerZero ℓ := fun s ↦ w₁ s - w₂ s
  have hd_c : ContinuousOn d (Set.Icc τ (τ + T)) := hw₁.1.sub hw₂.1
  have hdiff : ∀ t ∈ Set.Icc τ (τ + T),
      d t = -duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (d s)) t := fun t ht ↦ by
    have hsub : Set.Icc τ t ⊆ Set.Icc τ (τ + T) := Set.Icc_subset_Icc_right ht.2
    have hg₁ := continuousOn_bbmBilin hℓ (ha.mono hsub) (hw₁.1.mono hsub)
    have hg₂ := continuousOn_bbmBilin hℓ (ha.mono hsub) (hw₂.1.mono hsub)
    dsimp only [d]
    rw [hw₁.2 t ht, hw₂.2 t ht, sub_sub_sub_cancel_left, ← duhamelInt_sub ht.1 hg₂ hg₁,
      ← duhamelInt_neg]
    refine duhamelInt_congr ht.1 fun s _ ↦ ?_
    have hneg : bbmBilin hℓ (a s) (w₁ s - w₂ s) =
        bbmBilin hℓ (a s) (w₁ s) - bbmBilin hℓ (a s) (w₂ s) := by
      have h := bbmBilin_add_right hℓ (a s) (w₁ s) (-w₂ s)
      have hsm := bbmBilin_smul_right hℓ (-1 : ℂ) (a s) (w₂ s)
      rw [neg_one_smul, neg_one_smul] at hsm
      rw [sub_eq_add_neg, h, hsm, ← sub_eq_add_neg]
    rw [hneg, neg_sub]
  set L : ℝ := kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ) * supNormIcc τ T a
  have hL_nn : 0 ≤ L := mul_nonneg (kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)).le
    (supNormIcc_nonneg _ _ _)
  set ω := bbmDecayRate β γ
  set α : ℝ := |ω| + L + 1
  have hα_sub : 0 < α - |ω| := by dsimp only [α]; linarith
  have hL_lt : L < α - |ω| := by dsimp only [α]; linarith
  let h : ℝ → ℝ := fun t ↦ Real.exp (-α * (t - τ)) * ‖d t‖
  have hh_c : ContinuousOn h (Set.Icc τ (τ + T)) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul hd_c.norm
  have hh_nn : ∀ t, 0 ≤ h t := fun t ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hne : (Set.Icc τ (τ + T)).Nonempty := ⟨τ, ⟨le_rfl, by linarith⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hh_c
  set M : ℝ := h t₀
  have hM_nn : 0 ≤ M := hh_nn t₀
  have hM_ge : ∀ t ∈ Set.Icc τ (τ + T), h t ≤ M := fun t ht ↦ ht₀_max ht
  have hM_le : M ≤ (L / (α - |ω|)) * M := by
    have hsub : Set.Icc τ t₀ ⊆ Set.Icc τ (τ + T) := Set.Icc_subset_Icc_right ht₀_mem.2
    have hnorm_d : ‖d t₀‖ ≤ ∫ s in τ..t₀, Real.exp (-ω * (t₀ - s)) * ‖bbmBilin hℓ (a s) (d s)‖ := by
      rw [hdiff t₀ ht₀_mem, norm_neg]
      exact norm_duhamelInt_le_exp_integral ht₀_mem.1
        (continuousOn_bbmBilin hℓ (ha.mono hsub) (hd_c.mono hsub))
    have hbd_int : ∀ s ∈ Set.Icc τ t₀,
        Real.exp (-α * (t₀ - τ)) * (Real.exp (-ω * (t₀ - s)) * ‖bbmBilin hℓ (a s) (d s)‖) ≤
          (L * M) * Real.exp (-(α - |ω|) * (t₀ - s)) := fun s hs ↦ by
      have ha_le : ‖a s‖ ≤ supNormIcc τ T a := norm_le_supNormIcc ha (hsub hs)
      have hb_le : ‖bbmBilin hℓ (a s) (d s)‖ ≤ L * ‖d s‖ :=
        (norm_bbmBilin_le hℓ (a s) (d s)).trans <|
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha_le
              (kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)).le) (norm_nonneg _)
      have hω_le : -ω * (t₀ - s) ≤ |ω| * (t₀ - s) :=
        mul_le_mul_of_nonneg_right (neg_le_abs ω) (sub_nonneg.2 hs.2)
      have hexp_eq : Real.exp (-α * (t₀ - τ)) * Real.exp (|ω| * (t₀ - s)) =
          Real.exp (-(α - |ω|) * (t₀ - s)) * Real.exp (-α * (s - τ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-α * (t₀ - τ)) * (Real.exp (-ω * (t₀ - s)) * ‖bbmBilin hℓ (a s) (d s)‖)
          ≤ Real.exp (-α * (t₀ - τ)) * (Real.exp (|ω| * (t₀ - s)) * (L * ‖d s‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.exp_le_exp.2 hω_le) hb_le (norm_nonneg _) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = L * (Real.exp (-(α - |ω|) * (t₀ - s)) * (Real.exp (-α * (s - τ)) * ‖d s‖)) := by
            rw [← mul_assoc, hexp_eq]; ring
        _ ≤ L * (Real.exp (-(α - |ω|) * (t₀ - s)) * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM_ge s (hsub hs)) (Real.exp_pos _).le) hL_nn
        _ = (L * M) * Real.exp (-(α - |ω|) * (t₀ - s)) := by ring
    have hcont_l : ContinuousOn
        (fun s ↦ Real.exp (-α * (t₀ - τ)) *
          (Real.exp (-ω * (t₀ - s)) * ‖bbmBilin hℓ (a s) (d s)‖)) (Set.Icc τ t₀) :=
      continuousOn_const.mul <|
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
            (continuousOn_bbmBilin hℓ (ha.mono hsub) (hd_c.mono hsub)).norm
    have hcont_r : ContinuousOn
        (fun s ↦ (L * M) * Real.exp (-(α - |ω|) * (t₀ - s))) (Set.Icc τ t₀) :=
      continuousOn_const.mul <| (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hint_exp : ∫ s in τ..t₀, Real.exp (-(α - |ω|) * (t₀ - s)) ≤ 1 / (α - |ω|) := by
      have hderiv : ∀ s ∈ Set.uIcc τ t₀,
          HasDerivAt (fun r ↦ (1 / (α - |ω|)) * Real.exp (-(α - |ω|) * (t₀ - r)))
            (Real.exp (-(α - |ω|) * (t₀ - s))) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r ↦ -(α - |ω|) * (t₀ - r)) (α - |ω|) s := by
          have := ((hasDerivAt_const s t₀).sub (hasDerivAt_id s)).const_mul (-(α - |ω|))
          simpa using this
        have h2 := (h1.exp).const_mul (1 / (α - |ω|))
        refine h2.congr_deriv ?_
        field_simp [hα_sub.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
          ).intervalIntegrable τ t₀)]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      have : 0 ≤ (1 / (α - |ω|)) * Real.exp (-(α - |ω|) * (t₀ - τ)) := by positivity
      linarith
    calc M = Real.exp (-α * (t₀ - τ)) * ‖d t₀‖ := rfl
      _ ≤ Real.exp (-α * (t₀ - τ)) *
            ∫ s in τ..t₀, Real.exp (-ω * (t₀ - s)) * ‖bbmBilin hℓ (a s) (d s)‖ :=
          mul_le_mul_of_nonneg_left hnorm_d (Real.exp_pos _).le
      _ = ∫ s in τ..t₀, Real.exp (-α * (t₀ - τ)) *
            (Real.exp (-ω * (t₀ - s)) * ‖bbmBilin hℓ (a s) (d s)‖) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ s in τ..t₀, (L * M) * Real.exp (-(α - |ω|) * (t₀ - s)) :=
          intervalIntegral.integral_mono_on ht₀_mem.1
            (hcont_l.intervalIntegrable_of_Icc ht₀_mem.1)
            (hcont_r.intervalIntegrable_of_Icc ht₀_mem.1) hbd_int
      _ = (L * M) * ∫ s in τ..t₀, Real.exp (-(α - |ω|) * (t₀ - s)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (L * M) * (1 / (α - |ω|)) :=
          mul_le_mul_of_nonneg_left hint_exp (mul_nonneg hL_nn hM_nn)
      _ = (L / (α - |ω|)) * M := by ring
  have hM_zero : M = 0 := by
    have hlt1 : L / (α - |ω|) < 1 := (div_lt_one hα_sub).2 hL_lt
    nlinarith
  intro t ht
  exact sub_eq_zero.1 <| norm_eq_zero.1 <|
    (mul_eq_zero.mp (le_antisymm ((hM_ge t ht).trans_eq hM_zero) (hh_nn t))).resolve_left
      (Real.exp_pos _).ne'

/-- Unconditional uniqueness of global linearized damped BBM mild solutions on $[0, \infty)$. -/
theorem isLinearizedBBMMildSol_unique {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ : ℝ} {ψ : HPerZero ℓ}
    {a w₁ w₂ : ℝ → HPerZero ℓ} (ha : ContinuousOn a (Set.Ici 0))
    (hw₁ : IsLinearizedBBMMildSol hℓ β γ ψ a w₁) (hw₂ : IsLinearizedBBMMildSol hℓ β γ ψ a w₂) :
    ∀ t : ℝ, 0 ≤ t → w₁ t = w₂ t := fun t ht ↦
  isLinearizedBBMMildSolOn_unique ht (ha.mono fun _ hs ↦ hs.1)
    (by simpa only [hw₁.at_zero] using hw₁.toOn (τ := 0) (T := t) ha le_rfl)
    (by simpa only [hw₂.at_zero] using hw₂.toOn (τ := 0) (T := t) ha le_rfl) t ⟨ht, by linarith⟩

/-- Generalized difference identity for any two mild solutions with the same forcing $f$,
valid for every integer $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
theorem genBBM_sub_eq {p : ℕ} {hp : 2 ≤ p} {ℓ : ℝ}
    {hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ} {β γ τ t : ℝ} {ϕ₁ ϕ₂ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u₁ u₂ : ℝ → HPerZero ℓ}
    (hf : ContinuousOn f (Set.Ici 0))
    (hu₁ : IsGenBBMMildSol p hp hℓ β γ ϕ₁ f u₁) (hu₂ : IsGenBBMMildSol p hp hℓ β γ ϕ₂ f u₂)
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    u₁ t - u₂ t = bbmSemigroupOp β γ ℓ (t - τ) (u₁ τ - u₂ τ) -
      duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s)) t := by
  have hu₁_c : ContinuousOn u₁ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₁).1
  have hu₂_c : ContinuousOn u₂ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₂).1
  have h1 := ((isGenBBMMildSolOn_iff ..).1 (hu₁.toOn (τ := τ) (T := t - τ) hf hτ)).2 t
    ⟨hτt, by linarith⟩
  have h2 := ((isGenBBMMildSolOn_iff ..).1 (hu₂.toOn (τ := τ) (T := t - τ) hf hτ)).2 t
    ⟨hτt, by linarith⟩
  have hsub : Set.Icc τ t ⊆ Set.Ici 0 := fun _ hs ↦ hτ.trans hs.1
  have hg₁ : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₁ s))
      (Set.Icc τ t) :=
    (continuousOn_invHelmholtzSubTwo (hf.mono hsub)).sub
      (continuousOn_bbmNonlin p hp hℓ (hu₁_c.mono hsub))
  have hg₂ : ContinuousOn (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₂ s))
      (Set.Icc τ t) :=
    (continuousOn_invHelmholtzSubTwo (hf.mono hsub)).sub
      (continuousOn_bbmNonlin p hp hℓ (hu₂_c.mono hsub))
  rw [h1, h2, map_sub]
  have hd : duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₁ s)) t -
      duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₂ s)) t =
      -duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s)) t := by
    rw [← duhamelInt_sub hτt hg₁ hg₂, ← duhamelInt_neg]
    exact duhamelInt_congr hτt fun s _ ↦ by abel
  calc bbmSemigroupOp β γ ℓ (t - τ) (u₁ τ) +
        duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₁ s)) t -
        (bbmSemigroupOp β γ ℓ (t - τ) (u₂ τ) +
        duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₂ s)) t)
      = (bbmSemigroupOp β γ ℓ (t - τ) (u₁ τ) - bbmSemigroupOp β γ ℓ (t - τ) (u₂ τ)) +
        (duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₁ s)) t -
        duhamelInt β γ ℓ τ (fun s ↦ invHelmholtzSubTwo ℓ (f s) - bbmNonlin p hp hℓ (u₂ s)) t) := by
          abel
    _ = bbmSemigroupOp β γ ℓ (t - τ) (u₁ τ) - bbmSemigroupOp β γ ℓ (t - τ) (u₂ τ) -
        duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s)) t := by
          rw [hd]; abel

/-- Exact algebraic factorization of the quadratic BBM nonlinearity difference:
$\frac{1}{2}(I - \Delta)^{-1}\partial_x(u_1^2 - u_2^2) =
(I - \Delta)^{-1}\partial_x\bigl(\frac{u_1 + u_2}{2}(u_1 - u_2)\bigr)$. -/
theorem bbmNonlin_two_sub_eq_bbmBilin {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u₁ u₂ : HPerZero ℓ) :
    bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) u₁ -
      bbmNonlin 2 le_rfl (kimKwakExp_two_le hℓ) u₂ =
      bbmBilin hℓ (((2 : ℂ)⁻¹) • (u₁ + u₂)) (u₁ - u₂) := by
  have hsub_r (a b c : HPerZero ℓ) :
      bbmBilin hℓ a (b - c) = bbmBilin hℓ a b - bbmBilin hℓ a c := by
    have h1 := bbmBilin_add_right hℓ a b (-c)
    have h2 := bbmBilin_smul_right hℓ (-1 : ℂ) a c
    rw [neg_one_smul, neg_one_smul] at h2
    rw [sub_eq_add_neg, h1, h2, ← sub_eq_add_neg]
  rw [bbmNonlin_two_eq_half_bbmBilin hℓ u₁, bbmNonlin_two_eq_half_bbmBilin hℓ u₂,
    bbmBilin_smul_left, bbmBilin_add_left, hsub_r, hsub_r, bbmBilin_comm hℓ u₂ u₁, ← smul_sub]
  congr 1; abel

/-- For $p = 2$, the difference $u_1 - u_2$ of two damped BBM mild solutions with the same forcing
is a linearized damped BBM mild solution with coefficient $a = \frac{1}{2}(u_1 + u_2)$. -/
theorem isLinearizedBBMMildSol_of_bbm_sub {ℓ : ℝ} {hℓ : 0 ≤ ℓ} {β γ : ℝ} {ϕ₁ ϕ₂ : HPerZero ℓ}
    {f : ℝ → HPerZero (ℓ - 2)} {u₁ u₂ : ℝ → HPerZero ℓ}
    (hf : ContinuousOn f (Set.Ici 0))
    (hu₁ : IsBBMMildSol hℓ β γ ϕ₁ f u₁) (hu₂ : IsBBMMildSol hℓ β γ ϕ₂ f u₂) :
    IsLinearizedBBMMildSol hℓ β γ (ϕ₁ - ϕ₂) (fun t ↦ ((2 : ℂ)⁻¹) • (u₁ t + u₂ t))
      (fun t ↦ u₁ t - u₂ t) := by
  have hu₁_c : ContinuousOn u₁ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₁).1
  have hu₂_c : ContinuousOn u₂ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₂).1
  refine (isLinearizedBBMMildSol_iff ..).2 ⟨hu₁_c.sub hu₂_c, fun t ht ↦ ?_⟩
  have h := genBBM_sub_eq hf hu₁ hu₂ le_rfl ht
  rw [sub_zero, hu₁.at_zero, hu₂.at_zero] at h
  exact h.trans (by congr 1; exact duhamelInt_congr ht fun s _ ↦
    bbmNonlin_two_sub_eq_bbmBilin hℓ (u₁ s) (u₂ s))

private theorem yNorm_linearized_le_of_small {β γ ℓ τ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 ≤ T) {ψ : HPerZero ℓ}
    {a w : ℝ → HPerZero ℓ} (ha : ContinuousOn a (Set.Icc τ (τ + T)))
    (hw : IsLinearizedBBMMildSolOn hℓ β γ τ T ψ a w)
    (ha_small : yNorm τ T a ≤
      1 / (2 * bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ)) :
    yNorm τ T w ≤ (2 * bbmSemigroupConst β γ) * ‖ψ‖ := by
  set C_B : ℝ := bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ
  have hCB_pos : 0 < C_B := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  have hcont_d : ContinuousOn (duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (w s)))
      (Set.Icc τ (τ + T)) :=
    duhamelInt_continuousOn hT (continuousOn_bbmBilin hℓ ha hw.1)
  have hdu : yNorm τ T (duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (w s))) ≤
      C_B * yNorm τ T a * yNorm τ T w := by
    refine (yNorm_duhamelInt_le hγ hT (continuousOn_bbmBilin hℓ ha hw.1)).trans ?_
    calc (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) *
          l2NormIcc τ T (fun s ↦ bbmBilin hℓ (a s) (w s))
        ≤ (1 / Real.sqrt (2 * bbmDecayRate β γ) + 1 / bbmDecayRate β γ) *
          (2 * kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ) * yNorm τ T a * yNorm τ T w) :=
          mul_le_mul_of_nonneg_left
            ((l2NormIcc_le_yNorm _ _ _).trans (yNorm_bbmBilin_le hℓ τ T ha hw.1)) (by positivity)
      _ = C_B * yNorm τ T a * yNorm τ T w := by dsimp only [C_B]; ring
  have hCa : C_B * yNorm τ T a ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ha_small hCB_pos.le).trans_eq (by field_simp [hCB_pos.ne'])
  have hw_le : yNorm τ T w ≤ bbmSemigroupConst β γ * ‖ψ‖ + (1 / 2) * yNorm τ T w := by
    calc yNorm τ T w
        = yNorm τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) ψ -
            duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (w s)) t) := yNorm_congr hw.2
      _ ≤ yNorm τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) ψ) +
          yNorm τ T (duhamelInt β γ ℓ τ (fun s ↦ bbmBilin hℓ (a s) (w s))) :=
          yNorm_sub_le (continuousOn_semigroup_sub ψ) hcont_d
      _ ≤ bbmSemigroupConst β γ * ‖ψ‖ + C_B * yNorm τ T a * yNorm τ T w :=
          add_le_add (yNorm_semigroup_le hγ τ hT ψ) hdu
      _ ≤ bbmSemigroupConst β γ * ‖ψ‖ + (1 / 2) * yNorm τ T w :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hCa (yNorm_nonneg _ _ _))
  linarith

/-- Lemma 4.1, valid for all $\ell \ge 0$: under smallness
of $\|a\|_{Y^\ell_{0,T}}$, any linearized damped BBM mild solution satisfies
$\|w\|_{Y^\ell_{0,T}} \le C \|\psi\|_{H^\ell}$ with constants $\eta, C > 0$ independent of
$T \ge 0$ and $a$. -/
theorem lemma4_1_w_l1 {β γ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ η > 0, ∃ C > 0, ∀ (T : ℝ), 0 ≤ T → ∀ (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ),
      ContinuousOn a (Set.Icc 0 T) → yNorm 0 T a ≤ η →
      IsLinearizedBBMMildSolOn hℓ β γ 0 T ψ a w → yNorm 0 T w ≤ C * ‖ψ‖ := by
  have hCB_pos := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  have hCS_pos : 0 < bbmSemigroupConst β γ := by linarith [bbmSemigroupConst_gt_one hγ]
  refine ⟨1 / (2 * bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ), by positivity,
    2 * bbmSemigroupConst β γ, by positivity, fun T hT ψ a w ha ha_small hw ↦ ?_⟩
  exact yNorm_linearized_le_of_small hℓ hγ hT (by rwa [zero_add]) hw ha_small

/-- Lemma 4.1, shifted estimate valid for all
$\ell \ge 0$: if $\sup_{t \ge t_0} \|a\|_{Y^\ell_{t,T}} \le \eta$, then
$\|w\|_{Y^\ell_{\tau,T}} \le C \|w(\tau)\|_{H^\ell}$ for all $\tau \ge t_0$. -/
theorem lemma4_1_w_shifted {β γ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ η > 0, ∃ C > 0, ∀ (t₀ T : ℝ), 0 ≤ t₀ → 0 ≤ T → ∀ (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ),
      ContinuousOn a (Set.Ici 0) → (∀ t : ℝ, t₀ ≤ t → yNorm t T a ≤ η) →
      IsLinearizedBBMMildSol hℓ β γ ψ a w → ∀ τ : ℝ, t₀ ≤ τ → yNorm τ T w ≤ C * ‖w τ‖ := by
  have hCB_pos := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  have hCS_pos : 0 < bbmSemigroupConst β γ := by linarith [bbmSemigroupConst_gt_one hγ]
  refine ⟨1 / (2 * bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ), by positivity,
    2 * bbmSemigroupConst β γ, by positivity, fun t₀ T ht₀ hT ψ a w ha ha_bd hw τ hτ ↦ ?_⟩
  have hτ0 : 0 ≤ τ := ht₀.trans hτ
  exact yNorm_linearized_le_of_small hℓ hγ hT (ha.mono fun _ hs ↦ hτ0.trans hs.1)
    (hw.toOn (τ := τ) (T := T) ha hτ0) (ha_bd τ hτ)

/-- Lemma 4.1, shifted time-derivative estimate valid
for all $\ell \ge 0$: if $\sup_{t \ge t_0} \|a\|_{Y^\ell_{t,T}} \le \eta$, then
$\|w_t\|_{Y^\ell_{\tau,T}} \le C' \|w(\tau)\|_{H^\ell}$ for all $\tau \ge t_0$. -/
theorem lemma4_1_wt_shifted {β γ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) :
    ∃ η > 0, ∃ C' > 0, ∀ (t₀ T : ℝ), 0 ≤ t₀ → 0 ≤ T → ∀ (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ),
      ContinuousOn a (Set.Ici 0) → (∀ t : ℝ, t₀ ≤ t → yNorm t T a ≤ η) →
      IsLinearizedBBMMildSol hℓ β γ ψ a w →
      ∀ τ : ℝ, t₀ ≤ τ → yNorm τ T (linearizedBBMDeriv hℓ β γ a w) ≤ C' * ‖w τ‖ := by
  obtain ⟨η, hη_pos, C, hC_pos, hw_sh⟩ := lemma4_1_w_shifted (β := β) (γ := γ) hℓ hγ
  set K₂ : ℝ := kimKwakConst 2 le_rfl (kimKwakExp_two_le hℓ)
  have hK₂_pos : 0 < K₂ := kimKwakConst_pos 2 le_rfl (kimKwakExp_two_le hℓ)
  set M₀ : ℝ := |β| + |γ| + 1 + 2 * K₂ * η
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  set C' : ℝ := M₀ * C
  refine ⟨η, hη_pos, C', mul_pos hM₀_pos hC_pos,
    fun t₀ T ht₀ hT ψ a w ha ha_bd hw τ hτ ↦ ?_⟩
  have hτ0 : 0 ≤ τ := ht₀.trans hτ
  have ha_sub : ContinuousOn a (Set.Icc τ (τ + T)) := ha.mono fun _ hs ↦ hτ0.trans hs.1
  have hw_sub : ContinuousOn w (Set.Icc τ (τ + T)) := hw.1.mono fun _ hs ↦ hτ0.trans hs.1
  have hwy : yNorm τ T w ≤ C * ‖w τ‖ := hw_sh t₀ T ht₀ hT ψ a w ha ha_bd hw τ hτ
  have hay : yNorm τ T a ≤ η := ha_bd τ hτ
  rw [linearizedBBMDeriv_def]
  calc yNorm τ T (fun t ↦ bbmLinearOp β γ ℓ (w t) - bbmBilin hℓ (a t) (w t))
      ≤ yNorm τ T (fun t ↦ bbmLinearOp β γ ℓ (w t)) +
        yNorm τ T (fun t ↦ bbmBilin hℓ (a t) (w t)) :=
        yNorm_sub_le ((bbmLinearOp β γ ℓ).continuous.comp_continuousOn hw_sub)
          (continuousOn_bbmBilin hℓ ha_sub hw_sub)
    _ ≤ (|β| + |γ| + 1) * yNorm τ T w + 2 * K₂ * yNorm τ T a * yNorm τ T w :=
        add_le_add (yNorm_bbmLinearOp_le hT hw_sub) (yNorm_bbmBilin_le hℓ τ T ha_sub hw_sub)
    _ ≤ M₀ * yNorm τ T w := by
        have h1 : 2 * K₂ * yNorm τ T a * yNorm τ T w ≤ 2 * K₂ * η * yNorm τ T w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hay (by positivity)) (yNorm_nonneg _ _ _)
        dsimp only [M₀]; linarith
    _ ≤ C' * ‖w τ‖ := by
        dsimp only [C']; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hwy hM₀_pos.le

/-- Discrete-step exponential decay helper: a continuous trajectory on $[0, \infty)$ with window
bound $\|w\|_{Y_{\tau,T}} \le K \|w(\tau)\|$ and grid contraction
$\|w((k+1)T)\| \le \mu \|w(kT)\|$ ($0 < \mu < 1$) decays exponentially in both pointwise and
$Y_{\tau,T}$ norms. -/
theorem exp_decay_of_step_bound {E : Type*} [NormedAddCommGroup E] {T K μ : ℝ}
    (hT : 0 < T) (hK : 1 ≤ K) (hμ0 : 0 < μ) (hμ1 : μ < 1) {w : ℝ → E}
    (hw : ContinuousOn w (Set.Ici 0))
    (hy : ∀ τ : ℝ, 0 ≤ τ → yNorm τ T w ≤ K * ‖w τ‖)
    (hstep : ∀ k : ℕ, ‖w (((k + 1 : ℕ) : ℝ) * T)‖ ≤ μ * ‖w ((k : ℝ) * T)‖) :
    let ρ : ℝ := -Real.log μ / T
    let C : ℝ := K ^ 2 / μ
    0 < ρ ∧ 0 < C ∧
      (∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ C * Real.exp (-ρ * t) * ‖w 0‖) ∧
      (∀ τ : ℝ, 0 ≤ τ → yNorm τ T w ≤ C * Real.exp (-ρ * τ) * ‖w 0‖) := by
  intro ρ C
  have hlog_neg : Real.log μ < 0 := Real.log_neg hμ0 hμ1
  have hρ_pos : 0 < ρ := div_pos (by linarith) hT
  have hC_pos : 0 < C := div_pos (by positivity) hμ0
  have hgrid : ∀ k : ℕ, ‖w ((k : ℝ) * T)‖ ≤ μ ^ k * ‖w 0‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖w (((k + 1 : ℕ) : ℝ) * T)‖ ≤ μ * ‖w ((k : ℝ) * T)‖ := hstep k
        _ ≤ μ * (μ ^ k * ‖w 0‖) := mul_le_mul_of_nonneg_left ih hμ0.le
        _ = μ ^ (k + 1) * ‖w 0‖ := by rw [pow_succ']; ring
  have hpt : ∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ (K / μ) * Real.exp (-ρ * t) * ‖w 0‖ := fun t ht ↦ by
    set k : ℕ := Nat.floor (t / T)
    have hkT : 0 ≤ (k : ℝ) * T := by positivity
    have hkt_lo : (k : ℝ) * T ≤ t :=
      (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht hT.le))
    have hkt_hi : t ≤ (k : ℝ) * T + T := by
      have hlt : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      have hmul := (div_lt_iff₀ hT).1 hlt
      linarith
    have hmem : t ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := ⟨hkt_lo, hkt_hi⟩
    have hw_t : ‖w t‖ ≤ K * μ ^ k * ‖w 0‖ := by
      calc ‖w t‖ ≤ yNorm ((k : ℝ) * T) T w :=
            norm_le_yNorm (hw.mono fun _ hs ↦ hkT.trans hs.1) hmem
        _ ≤ K * ‖w ((k : ℝ) * T)‖ := hy ((k : ℝ) * T) hkT
        _ ≤ K * (μ ^ k * ‖w 0‖) := mul_le_mul_of_nonneg_left (hgrid k) (by linarith)
        _ = K * μ ^ k * ‖w 0‖ := by ring
    have hpow_eq : μ ^ k = Real.exp (-ρ * ((k : ℝ) * T)) := by
      have hexp : -ρ * ((k : ℝ) * T) = (k : ℝ) * Real.log μ := by
        dsimp only [ρ]; field_simp [hT.ne']
      rw [hexp, mul_comm (k : ℝ), Real.exp_mul, Real.exp_log hμ0, Real.rpow_natCast]
    have hrem : Real.exp (ρ * (t - (k : ℝ) * T)) ≤ 1 / μ := by
      have h1 : ρ * (t - (k : ℝ) * T) ≤ ρ * T :=
        mul_le_mul_of_nonneg_left (by linarith) hρ_pos.le
      calc Real.exp (ρ * (t - (k : ℝ) * T)) ≤ Real.exp (ρ * T) := Real.exp_le_exp.2 h1
        _ = Real.exp (-Real.log μ) := by dsimp only [ρ]; congr 1; field_simp [hT.ne']
        _ = 1 / μ := by rw [Real.exp_neg, Real.exp_log hμ0, one_div]
    have hμk_le : μ ^ k ≤ (1 / μ) * Real.exp (-ρ * t) := by
      rw [hpow_eq, show -ρ * ((k : ℝ) * T) = ρ * (t - (k : ℝ) * T) + (-ρ * t) by ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right hrem (Real.exp_pos _).le
    calc ‖w t‖ ≤ K * μ ^ k * ‖w 0‖ := hw_t
      _ ≤ K * ((1 / μ) * Real.exp (-ρ * t)) * ‖w 0‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμk_le (by linarith))
            (norm_nonneg _)
      _ = (K / μ) * Real.exp (-ρ * t) * ‖w 0‖ := by ring
  refine ⟨hρ_pos, hC_pos, fun t ht ↦ (hpt t ht).trans ?_, fun τ hτ ↦ ?_⟩
  · have hK_le : K / μ ≤ C := by
      dsimp only [C]
      exact div_le_div_of_nonneg_right (by nlinarith) hμ0.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le) (norm_nonneg _)
  · calc yNorm τ T w ≤ K * ‖w τ‖ := hy τ hτ
      _ ≤ K * ((K / μ) * Real.exp (-ρ * τ) * ‖w 0‖) :=
          mul_le_mul_of_nonneg_left (hpt τ hτ) (by linarith)
      _ = C * Real.exp (-ρ * τ) * ‖w 0‖ := by dsimp only [C]; ring

/-- Exponential decay of global linearized damped BBM mild solutions for all $\ell \ge 0$ under
uniform smallness of $a$ in $Y^\ell_{t,T}$. -/
theorem linearizedBBM_exp_decay {β γ ℓ T : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ η > 0, ∃ C > 0, ∃ ρ > 0, ∀ (ψ : HPerZero ℓ) (a w : ℝ → HPerZero ℓ),
      ContinuousOn a (Set.Ici 0) → (∀ t : ℝ, 0 ≤ t → yNorm t T a ≤ η) →
      IsLinearizedBBMMildSol hℓ β γ ψ a w →
        (∀ t : ℝ, 0 ≤ t → ‖w t‖ ≤ C * Real.exp (-ρ * t) * ‖ψ‖) ∧
        (∀ τ : ℝ, 0 ≤ τ → yNorm τ T w ≤ C * Real.exp (-ρ * τ) * ‖ψ‖) := by
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_gt : 1 < C_S := bbmSemigroupConst_gt_one hγ
  set C_B : ℝ := bbmDuhamelNonlinConst 2 le_rfl (kimKwakExp_two_le hℓ) β γ
  have hCB_pos : 0 < C_B := bbmDuhamelNonlinConst_pos 2 le_rfl (kimKwakExp_two_le hℓ) hγ
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set eT : ℝ := Real.exp (-bbmDecayRate β γ * T)
  have heT_pos : 0 < eT := Real.exp_pos _
  have heT_lt1 : eT < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set μ : ℝ := (1 + eT) / 2
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  set η : ℝ := min (1 / (2 * C_B)) ((1 - eT) / (4 * C_S * C_B))
  have hη_pos : 0 < η := by
    dsimp only [η]; exact lt_min (by positivity) (div_pos (by linarith) (by positivity))
  set ρ : ℝ := -Real.log μ / T
  have hρ_pos : 0 < ρ := div_pos (by linarith [Real.log_neg hμ0 hμ1]) hT
  set C : ℝ := (2 * C_S) ^ 2 / μ
  refine ⟨η, hη_pos, C, div_pos (by positivity) hμ0, ρ, hρ_pos, fun ψ a w ha ha_bd hw ↦ ?_⟩
  have hy : ∀ τ : ℝ, 0 ≤ τ → yNorm τ T w ≤ (2 * C_S) * ‖w τ‖ := fun τ hτ ↦
    yNorm_linearized_le_of_small hℓ hγ hT.le (ha.mono fun _ hs ↦ hτ.trans hs.1)
      (hw.toOn (τ := τ) (T := T) ha hτ) ((ha_bd τ hτ).trans (min_le_left _ _))
  have hstep : ∀ k : ℕ, ‖w (((k + 1 : ℕ) : ℝ) * T)‖ ≤ μ * ‖w ((k : ℝ) * T)‖ := fun k ↦ by
    have hkT : 0 ≤ (k : ℝ) * T := by positivity
    have hgrid : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
    have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := by
      rw [hgrid]; exact ⟨by linarith, le_rfl⟩
    have hon := hw.toOn (τ := (k : ℝ) * T) (T := T) ha hkT
    have ha_k : ContinuousOn a (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
      ha.mono fun _ hs ↦ hkT.trans hs.1
    have hcont_d := duhamelInt_continuousOn (β := β) (γ := γ) hT.le
      (continuousOn_bbmBilin hℓ ha_k hon.1)
    rw [hon.2 _ hmem, show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by linarith]
    have h1 := norm_bbmSemigroupOp_apply_le β γ ℓ hT.le (w ((k : ℝ) * T))
    have h2 : ‖duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ bbmBilin hℓ (a s) (w s))
        (((k + 1 : ℕ) : ℝ) * T)‖ ≤ C_B * η * ((2 * C_S) * ‖w ((k : ℝ) * T)‖) := by
      have hd1 := norm_le_yNorm hcont_d hmem
      have hd2 := yNorm_duhamelInt_le (β := β) (γ := γ) hγ hT.le
        (continuousOn_bbmBilin hℓ ha_k hon.1)
      have hd3 := (l2NormIcc_le_yNorm _ _ _).trans (yNorm_bbmBilin_le hℓ ((k : ℝ) * T) T ha_k hon.1)
      have hd4 : yNorm ((k : ℝ) * T) T (duhamelInt β γ ℓ ((k : ℝ) * T)
          (fun s ↦ bbmBilin hℓ (a s) (w s))) ≤
          C_B * yNorm ((k : ℝ) * T) T a * yNorm ((k : ℝ) * T) T w :=
        (hd2.trans (mul_le_mul_of_nonneg_left hd3 (by positivity))).trans_eq
          (by dsimp only [C_B]; ring)
      exact (hd1.trans hd4).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_left (ha_bd _ hkT) hCB_pos.le) (hy _ hkT)
          (yNorm_nonneg _ _ _) (by positivity)
    have hcoef : C_B * η * (2 * C_S) ≤ (1 - eT) / 2 := by
      have hη2 := min_le_right (1 / (2 * C_B)) ((1 - eT) / (4 * C_S * C_B))
      calc C_B * η * (2 * C_S) ≤ C_B * ((1 - eT) / (4 * C_S * C_B)) * (2 * C_S) := by gcongr
        _ = (1 - eT) / 2 := by field_simp [hCB_pos.ne', (show 0 < C_S by linarith).ne']; ring
    calc ‖bbmSemigroupOp β γ ℓ T (w ((k : ℝ) * T)) -
            duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ bbmBilin hℓ (a s) (w s))
              (((k + 1 : ℕ) : ℝ) * T)‖
        ≤ ‖bbmSemigroupOp β γ ℓ T (w ((k : ℝ) * T))‖ +
          ‖duhamelInt β γ ℓ ((k : ℝ) * T) (fun s ↦ bbmBilin hℓ (a s) (w s))
            (((k + 1 : ℕ) : ℝ) * T)‖ := norm_sub_le _ _
      _ ≤ eT * ‖w ((k : ℝ) * T)‖ + (C_B * η * (2 * C_S)) * ‖w ((k : ℝ) * T)‖ := by
          dsimp only [eT]; linarith
      _ ≤ (eT + (1 - eT) / 2) * ‖w ((k : ℝ) * T)‖ := by
          nlinarith [norm_nonneg (w ((k : ℝ) * T))]
      _ = μ * ‖w ((k : ℝ) * T)‖ := by dsimp only [μ]; ring
  obtain ⟨_, _, hpt, hy_dec⟩ := exp_decay_of_step_bound hT (by linarith : 1 ≤ 2 * C_S) hμ0 hμ1
    hw.1 hy hstep
  simpa only [hw.at_zero] using And.intro hpt hy_dec

/-- Exponential decay for the difference of any two small global generalized damped BBM mild
solutions sharing the same forcing $f$, for all $p \ge 2$ and $\ell \ge (p - 2)/(2p)$. -/
theorem genBBM_diff_exp_decay (p : ℕ) (hp : 2 ≤ p) {β γ ℓ T : ℝ}
    (hℓ : ((p : ℝ) - 2) / (2 * (p : ℝ)) ≤ ℓ)
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hT : 0 < T) :
    ∃ η > 0, ∃ C > 0, ∃ ρ > 0, ∀ (ϕ₁ ϕ₂ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2))
      (u₁ u₂ : ℝ → HPerZero ℓ), ContinuousOn f (Set.Ici 0) →
      IsGenBBMMildSol p hp hℓ β γ ϕ₁ f u₁ → IsGenBBMMildSol p hp hℓ β γ ϕ₂ f u₂ →
      (∀ t : ℝ, 0 ≤ t → yNorm t T u₁ ≤ η ∧ yNorm t T u₂ ≤ η) →
        (∀ t : ℝ, 0 ≤ t → ‖u₁ t - u₂ t‖ ≤ C * Real.exp (-ρ * t) * ‖u₁ 0 - u₂ 0‖) ∧
        (∀ τ : ℝ, 0 ≤ τ →
          yNorm τ T (fun t ↦ u₁ t - u₂ t) ≤ C * Real.exp (-ρ * τ) * ‖u₁ 0 - u₂ 0‖) := by
  set C_S : ℝ := bbmSemigroupConst β γ
  have hCS_gt : 1 < C_S := bbmSemigroupConst_gt_one hγ
  set C_N : ℝ := bbmDuhamelNonlinConst p hp hℓ β γ
  have hCN_pos : 0 < C_N := bbmDuhamelNonlinConst_pos p hp hℓ hγ
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  set eT : ℝ := Real.exp (-bbmDecayRate β γ * T)
  have heT_pos : 0 < eT := Real.exp_pos _
  have heT_lt1 : eT < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set μ : ℝ := (1 + eT) / 2
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  set η : ℝ := min 1 (min (1 / (2 * C_N)) ((1 - eT) / (4 * C_S * C_N)))
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact lt_min zero_lt_one (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_pow : η ^ (p - 1) ≤ η := by
    have hpow := pow_le_pow_of_le_one hη_pos.le hη_le1 (by omega : 1 ≤ p - 1)
    simpa only [pow_one] using hpow
  set ρ : ℝ := -Real.log μ / T
  have hρ_pos : 0 < ρ := div_pos (by linarith [Real.log_neg hμ0 hμ1]) hT
  set C : ℝ := (2 * C_S) ^ 2 / μ
  refine ⟨η, hη_pos, C, div_pos (by positivity) hμ0, ρ, hρ_pos,
    fun ϕ₁ ϕ₂ f u₁ u₂ hf hu₁ hu₂ hsmall ↦ ?_⟩
  have hu₁_c : ContinuousOn u₁ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₁).1
  have hu₂_c : ContinuousOn u₂ (Set.Ici 0) := ((isGenBBMMildSol_iff ..).1 hu₂).1
  let w : ℝ → HPerZero ℓ := fun t ↦ u₁ t - u₂ t
  have hw_c : ContinuousOn w (Set.Ici 0) := hu₁_c.sub hu₂_c
  have hdu_bd : ∀ τ : ℝ, 0 ≤ τ →
      yNorm τ T (duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s))) ≤
        C_N * η * yNorm τ T w := fun τ hτ ↦ by
    have hu₁_sub : ContinuousOn u₁ (Set.Icc τ (τ + T)) := hu₁_c.mono fun _ hs ↦ hτ.trans hs.1
    have hu₂_sub : ContinuousOn u₂ (Set.Icc τ (τ + T)) := hu₂_c.mono fun _ hs ↦ hτ.trans hs.1
    have hmax : max (yNorm τ T u₁) (yNorm τ T u₂) ≤ η :=
      max_le (hsmall τ hτ).1 (hsmall τ hτ).2
    have hmax_pow : max (yNorm τ T u₁) (yNorm τ T u₂) ^ (p - 1) ≤ η :=
      (pow_le_pow_left₀ (le_max_of_le_left (yNorm_nonneg _ _ _)) hmax (p - 1)).trans hη_pow
    have h1 := yNorm_duhamelInt_bbmNonlin_sub_le hp hℓ hγ hT.le hu₁_sub hu₂_sub
    have hcongr : yNorm τ T (duhamelInt β γ ℓ τ
        (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s))) =
        yNorm τ T (fun t ↦ duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₁ s)) t -
          duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₂ s)) t) :=
      yNorm_congr fun t ht ↦ duhamelInt_sub ht.1
        (continuousOn_bbmNonlin p hp hℓ (hu₁_sub.mono (Set.Icc_subset_Icc_right ht.2)))
        (continuousOn_bbmNonlin p hp hℓ (hu₂_sub.mono (Set.Icc_subset_Icc_right ht.2)))
    rw [hcongr]
    exact h1.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax_pow hCN_pos.le) (yNorm_nonneg _ _ _)
  have hy : ∀ τ : ℝ, 0 ≤ τ → yNorm τ T w ≤ (2 * C_S) * ‖w τ‖ := fun τ hτ ↦ by
    have hu₁_sub : ContinuousOn u₁ (Set.Icc τ (τ + T)) := hu₁_c.mono fun _ hs ↦ hτ.trans hs.1
    have hu₂_sub : ContinuousOn u₂ (Set.Icc τ (τ + T)) := hu₂_c.mono fun _ hs ↦ hτ.trans hs.1
    have hcont_d := duhamelInt_continuousOn (β := β) (γ := γ) hT.le
      ((continuousOn_bbmNonlin p hp hℓ hu₁_sub).sub (continuousOn_bbmNonlin p hp hℓ hu₂_sub))
    have hCNη : C_N * η ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        hCN_pos.le).trans_eq (by field_simp [hCN_pos.ne'])
    have hw_eq : ∀ t ∈ Set.Icc τ (τ + T), w t = bbmSemigroupOp β γ ℓ (t - τ) (w τ) -
        duhamelInt β γ ℓ τ (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s)) t :=
      fun t ht ↦ genBBM_sub_eq hf hu₁ hu₂ hτ ht.1
    have hle : yNorm τ T w ≤ C_S * ‖w τ‖ + (1 / 2) * yNorm τ T w := by
      calc yNorm τ T w
          = yNorm τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) (w τ) -
              duhamelInt β γ ℓ τ
                (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s)) t) :=
            yNorm_congr hw_eq
        _ ≤ yNorm τ T (fun t ↦ bbmSemigroupOp β γ ℓ (t - τ) (w τ)) +
            yNorm τ T (duhamelInt β γ ℓ τ
              (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s))) :=
            yNorm_sub_le (continuousOn_semigroup_sub (w τ)) hcont_d
        _ ≤ C_S * ‖w τ‖ + C_N * η * yNorm τ T w :=
            add_le_add (yNorm_semigroup_le hγ τ hT.le (w τ)) (hdu_bd τ hτ)
        _ ≤ C_S * ‖w τ‖ + (1 / 2) * yNorm τ T w :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hCNη (yNorm_nonneg _ _ _))
    linarith
  have hstep : ∀ k : ℕ, ‖w (((k + 1 : ℕ) : ℝ) * T)‖ ≤ μ * ‖w ((k : ℝ) * T)‖ := fun k ↦ by
    have hkT : 0 ≤ (k : ℝ) * T := by positivity
    have hgrid : (k : ℝ) * T + T = ((k + 1 : ℕ) : ℝ) * T := by push_cast; ring
    have hmem : ((k + 1 : ℕ) : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T) := by
      rw [hgrid]; exact ⟨by linarith, le_rfl⟩
    have hu₁_k : ContinuousOn u₁ (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
      hu₁_c.mono fun _ hs ↦ hkT.trans hs.1
    have hu₂_k : ContinuousOn u₂ (Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T)) :=
      hu₂_c.mono fun _ hs ↦ hkT.trans hs.1
    have hcont_d := duhamelInt_continuousOn (β := β) (γ := γ) hT.le
      ((continuousOn_bbmNonlin p hp hℓ hu₁_k).sub (continuousOn_bbmNonlin p hp hℓ hu₂_k))
    have hsub_eq := genBBM_sub_eq hf hu₁ hu₂ hkT (by linarith : (k : ℝ) * T ≤ ((k + 1 : ℕ) : ℝ) * T)
    rw [show ((k + 1 : ℕ) : ℝ) * T - (k : ℝ) * T = T by linarith] at hsub_eq
    have h1 := norm_bbmSemigroupOp_apply_le β γ ℓ hT.le (w ((k : ℝ) * T))
    have h2 : ‖duhamelInt β γ ℓ ((k : ℝ) * T)
        (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s))
        (((k + 1 : ℕ) : ℝ) * T)‖ ≤ C_N * η * ((2 * C_S) * ‖w ((k : ℝ) * T)‖) :=
      ((norm_le_yNorm hcont_d hmem).trans (hdu_bd ((k : ℝ) * T) hkT)).trans
        (mul_le_mul_of_nonneg_left (hy _ hkT) (by positivity))
    have hcoef : C_N * η * (2 * C_S) ≤ (1 - eT) / 2 := by
      have hη2 : η ≤ (1 - eT) / (4 * C_S * C_N) := (min_le_right _ _).trans (min_le_right _ _)
      calc C_N * η * (2 * C_S) ≤ C_N * ((1 - eT) / (4 * C_S * C_N)) * (2 * C_S) := by gcongr
        _ = (1 - eT) / 2 := by field_simp [hCN_pos.ne', (show 0 < C_S by linarith).ne']; ring
    have hw_k : ‖w (((k + 1 : ℕ) : ℝ) * T)‖ ≤
        ‖bbmSemigroupOp β γ ℓ T (w ((k : ℝ) * T))‖ +
        ‖duhamelInt β γ ℓ ((k : ℝ) * T)
          (fun s ↦ bbmNonlin p hp hℓ (u₁ s) - bbmNonlin p hp hℓ (u₂ s))
          (((k + 1 : ℕ) : ℝ) * T)‖ := by
      change ‖u₁ (((k + 1 : ℕ) : ℝ) * T) - u₂ (((k + 1 : ℕ) : ℝ) * T)‖ ≤ _
      rw [hsub_eq]; exact norm_sub_le _ _
    calc ‖w (((k + 1 : ℕ) : ℝ) * T)‖
        ≤ eT * ‖w ((k : ℝ) * T)‖ + (C_N * η * (2 * C_S)) * ‖w ((k : ℝ) * T)‖ := by
          dsimp only [eT]; linarith
      _ ≤ (eT + (1 - eT) / 2) * ‖w ((k : ℝ) * T)‖ := by
          nlinarith [norm_nonneg (w ((k : ℝ) * T))]
      _ = μ * ‖w ((k : ℝ) * T)‖ := by dsimp only [μ]; ring
  obtain ⟨_, _, hpt, hy_dec⟩ := exp_decay_of_step_bound hT (by linarith : 1 ≤ 2 * C_S) hμ0 hμ1
    hw_c hy hstep
  exact ⟨hpt, hy_dec⟩

end LinearizedEquationAndDecay

end Papers.arxiv_2607_23431
