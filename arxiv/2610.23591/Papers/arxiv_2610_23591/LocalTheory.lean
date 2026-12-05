module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.MildSolutions
public import Papers.arxiv_2610_23591.WeightedSpaces
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local Theory and Quantitative Second-Derivative Convexity for Navier–Stokes

Formalizes Section 4 of Niko Nikov and Leonardo Tolomeo, *"Gaussian
measures under the Navier–Stokes and heat flows are mutually singular"*, `arXiv:2610.23591`:
* Semi-linear local existence time `localXTime`, weighted Duhamel
  splitting `duhamelNSE_embed_split`, `prop_continuity_xNorm`, and
  `prop_localTheory_exist` (`\label{prop:local theory}` (i)).
* Exact first and second time derivatives `shellEnergyDeriv` and
  `shellEnergySecondDeriv` of $r_j(t) = \mathrm{e}^{\lambda t j}
  \|P_j u(t)\|_{\dot{H}^s}^2$ along mild solutions, together with `ContinuousOn` regularity.
* Young-inequality bounds, explicit local-theory
  constants (`lam₀_localTheory_def`, `δ₀_localTheory_def`, `η_localTheory_def`,
  `A_localTheory_def`), second-derivative nonlinearity bound, and
  `prop_localTheory_convexity` (`\label{lem:r'' bd}` / `\label{prop:local theory}` (ii)), under
  standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Weighted Duhamel Splitting, `prop:continuity`, and `prop:local theory` (i) -/

/-- Semi-linear local existence time $T_\ast(M, J) = c (1 + M)^{-2}
\mathrm{e}^{-(\lambda / 4 + \tau) t_0 J}$. -/
def localXTime (c lam t₀ : ℝ) (J : ℕ) (τ M : ℝ) : ℝ :=
  c * (1 + M) ^ (-2 : ℝ) * Real.exp (-(lam / 4 + τ) * t₀ * (J : ℝ))

theorem localXTime_def (c lam t₀ : ℝ) (J : ℕ) (τ M : ℝ) :
    localXTime c lam t₀ J τ M =
      c * (1 + M) ^ (-2 : ℝ) * Real.exp (-(lam / 4 + τ) * t₀ * (J : ℝ)) := by rfl

theorem localXTime_pos {c lam t₀ : ℝ} (hc : 0 < c) (J : ℕ) {τ M : ℝ} (hM : 0 ≤ M) :
    0 < localXTime c lam t₀ J τ M := by
  rw [localXTime_def]
  exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)

private theorem exp_half_sq' (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private def xNormEmb (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) :
    Hdot d s →L[ℝ] PiLp 2 (fun _ : Fin (J + 2) ↦ Hdot d s) :=
  let toF (f : Hdot d s) : PiLp 2 (fun _ : Fin (J + 2) ↦ Hdot d s) := WithLp.toLp 2 fun k ↦
    if (k : ℕ) < J + 1 then Real.exp (lam * t₀ * (k : ℝ) / 2) • projShell (k : ℕ) f
    else Real.exp (lam * t₀ * (J : ℝ) / 2) • projGt J f
  LinearMap.mkContinuous
    { toFun := toF
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by dsimp [toF]; split_ifs <;> rw [map_add, smul_add]
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ by
        dsimp [toF]; split_ifs <;> rw [map_smul, smul_comm] }
    (Real.sqrt (((J : ℝ) + 2) * Real.exp (|lam * t₀| * (J : ℝ)))) fun f ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
      have h_abs {m : ℕ} (hm : m ≤ J) :
          Real.exp (lam * t₀ * (m : ℝ)) ≤ Real.exp (|lam * t₀| * (J : ℝ)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (abs_nonneg _)))
      refine (Finset.sum_le_sum fun k _ ↦ ?_ : ∑ k : Fin (J + 2), ‖toF f k‖ ^ 2 ≤
          ∑ _k : Fin (J + 2), Real.exp (|lam * t₀| * (J : ℝ)) * ‖f‖ ^ 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
      dsimp [toF]; split_ifs with hk <;>
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, exp_half_sq']
      exacts [mul_le_mul (h_abs (Nat.lt_succ_iff.mp hk)) (pow_le_pow_left₀ (norm_nonneg _)
          (norm_projShell_le _ f) 2) (sq_nonneg _) (Real.exp_pos _).le,
        mul_le_mul (h_abs le_rfl) (pow_le_pow_left₀ (norm_nonneg _) (norm_projGt_le J f) 2)
          (sq_nonneg _) (Real.exp_pos _).le]

private theorem norm_xNormEmb (d : ℕ) (s lam t₀ : ℝ) (J : ℕ) (f : Hdot d s) :
    ‖xNormEmb d s lam t₀ J f‖ = xNorm d s lam t₀ J f := by
  refine (sq_eq_sq₀ (norm_nonneg _) (xNorm_nonneg _ _ _ _ _ _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, xNorm_sq_eq, Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last (J + 1) : Fin (J + 2)) : ℕ) < J + 1 := by simp
  simp only [xNormEmb, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, hlast, ↓reduceIte, Fin.val_castSucc, Fin.is_lt, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, exp_half_sq']
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Real.exp (lam * t₀ * (j : ℝ)) * ‖projShell j f‖ ^ 2)]

/-- Bochner interval integral inequality in $X_J^s(\lambda, t_0)$ for continuous paths. -/
theorem xNorm_integral_le {d : ℕ} (s lam t₀ : ℝ) (J : ℕ) {f : ℝ → Hdot d s} {t : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Set.Icc 0 t)) :
    xNorm d s lam t₀ J (∫ r in (0 : ℝ)..t, f r) ≤ ∫ r in (0 : ℝ)..t, xNorm d s lam t₀ J (f r) := by
  rw [← norm_xNormEmb,
    ← (xNormEmb d s lam t₀ J).intervalIntegral_comp_comm (hf.intervalIntegrable_of_Icc ht)]
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq
    (intervalIntegral.integral_congr fun _ _ ↦ norm_xNormEmb d s lam t₀ J _)

private def outerHdotCLM {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Hdot d s →L[ℝ] Hdot d s →L[ℝ] HdotMat d s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (outerHdot hs) (outerHdot_add_left hs) (outerHdot_smul_left hs)
      (outerHdot_add_right hs) (outerHdot_smul_right hs))
    (Classical.choose (norm_outerHdot_le hs)) (Classical.choose_spec (norm_outerHdot_le hs)).2

private theorem continuousOn_outerHdot {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {f g : ℝ → Hdot d s} {S : Set ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun r ↦ outerHdot hs (f r) (g r)) S :=
  (outerHdotCLM hs).continuous.comp_continuousOn hf |>.clm_apply hg

private theorem embed_embed' {d : ℕ} {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : Hdot d s₃) : Hdot.embed h₁ (Hdot.embed h₂ u) = Hdot.embed (h₁.trans h₂) u :=
  Hdot.ext_fourierCoeff fun _ ↦ by simp

/-- Weighted Duhamel decomposition `u_s(t) - S(t) u_s(0) = I(t) + II(t)` splitting the
nonlinearity into low-frequency advection and high-frequency matrix divergence
(`\eqref{eqn:Duhamel}`). -/
theorem duhamelNSE_embed_split {d : ℕ} {s σ : ℝ} (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
    (hσ : (d : ℝ) / 2 + 6 < σ) {T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolution d σ hσ T u)
    (J : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let u_s : ℝ → Hdot d s := fun r ↦ Hdot.embed (by linarith : s ≤ σ) (u r)
    u_s t - heatSemigroup t (u_s 0) =
      (∫ r in (0 : ℝ)..t,
        heatSemigroup (t - r) (nseB hs (u_s r) (projLeTo s (s + 1) J (u_s r)))) +
      (-lerayProj (duhamelMatDiv s (fun r ↦ outerHdot hs (u_s r) (projGt J (u_s r))) t)) := by
  rw [isMildSolution_iff] at hu; intro u_s
  let u₁ : ℝ → Hdot d (s + 1) := fun r ↦ Hdot.embed hsσ (u r)
  let G : ℝ → HdotMat d (s + 1) := fun r ↦
    outerHdot (by linarith : (d : ℝ) / 2 < s + 1) (u₁ r) (projGt J (u₁ r))
  have hcu {r' : ℝ} (hr' : r' ≤ σ) : ContinuousOn (fun r ↦ Hdot.embed hr' (u r)) (Set.Icc 0 t) :=
    (Hdot.embed hr').continuous.comp_continuousOn
      (hu.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
  let f₁ (r : ℝ) := heatSemigroup (t - r) (nseB hs (u_s r) (projLeTo s (s + 1) J (u_s r)))
  let f₂ (r : ℝ) := heatSemigroup (t - r) (matDivHdot (G r))
  have hf₁_c : ContinuousOn f₁ (Set.Icc 0 t) := by
    simp only [f₁, ← nseBCLM_apply hs]
    exact continuous_heatSemigroup_pair.comp_continuousOn ((continuousOn_const.sub
      continuousOn_id).prodMk (((nseBCLM hs).continuous.comp_continuousOn (hcu _)).clm_apply
      ((projLeTo s (s + 1) J).continuous.comp_continuousOn (hcu _))))
  have hf₂_c : ContinuousOn f₂ (Set.Icc 0 t) :=
    continuous_heatSemigroup_pair.comp_continuousOn ((continuousOn_const.sub continuousOn_id).prodMk
      (matDivHdot.continuous.comp_continuousOn (continuousOn_outerHdot (by linarith) (hcu hsσ)
        ((projGt J).continuous.comp_continuousOn (hcu hsσ)))))
  have hG_emb : (fun r ↦ outerHdot hs (u_s r) (projGt J (u_s r))) =
      fun r ↦ HdotMat.embed (by linarith : s ≤ s + 1) (G r) := funext fun r ↦ by
    rw [embed_outerHdot (by linarith : s ≤ s + 1) hs, projGt_embed,
      show Hdot.embed (by linarith : s ≤ s + 1) (u₁ r) = u_s r from embed_embed' _ _ _]
  have hsum : (∫ r in (0 : ℝ)..t, f₁ r) + (-lerayProj (duhamelMatDiv s
      (fun r ↦ outerHdot hs (u_s r) (projGt J (u_s r))) t)) =
      ∫ r in (0 : ℝ)..t, (f₁ r + -lerayProj (f₂ r)) := by
    rw [hG_emb, duhamelMatDiv_eq_integral_embed s ht.1]
    change (∫ r in (0 : ℝ)..t, f₁ r) + -lerayProj (∫ r in (0 : ℝ)..t, f₂ r) = _
    rw [← lerayProj.intervalIntegral_comp_comm (hf₂_c.intervalIntegrable_of_Icc ht.1),
      ← intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_add (hf₁_c.intervalIntegrable_of_Icc ht.1)
      ((lerayProj.continuous.comp_continuousOn hf₂_c).neg.intervalIntegrable_of_Icc ht.1)).symm
  have hduh : u_s t - heatSemigroup t (u_s 0) = ∫ r in (0 : ℝ)..t,
      Hdot.embed (by linarith : s ≤ σ) (duhamelNSEIntegrand (by linarith) u t r) := by
    have h1 : u_s t = heatSemigroup t (u_s 0) +
        Hdot.embed (by linarith : s ≤ σ) (duhamelNSE (by linarith) u 0 t) := by
      dsimp only [u_s]; rw [hu.duhamel ht, sub_zero, map_add, heatSemigroup_embed]
    rw [sub_eq_of_eq_add' h1, duhamelNSE_def, ← (Hdot.embed _).integral_comp_comm
      (integrableOn_duhamelNSEIntegrand _ hu.continuousOn ht),
      ← intervalIntegral.integral_of_le ht.1]
  rw [hduh, hsum]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ t} = 0)] with r hr_ne hr_mem
  rw [Set.uIoc_of_le ht.1] at hr_mem; have hrt : r < t := lt_of_le_of_ne hr_mem.2 hr_ne
  have hdiv : IsDivFree (u₁ r) :=
    (isDivFree_embed_iff hsσ).mpr (hu.isDivFree ⟨hr_mem.1.le, hr_mem.2.trans ht.2⟩)
  have hII_pt : -lerayProj (f₂ r) = heatSemigroup (t - r) (nseB hs (u_s r) (projGt J (u₁ r))) := by
    rw [show f₂ r = heatSemigroup (t - r) (matDivHdot (G r)) from rfl, lerayProj_heatSemigroup,
      ← map_neg, ← nseB_embed_eq_neg_lerayProj_matDivHdot_outerHdot hs hdiv, embed_embed']
  rw [duhamelNSEIntegrand_of_lt _ u hrt, embed_heatSemigroupTo,
    show heatSemigroupTo (σ - 1) s (sub_pos.mpr hrt) (nseBOn (by linarith) (u r)) =
      heatSemigroup (t - r) (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u r)))
      from Hdot.ext_fourierCoeff fun _ ↦ by simp [hrt.le],
    embed_nseBOn (by linarith : s ≤ σ - 1) hs (by linarith), hII_pt]
  dsimp only [f₁]; rw [show projLeTo s (s + 1) J (u_s r) = projLe J (u₁ r) from
    by ext n; simp [u_s, u₁], ← map_add, ← nseB_add_right, projLe_add_projGt]

/-- Local continuity and Duhamel error estimate in $X_J^s(\lambda, t_0)$. -/
theorem prop_continuity_xNorm {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {t₁ t₂ τ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hτ : 0 < τ) :
    ∃ c > 0, ∃ C_err > 0, ∀ {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) (_hsσ : s ≤ σ - 6)
      {lam t₀ T : ℝ}, lam ∈ Set.Icc 0 2 → t₀ ∈ Set.Icc t₁ t₂ → ∀ {J : ℕ}, 1 ≤ J →
      ∀ {u : ℝ → Hdot d σ}, IsMildSolution d σ hσ T u →
        let u₀ := Hdot.embed (by linarith : s ≤ σ) (u 0)
        let M := xNorm d s lam t₀ J u₀
        ∀ t ∈ Set.Icc 0 (min (localXTime c lam t₀ J τ M) T),
          xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤ 2 * M ∧
            xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ σ) (u t) -
              heatSemigroup t u₀) ≤ C_err * M ^ 2 := by
  obtain ⟨C₁, hC₁, hlow⟩ := xNorm_nseB_projLeTo_le hs hτ ht₁ ht₁₂
  obtain ⟨C₂, hC₂, hhigh⟩ := xMatNorm_outerHdot_projGt_le hs
  set C_τ : ℝ := max C₁ C₂; have hCτ : 0 < C_τ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  set c : ℝ := min (1 / (64 * C_τ ^ 2)) (1 / (16 * C_τ))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc_bd : 4 * C_τ * (c + Real.sqrt c) ≤ 3 / 4 := by
    have h1 : 4 * C_τ * c ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)).trans_eq (by field_simp [hCτ.ne']; norm_num)
    have h2 : 4 * C_τ * Real.sqrt c ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
      ⟨by positivity, (min_le_left _ _).trans_eq (by ring)⟩ : Real.sqrt c ≤ 1 / (8 * C_τ))
      (by positivity)).trans_eq (by field_simp [hCτ.ne']; norm_num)
    linarith only [h1, h2]
  refine ⟨c, hc, 3 / 4, by norm_num, fun {σ} hσ hsσ {lam t₀ T} hlam ht₀ {J} hJ {u} hu ↦ ?_⟩
  rw [isMildSolution_iff] at hu; intro u₀ M t_in ht_in
  let u_s : ℝ → Hdot d s := fun r ↦ Hdot.embed (by linarith : s ≤ σ) (u r)
  have hM : 0 ≤ M := xNorm_nonneg _ _ _ _ _ _; have ht₀0 : 0 ≤ t₀ := ht₁.le.trans ht₀.1
  have hsplit_bd : ∀ t' ∈ Set.Icc 0 T, ∀ M_sup : ℝ, 0 ≤ M_sup →
      (∀ r ∈ Set.Icc 0 t', xNorm d s lam t₀ J (u_s r) ≤ M_sup) →
      xNorm d s lam t₀ J (u_s t' - heatSemigroup t' u₀) ≤
        C_τ * (Real.exp ((lam / 4 + τ) * t₀ * (J : ℝ)) * t' + Real.sqrt t') * M_sup ^ 2 := by
    intro t' ht' M_sup hMsup hsup
    have hsp := duhamelNSE_embed_split hs (by linarith : s + 1 ≤ σ) hσ
      (isMildSolution_iff.mpr hu) J ht'
    change u_s t' - heatSemigroup t' u₀ = _ at hsp; rw [hsp]
    have hu_s_c := (Hdot.embed (by linarith : s ≤ σ)).continuous.comp_continuousOn
      (hu.continuousOn.mono (Set.Icc_subset_Icc_right ht'.2))
    let gI (r : ℝ) := heatSemigroup (t' - r) (nseB hs (u_s r) (projLeTo s (s + 1) J (u_s r)))
    have hgI_c : ContinuousOn gI (Set.Icc 0 t') := by
      simp only [gI, ← nseBCLM_apply hs]
      exact continuous_heatSemigroup_pair.comp_continuousOn ((continuousOn_const.sub
        continuousOn_id).prodMk (((nseBCLM hs).continuous.comp_continuousOn hu_s_c).clm_apply
        ((projLeTo s (s + 1) J).continuous.comp_continuousOn hu_s_c)))
    let E := Real.exp ((lam / 4 + τ) * t₀ * (J : ℝ))
    have hI_pt : ∀ r ∈ Set.Icc 0 t', xNorm d s lam t₀ J (gI r) ≤ C₁ * E * M_sup ^ 2 := fun r hr ↦
      (xNorm_heatSemigroup_le _ _ _ _ _ _ _).trans ((hlow _ _ hlam ht₀ J hJ _ _).trans (by
        rw [mul_assoc (C₁ * E), sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hsup r hr) ((xNorm_projLe_le _ _ _ _ _ _).trans
          (hsup r hr)) (xNorm_nonneg _ _ _ _ _ _) hMsup) (mul_nonneg hC₁.le (Real.exp_pos _).le)))
    have hI_bd : xNorm d s lam t₀ J (∫ r in (0 : ℝ)..t', gI r) ≤ C_τ * (E * t') * M_sup ^ 2 := by
      refine (xNorm_integral_le s lam t₀ J ht'.1 hgI_c).trans ((intervalIntegral.integral_mono_on
        ht'.1 (((continuous_xNorm d s lam t₀ J).comp_continuousOn hgI_c).intervalIntegrable_of_Icc
          ht'.1) intervalIntegrable_const hI_pt).trans ?_)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (Real.exp_pos _).le ht'.1)) (sq_nonneg _)).trans_eq' (by ring)
    let gII (r : ℝ) := outerHdot hs (u_s r) (projGt J (u_s r))
    have hgII_c := continuousOn_outerHdot hs hu_s_c ((projGt J).continuous.comp_continuousOn hu_s_c)
    have hII_bd : xNorm d s lam t₀ J (-lerayProj (duhamelMatDiv s gII t')) ≤
        C_τ * Real.sqrt t' * M_sup ^ 2 := by
      rw [xNorm_neg]; refine (xNorm_lerayProj_duhamelMatDiv_le s lam t₀ J ht'.1 hgII_c).trans ?_
      have hII_pt : ∀ r ∈ Set.Icc 0 t', xMatNorm d s lam t₀ J (gII r) ^ 2 ≤ (C₂ * M_sup ^ 2) ^ 2 :=
        fun r hr ↦ pow_le_pow_left₀ (xMatNorm_nonneg _ _ _ _ _ _)
          ((hhigh lam t₀ hlam.1 ht₀0 J (u_s r) (u_s r)).trans (by
            rw [mul_assoc C₂, sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul (hsup r hr)
              ((xNorm_projGt_le _ _ _ _ _ _).trans (hsup r hr)) (xNorm_nonneg _ _ _ _ _ _)
              hMsup) hC₂.le)) 2
      have h_int := intervalIntegral.integral_mono_on (μ := volume) ht'.1
        ((((continuous_xMatNorm d s lam t₀ J).pow 2).comp_continuousOn
          hgII_c).intervalIntegrable_of_Icc ht'.1) intervalIntegrable_const hII_pt
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_int
      refine (Real.sqrt_le_sqrt h_int).trans ?_
      rw [Real.sqrt_mul ht'.1, Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.sqrt_nonneg _)) (sq_nonneg _)).trans_eq' (by ring)
    exact (xNorm_add_le _ _ _ _ _ _ _).trans ((add_le_add hI_bd hII_bd).trans_eq (by ring))
  rcases eq_or_lt_of_le hM with hM0 | hMpos
  · have hu0 : u 0 = 0 := Hdot.ext_fourierCoeff fun n ↦ by
      simpa [u₀] using congrArg (fun v : Hdot d s ↦ Hdot.fourierCoeff v n)
        ((xNorm_eq_zero_iff d s lam t₀ J u₀).mp hM0.symm)
    have hzero := isMildSolution_iff.mpr (isMildSolutionOn_of_duhamel hσ hu.le continuousOn_const
      isDivFree_zero fun r _ ↦ by simp [duhamelNSE_def, duhamelNSEIntegrand_def])
    simp [u₀, M, eqOn_of_isMildSolution (isMildSolution_iff.mpr hu) hzero hu0
      ⟨ht_in.1, ht_in.2.trans (min_le_right _ _)⟩, hu0, ← hM0]
  · set t_end := min (localXTime c lam t₀ J τ M) T
    let E := Real.exp ((lam / 4 + τ) * t₀ * (J : ℝ))
    have hE1 : 1 ≤ E := Real.one_le_exp
      (mul_nonneg (mul_nonneg (by linarith [hlam.1, hτ]) ht₀0) (Nat.cast_nonneg _))
    have hT_bd : ∀ r ∈ Set.Icc 0 t_end, E * r ≤ c / (1 + M) ^ 2 := fun r hr ↦ by
      have hr_le := hr.2.trans (min_le_left _ _)
      rw [localXTime_def, Real.rpow_neg (by linarith), Real.rpow_two,
        show -(lam / 4 + τ) * t₀ * (J : ℝ) = -((lam / 4 + τ) * t₀ * (J : ℝ)) by ring,
        Real.exp_neg] at hr_le
      exact (mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le).trans_eq
        (by field_simp [(Real.exp_pos _).ne'])
    have hboot : ∀ r ∈ Set.Icc 0 t_end, xNorm d s lam t₀ J (u_s r) ≤ 2 * M := by
      by_contra hcon; push Not at hcon; obtain ⟨r₀, hr₀, hr₀_gt⟩ := hcon
      let B : Set ℝ := {r ∈ Set.Icc 0 t_end | 2 * M ≤ xNorm d s lam t₀ J (u_s r)}
      have hu_sub := (Hdot.embed (by linarith : s ≤ σ)).continuous.comp_continuousOn
        (hu.continuousOn.mono
          (Set.Icc_subset_Icc_right (min_le_right (localXTime c lam t₀ J τ M) T)))
      have hB_closed : IsClosed B := ((continuous_xNorm d s lam t₀ J).comp_continuousOn
        hu_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      set t_star := sInf B
      have ht_mem : t_star ∈ B := hB_closed.csInf_mem ⟨r₀, hr₀, hr₀_gt.le⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
      have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ by
        have h0_mem : 0 ∈ B := h0 ▸ ht_mem; linarith [h0_mem.2]
      have hsub_le : ∀ r ∈ Set.Icc 0 t_star, xNorm d s lam t₀ J (u_s r) ≤ 2 * M := fun r hr ↦ by
        rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · by_contra hlt; push Not at hlt
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
            (((continuous_xNorm d s lam t₀ J).comp_continuousOn (hu_sub.mono
              (Set.Icc_subset_Icc_right ht_mem.1.2))).continuousWithinAt ⟨ht_pos.le, le_rfl⟩)
            _ (sub_pos.mpr hlt)
          let y := max 0 (t_star - δ / 2); have hy_lt : y < t_star := max_lt ht_pos (by linarith)
          have hy_dist : dist y t_star < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
            linarith [le_max_right 0 (t_star - δ / 2)]
          have hy_gt : 2 * M < xNorm d s lam t₀ J (u_s y) := by
            have := (abs_lt.mp (hball ⟨le_max_left _ _, hy_lt.le⟩ hy_dist)).1
            dsimp only [Function.comp_apply] at this; linarith
          exact notMem_of_lt_csInf hy_lt ⟨0, fun _ hy ↦ hy.1.1⟩
            ⟨⟨le_max_left _ _, hy_lt.le.trans ht_mem.1.2⟩, hy_gt.le⟩
        · exact by_contra fun hlt ↦ notMem_of_lt_csInf hr_lt ⟨0, fun _ hy ↦ hy.1.1⟩
            ⟨⟨hr.1, hr.2.trans ht_mem.1.2⟩, (not_le.mp hlt).le⟩
      have herr := hsplit_bd t_star ⟨ht_mem.1.1, ht_mem.1.2.trans (min_le_right _ _)⟩ (2 * M)
        (by positivity) hsub_le
      have hEt := hT_bd t_star ht_mem.1
      have hEM : E * t_star * M ≤ c := (mul_le_mul_of_nonneg_right hEt hM).trans (by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith))
          hc.le).trans_eq (mul_one _))
      have hsqM : Real.sqrt t_star * M ≤ Real.sqrt c := by
        have h1 : Real.sqrt t_star ≤ Real.sqrt c / (1 + M) :=
          (Real.sqrt_le_sqrt (le_mul_of_one_le_left ht_mem.1.1 hE1)).trans
            ((Real.sqrt_le_sqrt hEt).trans_eq
              (by rw [Real.sqrt_div hc.le, Real.sqrt_sq (by linarith)]))
        exact (mul_le_mul_of_nonneg_right h1 hM).trans (by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (Real.sqrt_nonneg _)).trans_eq (mul_one _))
      have herr_lt : xNorm d s lam t₀ J (u_s t_star - heatSemigroup t_star u₀) ≤ 3 / 4 * M :=
        (herr.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add hEM hsqM) (by positivity)) hM).trans (mul_le_mul_of_nonneg_right hc_bd hM))
      have htri : xNorm d s lam t₀ J (u_s t_star) ≤ xNorm d s lam t₀ J (heatSemigroup t_star u₀) +
          xNorm d s lam t₀ J (u_s t_star - heatSemigroup t_star u₀) := by
        simpa using xNorm_add_le d s lam t₀ J (heatSemigroup t_star u₀)
          (u_s t_star - heatSemigroup t_star u₀)
      linarith [xNorm_heatSemigroup_le d s lam t₀ J t_star u₀, ht_mem.2]
    refine ⟨hboot t_in ht_in, ?_⟩
    have herr := hsplit_bd t_in ⟨ht_in.1, ht_in.2.trans (min_le_right _ _)⟩ (2 * M)
      (by positivity) fun r hr ↦ hboot r ⟨hr.1, hr.2.trans ht_in.2⟩
    have hEt : E * t_in ≤ c := (hT_bd t_in ht_in).trans (div_le_self hc.le (by nlinarith))
    have hsqt := Real.sqrt_le_sqrt ((le_mul_of_one_le_left ht_in.1 hE1).trans hEt)
    exact (herr.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hEt hsqt) (by positivity)) (sq_nonneg M)).trans
      (mul_le_mul_of_nonneg_right hc_bd (sq_nonneg M)))

/-- Proposition 4.1 (i) (`\label{prop:local theory}`, `\eqref{eqn:T ast}`): local weighted
persistence and heat approximation on $[T_0, T_0 + \min\{T_\ast(\|u(T_0)\|_{X}, J), T - T_0\}]$. -/
theorem prop_localTheory_exist {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s) {t₁ t₂ τ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (hτ : 0 < τ) :
    ∃ c > 0, ∃ C_err > 0, ∀ {σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ) (_hsσ : s ≤ σ - 6)
      {lam t₀ T₀ T : ℝ}, lam ∈ Set.Icc 0 2 → t₀ ∈ Set.Icc t₁ t₂ → ∀ {J : ℕ}, 1 ≤ J →
      ∀ {u : ℝ → Hdot d σ}, IsMildSolutionOn d σ hσ T₀ T u →
        let u₀ := Hdot.embed (by linarith : s ≤ σ) (u T₀)
        let M := xNorm d s lam t₀ J u₀
        ∀ t ∈ Set.Icc T₀ (T₀ + min (localXTime c lam t₀ J τ M) (T - T₀)),
          xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ σ) (u t)) ≤ 2 * M ∧
            xNorm d s lam t₀ J (Hdot.embed (by linarith : s ≤ σ) (u t) -
              heatSemigroup (t - T₀) u₀) ≤ C_err * M ^ 2 := by
  obtain ⟨c, hc, C_err, hCerr, hcont⟩ := prop_continuity_xNorm hs ht₁ ht₁₂ hτ
  refine ⟨c, hc, C_err, hCerr, fun {σ} hσ hsσ {lam t₀ T₀ T} hlam ht₀ {J} hJ {u} hu ↦ ?_⟩
  intro u₀ M t_in ht
  have hτ_in : t_in - T₀ ∈ Set.Icc 0 (min (localXTime c lam t₀ J τ (xNorm d s lam t₀ J
      (Hdot.embed (by linarith : s ≤ σ) (u (T₀ + 0))))) (T - T₀)) := by
    simp only [add_zero]; exact ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  simpa [u₀, M, add_sub_cancel] using
    hcont hσ hsσ hlam ht₀ hJ (isMildSolution_shift_iff.mpr hu) (t_in - T₀) hτ_in

/-! ### 2. Exact First and Second Time Derivatives of Shell Energies (`eqn:rj'`, `eqn:rj''`) -/

/-- Exact first time derivative $\frac{\mathrm{d}}{\mathrm{d}t}
\bigl(\mathrm{e}^{\lambda t j} \|P_j u(t)\|_{\dot{H}^s}^2\bigr)$. -/
def shellEnergyDeriv (d : ℕ) (σ s lam : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (_hs : s ≤ σ - 6)
    (j : ℕ) (t : ℝ) (u : Hdot d σ) : ℝ :=
  let p := projShell j (Hdot.embed (by linarith : s ≤ σ) u)
  let p1 := projShell j (Hdot.embed (by linarith : s + 1 ≤ σ) u)
  let b := Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)
  Real.exp (lam * t * (j : ℝ)) * (lam * (j : ℝ) * ‖p‖ ^ 2 - 2 * ‖p1‖ ^ 2 + 2 * ⟪p, b⟫_ℝ)

theorem shellEnergyDeriv_def (d : ℕ) (σ s lam : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) (j : ℕ) (t : ℝ) (u : Hdot d σ) :
    shellEnergyDeriv d σ s lam hσ hs j t u =
      let p := projShell j (Hdot.embed (by linarith : s ≤ σ) u)
      let p1 := projShell j (Hdot.embed (by linarith : s + 1 ≤ σ) u)
      let b := Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)
      Real.exp (lam * t * (j : ℝ)) *
        (lam * (j : ℝ) * ‖p‖ ^ 2 - 2 * ‖p1‖ ^ 2 + 2 * ⟪p, b⟫_ℝ) := by rfl

/-- Exact second time derivative $\frac{\mathrm{d}^2}{\mathrm{d}t^2}
\bigl(\mathrm{e}^{\lambda t j} \|P_j u(t)\|_{\dot{H}^s}^2\bigr)$. -/
def shellEnergySecondDeriv (d : ℕ) (σ s lam : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ) (_hs : s ≤ σ - 6)
    (j : ℕ) (t : ℝ) (u : Hdot d σ) : ℝ :=
  let p := projShell j (Hdot.embed (by linarith : s ≤ σ) u)
  let q := projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u))
  let u' := torusLaplacianTo σ (σ - 2) (by linarith) u +
    Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) u)
  let ns := Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin (by linarith) u u')
  Real.exp (lam * t * (j : ℝ)) * ((lam - 2) ^ 2 * (j : ℝ) ^ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 +
    (4 * lam - 6) * (j : ℝ) * ⟪p, q⟫_ℝ + 2 * ⟪p, ns⟫_ℝ)

theorem shellEnergySecondDeriv_def (d : ℕ) (σ s lam : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) (j : ℕ) (t : ℝ) (u : Hdot d σ) :
    shellEnergySecondDeriv d σ s lam hσ hs j t u =
      let p := projShell j (Hdot.embed (by linarith : s ≤ σ) u)
      let q := projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u))
      let u' := torusLaplacianTo σ (σ - 2) (by linarith) u +
        Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) u)
      let ns := Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin (by linarith) u u')
      Real.exp (lam * t * (j : ℝ)) * ((lam - 2) ^ 2 * (j : ℝ) ^ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 +
        (4 * lam - 6) * (j : ℝ) * ⟪p, q⟫_ℝ + 2 * ⟪p, ns⟫_ℝ) := by rfl

private theorem norm_projShell_add_one_sq_eq {d : ℕ} {s σ : ℝ} (h : s + 1 ≤ σ) (j : ℕ)
    (u : Hdot d σ) :
    ‖projShell j (Hdot.embed h u)‖ ^ 2 =
      (j : ℝ) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 := by
  rw [norm_projShell_add_one_eq j (Hdot.embed h u), embed_embed', mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem inner_projShell_eq {d : ℕ} {s : ℝ} (j : ℕ) (v w : Hdot d s) :
    ⟪projShell j v, w⟫_ℝ = ⟪projShell j v, projShell j w⟫_ℝ := by
  conv_lhs => rw [← projShell_projShell_self j v, inner_projShell_left]

private theorem shellEnergyDeriv_eq {d : ℕ} {σ s lam : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) (j : ℕ) (t : ℝ) (u : Hdot d σ) :
    shellEnergyDeriv d σ s lam hσ hs j t u =
      Real.exp (lam * t * (j : ℝ)) * ((lam - 2) * (j : ℝ) *
        ‖projShell j (Hdot.embed (by linarith : s ≤ σ) u)‖ ^ 2 +
        2 * ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
          projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u))⟫_ℝ) := by
  rw [shellEnergyDeriv_def]; dsimp only
  rw [norm_projShell_add_one_sq_eq (by linarith : s + 1 ≤ σ) j u, inner_projShell_eq]; ring

private theorem hasDerivWithinAt_exp_lam (lam : ℝ) (j : ℕ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ ↦ Real.exp (lam * τ * (j : ℝ)))
      ((lam * (j : ℝ)) * Real.exp (lam * t * (j : ℝ))) S t := by
  simpa [mul_comm] using (((hasDerivWithinAt_id t S).const_mul lam).mul_const (j : ℝ)).exp

private theorem continuousOn_shellEnergyDeriv_helper {d : ℕ} {σ s : ℝ}
    (hσ : (d : ℝ) / 2 + 6 < σ) (hs : s ≤ σ - 6) {T₀ T : ℝ} {u : ℝ → Hdot d σ}
    (hu : IsMildSolutionOn d σ hσ T₀ T u) (j : ℕ) :
    ContinuousOn (fun τ ↦ projShell j (Hdot.embed (by linarith : s ≤ σ) (u τ))) (Set.Icc T₀ T) ∧
      ContinuousOn (fun τ ↦ projShell j (Hdot.embed (by linarith : s ≤ σ - 1)
        (nseBOn (by linarith) (u τ)))) (Set.Icc T₀ T) :=
  ⟨((projShell j).continuous.comp
    (Hdot.embed (by linarith : s ≤ σ)).continuous).comp_continuousOn hu.continuousOn,
   ((projShell j).continuous.comp ((Hdot.embed (by linarith : s ≤ σ - 1)).continuous.comp
    (continuous_nseBOn (by linarith)))).comp_continuousOn hu.continuousOn⟩

/-- First derivative formula `\eqref{eqn:rj'}` along a mild solution on $[T_0, T]$. -/
theorem hasDerivWithinAt_shellEnergy {d : ℕ} {σ s lam : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) {T₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ T₀ T u)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc T₀ T) :
    HasDerivWithinAt (fun τ ↦ Real.exp (lam * τ * (j : ℝ)) *
        ‖projShell j (Hdot.embed (by linarith : s ≤ σ) (u τ))‖ ^ 2)
      (shellEnergyDeriv d σ s lam hσ hs j t (u t)) (Set.Icc T₀ T) t := by
  have hp := hasDerivWithinAt_projShell_isMildSolutionOn hu (by linarith : s ≤ σ - 1) j ht
  refine ((hasDerivWithinAt_exp_lam lam j (Set.Icc T₀ T) t).mul hp.norm_sq).congr_deriv ?_
  rw [shellEnergyDeriv_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Continuity of the first shell-energy derivative on $[T_0, T]$. -/
theorem continuousOn_shellEnergyDeriv {d : ℕ} {σ s lam : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) {T₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ T₀ T u)
    (j : ℕ) :
    ContinuousOn (fun τ ↦ shellEnergyDeriv d σ s lam hσ hs j τ (u τ)) (Set.Icc T₀ T) := by
  simp_rw [shellEnergyDeriv_eq]
  obtain ⟨hp, hq⟩ := continuousOn_shellEnergyDeriv_helper hσ hs hu j
  exact (Continuous.continuousOn (by fun_prop)).mul
    ((continuousOn_const.mul (hp.norm.pow 2)).add (continuousOn_const.mul (hp.inner hq)))

/-- Second derivative formula `\eqref{eqn:rj''}` along a mild solution on $[T_0, T]$. -/
theorem hasDerivWithinAt_shellEnergyDeriv {d : ℕ} {σ s lam : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) {T₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ T₀ T u)
    (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc T₀ T) :
    HasDerivWithinAt (fun τ ↦ shellEnergyDeriv d σ s lam hσ hs j τ (u τ))
      (shellEnergySecondDeriv d σ s lam hσ hs j t (u t)) (Set.Icc T₀ T) t := by
  let p (τ : ℝ) := projShell j (Hdot.embed (by linarith : s ≤ σ) (u τ))
  let q (τ : ℝ) := projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u τ)))
  let u' := torusLaplacianTo σ (σ - 2) (by linarith) (u t) +
    Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u t))
  let ns := Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin (by linarith) (u t) u')
  have hp := hasDerivWithinAt_projShell_isMildSolutionOn hu (by linarith : s ≤ σ - 1) j ht
  have hp' := hasDerivWithinAt_projShell_deriv_isMildSolutionOn hu (by linarith : s ≤ σ - 3) j ht
  have hq : HasDerivWithinAt q (projShell j ns) (Set.Icc T₀ T) t :=
    (((hp'.add (hp.const_smul (j : ℝ))).congr (fun τ _ ↦ by dsimp [p, q]; simp [add_assoc])
      (by dsimp [p, q]; simp [add_assoc])).congr_deriv (by
      dsimp [p, q, ns, u']; simp only [sq, smul_add, smul_smul, smul_neg, neg_smul]; abel))
  refine (((hasDerivWithinAt_exp_lam lam j (Set.Icc T₀ T) t).mul
    ((hp.norm_sq.const_mul ((lam - 2) * (j : ℝ))).add
      ((HasDerivWithinAt.inner ℝ hp hq).const_mul (2 : ℝ)))).congr
    (fun τ _ ↦ shellEnergyDeriv_eq (lam := lam) hσ hs j τ (u τ))
    (shellEnergyDeriv_eq (lam := lam) hσ hs j t (u t))).congr_deriv ?_
  rw [shellEnergySecondDeriv_def]; dsimp only [p, q, ns, u']; simp only [Pi.add_apply]
  rw [(inner_projShell_eq j _ (Hdot.embed _ (secondDerivNonlin _ (u t) _))).symm,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial]; ring

/-- Continuity of the second shell-energy derivative on $[T_0, T]$. -/
theorem continuousOn_shellEnergySecondDeriv {d : ℕ} {σ s lam : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs : s ≤ σ - 6) {T₀ T : ℝ} {u : ℝ → Hdot d σ} (hu : IsMildSolutionOn d σ hσ T₀ T u)
    (j : ℕ) :
    ContinuousOn (fun τ ↦ shellEnergySecondDeriv d σ s lam hσ hs j τ (u τ)) (Set.Icc T₀ T) := by
  simp_rw [shellEnergySecondDeriv_def]
  obtain ⟨hp, hq⟩ := continuousOn_shellEnergyDeriv_helper hσ hs hu j
  have hns : ContinuousOn (fun τ ↦ Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin
      (by linarith) (u τ) (torusLaplacianTo σ (σ - 2) (by linarith) (u τ) +
      Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u τ))))) (Set.Icc T₀ T) :=
    (((Hdot.embed (by linarith : s ≤ σ - 4)).continuous.comp_continuousOn
      (continuousOn_second_deriv_isMildSolutionOn hu)).sub
      (((Hdot.embed (by linarith : s ≤ σ - 4)).continuous.comp
        (torusLaplacianTo (σ - 2) (σ - 4) (by linarith)).continuous).comp_continuousOn
        (continuousOn_deriv_isMildSolutionOn hu))).congr fun τ _ ↦ by
      dsimp only [Pi.sub_apply, Function.comp_apply]
      rw [map_add, add_sub_cancel_left, embed_embed']
  exact (Continuous.continuousOn (by fun_prop)).mul
    ((((continuousOn_const.mul (hp.norm.pow 2)).add (continuousOn_const.mul (hq.norm.pow 2))).add
      (continuousOn_const.mul (hp.inner hq))).add (continuousOn_const.mul (hp.inner hns)))

/-! ### 3. Young Bounds (`eqn:Young1`, `eqn:Young2`), `lem:r'' bd`, and `prop:local theory` (ii) -/

/-- Explicit threshold $\lambda_0 = 199 / 100 \in (1, 2)$ for Proposition 4.1 (ii) / 4.3. -/
def lam₀_localTheory : ℝ := 199 / 100
theorem lam₀_localTheory_def : lam₀_localTheory = 199 / 100 := by rfl

/-- Explicit threshold $\delta_0 = 1 / 20 > 0$ for Proposition 4.1 (ii) / 4.3. -/
def δ₀_localTheory : ℝ := 1 / 20
theorem δ₀_localTheory_def : δ₀_localTheory = 1 / 20 := by rfl

/-- Explicit exponent slack $\eta = 1 / 40 \in (0, 1)$ for Proposition 4.1 (ii) / 4.3. -/
def η_localTheory : ℝ := 1 / 40
theorem η_localTheory_def : η_localTheory = 1 / 40 := by rfl

/-- Explicit Young exponent $A = 153 > 0$ for Proposition 4.1 (ii) / 4.3. -/
def A_localTheory : ℝ := 153
theorem A_localTheory_def : A_localTheory = 153 := by rfl

/-- Young bound `\eqref{eqn:Young1}`: $C' K^b \mathrm{e}^{a t J} x^p \le \varepsilon' x^A +
C K^4 \mathrm{e}^{(\lambda - 1 - \eta) J t}$. -/
theorem young_bd_one {C' eps' p b a lam η A : ℝ}
    (hC' : 0 ≤ C') (heps' : 0 < eps') (hp : 0 < p) (_hb0 : 0 ≤ b) (hb : b ≤ 8 / 3)
    (ha0 : 0 ≤ a) (hq : 51 / 50 * a ≤ lam - 1 - η) (hA : 51 * p ≤ A) :
    ∃ C > 0, ∀ {K t x : ℝ} {J : ℕ}, 1 ≤ K → 0 ≤ t → 0 ≤ x →
      C' * K ^ b * Real.exp (a * t * (J : ℝ)) * x ^ p ≤
        eps' * x ^ A + C * K ^ 4 * Real.exp ((lam - 1 - η) * (J : ℝ) * t) := by
  let p' : ℝ := A / p; let q' : ℝ := A / (A - p)
  have hA_pos : 0 < A := by linarith
  have hAp_pos : 0 < A - p := sub_pos.mpr (by linarith)
  have hp'_gt : 1 < p' := (one_lt_div hp).mpr (by linarith)
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt
  have hq'_pos : 0 < q' := div_pos hA_pos hAp_pos
  have hconj : Real.HolderConjugate p' q' := Real.holderConjugate_iff.mpr ⟨hp'_gt, by
    dsimp [p', q']; field_simp [hA_pos.ne', hp.ne', hAp_pos.ne']; ring⟩
  have hq'_le : q' ≤ 51 / 50 := by dsimp [q']; rw [div_le_iff₀ hAp_pos]; linarith
  let D : ℝ := ((p' * eps') ^ (-p'⁻¹) * C') ^ q' / q'
  refine ⟨D + 1, by positivity, fun {K t x} {J} hK ht hx ↦ ?_⟩
  let u : ℝ := (p' * eps') ^ p'⁻¹ * x ^ p
  let v : ℝ := (p' * eps') ^ (-p'⁻¹) * (C' * K ^ b * Real.exp (a * t * (J : ℝ)))
  have h1 : (p' * eps') ^ p'⁻¹ * (p' * eps') ^ (-p'⁻¹) = 1 := by
    rw [← Real.rpow_add (mul_pos hp'_pos heps'), add_neg_cancel, Real.rpow_zero]
  have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ u)
    (mul_nonneg (by positivity) (by positivity) : 0 ≤ v) hconj
  rw [show u * v = C' * K ^ b * Real.exp (a * t * (J : ℝ)) * x ^ p by
    dsimp [u, v]; linear_combination (C' * K ^ b * Real.exp (a * t * (J : ℝ)) * x ^ p) * h1] at hy
  have hu_eq : u ^ p' / p' = eps' * x ^ A := by
    dsimp [u]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ hp'_pos.ne', Real.rpow_one, ← Real.rpow_mul hx,
      show p * p' = A by dsimp [p']; field_simp [hp.ne']]; field_simp [hp'_pos.ne']
  have hK_le : K ^ (b * q') ≤ K ^ 4 := Real.rpow_natCast K 4 ▸ Real.rpow_le_rpow_of_exponent_le hK
    (by have := mul_le_mul hb hq'_le hq'_pos.le (by norm_num); norm_num; linarith)
  have haq : a * q' ≤ lam - 1 - η := (mul_le_mul_of_nonneg_left hq'_le ha0).trans (by linarith)
  have hE_le : Real.exp (a * t * (J : ℝ) * q') ≤ Real.exp ((lam - 1 - η) * (J : ℝ) * t) :=
    Real.exp_le_exp.mpr ((show a * t * (J : ℝ) * q' = (a * q') * (J : ℝ) * t by ring).symm ▸
      by gcongr)
  have hv_le : v ^ q' / q' ≤ D * K ^ 4 * Real.exp ((lam - 1 - η) * (J : ℝ) * t) := by
    rw [show v = ((p' * eps') ^ (-p'⁻¹) * C') * (K ^ b * Real.exp (a * t * (J : ℝ))) by
        dsimp [v]; ring, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.rpow_mul (zero_le_one.trans hK), ← Real.exp_mul,
      show ((p' * eps') ^ (-p'⁻¹) * C') ^ q' * (K ^ (b * q') * Real.exp (a * t * (J : ℝ) * q'))
        / q' = D * (K ^ (b * q') * Real.exp (a * t * (J : ℝ) * q')) by dsimp [D]; ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hK_le hE_le (Real.exp_pos _).le (by positivity))
      (by dsimp [D]; positivity)).trans_eq (by ring)
  exact hy.trans (add_le_add hu_eq.le (hv_le.trans (by gcongr; linarith)))

/-- Young bound `\eqref{eqn:Young2}`: $C' K^b \mathrm{e}^{a t J} x^p y^{1/2} \le
\varepsilon' \mathrm{e}^{-\delta t J} y^2 + \varepsilon' x^A +
C K^4 \mathrm{e}^{(\lambda - 1 - \eta) J t}$. -/
theorem young_bd_two {C' eps' p b a lam δ η A : ℝ}
    (hC' : 0 ≤ C') (heps' : 0 < eps') (hp : 0 < p) (hb0 : 0 ≤ b) (hb : b ≤ 2)
    (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ) (hq : 51 / 50 * (4 / 3 * (a + δ / 4)) ≤ lam - 1 - η)
    (hA : 51 * (4 / 3 * p) ≤ A) :
    ∃ C > 0, ∀ {K t x y : ℝ} {J : ℕ}, 1 ≤ K → 0 ≤ t → 0 ≤ x → 0 ≤ y →
      C' * K ^ b * Real.exp (a * t * (J : ℝ)) * x ^ p * y ^ (1 / 2 : ℝ) ≤
        eps' * Real.exp (-δ * t * (J : ℝ)) * y ^ 2 + eps' * x ^ A +
          C * K ^ 4 * Real.exp ((lam - 1 - η) * (J : ℝ) * t) := by
  let C'' : ℝ := 3 / 4 * ((4 * eps') ^ (-(1 / 4 : ℝ)) * C') ^ (4 / 3 : ℝ)
  obtain ⟨C, hC, hbd1⟩ := young_bd_one (C' := C'') (eps' := eps') (p := 4 / 3 * p)
    (b := 4 / 3 * b) (a := 4 / 3 * (a + δ / 4)) (lam := lam) (η := η) (A := A)
    (by positivity) heps' (by positivity) (by positivity) (by linarith) (by positivity) hq hA
  refine ⟨C, hC, fun {K t x y} {J} hK ht hx hy ↦ ?_⟩
  let u : ℝ := (4 * eps') ^ (1 / 4 : ℝ) * Real.exp (-(δ / 4) * t * (J : ℝ)) * y ^ (1 / 2 : ℝ)
  let v : ℝ := (4 * eps') ^ (-(1 / 4 : ℝ)) *
    (C' * K ^ b * Real.exp ((a + δ / 4) * t * (J : ℝ)) * x ^ p)
  have hy_ineq := Real.young_inequality_of_nonneg (by positivity : 0 ≤ u)
    (mul_nonneg (by positivity) (by positivity) : 0 ≤ v)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate 4 (4 / 3))
  rw [show u * v = C' * K ^ b * Real.exp (a * t * (J : ℝ)) * x ^ p * y ^ (1 / 2 : ℝ) by
    dsimp [u, v]
    have h1 : (4 * eps') ^ (1 / 4 : ℝ) * (4 * eps') ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    have h2 : Real.exp (-(δ / 4) * t * (J : ℝ)) * Real.exp ((a + δ / 4) * t * (J : ℝ)) =
        Real.exp (a * t * (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc _ = ((4 * eps') ^ (1 / 4 : ℝ) * (4 * eps') ^ (-(1 / 4 : ℝ))) *
            (Real.exp (-(δ / 4) * t * (J : ℝ)) * Real.exp ((a + δ / 4) * t * (J : ℝ))) *
            (C' * K ^ b * x ^ p * y ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [h1, h2]; ring] at hy_ineq
  have hu_eq : u ^ (4 : ℝ) / 4 = eps' * Real.exp (-δ * t * (J : ℝ)) * y ^ 2 := by
    dsimp [u]; rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul (by positivity),
      ← Real.exp_mul, ← Real.rpow_mul hy]; norm_num; ring_nf
  have hv_eq : v ^ (4 / 3 : ℝ) / (4 / 3) =
      C'' * K ^ (4 / 3 * b) * Real.exp (4 / 3 * (a + δ / 4) * t * (J : ℝ)) * x ^ (4 / 3 * p) := by
    have hpow : (K ^ b * Real.exp ((a + δ / 4) * t * (J : ℝ)) * x ^ p) ^ (4 / 3 : ℝ) =
        K ^ (4 / 3 * b) * Real.exp (4 / 3 * (a + δ / 4) * t * (J : ℝ)) * x ^ (4 / 3 * p) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.rpow_mul (zero_le_one.trans hK), ← Real.exp_mul, ← Real.rpow_mul hx]; ring_nf
    rw [show v = ((4 * eps') ^ (-(1 / 4 : ℝ)) * C') * (K ^ b *
        Real.exp ((a + δ / 4) * t * (J : ℝ)) * x ^ p) by dsimp [v]; ring,
      Real.mul_rpow (by positivity) (by positivity), hpow]; dsimp [C'']; ring
  linarith [hbd1 hK ht hx (J := J)]

private theorem nat_pow_le_const_mul_exp {p : ℕ} (_hp : 1 ≤ p) {κ t₁ t y : ℝ}
    (hκ : 0 < κ) (ht₁ : 0 < t₁) (ht : t₁ ≤ t) (hy : 0 ≤ y) :
    y ^ p ≤ ((p : ℝ) / (κ * t₁)) ^ p * Real.exp (κ * t * y) := by
  set a : ℝ := κ * t₁ / (p : ℝ); have ha : 0 < a := by positivity
  have h1 : (a * y) ^ p ≤ Real.exp (κ * t₁ * y) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a * y)]) p).trans_eq
      ((Real.exp_nat_mul (a * y) p).symm.trans (congrArg Real.exp (by simp [a]; field_simp)))
  have hdiv := mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hκ.le) hy)))
    (show 0 ≤ a⁻¹ ^ p by positivity)
  rwa [← mul_pow, inv_mul_cancel_left₀ ha.ne', inv_div] at hdiv

private theorem sq_le_exp_half_bd {a b c K x : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hK : 0 ≤ K)
    (hx : 0 ≤ x) (hsq : a ^ 2 ≤ Real.exp (-2 * b) * x * (c * K ^ 2)) :
    a ≤ (Real.sqrt c + 1) * K * Real.exp (-b) * x ^ (1 / 2 : ℝ) := by
  refine (sq_le_sq₀ ha (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
    ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num
  have hc_le : c ≤ (Real.sqrt c + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg c, Real.sq_sqrt hc.le]
  calc a ^ 2 ≤ c * K ^ 2 * Real.exp (-(2 * b)) * x := by
        rw [show (-2 * b : ℝ) = -(2 * b) by ring] at hsq; linarith
    _ ≤ (Real.sqrt c + 1) ^ 2 * K ^ 2 * Real.exp (-(2 * b)) * x := by gcongr

private theorem norm_embed_nseBOn_le {d : ℕ} {s σ : ℝ} (hs : (d : ℝ) / 2 < s) (h : s ≤ σ - 1)
    (hσ : (d : ℝ) / 2 + 1 < σ) {C K : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ (u : Hdot d s) (v : Hdot d (s + 1)), ‖nseB hs u v‖ ≤ C * ‖u‖ * ‖v‖)
    {u : Hdot d σ} (huK : ‖u‖ ≤ K) : ‖Hdot.embed h (nseBOn hσ u)‖ ≤ C * K ^ 2 := by
  rw [embed_nseBOn h hs hσ u]
  exact (hbd _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    ((Hdot.norm_embed_le _ _).trans huK) hC) ((Hdot.norm_embed_le _ _).trans huK)
    (norm_nonneg _) (mul_nonneg hC ((norm_nonneg _).trans huK))).trans_eq (by ring))

private theorem norm_projGt_embed_congr {d : ℕ} {s₁ s₂ σ : ℝ} (h1 : s₁ ≤ σ) (h2 : s₂ ≤ σ)
    (heq : s₁ = s₂) {J : ℕ} {u : Hdot d σ} :
    ‖projGt J (Hdot.embed h1 u)‖ = ‖projGt J (Hdot.embed h2 u)‖ := by subst heq; rfl

private theorem norm_projGt_embed_le {d : ℕ} {s σ : ℝ} (s' : ℝ) (hs'0 : 0 ≤ s') (_hs'3 : s' ≤ 3)
    (hsσ : s ≤ σ - 6) {lam t K : ℝ} (_hlam : 0 ≤ lam) (_ht : 0 ≤ t) (J : ℕ)
    {u : Hdot d σ} (huK : ‖u‖ ≤ K) :
    ‖projGt J (Hdot.embed (by linarith : s + s' ≤ σ) u)‖ ≤ K ^ (1 / 2 : ℝ) *
      Real.exp (-(lam * t * (J : ℝ) / 4)) *
      xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ) u) ^ (1 / 2 : ℝ) := by
  let u_s := Hdot.embed (by linarith : s ≤ σ) u
  let w : Hdot d (s + 2 * s') := Hdot.embed (by linarith : s + 2 * s' ≤ σ) (projGt J u)
  have hmid := Hdot.norm_sq_midpoint_le hs'0 w
  rw [show Hdot.embed (by linarith : s + s' ≤ s + 2 * s') w =
        projGt J (Hdot.embed (by linarith : s + s' ≤ σ) u) from
      Hdot.ext_fourierCoeff fun _ ↦ by simp [w],
    show Hdot.embed (by linarith : s ≤ s + 2 * s') w = projGt J u_s from
      Hdot.ext_fourierCoeff fun _ ↦ by simp [w, u_s]] at hmid
  have hgt_x : ‖projGt J u_s‖ ≤ Real.exp (-(lam * t * (J : ℝ) / 2)) * xNorm d s lam t J u_s :=
    (mul_le_mul_of_nonneg_left (exp_half_mul_norm_projGt_le_xNorm d s lam t J u_s)
      (Real.exp_pos _).le).trans_eq'
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  have hK0 : 0 ≤ K := (norm_nonneg u).trans huK; have hx0 := xNorm_nonneg d s lam t J u_s
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (K ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hK0,
    ← Real.exp_nat_mul, ← Real.rpow_natCast (xNorm d s lam t J u_s ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hx0]; norm_num
  exact hmid.trans ((mul_le_mul hgt_x ((Hdot.norm_embed_le _ _).trans ((norm_projGt_le J u).trans
    huK)) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le hx0)).trans_eq (by ring_nf))

private theorem norm_projGt_nseBOn_le {d : ℕ} {s σ : ℝ} (hs : (d : ℝ) / 2 < s) (hsσ : s ≤ σ - 6) :
    ∃ C > 0, ∀ {lam t K : ℝ}, 0 ≤ lam → 0 ≤ t → 0 ≤ K → ∀ (J : ℕ) {u : Hdot d σ},
      ‖u‖ ≤ K → ‖projGt J (Hdot.embed (by linarith : s + 1 ≤ σ - 1) (nseBOn (by linarith) u))‖ ≤
        C * K * Real.exp (-(lam * t * (J : ℝ) / 4)) *
          xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)) ^
            (1 / 2 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := norm_nseB_le (d := d) (by linarith : (d : ℝ) / 2 < s + 2)
  refine ⟨Real.sqrt C₂ + 1, by positivity, fun {lam t K} _ _ hK J {u} huK ↦ ?_⟩
  let b₂ := Hdot.embed (by linarith : s + 2 ≤ σ - 1) (nseBOn (by linarith) u)
  let w : Hdot d (s + 2 * 1) := Hdot.embed (show s + 2 * 1 ≤ s + 2 by linarith) (projGt J b₂)
  have hmid := Hdot.norm_sq_midpoint_le zero_le_one w
  rw [show Hdot.embed (show s + 1 ≤ s + 2 * 1 by linarith) w =
        projGt J (Hdot.embed (by linarith : s + 1 ≤ σ - 1) (nseBOn (by linarith) u)) from
      Hdot.ext_fourierCoeff fun _ ↦ by simp [w, b₂],
    show Hdot.embed (show s ≤ s + 2 * 1 by linarith) w =
        projGt J (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)) from
      Hdot.ext_fourierCoeff fun _ ↦ by simp [w, b₂]] at hmid
  let b_s := Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)
  have hgt_y : ‖projGt J b_s‖ ≤ Real.exp (-(lam * t * (J : ℝ) / 2)) * xNorm d s lam t J b_s :=
    (mul_le_mul_of_nonneg_left (exp_half_mul_norm_projGt_le_xNorm d s lam t J b_s)
      (Real.exp_pos _).le).trans_eq'
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  exact sq_le_exp_half_bd (norm_nonneg _) hC₂ hK (xNorm_nonneg _ _ _ _ _ _) (by
    rw [show -2 * (lam * t * (J : ℝ) / 4) = -(lam * t * (J : ℝ) / 2) by ring]
    exact hmid.trans (mul_le_mul hgt_y ((Hdot.norm_embed_le _ _).trans ((norm_projGt_le J b₂).trans
      (norm_embed_nseBOn_le (by linarith) (by linarith) (by linarith) hC₂.le hbd₂ huK)))
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (xNorm_nonneg _ _ _ _ _ _))))

private theorem norm_projShell_nseBOn_le {d : ℕ} {s σ : ℝ} (hs : (d : ℝ) / 2 < s)
    (hsσ : s ≤ σ - 6) :
    ∃ C > 0, ∀ {lam t K : ℝ}, 0 ≤ lam → 0 ≤ t → 0 ≤ K → ∀ {k J : ℕ}, k ≤ J →
      ∀ {u : Hdot d σ}, ‖u‖ ≤ K →
        ‖projShell k (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u))‖ ≤
          C * K * Real.exp (-(lam * t * (k : ℝ) / 4)) *
            xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)) ^
              (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := norm_nseB_le hs
  refine ⟨Real.sqrt C₀ + 1, by positivity, fun {lam t K} _ _ hK {k J} hk {u} huK ↦ ?_⟩
  let b_s := Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)
  have hsh_y : ‖projShell k b_s‖ ≤ Real.exp (-(lam * t * (k : ℝ) / 2)) * xNorm d s lam t J b_s :=
    (mul_le_mul_of_nonneg_left (exp_half_mul_norm_projShell_le_xNorm (lam := lam) (t₀ := t) hk b_s)
      (Real.exp_pos _).le).trans_eq'
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  exact sq_le_exp_half_bd (norm_nonneg _) hC₀ hK (xNorm_nonneg _ _ _ _ _ _) (by
    rw [show -2 * (lam * t * (k : ℝ) / 4) = -(lam * t * (k : ℝ) / 2) by ring, sq]
    exact mul_le_mul hsh_y ((norm_projShell_le k b_s).trans
      (norm_embed_nseBOn_le hs (by linarith) (by linarith) hC₀.le hbd₀ huK))
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (xNorm_nonneg _ _ _ _ _ _)))

private theorem inner_nseB_shell_split_bd {d : ℕ} {s lam t C_B : ℝ} (hs : (d : ℝ) / 2 < s)
    (_hC_B : 0 ≤ C_B)
    (hbd_B : ∀ (u : Hdot d s) (v : Hdot d (s + 1)), ‖nseB hs u v‖ ≤ C_B * ‖u‖ * ‖v‖)
    {j J : ℕ} (hj : j ≤ J) (u_s : Hdot d s) (f : Hdot d s) (g : Hdot d (s + 1)) :
    Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs f g⟫_ℝ| ≤
      C_B * xNorm d s lam t J u_s * Real.exp (lam * t * (j : ℝ) / 2) *
        ((∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
            (lambdaSet j).indicator (fun p ↦ ‖projShell p.1 f‖ * ‖projShell p.2 g‖) (k, ℓ)) +
          ((∑ ℓ ∈ Finset.range (J + 1), ‖projGt J f‖ * ‖projShell ℓ g‖) +
           (∑ k ∈ Finset.range (J + 1), ‖projShell k f‖ * ‖projGt J g‖) +
           ‖projGt J f‖ * ‖projGt J g‖)) := by
  classical
  rw [inner_projShell_eq]
  have hsplit_fg : projShell j (nseB hs f g) =
      (∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
        projShell j (nseB hs (projShell k f) (projShell ℓ g))) +
      (∑ ℓ ∈ Finset.range (J + 1), projShell j (nseB hs (projGt J f) (projShell ℓ g))) +
      (∑ k ∈ Finset.range (J + 1), projShell j (nseB hs (projShell k f) (projGt J g))) +
      projShell j (nseB hs (projGt J f) (projGt J g)) := by
    conv_lhs => rw [← projLe_add_projGt J f, ← projLe_add_projGt J g, projLe_eq_sum_projShell,
      projLe_eq_sum_projShell, nseB_add_left, nseB_add_right, nseB_add_right, map_add, map_add,
      map_add]
    have hs1 (a : ℕ → Hdot d s) (b : Hdot d (s + 1)) : nseB hs (∑ k ∈ Finset.range (J + 1),
        a k) b = ∑ k ∈ Finset.range (J + 1), nseB hs (a k) b :=
      map_sum (AddMonoidHom.mk' (fun x ↦ nseB hs x b) fun _ _ ↦ nseB_add_left hs _ _ _) a _
    have hs2 (a : Hdot d s) (b : ℕ → Hdot d (s + 1)) : nseB hs a (∑ ℓ ∈ Finset.range (J + 1),
        b ℓ) = ∑ ℓ ∈ Finset.range (J + 1), nseB hs a (b ℓ) :=
      map_sum (AddMonoidHom.mk' (fun y ↦ nseB hs a y) fun _ _ ↦ nseB_add_right hs _ _ _) b _
    simp_rw [hs1, hs2, map_sum]; abel
  have hterm (a : Hdot d s) (b : Hdot d (s + 1)) :
      ‖projShell j (nseB hs a b)‖ ≤ C_B * (‖a‖ * ‖b‖) :=
    (norm_projShell_le j _).trans ((hbd_B a b).trans_eq (by ring))
  have hlow_sum : ‖∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
      projShell j (nseB hs (projShell k f) (projShell ℓ g))‖ ≤
      C_B * ∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
        (lambdaSet j).indicator (fun p ↦ ‖projShell p.1 f‖ * ‖projShell p.2 g‖) (k, ℓ) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun ℓ _ ↦ ?_))
    by_cases hkl : (k, ℓ) ∈ lambdaSet j
    · rw [Set.indicator_of_mem hkl]; exact hterm _ _
    · rw [Set.indicator_of_notMem hkl, projShell_nseB_projShell_eq_zero hs hkl, norm_zero, mul_zero]
  have h1 : ‖∑ ℓ ∈ Finset.range (J + 1), projShell j (nseB hs (projGt J f) (projShell ℓ g))‖ ≤
      C_B * ∑ ℓ ∈ Finset.range (J + 1), ‖projGt J f‖ * ‖projShell ℓ g‖ := by
    rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ hterm _ _)
  have h2 : ‖∑ k ∈ Finset.range (J + 1), projShell j (nseB hs (projShell k f) (projGt J g))‖ ≤
      C_B * ∑ k ∈ Finset.range (J + 1), ‖projShell k f‖ * ‖projGt J g‖ := by
    rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ hterm _ _)
  have hnorm_fg : ‖projShell j (nseB hs f g)‖ ≤ C_B *
      ((∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
          (lambdaSet j).indicator (fun p ↦ ‖projShell p.1 f‖ * ‖projShell p.2 g‖) (k, ℓ)) +
        ((∑ ℓ ∈ Finset.range (J + 1), ‖projGt J f‖ * ‖projShell ℓ g‖) +
         (∑ k ∈ Finset.range (J + 1), ‖projShell k f‖ * ‖projGt J g‖) +
         ‖projGt J f‖ * ‖projGt J g‖)) := by
    rw [hsplit_fg, mul_add, mul_add, mul_add, ← add_assoc, ← add_assoc]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hlow_sum h1)) h2)) (hterm _ _))
  calc Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, projShell j (nseB hs f g)⟫_ℝ|
      ≤ Real.exp (lam * t * (j : ℝ) / 2) *
          (Real.exp (lam * t * (j : ℝ) / 2) * ‖projShell j u_s‖) * ‖projShell j (nseB hs f g)‖ := by
        rw [show Real.exp (lam * t * (j : ℝ)) = Real.exp (lam * t * (j : ℝ) / 2) *
            Real.exp (lam * t * (j : ℝ) / 2) by rw [← Real.exp_add]; congr 1; ring]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq
          (by ring)
    _ ≤ Real.exp (lam * t * (j : ℝ) / 2) * xNorm d s lam t J u_s * (C_B * _) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (exp_half_mul_norm_projShell_le_xNorm hj u_s)
          (Real.exp_pos _).le) hnorm_fg (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (xNorm_nonneg _ _ _ _ _ _))
    _ = _ := by ring

private theorem low_low_sum_bd {lam t t₁ T : ℝ} (j J q : ℕ) (M a b cj c0 : ℝ)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (ht₁ : 0 < t₁) (ht : t ∈ Set.Icc t₁ T)
    (hJ : 1 ≤ J) (hM : 0 ≤ M) (hc0 : 0 ≤ c0)
    (hineq : ∀ {k ℓ : ℕ}, (k, ℓ) ∈ lambdaSet j →
      (j : ℝ) / 2 - (a * (k : ℝ) + b * (ℓ : ℝ)) ≤ cj * (J : ℝ) + c0)
    (nf ng : ℕ → ℝ)
    (hprod : ∀ k ≤ J, ∀ ℓ ≤ J, nf k * ng ℓ ≤ M * (J : ℝ) ^ q *
      Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ))))) :
    Real.exp (lam * t * (j : ℝ) / 2) * (∑ k ∈ Finset.range (J + 1), ∑ ℓ ∈ Finset.range (J + 1),
        (lambdaSet j).indicator (fun p ↦ nf p.1 * ng p.2) (k, ℓ)) ≤
      4 * M * Real.exp (2 * c0 * T) * (((q : ℝ) + 2) / ((1 / 40 : ℝ) * t₁)) ^ (q + 2) *
        Real.exp ((cj * lam + 1 / 40) * t * (J : ℝ)) := by
  have ht0 : 0 ≤ t := ht₁.le.trans ht.1; have h1J : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  have hJp := nat_pow_le_const_mul_exp (p := q + 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 40)
    ht₁ ht.1 (Nat.cast_nonneg J)
  push_cast at hJp
  have hterm : ∀ k ∈ Finset.range (J + 1), ∀ ℓ ∈ Finset.range (J + 1),
      Real.exp (lam * t * (j : ℝ) / 2) *
        (lambdaSet j).indicator (fun p ↦ nf p.1 * ng p.2) (k, ℓ) ≤
      M * (J : ℝ) ^ q * Real.exp (2 * c0 * T) * Real.exp (cj * lam * t * (J : ℝ)) :=
    fun k hk ℓ hℓ ↦ by
    by_cases hkl : (k, ℓ) ∈ lambdaSet j
    · rw [Set.indicator_of_mem hkl]
      have hexp : Real.exp (lam * t * (j : ℝ) / 2) *
          (Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ))))) ≤
          Real.exp (2 * c0 * T) * Real.exp (cj * lam * t * (J : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left (hineq hkl) (mul_nonneg hlam0 ht0)
        have h2 : lam * t * c0 ≤ 2 * c0 * T :=
          (mul_le_mul_of_nonneg_right (mul_le_mul hlam2 ht.2 ht0 zero_le_two) hc0).trans_eq
            (by ring)
        linarith only [h1, h2, show lam * t * (j : ℝ) / 2 + (-(lam * t * (a * (k : ℝ))) +
          -(lam * t * (b * (ℓ : ℝ)))) = lam * t * ((j : ℝ) / 2 - (a * (k : ℝ) + b * (ℓ : ℝ)))
          by ring, show lam * t * (cj * (J : ℝ) + c0) = lam * t * c0 + cj * lam * t * (J : ℝ)
          by ring]
      calc Real.exp (lam * t * (j : ℝ) / 2) * (nf k * ng ℓ)
          ≤ Real.exp (lam * t * (j : ℝ) / 2) * (M * (J : ℝ) ^ q *
              Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ))))) :=
            mul_le_mul_of_nonneg_left (hprod k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
              ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))) (Real.exp_pos _).le
        _ ≤ M * (J : ℝ) ^ q * (Real.exp (2 * c0 * T) * Real.exp (cj * lam * t * (J : ℝ))) := by
            rw [show Real.exp (lam * t * (j : ℝ) / 2) * (M * (J : ℝ) ^ q *
                Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ))))) =
                M * (J : ℝ) ^ q * (Real.exp (lam * t * (j : ℝ) / 2) *
                (Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ))))))
                by ring]
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hkl, mul_zero]; positivity
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hterm k hk ℓ hℓ).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hJ2 : ((J : ℝ) + 1) ^ 2 ≤ 4 * (J : ℝ) ^ 2 := by nlinarith only [h1J]
  have hnn : 0 ≤ M * Real.exp (2 * c0 * T) * Real.exp (cj * lam * t * (J : ℝ)) := by positivity
  calc ((J : ℝ) + 1) * (((J : ℝ) + 1) * (M * (J : ℝ) ^ q * Real.exp (2 * c0 * T) *
          Real.exp (cj * lam * t * (J : ℝ))))
      ≤ 4 * (J : ℝ) ^ 2 * (M * (J : ℝ) ^ q * Real.exp (2 * c0 * T) *
          Real.exp (cj * lam * t * (J : ℝ))) := by
        rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hJ2 (by positivity)
    _ = 4 * M * (J : ℝ) ^ (q + 2) *
          (Real.exp (2 * c0 * T) * Real.exp (cj * lam * t * (J : ℝ))) := by rw [pow_add]; ring
    _ ≤ 4 * M * ((((q : ℝ) + 2) / ((1 / 40 : ℝ) * t₁)) ^ (q + 2) *
          Real.exp ((1 / 40 : ℝ) * t * (J : ℝ))) *
          (Real.exp (2 * c0 * T) * Real.exp (cj * lam * t * (J : ℝ))) := by gcongr
    _ = _ := by
        rw [show (cj * lam + 1 / 40) * t * (J : ℝ) =
          (1 / 40 : ℝ) * t * (J : ℝ) + cj * lam * t * (J : ℝ) by ring, Real.exp_add]; ring

private theorem nseB_inner_bd {d : ℕ} {s lam t t₁ T C_B x : ℝ} (hs_lo : (d : ℝ) / 2 < s)
    (hCB : 0 ≤ C_B)
    (hbd_B : ∀ (u : Hdot d s) (v : Hdot d (s + 1)), ‖nseB hs_lo u v‖ ≤ C_B * ‖u‖ * ‖v‖)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (ht₁ : 0 < t₁) (ht : t ∈ Set.Icc t₁ T)
    {j J q : ℕ} (hJ : 1 ≤ J) (hj : j ≤ J) (hx0 : 0 ≤ x)
    (M_ll a b cj lam_eff c0 HB₀ HU₀ HB HU : ℝ) (hM : 0 ≤ M_ll) (hc0 : 0 ≤ c0)
    (hlam_eff : cj * lam = lam_eff)
    (u_s f : Hdot d s) (g : Hdot d (s + 1)) (hx_eq : xNorm d s lam t J u_s = x)
    (hineq : ∀ {k ℓ : ℕ}, (k, ℓ) ∈ lambdaSet j →
      (j : ℝ) / 2 - (a * (k : ℝ) + b * (ℓ : ℝ)) ≤ cj * (J : ℝ) + c0)
    (hlow : ∀ k ≤ J, ∀ ℓ ≤ J, ‖projShell k f‖ * ‖projShell ℓ g‖ ≤ M_ll * (J : ℝ) ^ q *
      Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ)))))
    {A B C : ℝ} (h1 : ‖projGt J f‖ * ‖g‖ ≤ A) (h2 : ‖f‖ * ‖projGt J g‖ ≤ B)
    (h3 : ‖projGt J f‖ * ‖projGt J g‖ ≤ C)
    (hAB : ((J : ℝ) + 1) * A + ((J : ℝ) + 1) * B + C ≤ 2 * (J : ℝ) * HB₀ + 3 * (J : ℝ) * HU₀)
    (hHB : Real.exp (lam * t * (j : ℝ) / 2) * HB₀ ≤ HB)
    (hHU : Real.exp (lam * t * (j : ℝ) / 2) * HU₀ ≤ HU) :
    Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo f g⟫_ℝ| ≤
      C_B * x * (4 * M_ll * Real.exp (2 * c0 * T) *
        (((q : ℝ) + 2) / ((1 / 40 : ℝ) * t₁)) ^ (q + 2) *
        Real.exp ((lam_eff + 1 / 40) * t * (J : ℝ)) + (2 * (J : ℝ) * HB + 3 * (J : ℝ) * HU)) := by
  have hll := (low_low_sum_bd j J q M_ll a b cj c0 hlam0 hlam2 ht₁ ht hJ hM hc0 hineq _ _
    hlow).trans_eq (by rw [hlam_eff])
  have s1 : ∑ ℓ ∈ Finset.range (J + 1), ‖projGt J f‖ * ‖projShell ℓ g‖ ≤ ((J : ℝ) + 1) * A :=
    (Finset.sum_le_sum fun ℓ _ ↦ (mul_le_mul_of_nonneg_left (norm_projShell_le ℓ g)
      (norm_nonneg _)).trans h1).trans (by simp [Finset.sum_const, nsmul_eq_mul])
  have s2 : ∑ k ∈ Finset.range (J + 1), ‖projShell k f‖ * ‖projGt J g‖ ≤ ((J : ℝ) + 1) * B :=
    (Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right (norm_projShell_le k f)
      (norm_nonneg _)).trans h2).trans (by simp [Finset.sum_const, nsmul_eq_mul])
  have htail : Real.exp (lam * t * (j : ℝ) / 2) *
      ((∑ ℓ ∈ Finset.range (J + 1), ‖projGt J f‖ * ‖projShell ℓ g‖) +
       (∑ k ∈ Finset.range (J + 1), ‖projShell k f‖ * ‖projGt J g‖) +
       ‖projGt J f‖ * ‖projGt J g‖) ≤ 2 * (J : ℝ) * HB + 3 * (J : ℝ) * HU :=
    calc _ ≤ Real.exp (lam * t * (j : ℝ) / 2) * (2 * (J : ℝ) * HB₀ + 3 * (J : ℝ) * HU₀) :=
          mul_le_mul_of_nonneg_left ((add_le_add (add_le_add s1 s2) h3).trans hAB) (by positivity)
      _ = 2 * (J : ℝ) * (Real.exp (lam * t * (j : ℝ) / 2) * HB₀) +
          3 * (J : ℝ) * (Real.exp (lam * t * (j : ℝ) / 2) * HU₀) := by ring
      _ ≤ 2 * (J : ℝ) * HB + 3 * (J : ℝ) * HU := by gcongr
  refine (inner_nseB_shell_split_bd hs_lo hCB hbd_B hj u_s f g).trans ?_
  rw [hx_eq]
  exact (mul_le_mul_of_nonneg_left (add_le_add hll htail) (mul_nonneg hCB hx0)).trans_eq' (by ring)

private theorem nonlin_inner_sum_bd {d : ℕ} {s σ t₁ T : ℝ}
    (hσ : (d : ℝ) / 2 + 6 < σ) (hs_lo : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    (ht₁ : 0 < t₁) (_ht₁T : t₁ < T) :
    ∃ C_low1 > 0, ∃ C_low2 > 0, ∃ C_hu > 0, ∃ C_hb > 0,
      ∀ {lam K : ℝ}, 0 ≤ lam → lam ≤ 2 → 1 ≤ K → ∀ {J j : ℕ}, 1 ≤ J → j ≤ J →
      ∀ {u : Hdot d σ}, ‖u‖ ≤ K → ∀ {t : ℝ}, t ∈ Set.Icc t₁ T →
        let u_s := Hdot.embed (by linarith : s ≤ σ) u
        let b_s := Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)
        let u' := torusLaplacianTo σ (σ - 2) (by linarith) u +
          Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) u)
        let ns := Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin (by linarith) u u')
        let x := xNorm d s lam t J u_s
        let y := xNorm d s lam t J b_s
        2 * Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, ns⟫_ℝ| ≤
          C_low1 * Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) * x ^ 3 +
          C_low2 * K * Real.exp ((lam / 3 + 1 / 40) * t * (J : ℝ)) * x ^ 2 * y ^ (1 / 2 : ℝ) +
          C_hu * K ^ (5 / 2 : ℝ) * Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) * x ^ (3 / 2 : ℝ) +
          C_hb * K ^ 2 * Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) * x * y ^ (1 / 2 : ℝ) := by
  obtain ⟨C_B, hCB, hbd_B⟩ := norm_nseB_le hs_lo
  obtain ⟨C_B1, hCB1, hbd_B1⟩ := norm_nseB_le (d := d) (by linarith : (d : ℝ) / 2 < s + 1)
  obtain ⟨C_Bh, hCBh, hbd_Bh⟩ := norm_projGt_nseBOn_le hs_lo hs_hi
  obtain ⟨C_Bs, hCBs, hbd_Bs⟩ := norm_projShell_nseBOn_le hs_lo hs_hi
  let C_bmax : ℝ := max C_B (max C_B1 1)
  have hCbmax : 1 ≤ C_bmax := (le_max_right _ _).trans (le_max_right _ _)
  let M_p1 : ℝ := 1 / ((1 / 40 : ℝ) * t₁)
  let C_low1 : ℝ := 16 * C_B * Real.exp (2 * T) * (4 / ((1 / 40 : ℝ) * t₁)) ^ 4
  let C_low2 : ℝ := 16 * C_B * C_Bs * Real.exp (3 / 2 * T) * (3 / ((1 / 40 : ℝ) * t₁)) ^ 3
  let C_hu : ℝ := 32 * C_B * C_bmax * M_p1; let C_hb : ℝ := 8 * C_B * C_Bh * M_p1
  refine ⟨C_low1, by positivity, C_low2, by positivity, C_hu, by positivity, C_hb, by positivity,
    fun {lam K} hlam0 hlam2 hK {J j} hJ hj {u} huK {t} ht ↦ ?_⟩
  intro u_s b_s u' ns x y
  have ht0 : 0 ≤ t := ht₁.le.trans ht.1; have h1J : (1 : ℝ) ≤ (J : ℝ) := Nat.one_le_cast.mpr hJ
  have hjJ : (j : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hj; have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hx0 : 0 ≤ x := xNorm_nonneg _ _ _ _ _ _; have hy0 : 0 ≤ y := xNorm_nonneg _ _ _ _ _ _
  have hE0 (z : ℝ) : 0 ≤ Real.exp z := (Real.exp_pos z).le
  have hx_r : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0 _
  have hy_r : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0 _
  have hK_r : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK0 _
  have hCbmK2 : 0 ≤ C_bmax * K ^ 2 := mul_nonneg (zero_le_one.trans hCbmax) (sq_nonneg K)
  have hs_σ : s ≤ σ := (by linarith); have hs1_σ : s + 1 ≤ σ := (by linarith)
  have hs_σ1 : s ≤ σ - 1 := (by linarith); have hs1_σ1 : s + 1 ≤ σ - 1 := (by linarith)
  have hs_σ2 : s ≤ σ - 2 := (by linarith); have hs1_σ2 : s + 1 ≤ σ - 2 := (by linarith)
  have hs_σ3 : s ≤ σ - 3 := (by linarith); have hσ1 : (d : ℝ) / 2 + 1 < σ := (by linarith)
  let u₁ := Hdot.embed hs1_σ u; let du_s := torusLaplacianTo σ s (by linarith : s + 2 ≤ σ) u
  let du₁ := torusLaplacianTo σ (s + 1) (by linarith : s + 1 + 2 ≤ σ) u
  let b₁ := Hdot.embed hs1_σ1 (nseBOn hσ1 u)
  have hns_eq : ns = nseB hs_lo du_s u₁ + nseB hs_lo u_s du₁ +
      nseB hs_lo b_s u₁ + nseB hs_lo u_s b₁ := by
    have he1 : Hdot.embed hs_σ2 u' = du_s + b_s := by
      dsimp [u', du_s, b_s]; rw [map_add]; congr 1 <;> exact Hdot.ext_fourierCoeff fun _ ↦ by simp
    have he2 : Hdot.embed hs1_σ2 u' = du₁ + b₁ := by
      dsimp [u', du₁, b₁]; rw [map_add]; congr 1 <;> exact Hdot.ext_fourierCoeff fun _ ↦ by simp
    dsimp [ns]; rw [secondDerivNonlin_def, map_add, embed_nseB hs_σ3 hs_lo,
      embed_nseB hs_σ3 hs_lo,
      congrArg₂ (nseB hs_lo) ((embed_embed' _ _ _).trans he1) (embed_embed' _ _ _),
      congrArg₂ (nseB hs_lo) (embed_embed' _ _ _) ((embed_embed' _ _ _).trans he2),
      nseB_add_left, nseB_add_right]; abel
  have hsqJ {ℓ : ℕ} (hℓ : ℓ ≤ J) : Real.sqrt (ℓ : ℝ) ≤ (J : ℝ) :=
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hℓ)).trans (Real.sqrt_le_iff.mpr
      ⟨Nat.cast_nonneg _, by nlinarith only [Nat.cast_le (α := ℝ).mpr hℓ, h1J]⟩)
  have hsh_u (k : ℕ) (hk : k ≤ J) :
      ‖projShell k u_s‖ ≤ Real.exp (-(lam * t * (1 / 2 * (k : ℝ)))) * x := by
    rw [show lam * t * (1 / 2 * (k : ℝ)) = lam * t * (k : ℝ) / 2 by ring]
    exact (mul_le_mul_of_nonneg_left (exp_half_mul_norm_projShell_le_xNorm hk u_s)
      (hE0 _)).trans_eq'
      (by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
  have hsh_u1 (ℓ : ℕ) (hℓ : ℓ ≤ J) :
      ‖projShell ℓ u₁‖ ≤ (J : ℝ) * Real.exp (-(lam * t * (1 / 2 * (ℓ : ℝ)))) * x := by
    rw [norm_projShell_add_one_eq ℓ u₁, (embed_embed' _ _ u : Hdot.embed (by linarith) u₁ = u_s)]
    exact (mul_le_mul (hsqJ hℓ) (hsh_u ℓ hℓ) (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsh_du (k : ℕ) (hk : k ≤ J) :
      ‖projShell k du_s‖ ≤ (J : ℝ) * Real.exp (-(lam * t * (1 / 2 * (k : ℝ)))) * x := by
    rw [show projShell k du_s = -(k : ℝ) • projShell k u_s by simp [du_s, u_s], norm_smul, norm_neg,
      Real.norm_natCast]
    exact (mul_le_mul (Nat.cast_le.mpr hk) (hsh_u k hk) (norm_nonneg _)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsh_du1 (ℓ : ℕ) (hℓ : ℓ ≤ J) :
      ‖projShell ℓ du₁‖ ≤ (J : ℝ) ^ 2 * Real.exp (-(lam * t * (1 / 2 * (ℓ : ℝ)))) * x := by
    rw [show projShell ℓ du₁ = -(ℓ : ℝ) • projShell ℓ u₁ by simp [du₁, u₁], norm_smul, norm_neg,
      Real.norm_natCast]
    exact (mul_le_mul (Nat.cast_le.mpr hℓ) (hsh_u1 ℓ hℓ) (norm_nonneg _)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsh_bs (k : ℕ) (hk : k ≤ J) : ‖projShell k b_s‖ ≤
      C_Bs * K * Real.exp (-(lam * t * (1 / 4 * (k : ℝ)))) * y ^ (1 / 2 : ℝ) := by
    rw [show lam * t * (1 / 4 * (k : ℝ)) = lam * t * (k : ℝ) / 4 by ring]
    exact hbd_Bs hlam0 ht0 hK0 hk huK
  have hsh_b1 (ℓ : ℕ) (hℓ : ℓ ≤ J) : ‖projShell ℓ b₁‖ ≤
      C_Bs * (J : ℝ) * K * Real.exp (-(lam * t * (1 / 4 * (ℓ : ℝ)))) * y ^ (1 / 2 : ℝ) := by
    rw [norm_projShell_add_one_eq ℓ b₁, (embed_embed' _ _ _ : Hdot.embed (by linarith) b₁ = b_s)]
    exact (mul_le_mul (hsqJ hℓ) (hsh_bs ℓ hℓ) (norm_nonneg _)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hnorm_emb {s' : ℝ} (hs' : s' ≤ σ) : ‖Hdot.embed hs' u‖ ≤ C_bmax * K ^ 2 :=
    ((Hdot.norm_embed_le _ u).trans huK).trans
      ((le_self_pow₀ hK (by norm_num)).trans (le_mul_of_one_le_left (sq_nonneg K) hCbmax))
  have hnorm_du : ‖du_s‖ ≤ C_bmax * K ^ 2 := by
    dsimp [du_s]; rw [torusLaplacianTo_def, norm_torusLaplacian]; exact hnorm_emb _
  have hnorm_du1 : ‖du₁‖ ≤ C_bmax * K ^ 2 := by
    dsimp [du₁]; rw [torusLaplacianTo_def, norm_torusLaplacian]; exact hnorm_emb _
  have hnorm_bs : ‖b_s‖ ≤ C_bmax * K ^ 2 := (norm_embed_nseBOn_le hs_lo hs_σ1 hσ1 hCB.le hbd_B
    huK).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg K))
  have hnorm_b1 : ‖b₁‖ ≤ C_bmax * K ^ 2 := (norm_embed_nseBOn_le (by linarith : (d : ℝ) / 2 < s + 1)
    hs1_σ1 hσ1 hCB1.le hbd_B1 huK).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg K))
  have hgt_us : ‖projGt J u_s‖ ≤
      K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ) := by
    rw [norm_projGt_embed_congr hs_σ (by linarith : s + 0 ≤ σ) (by ring)]
    exact norm_projGt_embed_le 0 le_rfl (by norm_num) hs_hi hlam0 ht0 J huK
  have hgt_u1 := norm_projGt_embed_le 1 zero_le_one (by norm_num) hs_hi hlam0 ht0 J huK (u := u)
  have hgt_du : ‖projGt J du_s‖ ≤
      K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ) := by
    dsimp [du_s]; rw [torusLaplacianTo_def, projGt_torusLaplacian, norm_torusLaplacian]
    exact norm_projGt_embed_le 2 (by norm_num) (by norm_num) hs_hi hlam0 ht0 J huK
  have hgt_du1 : ‖projGt J du₁‖ ≤
      K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ) := by
    dsimp [du₁]; rw [torusLaplacianTo_def, projGt_torusLaplacian, norm_torusLaplacian,
      norm_projGt_embed_congr (by linarith : s + 1 + 2 ≤ σ) (by linarith : s + 3 ≤ σ) (by ring)]
    exact norm_projGt_embed_le 3 (by norm_num) (by norm_num) hs_hi hlam0 ht0 J huK
  have hgt_b1 := hbd_Bh hlam0 ht0 hK0 J huK
  have hgt_bs : ‖projGt J b_s‖ ≤
      C_Bh * K * Real.exp (-(lam * t * (J : ℝ) / 4)) * y ^ (1 / 2 : ℝ) := by
    dsimp only [b_s]; rw [← (embed_embed' _ _ _ : Hdot.embed (by linarith) b₁ = _), ← projGt_embed]
    exact (Hdot.norm_embed_le _ _).trans hgt_b1
  let HB₀ := C_Bh * K * Real.exp (-(lam * t * (J : ℝ) / 4)) * y ^ (1 / 2 : ℝ) * K
  let HU₀ := K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ) *
    (C_bmax * K ^ 2)
  let HU := C_bmax * K ^ (5 / 2 : ℝ) * Real.exp (lam * t * (J : ℝ) / 4) * x ^ (1 / 2 : ℝ)
  let HB := C_Bh * K ^ 2 * Real.exp (lam * t * (J : ℝ) / 4) * y ^ (1 / 2 : ℝ)
  have hHU₀_l : 0 ≤ K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hK_r (hE0 _)) hx_r
  have hHB₀_l : 0 ≤ C_Bh * K * Real.exp (-(lam * t * (J : ℝ) / 4)) * y ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCBh.le hK0) (hE0 _)) hy_r
  have hHU₀_nn : 0 ≤ HU₀ := mul_nonneg hHU₀_l hCbmK2
  have hHB₀_nn : 0 ≤ HB₀ := mul_nonneg hHB₀_l hK0
  have hM_ub : 0 ≤ C_Bs * K * x * y ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCBs.le hK0) hx0) hy_r
  have hK52 : K ^ (1 / 2 : ℝ) * (C_bmax * K ^ 2) = C_bmax * K ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast K 2, mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hK)]; norm_num
  have hExp_q : Real.exp (lam * t * (j : ℝ) / 2) * Real.exp (-(lam * t * (J : ℝ) / 4)) ≤
      Real.exp (lam * t * (J : ℝ) / 4) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : lam * t * (j : ℝ) / 2 ≤ lam * t * (J : ℝ) / 2 := by gcongr
    linarith only [this]
  have hHU_exp : Real.exp (lam * t * (j : ℝ) / 2) * HU₀ ≤ HU := by
    dsimp [HU₀, HU]; rw [show Real.exp (lam * t * (j : ℝ) / 2) * (K ^ (1 / 2 : ℝ) *
      Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ) * (C_bmax * K ^ 2)) =
      C_bmax * K ^ (5 / 2 : ℝ) * (Real.exp (lam * t * (j : ℝ) / 2) *
      Real.exp (-(lam * t * (J : ℝ) / 4))) * x ^ (1 / 2 : ℝ) by rw [← hK52]; ring]; gcongr
  have hHB_exp : Real.exp (lam * t * (j : ℝ) / 2) * HB₀ ≤ HB := by
    dsimp [HB₀, HB]; rw [show Real.exp (lam * t * (j : ℝ) / 2) * (C_Bh * K *
      Real.exp (-(lam * t * (J : ℝ) / 4)) * y ^ (1 / 2 : ℝ) * K) = C_Bh * K ^ 2 *
      (Real.exp (lam * t * (j : ℝ) / 2) * Real.exp (-(lam * t * (J : ℝ) / 4))) * y ^ (1 / 2 : ℝ)
      by ring]; gcongr
  have hAB0 : ((J : ℝ) + 1) * HU₀ + ((J : ℝ) + 1) * HU₀ + HU₀ ≤
      2 * (J : ℝ) * HU₀ + 3 * (J : ℝ) * HU₀ := by nlinarith only [h1J, hHU₀_nn]
  have hAB1 : ((J : ℝ) + 1) * HB₀ + ((J : ℝ) + 1) * HU₀ + HU₀ ≤
      2 * (J : ℝ) * HB₀ + 3 * (J : ℝ) * HU₀ := by nlinarith only [h1J, hHB₀_nn, hHU₀_nn]
  have h_uu {f : Hdot d s} {g : Hdot d (s + 1)}
      (hlow : ∀ k ≤ J, ∀ ℓ ≤ J, ‖projShell k f‖ * ‖projShell ℓ g‖ ≤ x ^ 2 * (J : ℝ) ^ 2 *
        Real.exp (-(lam * t * (1 / 2 * (k : ℝ)))) * Real.exp (-(lam * t * (1 / 2 * (ℓ : ℝ)))))
      (hfn : ‖f‖ ≤ C_bmax * K ^ 2) (hgn : ‖g‖ ≤ C_bmax * K ^ 2)
      (hfgt : ‖projGt J f‖ ≤
        K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ))
      (hggt : ‖projGt J g‖ ≤
        K ^ (1 / 2 : ℝ) * Real.exp (-(lam * t * (J : ℝ) / 4)) * x ^ (1 / 2 : ℝ)) :
      Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo f g⟫_ℝ| ≤
        C_B * x * (4 * x ^ 2 * Real.exp (2 * T) * (4 / ((1 / 40 : ℝ) * t₁)) ^ 4 *
          Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) + (2 * (J : ℝ) * HU + 3 * (J : ℝ) * HU)) := by
    have h := nseB_inner_bd hs_lo hCB.le hbd_B hlam0 hlam2 ht₁ ht (q := 2) hJ hj hx0
      (x ^ 2) (1 / 2) (1 / 2) (1 / 4) (lam / 4) 1 HU₀ HU₀ HU HU (sq_nonneg x) zero_le_one
      (by ring) u_s f g rfl (fun {k ℓ} hkl ↦ by linarith only [(lambdaSet_inequalities hkl).1, hjJ])
      hlow (mul_le_mul hfgt hgn (norm_nonneg _) hHU₀_l)
      ((mul_le_mul hfn hggt (norm_nonneg _) hCbmK2).trans_eq (mul_comm _ _))
      (mul_le_mul hfgt ((norm_projGt_le J g).trans hgn) (norm_nonneg _) hHU₀_l)
      hAB0 hHU_exp hHU_exp
    norm_num at h; exact h
  have h_ub (a b : ℝ) {f : Hdot d s} {g : Hdot d (s + 1)} {A B : ℝ}
      (hineq : ∀ {k ℓ : ℕ}, (k, ℓ) ∈ lambdaSet j →
        (j : ℝ) / 2 - (a * (k : ℝ) + b * (ℓ : ℝ)) ≤ 1 / 3 * (J : ℝ) + 3 / 4)
      (hlow : ∀ k ≤ J, ∀ ℓ ≤ J, ‖projShell k f‖ * ‖projShell ℓ g‖ ≤
        C_Bs * K * x * y ^ (1 / 2 : ℝ) * (J : ℝ) ^ 1 *
        Real.exp (-(lam * t * (a * (k : ℝ)))) * Real.exp (-(lam * t * (b * (ℓ : ℝ)))))
      (h1 : ‖projGt J f‖ * ‖g‖ ≤ A) (h2 : ‖f‖ * ‖projGt J g‖ ≤ B)
      (h3 : ‖projGt J f‖ * ‖projGt J g‖ ≤ HU₀)
      (hAB : ((J : ℝ) + 1) * A + ((J : ℝ) + 1) * B + HU₀ ≤
        2 * (J : ℝ) * HB₀ + 3 * (J : ℝ) * HU₀) :
      Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo f g⟫_ℝ| ≤
        C_B * x * (4 * (C_Bs * K * x * y ^ (1 / 2 : ℝ)) * Real.exp (3 / 2 * T) *
          (3 / ((1 / 40 : ℝ) * t₁)) ^ 3 * Real.exp ((lam / 3 + 1 / 40) * t * (J : ℝ)) +
          (2 * (J : ℝ) * HB + 3 * (J : ℝ) * HU)) := by
    have h := nseB_inner_bd hs_lo hCB.le hbd_B hlam0 hlam2 ht₁ ht (q := 1) hJ hj hx0
      (C_Bs * K * x * y ^ (1 / 2)) a b (1 / 3) (lam / 3) (3 / 4) HB₀ HU₀ HB HU hM_ub
      (by norm_num) (by ring) u_s f g rfl hineq hlow h1 h2 h3 hAB hHB_exp hHU_exp
    norm_num at h; exact h
  have hb1 := h_uu (fun k hk ℓ hℓ ↦ (mul_le_mul (hsh_du k hk) (hsh_u1 ℓ hℓ) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hE0 _)) hx0)).trans_eq (by ring))
    hnorm_du (hnorm_emb _) hgt_du hgt_u1
  have hb2 := h_uu (fun k hk ℓ hℓ ↦ (mul_le_mul (hsh_u k hk) (hsh_du1 ℓ hℓ) (norm_nonneg _)
    (mul_nonneg (hE0 _) hx0)).trans_eq (by ring)) (hnorm_emb _) hnorm_du1 hgt_us hgt_du1
  have hb3 := h_ub (1 / 4) (1 / 2)
    (fun {k ℓ} hkl ↦ by linarith only [(lambdaSet_inequalities hkl).2.1, hjJ])
    (fun k hk ℓ hℓ ↦ (mul_le_mul (hsh_bs k hk) (hsh_u1 ℓ hℓ) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hCBs.le hK0) (hE0 _)) hy_r)).trans_eq (by ring))
    (mul_le_mul hgt_bs ((Hdot.norm_embed_le _ _).trans huK) (norm_nonneg _) hHB₀_l)
    ((mul_le_mul hnorm_bs hgt_u1 (norm_nonneg _) hCbmK2).trans_eq (mul_comm _ _))
    ((mul_le_mul ((norm_projGt_le J b_s).trans hnorm_bs) hgt_u1 (norm_nonneg _) hCbmK2).trans_eq
      (mul_comm _ _)) hAB1
  have hb4 := h_ub (1 / 2) (1 / 4)
    (fun {k ℓ} hkl ↦ by linarith only [(lambdaSet_inequalities hkl).2.2, hjJ])
    (fun k hk ℓ hℓ ↦ (mul_le_mul (hsh_u k hk) (hsh_b1 ℓ hℓ) (norm_nonneg _)
      (mul_nonneg (hE0 _) hx0)).trans_eq (by ring))
    (mul_le_mul hgt_us hnorm_b1 (norm_nonneg _) hHU₀_l)
    ((mul_le_mul ((Hdot.norm_embed_le _ _).trans huK) hgt_b1 (norm_nonneg _) hK0).trans_eq
      (mul_comm _ _))
    (mul_le_mul hgt_us ((norm_projGt_le J b₁).trans hnorm_b1) (norm_nonneg _) hHU₀_l)
    (by linarith only [hAB1])
  have hJ1 : (J : ℝ) ≤ M_p1 * Real.exp ((1 / 40 : ℝ) * t * (J : ℝ)) := by
    simpa [M_p1] using nat_pow_le_const_mul_exp (p := 1) (κ := 1 / 40) le_rfl (by norm_num) ht₁
      ht.1 (Nat.cast_nonneg J)
  have hx32 : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_pos
    · rw [← hx_eq0, zero_mul, Real.zero_rpow (by norm_num)]
    · nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos]; norm_num
  have hExp_sum : Real.exp ((1 / 40 : ℝ) * t * (J : ℝ)) * Real.exp (lam * t * (J : ℝ) / 4) =
      Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hHU_bd : 2 * (C_B * x * (16 * (J : ℝ) * HU)) ≤
      C_hu * K ^ (5 / 2 : ℝ) * Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) * x ^ (3 / 2 : ℝ) := by
    have hxr : 0 ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    calc 2 * (C_B * x * (16 * (J : ℝ) * HU))
        = 32 * C_B * (J : ℝ) * (C_bmax * K ^ (5 / 2 : ℝ) * Real.exp (lam * t * (J : ℝ) / 4) *
            x ^ (3 / 2 : ℝ)) := by dsimp [HU]; rw [← hx32]; ring
      _ ≤ 32 * C_B * (M_p1 * Real.exp ((1 / 40 : ℝ) * t * (J : ℝ))) *
            (C_bmax * K ^ (5 / 2 : ℝ) * Real.exp (lam * t * (J : ℝ) / 4) *
            x ^ (3 / 2 : ℝ)) := by gcongr
      _ = _ := by dsimp [C_hu]; rw [← hExp_sum]; ring
  have hhb_bd : 2 * (C_B * x * (4 * (J : ℝ) * HB)) ≤
      C_hb * K ^ 2 * Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) * x * y ^ (1 / 2 : ℝ) :=
    calc 2 * (C_B * x * (4 * (J : ℝ) * HB))
        = 8 * C_B * C_Bh * (J : ℝ) * K ^ 2 * Real.exp (lam * t * (J : ℝ) / 4) * x *
            y ^ (1 / 2 : ℝ) := by dsimp [HB]; ring
      _ ≤ 8 * C_B * C_Bh * (M_p1 * Real.exp ((1 / 40 : ℝ) * t * (J : ℝ))) * K ^ 2 *
            Real.exp (lam * t * (J : ℝ) / 4) * x * y ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by dsimp [C_hb]; rw [← hExp_sum]; ring
  have htri_ns : |⟪projShell j u_s, ns⟫_ℝ| ≤ |⟪projShell j u_s, nseB hs_lo du_s u₁⟫_ℝ| +
      |⟪projShell j u_s, nseB hs_lo u_s du₁⟫_ℝ| + |⟪projShell j u_s, nseB hs_lo b_s u₁⟫_ℝ| +
      |⟪projShell j u_s, nseB hs_lo u_s b₁⟫_ℝ| := by
    rw [hns_eq, inner_add_right, inner_add_right, inner_add_right]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (abs_add_le _ _) le_rfl)) le_rfl)
  have h0 : 2 * Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, ns⟫_ℝ| ≤
      2 * (Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo du_s u₁⟫_ℝ| +
        Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo u_s du₁⟫_ℝ| +
        Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo b_s u₁⟫_ℝ| +
        Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo u_s b₁⟫_ℝ|) :=
    (mul_le_mul_of_nonneg_left htri_ns (mul_nonneg zero_le_two (hE0 _))).trans_eq (by ring)
  have h1 : 2 * (Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo du_s u₁⟫_ℝ| +
        Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo u_s du₁⟫_ℝ| +
        Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo b_s u₁⟫_ℝ| +
        Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, nseB hs_lo u_s b₁⟫_ℝ|) ≤
      C_low1 * Real.exp ((lam / 4 + 1 / 40) * t * (J : ℝ)) * x ^ 3 +
        C_low2 * K * Real.exp ((lam / 3 + 1 / 40) * t * (J : ℝ)) * x ^ 2 * y ^ (1 / 2 : ℝ) +
        2 * (C_B * x * (16 * (J : ℝ) * HU)) + 2 * (C_B * x * (4 * (J : ℝ) * HB)) :=
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)
      zero_le_two).trans_eq (by dsimp [C_low1, C_low2, HU, HB]; ring)
  linarith only [h0, h1, hHU_bd, hhb_bd]

private theorem nonlin_inner_bound {d : ℕ} {s σ lam δ t₁ T : ℝ}
    (hlam : lam ∈ Set.Ioo lam₀_localTheory 2) (hδ : δ ∈ Set.Ioo 0 δ₀_localTheory)
    (hσ : (d : ℝ) / 2 + 6 < σ) (hs_lo : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
    (ht₁ : 0 < t₁) (ht₁T : t₁ < T) :
    ∃ C > 0, ∀ {K : ℝ}, 1 ≤ K → ∀ {J j : ℕ}, 1 ≤ J → j ≤ J → ∀ {u : Hdot d σ}, ‖u‖ ≤ K →
      ∀ {t : ℝ}, t ∈ Set.Icc t₁ T →
        let u_s := Hdot.embed (by linarith : s ≤ σ) u
        let b_s := Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) u)
        let u' := torusLaplacianTo σ (σ - 2) (by linarith) u +
          Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) u)
        let ns := Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin (by linarith) u u')
        2 * Real.exp (lam * t * (j : ℝ)) * |⟪projShell j u_s, ns⟫_ℝ| ≤
          Real.exp (-δ * t * (J : ℝ)) * xNorm d s lam t J b_s ^ 2 +
            xNorm d s lam t J u_s ^ A_localTheory +
            C * K ^ 4 * Real.exp ((lam - 1 - η_localTheory) * (J : ℝ) * t) := by
  obtain ⟨C_low1, hC1, C_low2, hC2, C_hu, hChu, C_hb, hChb, hsum⟩ :=
    nonlin_inner_sum_bd hσ hs_lo hs_hi ht₁ ht₁T
  have hlam_gt : 199 / 100 < lam := lam₀_localTheory_def ▸ hlam.1
  have hδ_lt : δ < 1 / 20 := δ₀_localTheory_def ▸ hδ.2
  have hlam_nn : 0 ≤ lam := by linarith
  have hq1 : 51 / 50 * (lam / 4 + 1 / 40) ≤ lam - 1 - η_localTheory := by
    rw [η_localTheory_def]; linarith
  have hq2 : 51 / 50 * (4 / 3 * (lam / 3 + 1 / 40 + δ / 4)) ≤ lam - 1 - η_localTheory := by
    rw [η_localTheory_def]; linarith [hδ.1]
  have hq3 : 51 / 50 * (4 / 3 * (lam / 4 + 1 / 40 + δ / 4)) ≤ lam - 1 - η_localTheory := by
    rw [η_localTheory_def]; linarith [hδ.1]
  have hA51 : ∀ {p : ℝ}, p ≤ 3 → 51 * p ≤ A_localTheory := fun hp ↦ by
    rw [A_localTheory_def]; linarith
  obtain ⟨C_y1, _, hy1⟩ := young_bd_one (C' := C_low1) (eps' := 1 / 4) (p := 3) (b := 0)
    (a := lam / 4 + 1 / 40) (lam := lam) (η := η_localTheory) (A := A_localTheory)
    hC1.le (by norm_num) (by norm_num) le_rfl (by norm_num) (by positivity) hq1 (hA51 le_rfl)
  obtain ⟨C_y2, _, hy2⟩ := young_bd_two (C' := C_low2) (eps' := 1 / 4) (p := 2) (b := 1)
    (a := lam / 3 + 1 / 40) (lam := lam) (δ := δ) (η := η_localTheory) (A := A_localTheory)
    hC2.le (by norm_num) (by norm_num) zero_le_one (by norm_num) (by positivity) hδ.1.le hq2
    (hA51 (by norm_num))
  obtain ⟨C_y3, _, hy3⟩ := young_bd_one (C' := C_hu) (eps' := 1 / 4) (p := 3 / 2) (b := 5 / 2)
    (a := lam / 4 + 1 / 40) (lam := lam) (η := η_localTheory) (A := A_localTheory)
    hChu.le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) hq1
    (hA51 (by norm_num))
  obtain ⟨C_y4, _, hy4⟩ := young_bd_two (C' := C_hb) (eps' := 1 / 4) (p := 1) (b := 2)
    (a := lam / 4 + 1 / 40) (lam := lam) (δ := δ) (η := η_localTheory) (A := A_localTheory)
    hChb.le (by norm_num) one_pos (by norm_num) le_rfl (by positivity) hδ.1.le hq3
    (hA51 (by norm_num))
  refine ⟨C_y1 + C_y2 + C_y3 + C_y4, by positivity, fun {K} hK {J j} hJ hj {u} huK {t} ht ↦ ?_⟩
  intro u_s b_s u' ns
  have ht0 : 0 ≤ t := ht₁.le.trans ht.1
  have hx0 : 0 ≤ xNorm d s lam t J u_s := xNorm_nonneg _ _ _ _ _ _
  have hy0 : 0 ≤ xNorm d s lam t J b_s := xNorm_nonneg _ _ _ _ _ _
  have h1 := hy1 hK ht0 hx0 (J := J); have h2 := hy2 hK ht0 hx0 hy0 (J := J)
  have h3 := hy3 hK ht0 hx0 (J := J); have h4 := hy4 hK ht0 hx0 hy0 (J := J)
  simp only [Real.rpow_zero, mul_one, Real.rpow_one, Real.rpow_two,
    show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1 h2 h4
  have hs := hsum hlam_nn hlam.2.le hK hJ hj huK ht
  have h_half : 1 / 2 * (Real.exp (-δ * t * (J : ℝ)) * xNorm d s lam t J b_s ^ 2) ≤
      Real.exp (-δ * t * (J : ℝ)) * xNorm d s lam t J b_s ^ 2 :=
    (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).trans_eq (one_mul _)
  linarith only [hs, h1, h2, h3, h4, h_half]

/-- Quantitative second-derivative convexity estimate (`\label{lem:r'' bd}` /
`\label{prop:local theory}` (ii), `\eqref{eqn:convexity}`) with explicit constants
`lam₀_localTheory`, `δ₀_localTheory`, `η_localTheory`, and `A_localTheory`. -/
theorem localTheory_convexity {lam δ : ℝ} (hlam : lam ∈ Set.Ioo lam₀_localTheory 2)
    (hδ : δ ∈ Set.Ioo 0 δ₀_localTheory) {d : ℕ} {s σ : ℝ} (hσ : (d : ℝ) / 2 + 6 < σ)
    (hs_lo : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6) {t₁ T : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) :
    ∃ C > 0, ∀ {T₀ : ℝ} (_hT₀ : 0 ≤ T₀) (hT₀t₁ : T₀ ≤ t₁) {K : ℝ} (hK : 1 ≤ K) {J j : ℕ}
      (hJ : 1 ≤ J) (hj : j ≤ J) (u : ℝ → Hdot d σ), IsMildSolutionOn d σ hσ T₀ T u →
      (∀ t ∈ Set.Icc T₀ T, ‖u t‖ ≤ K) → ∀ t ∈ Set.Icc t₁ T,
        shellEnergySecondDeriv d σ s lam hσ hs_hi j t (u t) ≥
          Real.exp (lam * t * (j : ℝ)) * ‖projShell j (Hdot.embed (by linarith : s ≤ σ - 1)
            (nseBOn (by linarith) (u t)))‖ ^ 2 -
          (j : ℝ) ^ 2 * Real.exp (lam * t * (j : ℝ)) *
            ‖projShell j (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2 -
          Real.exp (-δ * t * (J : ℝ)) * xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ - 1)
            (nseBOn (by linarith) (u t))) ^ 2 -
          xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ A_localTheory -
          C * K ^ 4 * Real.exp ((lam - 1 - η_localTheory) * (J : ℝ) * t) := by
  obtain ⟨C, hC, hnb⟩ := nonlin_inner_bound hlam hδ hσ hs_lo hs_hi ht₁ ht₁T
  refine ⟨C, hC, fun {T₀} _hT₀ hT₀t₁ {K} hK {J j} hJ hj u _hu huK t ht ↦ ?_⟩
  have h_inner := hnb hK hJ hj (huK t ⟨hT₀t₁.trans ht.1, ht.2⟩) ht
  rw [shellEnergySecondDeriv_def]; dsimp only
  set p := projShell j (Hdot.embed (by linarith : s ≤ σ) (u t))
  set q := projShell j (Hdot.embed (by linarith : s ≤ σ - 1) (nseBOn (by linarith) (u t)))
  set u' := torusLaplacianTo σ (σ - 2) (by linarith) (u t) +
    Hdot.embed (by linarith : σ - 2 ≤ σ - 1) (nseBOn (by linarith) (u t))
  set ns := Hdot.embed (by linarith : s ≤ σ - 3) (secondDerivNonlin (by linarith) (u t) u')
  have hcs : |(4 * lam - 6) * (j : ℝ) * ⟪p, q⟫_ℝ| ≤
      ‖q‖ ^ 2 + (2 * lam - 3) ^ 2 * (j : ℝ) ^ 2 * ‖p‖ ^ 2 := by
    have h1 : |(4 * lam - 6) * (j : ℝ) * ⟪p, q⟫_ℝ| ≤ 2 * (|2 * lam - 3| * (j : ℝ) * ‖p‖) * ‖q‖ := by
      rw [abs_mul, abs_mul, show (4 * lam - 6 : ℝ) = 2 * (2 * lam - 3) by ring, abs_mul,
        abs_of_pos zero_lt_two, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p q) (by positivity)).trans_eq
        (by ring)
    have h2 := two_mul_le_add_sq (|2 * lam - 3| * (j : ℝ) * ‖p‖) ‖q‖
    have h3 : (|2 * lam - 3| * (j : ℝ) * ‖p‖) ^ 2 = (2 * lam - 3) ^ 2 * (j : ℝ) ^ 2 * ‖p‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    linarith only [h1, h2, h3]
  have hquad : -(j : ℝ) ^ 2 * ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤
      (lam - 2) ^ 2 * (j : ℝ) ^ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 + (4 * lam - 6) * (j : ℝ) * ⟪p, q⟫_ℝ := by
    rw [lam₀_localTheory_def] at hlam
    have hp2 : -((j : ℝ) ^ 2 * ‖p‖ ^ 2) ≤
        ((lam - 2) ^ 2 - (2 * lam - 3) ^ 2) * ((j : ℝ) ^ 2 * ‖p‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [hlam.1, hlam.2] :
        (lam - 2) ^ 2 - (2 * lam - 3) ^ 2 ≥ -1) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq'
        (by ring)
    linarith only [hcs, hp2, neg_abs_le ((4 * lam - 6) * (j : ℝ) * ⟪p, q⟫_ℝ)]
  have h1 := mul_le_mul_of_nonneg_left hquad (Real.exp_pos (lam * t * (j : ℝ))).le
  have h2 : -(2 * Real.exp (lam * t * (j : ℝ)) * |⟪p, ns⟫_ℝ|) ≤
      Real.exp (lam * t * (j : ℝ)) * (2 * ⟪p, ns⟫_ℝ) :=
    ((mul_le_mul_of_nonneg_left (neg_abs_le ⟪p, ns⟫_ℝ)
      (mul_nonneg zero_le_two (Real.exp_pos (lam * t * (j : ℝ))).le)).trans_eq
      (by ring)).trans_eq' (by ring)
  linarith only [h1, h2, h_inner]

/-- Proposition 4.3 and Proposition 4.1 (ii): universal quantitative second-derivative convexity
estimate. -/
theorem prop_localTheory_convexity :
    ∃ lam₀ ∈ Set.Ioo (1 : ℝ) 2, 3 / 2 ≤ lam₀ ∧ ∃ δ₀ > 0,
      ∀ lam ∈ Set.Ioo lam₀ 2, ∀ δ ∈ Set.Ioo 0 δ₀,
      ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ A : ℝ, 0 < A ∧
      ∀ (d : ℕ) (s σ : ℝ) (hσ : (d : ℝ) / 2 + 6 < σ)
        (hs_lo : (d : ℝ) / 2 < s) (hs_hi : s ≤ σ - 6)
        (t₁ T : ℝ) (ht₁ : 0 < t₁) (ht₁T : t₁ < T),
      ∃ C > 0,
      ∀ (T₀ : ℝ) (_hT₀ : 0 ≤ T₀) (hT₀t₁ : T₀ ≤ t₁)
        (K : ℝ) (hK : 1 ≤ K) (J j : ℕ) (hJ : 1 ≤ J) (hj : j ≤ J)
        (u : ℝ → Hdot d σ),
        IsMildSolutionOn d σ hσ T₀ T u →
        (∀ t ∈ Set.Icc T₀ T, ‖u t‖ ≤ K) →
        ∀ t ∈ Set.Icc t₁ T,
          shellEnergySecondDeriv d σ s lam hσ hs_hi j t (u t) ≥
            Real.exp (lam * t * (j : ℝ)) *
              ‖projShell j (Hdot.embed (by linarith : s ≤ σ - 1)
                (nseBOn (by linarith) (u t)))‖ ^ 2 -
            (j : ℝ) ^ 2 * Real.exp (lam * t * (j : ℝ)) *
              ‖projShell j (Hdot.embed (by linarith : s ≤ σ) (u t))‖ ^ 2 -
            Real.exp (-δ * t * (J : ℝ)) * xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ - 1)
              (nseBOn (by linarith) (u t))) ^ 2 -
            xNorm d s lam t J (Hdot.embed (by linarith : s ≤ σ) (u t)) ^ A -
            C * K ^ 4 * Real.exp ((lam - 1 - η) * (J : ℝ) * t) := by
  refine ⟨lam₀_localTheory, ⟨by rw [lam₀_localTheory_def]; norm_num,
      by rw [lam₀_localTheory_def]; norm_num⟩, by rw [lam₀_localTheory_def]; norm_num,
    δ₀_localTheory, by rw [δ₀_localTheory_def]; norm_num, fun lam hlam δ hδ ↦
      ⟨η_localTheory, ⟨by rw [η_localTheory_def]; norm_num, by rw [η_localTheory_def]; norm_num⟩,
        A_localTheory, by rw [A_localTheory_def]; norm_num,
        fun d s σ hσ hs_lo hs_hi t₁ T ht₁ ht₁T ↦ ?_⟩⟩
  obtain ⟨C, hC, hconv⟩ := localTheory_convexity hlam hδ hσ hs_lo hs_hi ht₁ ht₁T
  exact ⟨C, hC, fun T₀ hT₀ hT₀t₁ K hK J j hJ hj u hu huK t ht ↦
    hconv hT₀ hT₀t₁ hK hJ hj u hu huK t ht⟩

end Papers.arxiv_2610_23591
