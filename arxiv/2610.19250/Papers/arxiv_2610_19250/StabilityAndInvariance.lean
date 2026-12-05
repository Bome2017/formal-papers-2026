module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.ErrorCertificate

/-!
# Hurwitz Stability, Transverse Contraction, and Invariant Manifolds

Formalizes Remark 3 of Luis Pabon, Johannes Köhler, Revant Kasichainula, and
Marco Pavone, *Full-Order Safety for Nonlinear Reduced-Order MPC* (`arXiv:2610.19250v1`):

1. **Hurwitz Stability and Ultimate Bounds**:
   `isHurwitzStable_rateMatrix_iff`, `equilibriumRadius`, `equilibriumRadius_nonneg`,
   `mulVec_equilibriumRadius_add_eq_zero`, `comparison_box_invariant_of_hurwitz`,
   `comparison_le_equilibriumRadius_add_exp_of_hurwitz`, and
   `comparison_ultimatelyBounded_of_hurwitz`.
2. **Invariant Manifolds and Upper-Triangular Rate Matrices**:
   `IsAutonomousInvariantManifold`, `IsAutonomousInvariantManifold.transverseDrift_zero`,
   `IsAutonomousInvariantManifold.transverseResidual_zero`,
   `IsAutonomousInvariantManifold.norm_transverseDrift_sub_zero_le`, and
   `isHurwitzStable_rateMatrix_of_zero_coupling_iff`.
3. **Transverse Radius Boundedness When $M$ Is Not Hurwitz**:
   necessity of $\mu_\perp < 0$ (`comparison_transverse_noncontraction_of_muPerp_nonneg`),
   non-sufficiency of $\mu_\perp < 0$ alone (`exists_muPerp_neg_noncontraction_witness`),
   single-interval transverse contraction (`comparison_transverse_contraction_of_interval_bound`),
   and multi-update carried transverse radius boundedness
   (`carried_transverse_radius_bounded_of_contraction`).

## Main declarations

* `Papers.arxiv_2610_19250.isHurwitzStable_rateMatrix_iff`,
  `Papers.arxiv_2610_19250.equilibriumRadius`,
  `Papers.arxiv_2610_19250.equilibriumRadius_nonneg`,
  `Papers.arxiv_2610_19250.comparison_box_invariant_of_hurwitz`,
  `Papers.arxiv_2610_19250.comparison_le_equilibriumRadius_add_exp_of_hurwitz`,
  `Papers.arxiv_2610_19250.comparison_ultimatelyBounded_of_hurwitz`.
* `Papers.arxiv_2610_19250.IsAutonomousInvariantManifold`,
  `Papers.arxiv_2610_19250.IsAutonomousInvariantManifold.norm_transverseDrift_sub_zero_le`,
  `Papers.arxiv_2610_19250.isHurwitzStable_rateMatrix_of_zero_coupling_iff`.
* `Papers.arxiv_2610_19250.comparison_transverse_noncontraction_of_muPerp_nonneg`,
  `Papers.arxiv_2610_19250.exists_muPerp_neg_noncontraction_witness`,
  `Papers.arxiv_2610_19250.comparison_transverse_contraction_of_interval_bound`,
  `Papers.arxiv_2610_19250.carried_transverse_radius_bounded_of_contraction`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section III-B,
  Remark 3 `\label{rem:M}` (lines 275--280).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set

/-! ### 1. Hurwitz Stability and Ultimate Bounds -/
section HurwitzStability

/-- Hurwitz stability criterion for $M(z, u)$: when $\gamma_{\parallel\perp} \ge 0$ and
$\gamma_{\perp\parallel} \ge 0$, $M(z, u)$ is Hurwitz stable iff $\mu_\parallel < 0$,
$\mu_\perp < 0$, and $\gamma_{\parallel\perp}\gamma_{\perp\parallel} < \mu_\parallel \mu_\perp$. -/
theorem isHurwitzStable_rateMatrix_iff {Z U : Type*}
    {μPar γParPerp γPerpPar μPerp : Z → U → ℝ} {z : Z} {u : U}
    (hParPerp : 0 ≤ γParPerp z u) (hPerpPar : 0 ≤ γPerpPar z u) :
    (rateMatrix μPar γParPerp γPerpPar μPerp z u).IsHurwitzStable ↔ μPar z u < 0 ∧ μPerp z u < 0 ∧
        γParPerp z u * γPerpPar z u < μPar z u * μPerp z u :=
  (isMetzler_rateMatrix hParPerp hPerpPar).isHurwitzStable_fin_two_iff

/-- Steady-state / ultimate comparison radius $\rho_\infty := -\bar{M}^{-1}\bar{b}$. -/
noncomputable def equilibriumRadius (MBar : Matrix (Fin 2) (Fin 2) ℝ) (bBar : Fin 2 → ℝ) :
    Fin 2 → ℝ := (-MBar⁻¹) *ᵥ bBar

/-- Definitional unfolding of `equilibriumRadius`. -/
theorem equilibriumRadius_def (MBar : Matrix (Fin 2) (Fin 2) ℝ) (bBar : Fin 2 → ℝ) :
    equilibriumRadius MBar bBar = (-MBar⁻¹) *ᵥ bBar := rfl

/-- When $\bar{M}$ is Metzler and Hurwitz stable and $\bar{b} \ge 0$,
$-\bar{M}^{-1}\bar{b} \ge 0$. -/
theorem equilibriumRadius_nonneg {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar : Fin 2 → ℝ}
    (hM : MBar.IsMetzler) (hH : MBar.IsHurwitzStable) (hb : 0 ≤ bBar) :
    0 ≤ equilibriumRadius MBar bBar := fun i ↦ by
  rw [equilibriumRadius_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM.neg_inv_nonneg_fin_two hH i j) (hb j)

/-- For Hurwitz stable $\bar{M}$, $\bar{M}(-\bar{M}^{-1}\bar{b}) + \bar{b} = 0$. -/
theorem mulVec_equilibriumRadius_add_eq_zero {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar : Fin 2 → ℝ}
    (hH : MBar.IsHurwitzStable) : MBar *ᵥ equilibriumRadius MBar bBar + bBar = 0 := by
  rw [equilibriumRadius_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv MBar hH.isUnit_det, Matrix.one_mulVec, neg_add_cancel]

/-- **Forward box invariance $[0, -\bar{M}^{-1}\bar{b}]$ under a Hurwitz constant bound**. -/
theorem comparison_box_invariant_of_hurwitz {Z U : Type*}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar : Fin 2 → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ K : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hK : 0 ≤ K) (hH : MBar.IsHurwitzStable) (hρ : IsComparisonTrajectory M b z u t₀ t₁ ρ)
    (hM_metz : ∀ t ∈ Ico t₀ t₁, (M (z t) (u t)).IsMetzler)
    (hM_bdd : ∀ t ∈ Ico t₀ t₁, ∀ i j, |M (z t) (u t) i j| ≤ K)
    (hM_le : ∀ t ∈ Ico t₀ t₁, ∀ i j, M (z t) (u t) i j ≤ MBar i j)
    (hb_nonneg : ∀ t ∈ Ico t₀ t₁, 0 ≤ b (z t) (u t))
    (hb_le : ∀ t ∈ Ico t₀ t₁, b (z t) (u t) ≤ bBar)
    (hinit_nonneg : 0 ≤ ρ t₀) (hinit_le : ρ t₀ ≤ equilibriumRadius MBar bBar) :
    ∀ t ∈ Icc t₀ t₁, 0 ≤ ρ t ∧ ρ t ≤ equilibriumRadius MBar bBar :=
  ODE.metzler_box_invariant_of_le (M := fun t ↦ M (z t) (u t)) (bVec := fun t ↦ b (z t) (u t))
    (ρ' := fun t ↦ comparisonRHS M b (z t) (u t) (ρ t)) hK hρ.continuousOn
    (fun _ ht i ↦ hρ.hasDerivWithinAt ht i) hM_metz hM_bdd hM_le hb_nonneg hb_le (fun _ _ ↦ rfl)
    (mulVec_equilibriumRadius_add_eq_zero hH).le hinit_nonneg hinit_le

private noncomputable def hurwitzPosVec (MBar : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  (-MBar⁻¹) *ᵥ ![1, 1]

private lemma mulVec_hurwitzPosVec {MBar : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : MBar.IsHurwitzStable) : MBar *ᵥ hurwitzPosVec MBar = -![1, 1] := by
  rw [hurwitzPosVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv MBar hH.isUnit_det, Matrix.one_mulVec]

private lemma hurwitzPosVec_pos {MBar : Matrix (Fin 2) (Fin 2) ℝ}
    (hMBar : MBar.IsMetzler) (hH : MBar.IsHurwitzStable) (i : Fin 2) :
    0 < hurwitzPosVec MBar i := by
  have hv_nn : 0 ≤ hurwitzPosVec MBar := hMBar.nonneg_of_mulVec_nonpos_fin_two hH
    (by rw [mulVec_hurwitzPosVec hH]; intro j; fin_cases j <;> norm_num)
  obtain ⟨h01, h10⟩ := Matrix.isMetzler_fin_two_iff.mp hMBar
  have hmv := congrFun (mulVec_hurwitzPosVec hH) i
  fin_cases i
  · change 0 < hurwitzPosVec MBar 0
    change (MBar *ᵥ hurwitzPosVec MBar) 0 = (-![1, 1] : Fin 2 → ℝ) 0 at hmv
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero] at hmv
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (hv_nn 0), mul_zero, zero_add] at hmv
    linarith [mul_nonneg h01 (hv_nn 1)]
  · change 0 < hurwitzPosVec MBar 1
    change (MBar *ᵥ hurwitzPosVec MBar) 1 = (-![1, 1] : Fin 2 → ℝ) 1 at hmv
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] at hmv
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (hv_nn 1), mul_zero, add_zero] at hmv
    linarith [mul_nonneg h10 (hv_nn 0)]

private noncomputable def hurwitzDecayRate (MBar : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  1 / max (hurwitzPosVec MBar 0) (hurwitzPosVec MBar 1)

private noncomputable def hurwitzExcessScale (MBar : Matrix (Fin 2) (Fin 2) ℝ)
    (bBar ρ₀ : Fin 2 → ℝ) : ℝ :=
  max 0 (max ((ρ₀ 0 - equilibriumRadius MBar bBar 0) / hurwitzPosVec MBar 0)
    ((ρ₀ 1 - equilibriumRadius MBar bBar 1) / hurwitzPosVec MBar 1))

private lemma comparison_le_hurwitzUpper_aux {Z U : Type*}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar : Fin 2 → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hMBar : MBar.IsMetzler) (hH : MBar.IsHurwitzStable) (hbBar : 0 ≤ bBar)
    (hρ : IsComparisonTrajectory M b z u t₀ t₁ ρ)
    (hM_metz : ∀ t ∈ Ico t₀ t₁, (M (z t) (u t)).IsMetzler)
    (hM_le : ∀ t ∈ Ico t₀ t₁, ∀ i j, M (z t) (u t) i j ≤ MBar i j)
    (hb_le : ∀ t ∈ Ico t₀ t₁, b (z t) (u t) ≤ bBar) :
    ∀ t ∈ Icc t₀ t₁, ∀ i, ρ t i ≤ equilibriumRadius MBar bBar i +
      (hurwitzExcessScale MBar bBar (ρ t₀) * max (hurwitzPosVec MBar 0) (hurwitzPosVec MBar 1)) *
        Real.exp (-hurwitzDecayRate MBar * (t - t₀)) := by
  let v := hurwitzPosVec MBar; let vmax := max (v 0) (v 1)
  let α := hurwitzDecayRate MBar; let c := hurwitzExcessScale MBar bBar (ρ t₀)
  have hv0 : 0 < v 0 := hurwitzPosVec_pos hMBar hH 0
  have hv1 : 0 < v 1 := hurwitzPosVec_pos hMBar hH 1
  have hvmax : 0 < vmax := lt_max_of_lt_left hv0
  have hvi_le (i : Fin 2) : v i ≤ vmax := by
    fin_cases i; · exact le_max_left (v 0) (v 1)
    · exact le_max_right (v 0) (v 1)
  have hc_nn : 0 ≤ c := le_max_left _ _
  let w : ℝ → (Fin 2 → ℝ) := fun t i ↦
    equilibriumRadius MBar bBar i + c * Real.exp (-α * (t - t₀)) * v i
  let w' : ℝ → (Fin 2 → ℝ) := fun t i ↦ -α * c * Real.exp (-α * (t - t₀)) * v i
  let K : ℝ := max 0 (max (max (MBar 0 0) (MBar 0 1)) (max (MBar 1 0) (MBar 1 1)))
  have hMBar_K (i j : Fin 2) : MBar i j ≤ K := by
    fin_cases i <;> fin_cases j
    · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
    · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hw_deriv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivWithinAt (fun s ↦ w s i) (w' t i) (Ici t) t := fun t _ i ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-α * (s - t₀)))
        (Real.exp (-α * (t - t₀)) * -α) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul (-α)).exp
    refine (((hasDerivAt_const t (equilibriumRadius MBar bBar i)).add
      ((hexp.const_mul c).mul_const (v i))).hasDerivWithinAt).congr_deriv ?_
    dsimp [w']; ring
  have hw_ge : ∀ t ∈ Ico t₀ t₁, M (z t) (u t) *ᵥ w t + b (z t) (u t) ≤ w' t := fun t ht i ↦ by
    have hw_nn : ∀ j, 0 ≤ w t j := fun j ↦ add_nonneg (equilibriumRadius_nonneg hMBar hH hbBar j)
      (mul_nonneg (mul_nonneg hc_nn (Real.exp_nonneg _)) (hurwitzPosVec_pos hMBar hH j).le)
    have hle1 : (M (z t) (u t) *ᵥ w t + b (z t) (u t)) i ≤ (MBar *ᵥ w t + bBar) i := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact add_le_add (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hM_le t ht i j) (hw_nn j)) (hb_le t ht i)
    have hw_decomp : w t = equilibriumRadius MBar bBar +
        (c * Real.exp (-α * (t - t₀))) • v := by ext j; simp [w, mul_assoc]
    have hMBar_w : (MBar *ᵥ w t + bBar) i = -(c * Real.exp (-α * (t - t₀))) := by
      have hvec : MBar *ᵥ w t + bBar = (MBar *ᵥ equilibriumRadius MBar bBar + bBar) +
          (c * Real.exp (-α * (t - t₀))) • (MBar *ᵥ v) := by
        rw [hw_decomp, Matrix.mulVec_add, Matrix.mulVec_smul]; abel
      have hvi := congrFun hvec i
      rw [mulVec_equilibriumRadius_add_eq_zero hH, mulVec_hurwitzPosVec hH] at hvi
      fin_cases i <;> simpa [v] using hvi
    have hαv : α * v i ≤ 1 := by
      change (1 / vmax) * v i ≤ 1; rw [one_div_mul_eq_div, div_le_one hvmax]; exact hvi_le i
    have hcexp_nn : 0 ≤ c * Real.exp (-α * (t - t₀)) := mul_nonneg hc_nn (Real.exp_nonneg _)
    have hle2 : -(c * Real.exp (-α * (t - t₀))) ≤ w' t i := by
      dsimp [w']; nlinarith [mul_le_mul_of_nonneg_left hαv hcexp_nn]
    exact hle1.trans (hMBar_w ▸ hle2)
  have hinit : ρ t₀ ≤ w t₀ := fun i ↦ by
    dsimp [w]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    fin_cases i
    · change ρ t₀ 0 ≤ equilibriumRadius MBar bBar 0 + c * v 0
      have hc0 : (ρ t₀ 0 - equilibriumRadius MBar bBar 0) / v 0 ≤ c :=
        le_max_of_le_right (le_max_left _ _)
      linarith [(div_le_iff₀ hv0).mp hc0]
    · change ρ t₀ 1 ≤ equilibriumRadius MBar bBar 1 + c * v 1
      have hc1 : (ρ t₀ 1 - equilibriumRadius MBar bBar 1) / v 1 ≤ c :=
        le_max_of_le_right (le_max_right _ _)
      linarith [(div_le_iff₀ hv1).mp hc1]
  have hcomp := ODE.metzler_comparison_le_of_le (M := fun t ↦ M (z t) (u t))
    (bVec := fun t ↦ b (z t) (u t)) (v := ρ) (ρ := w)
    (v' := fun t ↦ comparisonRHS M b (z t) (u t) (ρ t)) (ρ' := w') (le_max_left 0 _)
    hρ.continuousOn (fun i ↦ by dsimp [w]; fun_prop)
    (fun _ ht i ↦ hρ.hasDerivWithinAt ht i) hw_deriv hM_metz
    (fun t ht i j ↦ (hM_le t ht i j).trans (hMBar_K i j)) (fun _ _ ↦ le_rfl) hw_ge hinit
  intro t ht i; refine (hcomp t ht i).trans ?_; dsimp [w]
  have hcexp_nn : 0 ≤ c * Real.exp (-α * (t - t₀)) := mul_nonneg hc_nn (Real.exp_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (hvi_le i) hcexp_nn]

/-- **Exponential transient bound toward $-\bar{M}^{-1}\bar{b}$ on $[t_0, t_1]$**: for any
initial comparison vector $\rho(t_0)$ (without requiring $\rho(t_0) \le -\bar{M}^{-1}\bar{b}$),
dominating $M(z, u) \le \bar{M}$ and $b(z, u) \le \bar{b}$ with Metzler Hurwitz $\bar{M}$ and
$\bar{b} \ge 0$ yields horizon-independent constants $\alpha > 0$ and $C \ge 0$ (depending only on
$\bar{M}$, $\bar{b}$, and $\rho(t_0)$) such that $\rho(t)_i \le (-\bar{M}^{-1}\bar{b})_i +
C e^{-\alpha(t - t_0)}$ for all $t \in [t_0, t_1]$. -/
theorem comparison_le_equilibriumRadius_add_exp_of_hurwitz {Z U : Type*}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar : Fin 2 → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hMBar : MBar.IsMetzler) (hH : MBar.IsHurwitzStable) (hbBar : 0 ≤ bBar)
    (hρ : IsComparisonTrajectory M b z u t₀ t₁ ρ)
    (hM_metz : ∀ t ∈ Ico t₀ t₁, (M (z t) (u t)).IsMetzler)
    (hM_le : ∀ t ∈ Ico t₀ t₁, ∀ i j, M (z t) (u t) i j ≤ MBar i j)
    (hb_le : ∀ t ∈ Ico t₀ t₁, b (z t) (u t) ≤ bBar) :
    ∃ α > 0, ∃ C ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ i,
      ρ t i ≤ equilibriumRadius MBar bBar i + C * Real.exp (-α * (t - t₀)) := by
  have hvmax : 0 < max (hurwitzPosVec MBar 0) (hurwitzPosVec MBar 1) :=
    lt_max_of_lt_left (hurwitzPosVec_pos hMBar hH 0)
  refine ⟨hurwitzDecayRate MBar, one_div_pos.mpr hvmax,
    hurwitzExcessScale MBar bBar (ρ t₀) * max (hurwitzPosVec MBar 0) (hurwitzPosVec MBar 1),
    mul_nonneg (le_max_left _ _) hvmax.le,
    comparison_le_hurwitzUpper_aux hMBar hH hbBar hρ hM_metz hM_le hb_le⟩

/-- **Ultimate boundedness of $\rho(t)$ by $-\bar{M}^{-1}\bar{b}$ on $[t_0, \infty)$ under a
Hurwitz constant bound**: if $\bar{M}$ is Metzler and Hurwitz stable, $\bar{b} \ge 0$, and
$M(z(t), u(t)) \le \bar{M}$ and $b(z(t), u(t)) \le \bar{b}$ hold for all $t \ge t_0$, then from
any initial comparison vector $\rho(t_0)$ the excess above $-\bar{M}^{-1}\bar{b}$ decays
exponentially on $[t_0, \infty)$ and $\rho(t)$ is ultimately bounded by $-\bar{M}^{-1}\bar{b}$
(for every $\varepsilon > 0$ there exists $T \ge t_0$ such that $\rho(t)_i \le
(-\bar{M}^{-1}\bar{b})_i + \varepsilon$ for all $t \ge T$). -/
theorem comparison_ultimatelyBounded_of_hurwitz {Z U : Type*}
    {M : Z → U → Matrix (Fin 2) (Fin 2) ℝ} {b : Z → U → (Fin 2 → ℝ)}
    {MBar : Matrix (Fin 2) (Fin 2) ℝ} {bBar : Fin 2 → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {t₀ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hMBar : MBar.IsMetzler) (hH : MBar.IsHurwitzStable) (hbBar : 0 ≤ bBar)
    (hρ : ∀ t₁ ≥ t₀, IsComparisonTrajectory M b z u t₀ t₁ ρ)
    (hM_metz : ∀ t ≥ t₀, (M (z t) (u t)).IsMetzler)
    (hM_le : ∀ t ≥ t₀, ∀ i j, M (z t) (u t) i j ≤ MBar i j)
    (hb_le : ∀ t ≥ t₀, b (z t) (u t) ≤ bBar) :
    (∃ α > 0, ∃ C ≥ 0, ∀ t ≥ t₀, ∀ i,
      ρ t i ≤ equilibriumRadius MBar bBar i + C * Real.exp (-α * (t - t₀))) ∧
    ∀ ε > 0, ∃ T ≥ t₀, ∀ t ≥ T, ∀ i, ρ t i ≤ equilibriumRadius MBar bBar i + ε := by
  have hvmax : 0 < max (hurwitzPosVec MBar 0) (hurwitzPosVec MBar 1) :=
    lt_max_of_lt_left (hurwitzPosVec_pos hMBar hH 0)
  let α := hurwitzDecayRate MBar
  let C := hurwitzExcessScale MBar bBar (ρ t₀) * max (hurwitzPosVec MBar 0) (hurwitzPosVec MBar 1)
  have hα : 0 < α := one_div_pos.mpr hvmax
  have hexp_bound : ∀ t ≥ t₀, ∀ i, ρ t i ≤ equilibriumRadius MBar bBar i +
      C * Real.exp (-α * (t - t₀)) := fun t ht i ↦
    comparison_le_hurwitzUpper_aux hMBar hH hbBar (hρ t ht)
      (fun s hs ↦ hM_metz s hs.1) (fun s hs ↦ hM_le s hs.1) (fun s hs ↦ hb_le s hs.1)
      t ⟨ht, le_rfl⟩ i
  refine ⟨⟨α, hα, C, mul_nonneg (le_max_left _ _) hvmax.le, hexp_bound⟩, fun ε hε ↦ ?_⟩
  have hlim : Filter.Tendsto (fun s : ℝ ↦ C * Real.exp (-α * s)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul C
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max t₀ (t₀ + S), le_max_left _ _, fun t ht i ↦ ?_⟩
  have htS : S ≤ t - t₀ := by linarith [(le_max_right t₀ (t₀ + S)).trans ht]
  have hlt : |C * Real.exp (-α * (t - t₀))| < ε := by simpa [Real.dist_eq] using hS (t - t₀) htS
  linarith [hexp_bound t ((le_max_left _ _).trans ht) i, le_abs_self (C * Real.exp (-α * (t - t₀)))]

end HurwitzStability

/-! ### 2. Autonomous Invariant Manifolds -/
section InvariantManifolds

section
variable {X Z U : Type*} [Zero U] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The approximation manifold $\Phi(Z)$ is **autonomously invariant** under $F(\cdot, 0)$ if
$Q(\zeta) F(\Phi(\zeta), 0) = 0$ for all $\zeta \in Z$. -/
def IsAutonomousInvariantManifold (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) : Prop :=
  ∀ ζ : Z, obliqueProj P Φ ζ (F (Φ ζ) 0) = 0

/-- Definitional unfolding of `IsAutonomousInvariantManifold`. -/
theorem isAutonomousInvariantManifold_def (P : X →L[ℝ] Z) (Φ : Z → X) (F : X → U → X) :
    IsAutonomousInvariantManifold P Φ F = (∀ ζ : Z, obliqueProj P Φ ζ (F (Φ ζ) 0) = 0) := rfl

@[simp, grind =]
theorem isAutonomousInvariantManifold_iff {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} :
    IsAutonomousInvariantManifold P Φ F ↔ ∀ ζ : Z, obliqueProj P Φ ζ (F (Φ ζ) 0) = 0 := Iff.rfl

/-- On an autonomously invariant manifold, $g_\perp(z, 0, e_\parallel, 0) = 0$ for all $z,
e_\parallel \in Z$. -/
theorem IsAutonomousInvariantManifold.transverseDrift_zero {P : X →L[ℝ] Z} {Φ : Z → X}
    {F : X → U → X} (hInv : IsAutonomousInvariantManifold P Φ F) (z ePar : Z) :
    transverseDrift P Φ F z 0 ePar 0 = 0 := by simpa [transverseDrift_def] using hInv (z + ePar)

/-- On an autonomously invariant manifold, the autonomous transverse residual $g_\perp(z, 0, 0,
0)$ vanishes. -/
theorem IsAutonomousInvariantManifold.transverseResidual_zero {P : X →L[ℝ] Z} {Φ : Z → X}
    {F : X → U → X} (hInv : IsAutonomousInvariantManifold P Φ F) (z : Z) :
    transverseResidual P Φ F z 0 = 0 := hInv.transverseDrift_zero z 0

/-- On an autonomously invariant manifold, the tangential-to-transverse coupling increment at zero
input satisfies $\|g_\perp(z, 0, e_\parallel, 0) - g_\perp(z, 0, 0, 0)\| \le 0 \cdot
\|e_\parallel\|$, certifying $\gamma_{\perp\parallel}(z, 0) = 0$. -/
theorem IsAutonomousInvariantManifold.norm_transverseDrift_sub_zero_le {P : X →L[ℝ] Z} {Φ : Z → X}
    {F : X → U → X} (hInv : IsAutonomousInvariantManifold P Φ F) (z ePar : Z) :
    ‖transverseDrift P Φ F z 0 ePar 0 - transverseDrift P Φ F z 0 0 0‖ ≤ 0 * ‖ePar‖ := by
  rw [hInv.transverseDrift_zero, hInv.transverseDrift_zero, sub_self, norm_zero, zero_mul]

end

/-- **Upper-triangular Hurwitz stability on an invariant manifold**: when
$\gamma_{\perp\parallel}(z, 0) = 0$ and $\gamma_{\parallel\perp}(z, 0) \ge 0$, $M(z, 0)$ is Hurwitz
stable iff $\mu_\parallel(z, 0) < 0$ and $\mu_\perp(z, 0) < 0$. -/
theorem isHurwitzStable_rateMatrix_of_zero_coupling_iff {Z U : Type*} [Zero U]
    {μPar γParPerp γPerpPar μPerp : Z → U → ℝ}
    {z : Z} (hParPerp : 0 ≤ γParPerp z 0) (hPerpPar : γPerpPar z 0 = 0) :
    (rateMatrix μPar γParPerp γPerpPar μPerp z 0).IsHurwitzStable ↔
      μPar z 0 < 0 ∧ μPerp z 0 < 0 := by
  rw [isHurwitzStable_rateMatrix_iff hParPerp hPerpPar.symm.le, hPerpPar, mul_zero]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, mul_pos_of_neg_of_neg h1 h2⟩⟩

end InvariantManifolds

/-! ### 3. Carried Transverse Radius Contraction and Non-Hurwitz Systems -/
section TransverseContraction

/-- **Necessity of negative transverse rate $\mu_\perp < 0$ for carried transverse contraction**:
along a nonnegative comparison trajectory $\dot{\rho} = M(z, u)\rho + b(z, u)$ with Metzler
$M(z, u)$ and $b_\perp(z, u) \ge 0$, if $\mu_\perp(z(t), u(t)) \ge 0$ on $[t_0, t_1)$, then the
carried transverse radius cannot contract: $\rho_1(t_0) \le \rho_1(t)$ for all
$t \in [t_0, t_1]$. -/
theorem comparison_transverse_noncontraction_of_muPerp_nonneg {Z U : Type*}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {t₀ t₁ : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hρ : IsComparisonTrajectory (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) z u t₀ t₁ ρ)
    (hγPerpPar : ∀ t ∈ Ico t₀ t₁, 0 ≤ γPerpPar (z t) (u t))
    (hμPerp : ∀ t ∈ Ico t₀ t₁, 0 ≤ μPerp (z t) (u t))
    (hbPerp : ∀ t ∈ Ico t₀ t₁, 0 ≤ bPerp (z t) (u t))
    (hρ_nn : ∀ t ∈ Ico t₀ t₁, 0 ≤ ρ t) :
    ∀ t ∈ Icc t₀ t₁, ρ t₀ 1 ≤ ρ t 1 := by
  let w' : ℝ → (Fin 1 → ℝ) := fun t _ ↦ comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp)
    (forcingVec bPar bPerp) (z t) (u t) (ρ t) 1
  have hcomp := ODE.metzler_comparison_le_of_le (ι := Fin 1) (K := 0) (a := t₀) (b := t₁)
    (M := fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (bVec := fun _ ↦ (0 : Fin 1 → ℝ))
    (v := fun _ _ ↦ ρ t₀ 1) (ρ := fun t _ ↦ ρ t 1) (v' := fun _ ↦ (0 : Fin 1 → ℝ)) (ρ' := w')
    le_rfl (fun _ ↦ continuousOn_const) (fun _ ↦ hρ.continuousOn 1)
    (fun t _ _ ↦ hasDerivWithinAt_const t (Ici t) (ρ t₀ 1))
    (fun t ht _ ↦ hρ.hasDerivWithinAt ht 1)
    (fun _ _ i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij)
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by simp [Matrix.zero_mulVec])
    (fun t ht i ↦ by
      have hnn : 0 ≤ w' t 0 := by
        simp only [w', comparisonRHS_rateMatrix_one]
        exact add_nonneg (add_nonneg (mul_nonneg (hγPerpPar t ht) (hρ_nn t ht 0))
          (mul_nonneg (hμPerp t ht) (hρ_nn t ht 1))) (hbPerp t ht)
      fin_cases i; simpa [Matrix.zero_mulVec] using hnn) (fun _ ↦ le_rfl)
  exact fun t ht ↦ hcomp t ht 0

/-- **Non-sufficiency of $\mu_\perp < 0$ alone for transverse contraction**: there exist a
Metzler rate matrix $M$ with $\mu_\perp = -1 < 0$, forcing vector $b \ge 0$, and nonnegative
comparison solution $\rho(t) \ge 0$ on $[0, 2]$ whose transverse radius strictly grows:
$\rho_1(0) < \rho_1(2)$. -/
theorem exists_muPerp_neg_noncontraction_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (ρ : ℝ → (Fin 2 → ℝ)) (t₁ : ℝ),
      0 < t₁ ∧ M.IsMetzler ∧ M 1 1 < 0 ∧ 0 ≤ b ∧ (∀ t ≥ 0, 0 ≤ ρ t) ∧
      IsComparisonTrajectory (fun _ _ : Unit ↦ M) (fun _ _ : Unit ↦ b)
        (fun _ ↦ ()) (fun _ ↦ ()) 0 t₁ ρ ∧ ρ 0 1 < ρ t₁ 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2, -1]
  let b : Fin 2 → ℝ := ![1, 0]
  let ρ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t, 2 * t - 2 + 3 * Real.exp (-t)]
  refine ⟨M, b, ρ, 2, by norm_num,
    Matrix.isMetzler_fin_two_iff.mpr ⟨by norm_num [M], by norm_num [M]⟩,
    by norm_num [M], fun i ↦ by fin_cases i <;> norm_num [b], fun t ht i ↦ ?_,
    ⟨fun i ↦ ?_, fun t _ i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · simpa [ρ] using ht
    · change 0 ≤ 2 * t - 2 + 3 * Real.exp (-t)
      by_cases ht1 : t ≤ 1
      · have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        nlinarith
      · have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
        linarith
  · fin_cases i
    · change ContinuousOn (fun s ↦ s) (Icc 0 2); fun_prop
    · change ContinuousOn (fun s ↦ 2 * s - 2 + 3 * Real.exp (-s)) (Icc 0 2); fun_prop
  · fin_cases i
    · have hd : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [comparisonRHS_def]
      simp [M, b, ρ]
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * s - 2 + 3 * Real.exp (-s))
          (2 - 3 * Real.exp (-t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 2) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 2
        convert hlin.add (hexp.const_mul (3 : ℝ)) using 1
        ring
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [comparisonRHS_def]
      simp [M, b, ρ]
      ring
  · have h0 : ρ 0 1 = 1 := by simp [ρ]; norm_num
    have h2 : ρ 2 1 = 2 + 3 * Real.exp (-2) := by simp [ρ]; ring
    have hexp : 0 < Real.exp (-2) := Real.exp_pos _
    linarith

/-- **Single-interval transverse contraction when $\mu_\perp \le -\alpha_\perp < 0$ outweighs
coupling and forcing**: on $[0, \delta]$, if $\mu_\perp(z(\tau), u(\tau)) \le -\alpha_\perp < 0$,
$\gamma_{\perp\parallel}(z(\tau), u(\tau))\rho_0(\tau) + b_\perp(z(\tau), u(\tau)) \le c_\perp$,
and $\rho_1(\tau) \ge 0$ on $[0, \delta)$, then
$\rho_1(\tau) \le e^{-\alpha_\perp \tau}\rho_1(0) + (1 - e^{-\alpha_\perp \tau})
(c_\perp / \alpha_\perp)$ for all $\tau \in [0, \delta]$. In particular, $\rho_1(\delta) \le
\rho_1(0)$ whenever $c_\perp \le \alpha_\perp \rho_1(0)$. -/
theorem comparison_transverse_contraction_of_interval_bound {Z U : Type*}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {z : ℝ → Z} {u : ℝ → U} {δ αPerp cPerp : ℝ} {ρ : ℝ → (Fin 2 → ℝ)}
    (hδ : 0 ≤ δ) (hα : 0 < αPerp)
    (hρ : IsComparisonTrajectory (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) z u 0 δ ρ)
    (hμPerp : ∀ τ ∈ Ico 0 δ, μPerp (z τ) (u τ) ≤ -αPerp)
    (hCoupling : ∀ τ ∈ Ico 0 δ,
      γPerpPar (z τ) (u τ) * ρ τ 0 + bPerp (z τ) (u τ) ≤ cPerp)
    (hρ_nn : ∀ τ ∈ Ico 0 δ, 0 ≤ ρ τ 1) :
    (∀ τ ∈ Icc 0 δ, ρ τ 1 ≤ Real.exp (-αPerp * τ) * ρ 0 1 +
      (1 - Real.exp (-αPerp * τ)) * (cPerp / αPerp)) ∧
    (cPerp ≤ αPerp * ρ 0 1 → ρ δ 1 ≤ ρ 0 1) := by
  let w : ℝ → (Fin 1 → ℝ) := fun τ _ ↦
    Real.exp (-αPerp * τ) * ρ 0 1 + (1 - Real.exp (-αPerp * τ)) * (cPerp / αPerp)
  let w' : ℝ → (Fin 1 → ℝ) := fun τ _ ↦ -αPerp * w τ 0 + cPerp
  have hw_deriv : ∀ τ ∈ Ico 0 δ, ∀ i : Fin 1,
      HasDerivWithinAt (fun s ↦ w s i) (w' τ i) (Ici τ) τ := fun τ _ i ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-αPerp * s))
        (Real.exp (-αPerp * τ) * -αPerp) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-αPerp)).exp
    have hd := (hexp.mul_const (ρ 0 1)).add
      (((hasDerivAt_const τ (1 : ℝ)).sub hexp).mul_const (cPerp / αPerp))
    fin_cases i
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp [w', w]; field_simp [hα.ne']; ring
  have hcomp := ODE.metzler_comparison_le_of_le (ι := Fin 1) (K := 0) (a := 0) (b := δ)
    (M := fun _ ↦ (-αPerp : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (bVec := fun _ _ ↦ cPerp)
    (v := fun τ _ ↦ ρ τ 1) (ρ := w)
    (v' := fun τ _ ↦ comparisonRHS (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) (z τ) (u τ) (ρ τ) 1)
    (ρ' := w') le_rfl (fun _ ↦ hρ.continuousOn 1) (fun _ ↦ by dsimp [w]; fun_prop)
    (fun τ hτ _ ↦ hρ.hasDerivWithinAt hτ 1) hw_deriv
    (fun _ _ i j hij ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact absurd rfl hij)
    (fun _ _ i j ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith)
    (fun τ hτ i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [comparisonRHS_rateMatrix_one]
      have hmul : μPerp (z τ) (u τ) * ρ τ 1 ≤ -αPerp * ρ τ 1 :=
        mul_le_mul_of_nonneg_right (hμPerp τ hτ) (hρ_nn τ hτ)
      linarith [hCoupling τ hτ])
    (fun τ _ i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rfl)
    (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp [w])
  have hle : ∀ τ ∈ Icc 0 δ, ρ τ 1 ≤ Real.exp (-αPerp * τ) * ρ 0 1 +
      (1 - Real.exp (-αPerp * τ)) * (cPerp / αPerp) := fun τ hτ ↦ hcomp τ hτ 0
  refine ⟨hle, fun hc ↦ ?_⟩
  have hθ_le : Real.exp (-αPerp * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hc_div : cPerp / αPerp ≤ ρ 0 1 := (div_le_iff₀ hα).mpr (by linarith)
  have hδ_le := hle δ ⟨hδ, le_rfl⟩
  have hcomb : Real.exp (-αPerp * δ) * ρ 0 1 + (1 - Real.exp (-αPerp * δ)) * (cPerp / αPerp) ≤
      Real.exp (-αPerp * δ) * ρ 0 1 + (1 - Real.exp (-αPerp * δ)) * ρ 0 1 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hc_div (sub_nonneg.mpr hθ_le))
  linarith

/-- **Multi-update boundedness of the carried transverse radius $\sigma_k$ without Hurwitz
stability of $M$**: under the CoRE-MPC update $\sigma_{k+1} = \rho_{k, 1}(\delta)$, if on every
sampling interval $[0, \delta)$ the transverse contraction rate satisfies $\mu_\perp \le
-\alpha_\perp < 0$ and the tangential-to-transverse coupling plus residual/disturbance forcing
satisfies $\gamma_{\perp\parallel} \rho_{k, 0} + b_\perp \le c_\perp$, then setting $\theta :=
e^{-\alpha_\perp \delta} \in (0, 1)$, every step satisfies $\sigma_{k+1} \le \theta \sigma_k +
(1 - \theta)(c_\perp / \alpha_\perp)$ and the entire sequence $\sigma_k$ stays uniformly bounded
by $\max(\sigma_0, c_\perp / \alpha_\perp)$. -/
theorem carried_transverse_radius_bounded_of_contraction {Z U : Type*}
    {μPar γParPerp γPerpPar μPerp bPar bPerp : Z → U → ℝ}
    {zPlan : ℕ → ℝ → Z} {uPlan : ℕ → ℝ → U} {ρPlan : ℕ → ℝ → (Fin 2 → ℝ)} {σ : ℕ → ℝ}
    {δ αPerp cPerp : ℝ} (hδ : 0 < δ) (hα : 0 < αPerp)
    (hρ : ∀ k : ℕ, IsComparisonTrajectory (rateMatrix μPar γParPerp γPerpPar μPerp)
      (forcingVec bPar bPerp) (zPlan k) (uPlan k) 0 δ (ρPlan k))
    (hInit : ∀ k : ℕ, ρPlan k 0 1 = σ k) (hNext : ∀ k : ℕ, σ (k + 1) = ρPlan k δ 1)
    (hμPerp : ∀ k : ℕ, ∀ τ ∈ Ico 0 δ, μPerp (zPlan k τ) (uPlan k τ) ≤ -αPerp)
    (hCoupling : ∀ k : ℕ, ∀ τ ∈ Ico 0 δ,
      γPerpPar (zPlan k τ) (uPlan k τ) * ρPlan k τ 0 + bPerp (zPlan k τ) (uPlan k τ) ≤ cPerp)
    (hρ_nn : ∀ k : ℕ, ∀ τ ∈ Ico 0 δ, 0 ≤ ρPlan k τ 1) :
    let θ := Real.exp (-αPerp * δ)
    0 < θ ∧ θ < 1 ∧
      (∀ k : ℕ, σ (k + 1) ≤ θ * σ k + (1 - θ) * (cPerp / αPerp)) ∧
      (∀ k : ℕ, σ k ≤ θ ^ k * σ 0 + (1 - θ ^ k) * (cPerp / αPerp)) ∧
      (∀ k : ℕ, σ k ≤ max (σ 0) (cPerp / αPerp)) := by
  intro θ
  have hθ_pos : 0 < θ := Real.exp_pos _
  have hθ_lt : θ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hstep : ∀ k : ℕ, σ (k + 1) ≤ θ * σ k + (1 - θ) * (cPerp / αPerp) := fun k ↦ by
    have hcon := (comparison_transverse_contraction_of_interval_bound hδ.le hα (hρ k)
      (hμPerp k) (hCoupling k) (hρ_nn k)).1 δ ⟨hδ.le, le_rfl⟩
    rwa [hInit k, ← hNext k] at hcon
  have hpow : ∀ k : ℕ, σ k ≤ θ ^ k * σ 0 + (1 - θ ^ k) * (cPerp / αPerp) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep k
      have h2 : θ * σ k ≤ θ * (θ ^ k * σ 0 + (1 - θ ^ k) * (cPerp / αPerp)) :=
        mul_le_mul_of_nonneg_left ih hθ_pos.le
      rw [pow_succ']
      linarith
  have hmax : ∀ k : ℕ, σ k ≤ max (σ 0) (cPerp / αPerp) := fun k ↦ by
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have h1 := hstep k
      have h2 : θ * σ k ≤ θ * max (σ 0) (cPerp / αPerp) :=
        mul_le_mul_of_nonneg_left ih hθ_pos.le
      have h3 : (1 - θ) * (cPerp / αPerp) ≤ (1 - θ) * max (σ 0) (cPerp / αPerp) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hθ_lt.le)
      linarith
  exact ⟨hθ_pos, hθ_lt, hstep, hpow, hmax⟩

end TransverseContraction

end Papers.arxiv_2610_19250
