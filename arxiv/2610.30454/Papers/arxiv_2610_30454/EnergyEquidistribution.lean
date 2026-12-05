module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Module

/-!
# Symmetric Energy, Energy-Rate Equidistribution, and Monitor Rules

Formalization of Section 3 of Suki Shergill and JF Williams,
*"Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows"*
(`arXiv:2610.30454v1`):

* **Practical symmetric energy & energy--dissipation linkage** (`symEnergy`,
  `abs_symEnergy_sub_half_fderiv_le`, `abs_symEnergy_linkage_le`,
  `abs_abs_symEnergy_sub_energy_le`): Fréchet expansion
  $E_{\mathrm{sym}}^n - E(u^n) = \frac{1}{2} DE(u^n)[u^n - u^{n-1}] + O(\|u^n - u^{n-1}\|^2)$ on
  any normed vector space $X$, and Proposition 1 linking
  $E_{\mathrm{sym}}^n - E(u(t_n))$ along a $C^2$ trajectory to $\frac{1}{2}\Delta t_{n-1}\dot{E}
  (t_n) + O(\Delta t_{n-1}^2)$ and $|E_{\mathrm{sym}}^n - E(u(t_n))|$ under $\dot{E} \le 0$.
* **Continuous equidistribution & asymptotic minimax optimality** (`IsEquidistributingMeshMap`,
  `integral_monitor_comp_meshMap`, `le_sSup_monitor_density_and_eq_iff`,
  `minimax_equidistribution_optimal`): De Boor equidistribution condition
  $g(t(\xi)) t'(\xi) = \int_0^T g(s)\,\mathrm{d}s$, change-of-variables invariance on $[0, 1]$,
  minimax lower bound $\int_0^T g(s)\,\mathrm{d}s \le \sup_{\xi \in [0,1]} g(t(\xi)) t'(\xi)$ with
  equality if and only if $t$ equidistributes $g$, and specialization to monotonically decaying
  energies $\frac{E(0) - E(T)}{2 N}$ (Proposition 2).
* **Adaptive monitor properties, uniform local discrepancy & arclength linkage**
  (`linearRateStep`, `sqrtRateStep`, `combinedMonitor`, `combinedRateStep`, `regRateStep`,
  `arclengthMonitor`, `arclengthStep`, `discreteSymEnergyRate`): Proposition 3, Corollary 1, and
  Proposition 4.

## Main declarations

- `Papers.arxiv_2610_30454.symEnergy`, `Papers.arxiv_2610_30454.symEnergy_def`,
  `Papers.arxiv_2610_30454.symEnergy_self`,
  `Papers.arxiv_2610_30454.abs_symEnergy_sub_half_fderiv_le`,
  `Papers.arxiv_2610_30454.abs_symEnergy_linkage_le`,
  `Papers.arxiv_2610_30454.abs_abs_symEnergy_sub_energy_le`.
- `Papers.arxiv_2610_30454.IsEquidistributingMeshMap`,
  `Papers.arxiv_2610_30454.integral_monitor_comp_meshMap`,
  `Papers.arxiv_2610_30454.le_sSup_monitor_density_and_eq_iff`,
  `Papers.arxiv_2610_30454.minimax_equidistribution_optimal`.
- `Papers.arxiv_2610_30454.linearRateStep`, `Papers.arxiv_2610_30454.sqrtRateStep`,
  `Papers.arxiv_2610_30454.combinedMonitor`,
  `Papers.arxiv_2610_30454.combinedRateStep`, `Papers.arxiv_2610_30454.regRateStep`,
  `Papers.arxiv_2610_30454.arclengthMonitor`,
  `Papers.arxiv_2610_30454.arclengthStep`, `Papers.arxiv_2610_30454.discreteSymEnergyRate`,
  `Papers.arxiv_2610_30454.combinedRateStep_eq_inv_combinedMonitor`,
  `Papers.arxiv_2610_30454.combinedRateStep_regime_split`,
  `Papers.arxiv_2610_30454.combinedRateStep_mul_rate_le`,
  `Papers.arxiv_2610_30454.regRateStep_bounds_and_rate_le`,
  `Papers.arxiv_2610_30454.arclengthStep_eq_regularized`,
  `Papers.arxiv_2610_30454.abs_discreteSymEnergyRate_sub_abs_deriv_le`.

## Source correspondence

From `main.tex` (`arXiv:2610.30454v1`):

- Section 3.1 (`\label{eq:practical-sym-energy}`, lines 424--528): `symEnergy`,
  `abs_symEnergy_sub_half_fderiv_le`, `abs_symEnergy_linkage_le`,
  `abs_abs_symEnergy_sub_energy_le`.
- Section 3.2 (`\label{eq:continuous-equidist}`, lines 529--648): `IsEquidistributingMeshMap`,
  `integral_monitor_comp_meshMap`, `le_sSup_monitor_density_and_eq_iff`,
  `minimax_equidistribution_optimal`.
- Section 3.2--3.2.1 (`\label{prop:monitors}`, lines 649--755): `linearRateStep`,
  `sqrtRateStep`, `combinedMonitor`, `combinedRateStep`, `regRateStep`, `arclengthMonitor`,
  `arclengthStep`, `discreteSymEnergyRate`, `combinedRateStep_eq_inv_combinedMonitor`,
  `combinedRateStep_regime_split`, `combinedRateStep_mul_rate_le`,
  `regRateStep_bounds_and_rate_le`, `arclengthStep_eq_regularized`,
  `abs_discreteSymEnergyRate_expansion_le`, `discreteSymEnergyRate_affine_eq`.

## Formalization Notes

- Section 3.2.1, line 754 (`main.tex`) writes:
  "Note that $D_n = |\dot{E}(t_n)| + \mathcal{O}(h)$ by Proposition 1. Hence all the same bounds
  follow with only modified constants." Subtracting Proposition 1 across two unequal steps
  $\Delta t_{n-2}, \Delta t_{n-1} = \rho_{n-1}\Delta t_{n-2}$ actually yields
  $(E_{\mathrm{sym}}^n - E_{\mathrm{sym}}^{n-1}) / \Delta t_{n-1} =
  (3 / 2 - (2 \rho_{n-1})^{-1})\dot{E}(t_n) + \mathcal{O}(\Delta t_{n-1})$, proved in
  `abs_discreteSymEnergyRate_expansion_le` and witnessed with zero remainder on $E(x) = -x$ in
  `discreteSymEnergyRate_affine_eq` (at fixed $\rho_{n-1} = 2$, $D_n = \frac{5}{4}|\dot{E}| \ne
  |\dot{E}|$). Thus $D_n = |\dot{E}(t_n)| + \mathcal{O}(h)$ holds literally for quasi-uniform step
  ratios $\rho_{n-1} = 1 + \mathcal{O}(h)$, while for general bounded ratios $\rho_{n-1} > 1 / 3$
  the positive prefactor $3 / 2 - (2 \rho_{n-1})^{-1}$ explains why the second sentence ("all the
  same bounds follow with only modified constants") remains valid.
-/

@[expose] public section

namespace Papers.arxiv_2610_30454

/-! ### Section 3.1: Practical Symmetric Energy and Energy--Dissipation Linkage -/

section SymmetricEnergy

variable {X : Type*}

/-- Practical discrete symmetric energy $E_{\mathrm{sym}}(u^n, u^{n-1}) =
\frac{1}{2}\bigl(E(u^n) + E(2 u^n - u^{n-1})\bigr)$. -/
noncomputable def symEnergy [AddCommGroup X] (E : X → ℝ) (uCurr uPrev : X) : ℝ :=
  (1 / 2) * (E uCurr + E ((2 : ℤ) • uCurr - uPrev))

/-- Explicit unfolding of `symEnergy`. -/
theorem symEnergy_def [AddCommGroup X] (E : X → ℝ) (uCurr uPrev : X) :
    symEnergy E uCurr uPrev = (1 / 2) * (E uCurr + E ((2 : ℤ) • uCurr - uPrev)) :=
  rfl

/-- Alternative representation $2 u^n - u^{n-1} = u^n + (u^n - u^{n-1})$ inside `symEnergy`. -/
theorem symEnergy_eq_add_sub [AddCommGroup X] (E : X → ℝ) (uCurr uPrev : X) :
    symEnergy E uCurr uPrev = (1 / 2) * (E uCurr + E (uCurr + (uCurr - uPrev))) := by
  rw [symEnergy_def]
  congr 2
  rw [two_zsmul, add_sub_assoc]

/-- At equal states `uPrev = uCurr`, `symEnergy E uCurr uCurr = E uCurr`. -/
@[simp, grind =] theorem symEnergy_self [AddCommGroup X] (E : X → ℝ) (u : X) :
    symEnergy E u u = E u := by
  rw [symEnergy_eq_add_sub, sub_self, add_zero]
  ring

end SymmetricEnergy

section Linkage

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma abs_fderiv_taylor_step_le {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u δ : X} {L_DE : ℝ}
    (hDE : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt E (DE (u + s • δ)) (u + s • δ))
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖DE (u + s • δ) - DE u‖ ≤ L_DE * (s * ‖δ‖)) :
    |E (u + δ) - E u - DE u δ| ≤ (1 / 2) * L_DE * ‖δ‖ ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ E (u + s • δ) - E u - s * DE u δ
  let φ' : ℝ → ℝ := fun s ↦ (DE (u + s • δ) - DE u) δ
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * L_DE * ‖δ‖ ^ 2 * s ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • δ) δ s :=
      ((hasDerivAt_const s u).add (((hasDerivAt_id s).smul_const δ).congr_deriv (one_smul ℝ δ))
        ).congr_deriv (zero_add δ)
    have hdE : HasDerivAt (fun τ : ℝ ↦ E (u + τ • δ)) (DE (u + s • δ) δ) s :=
      (hDE s hs).comp_hasDerivAt s hline
    have hdLin : HasDerivAt (fun τ : ℝ ↦ τ * DE u δ) (DE u δ) s :=
      ((hasDerivAt_id s).mul_const (DE u δ)).congr_deriv (one_mul _)
    exact ((hdE.sub_const (E u)).sub hdLin).congr_deriv (by simp [φ'])
  have hφ'_bd : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖φ' s‖ ≤ L_DE * ‖δ‖ ^ 2 * s := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    calc
      |(DE (u + s • δ) - DE u) δ| = ‖(DE (u + s • δ) - DE u) δ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖DE (u + s • δ) - DE u‖ * ‖δ‖ := (DE (u + s • δ) - DE u).le_opNorm δ
      _ ≤ (L_DE * (s * ‖δ‖)) * ‖δ‖ :=
          mul_le_mul_of_nonneg_right (hLip s (Set.Ico_subset_Icc_self hs)) (norm_nonneg δ)
      _ = L_DE * ‖δ‖ ^ 2 * s := by ring
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (L_DE * ‖δ‖ ^ 2 * s) s := fun s ↦
    ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * L_DE * ‖δ‖ ^ 2)).congr_deriv (by ring)
  have hbd : ‖φ 1‖ ≤ B 1 :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := φ) (f' := φ') (B := B) (B' := fun s ↦ L_DE * ‖δ‖ ^ 2 * s) (a := 0) (b := 1)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [φ, B]) hB_deriv hφ'_bd ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs] at hbd
  simpa [φ, B] using hbd

private lemma norm_trajectory_backward_step_le {u u' u'' : ℝ → X} {t₀ t₁ dt M₂ : ℝ}
    (hdt : 0 ≤ dt) (ht₁ : t₁ = t₀ + dt)
    (hu : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt u' (u'' s) s)
    (hM₂ : ∀ s ∈ Set.Icc t₀ t₁, ‖u'' s‖ ≤ M₂) :
    ‖(u t₁ - u t₀) - dt • u' t₁‖ ≤ (1 / 2) * M₂ * dt ^ 2 := by
  let φ : ℝ → X := fun s ↦ u (t₁ - s) - u t₁ + s • u' t₁
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * M₂ * s ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc 0 dt, HasDerivAt φ (-u' (t₁ - s) + u' t₁) s := fun s hs ↦ by
    have hmem : t₁ - s ∈ Set.Icc t₀ t₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hlin : HasDerivAt (fun τ : ℝ ↦ t₁ - τ) (-1) s :=
      ((hasDerivAt_const s t₁).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun τ ↦ u (t₁ - τ)) (-u' (t₁ - s)) s :=
      ((hu (t₁ - s) hmem).scomp s hlin).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun τ : ℝ ↦ τ • u' t₁) (u' t₁) s :=
      ((hasDerivAt_id s).smul_const (u' t₁)).congr_deriv (one_smul ℝ _)
    exact (hd1.sub_const (u t₁)).add hd2
  have hφ'_bound : ∀ s ∈ Set.Ico 0 dt, ‖-u' (t₁ - s) + u' t₁‖ ≤ M₂ * s := fun s hs ↦ by
    have hsub : ∀ τ ∈ Set.Icc (t₁ - s) t₁,
        HasDerivWithinAt u' (u'' τ) (Set.Icc (t₁ - s) t₁) τ := fun τ hτ ↦
      (hu' τ ⟨by linarith [hτ.1, hs.2.le], hτ.2⟩).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hsub
      (fun τ hτ ↦ hM₂ τ ⟨by linarith [hτ.1, hs.2.le], hτ.2.le⟩) t₁ ⟨by linarith [hs.1], le_rfl⟩
    rw [show -u' (t₁ - s) + u' t₁ = u' t₁ - u' (t₁ - s) by abel]
    exact hmvt.trans_eq (by ring)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M₂ * s) s := fun s ↦
    ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * M₂)).congr_deriv (by ring)
  have hbound : ‖φ dt‖ ≤ B dt :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := φ) (f' := fun s ↦ -u' (t₁ - s) + u' t₁) (B := B) (B' := fun s ↦ M₂ * s)
      (a := 0) (b := dt)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [φ, B]) hB_deriv hφ'_bound ⟨hdt, le_rfl⟩
  have hφ_dt : φ dt = -((u t₁ - u t₀) - dt • u' t₁) := by
    dsimp only [φ]
    rw [show t₁ - dt = t₀ by linarith]
    module
  rw [hφ_dt, norm_neg] at hbound
  exact hbound

/-- **General Symmetric-Energy Defect Expansion**: if `E` has
Fréchet derivative `DE` along the segment `[uCurr, 2 uCurr - uPrev]` with `DE` `L_DE`-Lipschitz,
then
`|symEnergy E uCurr uPrev - E uCurr - (1 / 2) * DE uCurr (uCurr - uPrev)| ≤
(1 / 4) * L_DE * ‖uCurr - uPrev‖ ^ 2`. -/
theorem abs_symEnergy_sub_half_fderiv_le
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {uCurr uPrev : X} {L_DE : ℝ}
    (hDE : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt E (DE (uCurr + s • (uCurr - uPrev))) (uCurr + s • (uCurr - uPrev)))
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖DE (uCurr + s • (uCurr - uPrev)) - DE uCurr‖ ≤ L_DE * (s * ‖uCurr - uPrev‖)) :
    |symEnergy E uCurr uPrev - E uCurr - (1 / 2) * DE uCurr (uCurr - uPrev)| ≤
      (1 / 4) * L_DE * ‖uCurr - uPrev‖ ^ 2 := by
  let δ := uCurr - uPrev
  have htay := abs_fderiv_taylor_step_le hDE hLip
  have hid : symEnergy E uCurr uPrev - E uCurr - (1 / 2) * DE uCurr δ =
      (1 / 2) * (E (uCurr + δ) - E uCurr - DE uCurr δ) := by
    rw [symEnergy_eq_add_sub]
    dsimp only [δ]
    ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **Energy--Dissipation Linkage**: along a $C^2$ trajectory $u$ on $[t_{\mathrm{prev}},
t_{\mathrm{curr}}]$ with $t_{\mathrm{curr}} = t_{\mathrm{prev}} + h$ ($h \ge 0$), bounded
derivatives $\|u'\| \le M_1, \|u''\| \le M_2$, and Fréchet derivative `DE` globally
`L_DE`-Lipschitz with `‖DE (u tCurr)‖ ≤ M_DE`, the symmetric energy satisfies
`|symEnergy E (u tCurr) (u tPrev) - E (u tCurr) - (1 / 2) * h * deriv (E ∘ u) tCurr| ≤ C_0 * h ^ 2`
with explicit constant
`C_0 = (1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * h) ^ 2`. -/
theorem abs_symEnergy_linkage_le
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u u' u'' : ℝ → X}
    {tPrev tCurr h M₁ M₂ M_DE L_DE : ℝ}
    (hh : 0 ≤ h) (htCurr : tCurr = tPrev + h)
    (hu : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivAt u' (u'' s) s)
    (hM₁ : ‖u' tCurr‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Set.Icc tPrev tCurr, ‖u'' s‖ ≤ M₂)
    (hDE : ∀ x : X, HasFDerivAt E (DE x) x)
    (hM_DE : ‖DE (u tCurr)‖ ≤ M_DE)
    (hDE_lip : ∀ x y : X, ‖DE x - DE y‖ ≤ L_DE * ‖x - y‖) :
    |symEnergy E (u tCurr) (u tPrev) - E (u tCurr) -
        (1 / 2) * h * deriv (E ∘ u) tCurr| ≤
      ((1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * h) ^ 2) * h ^ 2 := by
  have htCurr_mem : tCurr ∈ Set.Icc tPrev tCurr := ⟨by linarith, le_rfl⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans hM₁
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tCurr htCurr_mem)
  have hM_DE_nn : 0 ≤ M_DE := (norm_nonneg _).trans hM_DE
  let δ := u tCurr - u tPrev
  have hδ_rem : ‖δ - h • u' tCurr‖ ≤ (1 / 2) * M₂ * h ^ 2 :=
    norm_trajectory_backward_step_le hh htCurr hu hu' hM₂
  have hδ_norm : ‖δ‖ ≤ (M₁ + (1 / 2) * M₂ * h) * h := by
    calc
      ‖δ‖ = ‖h • u' tCurr + (δ - h • u' tCurr)‖ := by congr 1; abel
      _ ≤ ‖h • u' tCurr‖ + ‖δ - h • u' tCurr‖ := norm_add_le _ _
      _ ≤ h * M₁ + (1 / 2) * M₂ * h ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
          exact add_le_add (mul_le_mul_of_nonneg_left hM₁ hh) hδ_rem
      _ = (M₁ + (1 / 2) * M₂ * h) * h := by ring
  have hderiv_Eu : deriv (E ∘ u) tCurr = DE (u tCurr) (u' tCurr) :=
    ((hDE (u tCurr)).comp_hasDerivAt tCurr (hu tCurr htCurr_mem)).deriv
  have hfderiv_step :
      |symEnergy E (u tCurr) (u tPrev) - E (u tCurr) - (1 / 2) * DE (u tCurr) δ| ≤
        (1 / 4) * max L_DE 0 * ‖δ‖ ^ 2 := by
    refine abs_symEnergy_sub_half_fderiv_le (fun s _ ↦ hDE _) fun s hs ↦ ?_
    have hnorm_seg : ‖(u tCurr + s • δ) - u tCurr‖ = s * ‖δ‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc
      ‖DE (u tCurr + s • δ) - DE (u tCurr)‖
        ≤ L_DE * ‖(u tCurr + s • δ) - u tCurr‖ := hDE_lip _ _
      _ ≤ max L_DE 0 * ‖(u tCurr + s • δ) - u tCurr‖ :=
          mul_le_mul_of_nonneg_right (le_max_left L_DE 0) (norm_nonneg _)
      _ = max L_DE 0 * (s * ‖δ‖) := by rw [hnorm_seg]
  have hlin_rem :
      |(1 / 2) * DE (u tCurr) δ - (1 / 2) * h * deriv (E ∘ u) tCurr| ≤
        (1 / 4) * M_DE * M₂ * h ^ 2 := by
    rw [hderiv_Eu]
    have hmap : (1 / 2) * DE (u tCurr) δ - (1 / 2) * h * DE (u tCurr) (u' tCurr) =
        (1 / 2) * DE (u tCurr) (δ - h • u' tCurr) := by
      rw [(DE (u tCurr)).map_sub δ (h • u' tCurr), (DE (u tCurr)).map_smul h (u' tCurr),
        smul_eq_mul]
      ring
    rw [hmap, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc
      (1 / 2) * |DE (u tCurr) (δ - h • u' tCurr)|
        = (1 / 2) * ‖DE (u tCurr) (δ - h • u' tCurr)‖ := by rw [Real.norm_eq_abs]
      _ ≤ (1 / 2) * (‖DE (u tCurr)‖ * ‖δ - h • u' tCurr‖) :=
          mul_le_mul_of_nonneg_left ((DE (u tCurr)).le_opNorm _) (by positivity)
      _ ≤ (1 / 2) * (M_DE * ((1 / 2) * M₂ * h ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hM_DE hδ_rem (norm_nonneg _) hM_DE_nn) (by positivity)
      _ = (1 / 4) * M_DE * M₂ * h ^ 2 := by ring
  have hsq_le : ‖δ‖ ^ 2 ≤ (M₁ + (1 / 2) * M₂ * h) ^ 2 * h ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg δ) hδ_norm 2
    exact hpow.trans_eq (by ring)
  have hsplit :
      symEnergy E (u tCurr) (u tPrev) - E (u tCurr) - (1 / 2) * h * deriv (E ∘ u) tCurr =
        (symEnergy E (u tCurr) (u tPrev) - E (u tCurr) - (1 / 2) * DE (u tCurr) δ) +
          ((1 / 2) * DE (u tCurr) δ - (1 / 2) * h * deriv (E ∘ u) tCurr) := by
    ring
  rw [hsplit]
  have hquad_term :
      (1 / 4) * max L_DE 0 * ‖δ‖ ^ 2 ≤
        (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * h) ^ 2 * h ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ (1 / 4) * max L_DE 0)
    linarith
  exact (abs_add_le _ _).trans (by linarith)

/-- Absolute-value form of the energy--dissipation linkage bound:
`|(|symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| - (1 / 2) * h * |deriv (E ∘ u) tCurr|)| ≤
C_0 * h ^ 2`. -/
theorem abs_abs_symEnergy_sub_energy_le
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u u' u'' : ℝ → X}
    {tPrev tCurr h M₁ M₂ M_DE L_DE : ℝ}
    (hh : 0 ≤ h) (htCurr : tCurr = tPrev + h)
    (hu : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivAt u' (u'' s) s)
    (hM₁ : ‖u' tCurr‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Set.Icc tPrev tCurr, ‖u'' s‖ ≤ M₂)
    (hDE : ∀ x : X, HasFDerivAt E (DE x) x)
    (hM_DE : ‖DE (u tCurr)‖ ≤ M_DE)
    (hDE_lip : ∀ x y : X, ‖DE x - DE y‖ ≤ L_DE * ‖x - y‖) :
    |(|symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| -
        (1 / 2) * h * |deriv (E ∘ u) tCurr|)| ≤
      ((1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * h) ^ 2) * h ^ 2 := by
  have hlink := abs_symEnergy_linkage_le hh htCurr hu hu' hM₁ hM₂ hDE hM_DE hDE_lip
  have habs_term : |(1 / 2) * h * deriv (E ∘ u) tCurr| = (1 / 2) * h * |deriv (E ∘ u) tCurr| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * h)]
  have htri := abs_abs_sub_abs_le_abs_sub
    (symEnergy E (u tCurr) (u tPrev) - E (u tCurr))
    ((1 / 2) * h * deriv (E ∘ u) tCurr)
  rw [habs_term] at htri
  exact htri.trans hlink

end Linkage

/-! ### Section 3.2: Continuous Equidistribution and Asymptotic Minimax Optimality -/

section Equidistribution

/-- De Boor equidistribution predicate on $[0, 1] \to [0, T]$: a mesh map `t` with derivative `t'`
equidistributes monitor `g` on `[0, T]` if `t 0 = 0`, `t 1 = T`, `HasDerivAt t (t' ξ) ξ` and
`0 ≤ t' ξ` on `[0, 1]`, and `g (t ξ) * t' ξ = ∫ s in 0..T, g s` for every `ξ ∈ [0, 1]`. -/
def IsEquidistributingMeshMap (g t t' : ℝ → ℝ) (T : ℝ) : Prop :=
  t 0 = 0 ∧ t 1 = T ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (t' ξ) ξ) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t' ξ) ∧
    ∀ ξ ∈ Set.Icc (0 : ℝ) 1, g (t ξ) * t' ξ = ∫ s in (0 : ℝ)..T, g s

/-- Change-of-variables invariance of the total monitor mass along any $C^1$ mesh map
$t : [0, 1] \to [0, T]$ with $t(0) = 0$ and $t(1) = T$:
$\int_0^1 g(t(\xi)) t'(\xi)\,\mathrm{d}\xi = \int_0^T g(s)\,\mathrm{d}s$. -/
theorem integral_monitor_comp_meshMap
    {g t t' : ℝ → ℝ} {T : ℝ}
    (ht0 : t 0 = 0) (ht1 : t 1 = T)
    (ht_deriv : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (t' ξ) ξ)
    (ht'_cont : ContinuousOn t' (Set.Icc 0 1))
    (ht_maps : Set.MapsTo t (Set.Icc 0 1) (Set.Icc 0 T))
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) :
    (∫ ξ in (0 : ℝ)..1, g (t ξ) * t' ξ) = ∫ s in (0 : ℝ)..T, g s := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hg_im : ContinuousOn g (t '' Set.uIcc 0 1) := by
    rw [huIcc]
    exact hg_cont.mono ht_maps.image_subset
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := 1) (f := t) (f' := t') (g := g)
    (by rw [huIcc]; exact ht_deriv)
    (by rw [huIcc]; exact ht'_cont)
    hg_im
  simpa [Function.comp_def, ht0, ht1] using hsub

/-- **Minimax Monitor Density Inequality & Equidistribution Characterization**: for any continuous
monitor $g \ge 0$ on $[0, T]$ and any $C^1$ non-decreasing mesh map $t : [0, 1] \to [0, T]$ with
$t(0) = 0, t(1) = T$, $\int_0^T g(s)\,\mathrm{d}s \le \sup_{\xi \in [0, 1]} g(t(\xi)) t'(\xi)$,
with equality if and only if $t$ equidistributes $g$ on $[0, 1]$. -/
theorem le_sSup_monitor_density_and_eq_iff
    {g t t' : ℝ → ℝ} {T : ℝ}
    (ht0 : t 0 = 0) (ht1 : t 1 = T)
    (ht_deriv : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (t' ξ) ξ)
    (ht'_cont : ContinuousOn t' (Set.Icc 0 1))
    (ht'_nn : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t' ξ)
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) :
    let q : ℝ → ℝ := fun ξ ↦ g (t ξ) * t' ξ
    let M := sSup (q '' Set.Icc 0 1)
    (∫ s in (0 : ℝ)..T, g s) ≤ M ∧
      (M = ∫ s in (0 : ℝ)..T, g s ↔ IsEquidistributingMeshMap g t t' T) := by
  intro q M
  have ht_cont : ContinuousOn t (Set.Icc 0 1) :=
    fun ξ hξ ↦ (ht_deriv ξ hξ).continuousAt.continuousWithinAt
  have ht_mono : MonotoneOn t (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ht_cont
      (fun ξ hξ ↦ (ht_deriv ξ (interior_subset hξ)).differentiableAt.differentiableWithinAt)
      (fun ξ hξ ↦ by
        rw [(ht_deriv ξ (interior_subset hξ)).deriv]
        exact ht'_nn ξ (interior_subset hξ))
  have ht_maps : Set.MapsTo t (Set.Icc 0 1) (Set.Icc 0 T) := fun ξ hξ ↦
    ⟨ht0 ▸ ht_mono ⟨le_rfl, zero_le_one⟩ hξ hξ.1,
      ht1 ▸ ht_mono hξ ⟨zero_le_one, le_rfl⟩ hξ.2⟩
  have hq_cont : ContinuousOn q (Set.Icc 0 1) :=
    (hg_cont.comp ht_cont ht_maps).mul ht'_cont
  have hq_bdd : BddAbove (q '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hq_cont).bddAbove
  have hq_le_M : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, q ξ ≤ M := fun ξ hξ ↦
    le_csSup hq_bdd (Set.mem_image_of_mem q hξ)
  have hint_eq : (∫ ξ in (0 : ℝ)..1, q ξ) = ∫ s in (0 : ℝ)..T, g s :=
    integral_monitor_comp_meshMap ht0 ht1 ht_deriv ht'_cont ht_maps hg_cont
  have hint_M : (∫ ξ in (0 : ℝ)..1, M) = M := by
    simp
  have hle : (∫ s in (0 : ℝ)..T, g s) ≤ M := by
    rw [← hint_eq, ← hint_M]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hq_cont.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const hq_le_M
  refine ⟨hle, ?_⟩
  constructor
  · intro hM_eq
    refine ⟨ht0, ht1, ht_deriv, ht'_nn, fun ξ hξ ↦ ?_⟩
    by_contra hne
    have hlt_ξ : q ξ < M := lt_of_le_of_ne (hq_le_M ξ hξ) (by rw [hM_eq]; exact hne)
    have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (a := 0) (b := 1) (f := q) (g := fun _ ↦ M) zero_lt_one hq_cont continuousOn_const
      (fun x hx ↦ hq_le_M x (Set.Ioc_subset_Icc_self hx)) ⟨ξ, hξ, hlt_ξ⟩
    rw [hint_eq, hint_M] at hstrict
    linarith
  · rintro ⟨-, -, -, -, heq_all⟩
    have himg : q '' Set.Icc 0 1 = {∫ s in (0 : ℝ)..T, g s} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact heq_all ξ hξ
      · rintro rfl
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, heq_all 0 ⟨le_rfl, zero_le_one⟩⟩
    dsimp only [M]
    rw [himg, csSup_singleton]

/-- **Monotonically Decaying Energy Minimax Value**: when $E : [0, T] \to \mathbb{R}$ has
continuous non-positive derivative $E' \le 0$ on $[0, T]$ and $g(s) = |E'(s)|$, every $C^1$
non-decreasing mesh map $t : [0, 1] \to [0, T]$ with $t(0) = 0, t(1) = T$ and step count $N \ge 1$
satisfies $\frac{E(0) - E(T)}{2 N} = \frac{1}{2 N}\int_0^T |E'(s)|\,\mathrm{d}s \le
\frac{1}{2 N}\sup_{\xi \in [0, 1]} |E'(t(\xi))| t'(\xi)$, with equality when $t$ equidistributes
$|E'|$. -/
theorem minimax_equidistribution_optimal
    {E E' t t' : ℝ → ℝ} {T : ℝ} {N : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N)
    (hE_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt E (E' s) s)
    (hE'_cont : ContinuousOn E' (Set.Icc 0 T))
    (hE'_nonpos : ∀ s ∈ Set.Icc 0 T, E' s ≤ 0)
    (ht0 : t 0 = 0) (ht1 : t 1 = T)
    (ht_deriv : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (t' ξ) ξ)
    (ht'_cont : ContinuousOn t' (Set.Icc 0 1))
    (ht'_nn : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t' ξ) :
    let g : ℝ → ℝ := fun s ↦ |E' s|
    let q : ℝ → ℝ := fun ξ ↦ g (t ξ) * t' ξ
    (∫ s in (0 : ℝ)..T, g s) = E 0 - E T ∧
      (E 0 - E T) / (2 * (N : ℝ)) ≤ sSup (q '' Set.Icc 0 1) / (2 * (N : ℝ)) ∧
      (IsEquidistributingMeshMap g t t' T →
        sSup (q '' Set.Icc 0 1) / (2 * (N : ℝ)) = (E 0 - E T) / (2 * (N : ℝ))) := by
  intro g q
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := continuous_abs.comp_continuousOn hE'_cont
  have hint_g : (∫ s in (0 : ℝ)..T, g s) = E 0 - E T := by
    have hcongr : Set.EqOn g (fun s ↦ -E' s) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      intro s hs
      exact abs_of_nonpos (hE'_nonpos s hs)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hE_deriv s (Set.Ioo_subset_Icc_self hs))
      (hE'_cont.intervalIntegrable_of_Icc hT)
    linarith
  obtain ⟨hle, heq_iff⟩ := le_sSup_monitor_density_and_eq_iff ht0 ht1 ht_deriv ht'_cont ht'_nn
    hg_cont
  rw [hint_g] at hle heq_iff
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  refine ⟨hint_g, div_le_div_of_nonneg_right hle h2N_pos.le, fun hequi ↦ ?_⟩
  rw [heq_iff.mpr hequi]

end Equidistribution

/-! ### Section 3.2.1: Adaptive Monitor Functions, Uniform Discrepancy, and Arclength Rule -/

section MonitorRules

/-- Linear energy-rate adaptive step rule $\Delta t = \tau_1 / D$. -/
noncomputable def linearRateStep (τ₁ D : ℝ) : ℝ :=
  τ₁ / D

/-- Square-root energy-rate adaptive step rule $\Delta t = \tau_2 / \sqrt{D}$.
-/
noncomputable def sqrtRateStep (τ₂ D : ℝ) : ℝ :=
  τ₂ / Real.sqrt D

/-- Combined energy-rate monitor $g_{\mathrm{comb}}(D) = \max(D / \tau_1, \sqrt{D} / \tau_2)$. -/
noncomputable def combinedMonitor (τ₁ τ₂ D : ℝ) : ℝ :=
  max (D / τ₁) (Real.sqrt D / τ₂)

/-- Combined unregularized step-size rule $\Delta t = \alpha \min(\tau_1 / D, \tau_2 / \sqrt{D})$.
-/
noncomputable def combinedRateStep (α τ₁ τ₂ D : ℝ) : ℝ :=
  α * min (linearRateStep τ₁ D) (sqrtRateStep τ₂ D)

/-- Regularized adaptive step-size proposal
$\Delta t_{\mathrm{prop}} = \alpha \min(\tau_1 / (\delta + D), \tau_2 / \sqrt{\delta^2 + D})$. -/
noncomputable def regRateStep (α τ₁ τ₂ δ D : ℝ) : ℝ :=
  α * min (τ₁ / (δ + D)) (τ₂ / Real.sqrt (δ ^ 2 + D))

/-- Scaled arclength monitor $g_{\mathrm{arc}}(\dot{E}) = \sqrt{1 + \beta^2 \dot{E}^2}$ along the
curve $t \mapsto (t, \beta E(t))$. -/
noncomputable def arclengthMonitor (β edot : ℝ) : ℝ :=
  Real.sqrt (1 + β ^ 2 * edot ^ 2)

/-- Scaled-arclength step rule
$\Delta t = \Delta t_{\max} / \sqrt{1 + (\Delta t_{\max} / \tau_1)^2 D^2}$. -/
noncomputable def arclengthStep (dtMax τ₁ D : ℝ) : ℝ :=
  dtMax / arclengthMonitor (dtMax / τ₁) D

/-- Computable discrete symmetric-energy dissipation rate estimator
$D_n = |E_{\mathrm{sym}}^n - E_{\mathrm{sym}}^{n-1}| / \Delta t_{n-1}$. -/
noncomputable def discreteSymEnergyRate (esymCurr esymPrev dtPrev : ℝ) : ℝ :=
  |esymCurr - esymPrev| / dtPrev

/-- **Reciprocal Monitor Duality**: for $\tau_1, \tau_2, D > 0$,
`combinedRateStep α τ₁ τ₂ D = α / combinedMonitor τ₁ τ₂ D`. -/
theorem combinedRateStep_eq_inv_combinedMonitor {α τ₁ τ₂ D : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hD : 0 < D) :
    combinedRateStep α τ₁ τ₂ D = α / combinedMonitor τ₁ τ₂ D := by
  have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  dsimp only [combinedRateStep, linearRateStep, sqrtRateStep, combinedMonitor]
  rw [div_eq_mul_inv α]
  congr 1
  rcases le_total (D / τ₁) (Real.sqrt D / τ₂) with hle | hle
  · rw [max_eq_right hle]
    have hinv : (Real.sqrt D / τ₂)⁻¹ ≤ (D / τ₁)⁻¹ := inv_anti₀ (by positivity) hle
    simp only [inv_div] at hinv ⊢
    exact min_eq_right hinv
  · rw [max_eq_left hle]
    have hinv : (D / τ₁)⁻¹ ≤ (Real.sqrt D / τ₂)⁻¹ := inv_anti₀ (by positivity) hle
    simp only [inv_div] at hinv ⊢
    exact min_eq_left hinv

/-- **Exact Crossover Regime Split**: for $\tau_1, \tau_2, D > 0$, `combinedRateStep` selects the
linear rule $\alpha \tau_1 / D$ when $D \ge (\tau_1 / \tau_2)^2$ (rapid dissipation) and the
square-root rule $\alpha \tau_2 / \sqrt{D}$ when $D \le (\tau_1 / \tau_2)^2$ (near equilibrium). -/
theorem combinedRateStep_regime_split {α τ₁ τ₂ D : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hD : 0 < D) :
    (D ≥ (τ₁ / τ₂) ^ 2 → combinedRateStep α τ₁ τ₂ D = α * (τ₁ / D)) ∧
      (D ≤ (τ₁ / τ₂) ^ 2 → combinedRateStep α τ₁ τ₂ D = α * (τ₂ / Real.sqrt D)) := by
  have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
  constructor
  · intro hge
    have hr_ge : τ₁ / τ₂ ≤ Real.sqrt D := by
      have h1 : (τ₁ / τ₂) ^ 2 ≤ (Real.sqrt D) ^ 2 := by rwa [Real.sq_sqrt hD.le]
      exact le_of_sq_le_sq h1 hrD.le
    have hle_step : τ₁ / D ≤ τ₂ / Real.sqrt D := by
      rw [div_le_div_iff₀ hD hrD]
      rw [div_le_iff₀ hτ₂] at hr_ge
      nlinarith
    dsimp only [combinedRateStep, linearRateStep, sqrtRateStep]
    rw [min_eq_left hle_step]
  · intro hle
    have hr_le : Real.sqrt D ≤ τ₁ / τ₂ := by
      have h1 : (Real.sqrt D) ^ 2 ≤ (τ₁ / τ₂) ^ 2 := by rwa [Real.sq_sqrt hD.le]
      exact le_of_sq_le_sq h1 (by positivity)
    have hge_step : τ₂ / Real.sqrt D ≤ τ₁ / D := by
      rw [div_le_div_iff₀ hrD hD]
      rw [le_div_iff₀ hτ₂] at hr_le
      nlinarith
    dsimp only [combinedRateStep, linearRateStep, sqrtRateStep]
    rw [min_eq_right hge_step]

/-- **Uniform Local Energy-Rate Product Bound**: for all $\alpha \ge 0, \tau_1 > 0, \tau_2 \ge 0$,
and $D \ge 0$, `combinedRateStep α τ₁ τ₂ D * D ≤ α * τ₁` in both the rapid-dissipation and
near-equilibrium regimes. -/
theorem combinedRateStep_mul_rate_le {α τ₁ τ₂ D : ℝ}
    (hα : 0 ≤ α) (hτ₁ : 0 < τ₁) (hD : 0 ≤ D) :
    combinedRateStep α τ₁ τ₂ D * D ≤ α * τ₁ := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · rw [mul_zero]
    positivity
  · calc
      combinedRateStep α τ₁ τ₂ D * D
        ≤ (α * (τ₁ / D)) * D := by
          refine mul_le_mul_of_nonneg_right ?_ hD_pos.le
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) hα
      _ = α * τ₁ := by field_simp [hD_pos.ne']

/-- **Regularized Step Proposal Bounds**: for $\alpha, \tau_1, \tau_2, \delta > 0$ and $D \ge 0$,
`regRateStep α τ₁ τ₂ δ D` is strictly positive, bounded above by `α * min (τ₁ / δ) (τ₂ / δ)`, and
satisfies `regRateStep α τ₁ τ₂ δ D * D < α * τ₁`. -/
theorem regRateStep_bounds_and_rate_le {α τ₁ τ₂ δ D : ℝ}
    (hα : 0 < α) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hδ : 0 < δ) (hD : 0 ≤ D) :
    0 < regRateStep α τ₁ τ₂ δ D ∧
      regRateStep α τ₁ τ₂ δ D ≤ α * min (τ₁ / δ) (τ₂ / δ) ∧
      regRateStep α τ₁ τ₂ δ D * D < α * τ₁ := by
  have h1 : 0 < τ₁ / (δ + D) := by positivity
  have h2 : 0 < τ₂ / Real.sqrt (δ ^ 2 + D) := by
    have hpos : 0 < δ ^ 2 + D := by positivity
    positivity
  refine ⟨mul_pos hα (lt_min h1 h2), ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) hα.le
    · exact div_le_div_of_nonneg_left hτ₁.le hδ (by linarith)
    · have hsq_le : δ ≤ Real.sqrt (δ ^ 2 + D) := by
        calc
          δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
          _ ≤ Real.sqrt (δ ^ 2 + D) := Real.sqrt_le_sqrt (by linarith)
      exact div_le_div_of_nonneg_left hτ₂.le hδ hsq_le
  · have hle_min : regRateStep α τ₁ τ₂ δ D ≤ α * (τ₁ / (δ + D)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hα.le
    have hD_lt : D < δ + D := by linarith
    calc
      regRateStep α τ₁ τ₂ δ D * D ≤ (α * (τ₁ / (δ + D))) * D :=
        mul_le_mul_of_nonneg_right hle_min hD
      _ < (α * (τ₁ / (δ + D))) * (δ + D) :=
        mul_lt_mul_of_pos_left hD_lt (by positivity)
      _ = α * τ₁ := by field_simp [(by positivity : δ + D ≠ 0)]

/-- **Arclength Regularization Equivalence**: for $\Delta t_{\max} > 0, \tau_1 > 0$, setting
$\varepsilon = \tau_1 / \Delta t_{\max}$ and $\beta = \Delta t_{\max} / \tau_1$ gives the exact
identity `τ₁ / Real.sqrt (ε ^ 2 + D ^ 2) = arclengthStep dtMax τ₁ D`, and
`arclengthStep dtMax τ₁ D ≤ dtMax` with `arclengthStep dtMax τ₁ D * |D| ≤ τ₁` for all `D : ℝ`. -/
theorem arclengthStep_eq_regularized {dtMax τ₁ D : ℝ}
    (hdtMax : 0 < dtMax) (hτ₁ : 0 < τ₁) :
    let ε := τ₁ / dtMax
    τ₁ / Real.sqrt (ε ^ 2 + D ^ 2) = arclengthStep dtMax τ₁ D ∧
      arclengthStep dtMax τ₁ D ≤ dtMax ∧
      arclengthStep dtMax τ₁ D * |D| ≤ τ₁ := by
  intro ε
  have hε : 0 < ε := div_pos hτ₁ hdtMax
  let β := dtMax / τ₁
  have hβ_pos : 0 < β := div_pos hdtMax hτ₁
  have hεβ : ε * β = 1 := by
    dsimp only [ε, β]
    field_simp [hdtMax.ne', hτ₁.ne']
  have hsqrt_eq : Real.sqrt (ε ^ 2 + D ^ 2) = ε * Real.sqrt (1 + β ^ 2 * D ^ 2) := by
    have hrad : ε ^ 2 + D ^ 2 = ε ^ 2 * (1 + β ^ 2 * D ^ 2) := by
      calc
        ε ^ 2 + D ^ 2 = ε ^ 2 + (ε * β) ^ 2 * D ^ 2 := by rw [hεβ, one_pow, one_mul]
        _ = ε ^ 2 * (1 + β ^ 2 * D ^ 2) := by ring
    rw [hrad, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [arclengthStep, arclengthMonitor]
    change τ₁ / Real.sqrt (ε ^ 2 + D ^ 2) = dtMax / Real.sqrt (1 + β ^ 2 * D ^ 2)
    rw [hsqrt_eq]
    have hden_pos : 0 < Real.sqrt (1 + β ^ 2 * D ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    dsimp only [ε]
    field_simp [hdtMax.ne', hτ₁.ne', hden_pos.ne']
  · dsimp only [arclengthStep, arclengthMonitor]
    have hge1 : 1 ≤ Real.sqrt (1 + (dtMax / τ₁) ^ 2 * D ^ 2) := by
      have hextra : 0 ≤ (dtMax / τ₁) ^ 2 * D ^ 2 := by positivity
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + (dtMax / τ₁) ^ 2 * D ^ 2) := Real.sqrt_le_sqrt (by linarith)
    exact div_le_self hdtMax.le hge1
  · dsimp only [arclengthStep, arclengthMonitor]
    have hden_ge : (dtMax / τ₁) * |D| ≤ Real.sqrt (1 + (dtMax / τ₁) ^ 2 * D ^ 2) := by
      have hsq : ((dtMax / τ₁) * |D|) ^ 2 ≤ 1 + (dtMax / τ₁) ^ 2 * D ^ 2 := by
        rw [mul_pow, sq_abs]
        linarith
      calc
        (dtMax / τ₁) * |D| = Real.sqrt (((dtMax / τ₁) * |D|) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (1 + (dtMax / τ₁) ^ 2 * D ^ 2) := Real.sqrt_le_sqrt hsq
    have hden_pos : 0 < Real.sqrt (1 + (dtMax / τ₁) ^ 2 * D ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hden_ge hτ₁.le
    calc
      dtMax * |D| = τ₁ * ((dtMax / τ₁) * |D|) := by field_simp [hτ₁.ne']
      _ ≤ τ₁ * Real.sqrt (1 + (dtMax / τ₁) ^ 2 * D ^ 2) := hmul

/-- **Exact Asymptotic Expansion of the Discrete Symmetric-Energy Rate Estimator**: across two
consecutive intervals $[t_{n-2}, t_{n-1}]$ of length $\Delta t_{n-2} > 0$ and $[t_{n-1}, t_n]$ of
length $\Delta t_{n-1} = \rho_{n-1}\Delta t_{n-2} > 0$, subtracting the two-step symmetric-energy
linkage expansions yields the exact leading factor $3 / 2 - (2 \rho_{n-1})^{-1}$:
`|(esymCurr - esymPrev) / dtPrev - (3 / 2 - (2 * ρPrev)⁻¹) * E' tCurr| ≤ ... * dtPrev`. -/
theorem abs_discreteSymEnergyRate_expansion_le
    {E E' E'' : ℝ → ℝ} {tPrev2 tPrev tCurr dtPrev2 dtPrev ρPrev M₂ esymPrev esymCurr C₀ : ℝ}
    (hdtPrev2 : 0 < dtPrev2) (hdtPrev : 0 < dtPrev)
    (htPrev : tPrev = tPrev2 + dtPrev2) (htCurr : tCurr = tPrev + dtPrev)
    (hρPrev : ρPrev = dtPrev / dtPrev2)
    (hE : ∀ s ∈ Set.Icc tPrev2 tCurr, HasDerivAt E (E' s) s)
    (hE' : ∀ s ∈ Set.Icc tPrev2 tCurr, HasDerivAt E' (E'' s) s)
    (hM₂ : ∀ s ∈ Set.Icc tPrev2 tCurr, |E'' s| ≤ M₂)
    (hlinkCurr : |esymCurr - E tCurr - (1 / 2) * dtPrev * E' tCurr| ≤ C₀ * dtPrev ^ 2)
    (hlinkPrev : |esymPrev - E tPrev - (1 / 2) * dtPrev2 * E' tPrev| ≤ C₀ * dtPrev2 ^ 2) :
    |(esymCurr - esymPrev) / dtPrev - (3 / 2 - (2 * ρPrev)⁻¹) * E' tCurr| ≤
      ((1 / 2 + (2 * ρPrev)⁻¹) * M₂ + C₀ * (1 + ρPrev⁻¹ ^ 2)) * dtPrev := by
  have hρ_pos : 0 < ρPrev := by rw [hρPrev]; exact div_pos hdtPrev hdtPrev2
  have hdt2_eq : dtPrev2 = ρPrev⁻¹ * dtPrev := by
    rw [hρPrev]
    field_simp [hdtPrev2.ne', hdtPrev.ne']
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ tCurr ⟨by linarith, le_rfl⟩)
  have hC₀_nn : 0 ≤ C₀ := by
    have h1 : 0 ≤ C₀ * dtPrev ^ 2 := (abs_nonneg _).trans hlinkCurr
    exact nonneg_of_mul_nonneg_left h1 (sq_pos_of_pos hdtPrev)
  have hE_step : |(E tCurr - E tPrev) - dtPrev * E' tCurr| ≤ (1 / 2) * M₂ * dtPrev ^ 2 := by
    have h := norm_trajectory_backward_step_le (X := ℝ) hdtPrev.le htCurr
      (fun s hs ↦ hE s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hE' s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hM₂ s ⟨by linarith [hs.1], hs.2⟩)
    simpa [Real.norm_eq_abs, smul_eq_mul] using h
  have hE'_diff : |E' tCurr - E' tPrev| ≤ M₂ * dtPrev := by
    have hsub : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivWithinAt E' (E'' s) (Set.Icc tPrev tCurr) s :=
      fun s hs ↦ (hE' s ⟨by linarith [hs.1], hs.2⟩).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hsub
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hM₂ s ⟨by linarith [hs.1], hs.2.le⟩)
      tCurr ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by rw [htCurr]; ring)
  let RCurr := esymCurr - E tCurr - (1 / 2) * dtPrev * E' tCurr
  let RPrev := esymPrev - E tPrev - (1 / 2) * dtPrev2 * E' tPrev
  let RE := (E tCurr - E tPrev) - dtPrev * E' tCurr
  have hident :
      (esymCurr - esymPrev) / dtPrev - (3 / 2 - (2 * ρPrev)⁻¹) * E' tCurr =
        (RE + (1 / 2) * dtPrev2 * (E' tCurr - E' tPrev) + RCurr - RPrev) / dtPrev := by
    dsimp only [RCurr, RPrev, RE]
    rw [hdt2_eq]
    field_simp [hdtPrev.ne', hρ_pos.ne']
    ring
  rw [hident, abs_div, abs_of_pos hdtPrev, div_le_iff₀ hdtPrev]
  have hmid : |(1 / 2) * dtPrev2 * (E' tCurr - E' tPrev)| ≤
      (2 * ρPrev)⁻¹ * M₂ * dtPrev ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 2) * dtPrev2), hdt2_eq]
    calc
      (1 / 2) * (ρPrev⁻¹ * dtPrev) * |E' tCurr - E' tPrev|
        ≤ (1 / 2) * (ρPrev⁻¹ * dtPrev) * (M₂ * dtPrev) :=
          mul_le_mul_of_nonneg_left hE'_diff (by positivity)
      _ = (2 * ρPrev)⁻¹ * M₂ * dtPrev ^ 2 := by ring
  have hRPrev_bd : |RPrev| ≤ C₀ * ρPrev⁻¹ ^ 2 * dtPrev ^ 2 := by
    calc
      |RPrev| ≤ C₀ * dtPrev2 ^ 2 := hlinkPrev
      _ = C₀ * ρPrev⁻¹ ^ 2 * dtPrev ^ 2 := by rw [hdt2_eq]; ring
  have habs4 :
      |RE + (1 / 2) * dtPrev2 * (E' tCurr - E' tPrev) + RCurr - RPrev| ≤
        |RE| + |(1 / 2) * dtPrev2 * (E' tCurr - E' tPrev)| + |RCurr| + |RPrev| := by
    have h1 := abs_sub_le (RE + (1 / 2) * dtPrev2 * (E' tCurr - E' tPrev) + RCurr) 0 RPrev
    have h2 := abs_add_le (RE + (1 / 2) * dtPrev2 * (E' tCurr - E' tPrev)) RCurr
    have h3 := abs_add_le RE ((1 / 2) * dtPrev2 * (E' tCurr - E' tPrev))
    simp only [sub_zero, zero_sub, abs_neg] at h1
    linarith
  calc
    |RE + (1 / 2) * dtPrev2 * (E' tCurr - E' tPrev) + RCurr - RPrev|
      ≤ (1 / 2) * M₂ * dtPrev ^ 2 + (2 * ρPrev)⁻¹ * M₂ * dtPrev ^ 2 +
          C₀ * dtPrev ^ 2 + C₀ * ρPrev⁻¹ ^ 2 * dtPrev ^ 2 := by
        linarith [habs4, hE_step, hmid, hlinkCurr, hRPrev_bd]
    _ = ((1 / 2 + (2 * ρPrev)⁻¹) * M₂ + C₀ * (1 + ρPrev⁻¹ ^ 2)) * dtPrev * dtPrev := by ring

/-- Exact affine counterexample witnessing that at fixed non-unit step ratio $\rho_{n-1} \ne 1$,
`discreteSymEnergyRate` evaluates to $|3/2 - 1/(2\rho_{n-1})| \ne 1$: for $E(x) = -x$ on
$\mathbb{R}$, $u^{n-2} = 0, u^{n-1} = h, u^n = (1 + \rho) h$ ($h, \rho > 0$),
`discreteSymEnergyRate (symEnergy E u^n u^{n-1}) (symEnergy E u^{n-1} u^{n-2}) (ρ * h) =
|3 / 2 - (2 * ρ)⁻¹|`. -/
theorem discreteSymEnergyRate_affine_eq {h ρ : ℝ} (hh : 0 < h) (hρ : 0 < ρ) :
    let E : ℝ → ℝ := fun x ↦ -x
    let uPrev2 : ℝ := 0
    let uPrev : ℝ := h
    let uCurr : ℝ := h + ρ * h
    discreteSymEnergyRate (symEnergy E uCurr uPrev) (symEnergy E uPrev uPrev2) (ρ * h) =
      |3 / 2 - (2 * ρ)⁻¹| := by
  intro E uPrev2 uPrev uCurr
  dsimp only [discreteSymEnergyRate, symEnergy, E, uPrev2, uPrev, uCurr]
  have hsmul : ∀ x : ℝ, (2 : ℤ) • x = 2 * x := fun x ↦ by rw [two_zsmul, two_mul]
  rw [hsmul, hsmul]
  have hinner :
      (1 / 2) * (-(h + ρ * h) + -(2 * (h + ρ * h) - h)) -
        (1 / 2) * (-h + -(2 * h - 0)) = -(3 / 2 - (2 * ρ)⁻¹) * (ρ * h) := by
    field_simp [hρ.ne']
    ring
  rw [hinner, abs_mul, abs_neg, abs_of_pos (mul_pos hρ hh),
    mul_div_cancel_right₀ _ (mul_pos hρ hh).ne']

/-- **Linear Energy-Rate Equidistribution Identity** (`\label{prop:monitors}`(a)): for $D > 0$,
`linearRateStep τ₁ D * D = τ₁`. -/
theorem linearRateStep_mul_rate_eq {τ₁ D : ℝ} (hD : 0 < D) :
    linearRateStep τ₁ D * D = τ₁ :=
  div_mul_cancel₀ τ₁ hD.ne'

/-- **Square-Root Energy-Rate Near-Equilibrium Properties** (`\label{prop:monitors}`(b)): for
$D \ge 0$, `sqrtRateStep τ₂ D * D = τ₂ * Real.sqrt D`, and whenever
$0 < D < (\tau_1 / \tau_2)^2$ ($\tau_1, \tau_2 > 0$), `sqrtRateStep τ₂ D < linearRateStep τ₁ D`
so the square-root monitor strictly caps the unbounded growth of `linearRateStep`. -/
theorem sqrtRateStep_mul_rate_eq_and_lt {τ₁ τ₂ D : ℝ} (hD : 0 ≤ D) :
    sqrtRateStep τ₂ D * D = τ₂ * Real.sqrt D ∧
      (0 < τ₁ → 0 < τ₂ → 0 < D → D < (τ₁ / τ₂) ^ 2 →
        sqrtRateStep τ₂ D < linearRateStep τ₁ D) := by
  refine ⟨?_, fun hτ₁ hτ₂ hD_pos hD_lt ↦ ?_⟩
  · dsimp only [sqrtRateStep]
    rcases eq_or_lt_of_le hD with rfl | hpos
    · simp
    · have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hpos
      calc
        τ₂ / Real.sqrt D * D = τ₂ / Real.sqrt D * (Real.sqrt D * Real.sqrt D) := by
          rw [Real.mul_self_sqrt hD]
        _ = τ₂ * Real.sqrt D := by field_simp [hrD.ne']
  · have hrD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hsqrt_lt : Real.sqrt D < τ₁ / τ₂ :=
      (Real.sqrt_lt_sqrt hD hD_lt).trans_eq (Real.sqrt_sq (div_pos hτ₁ hτ₂).le)
    dsimp only [sqrtRateStep, linearRateStep]
    rw [div_lt_div_iff₀ hrD hD_pos]
    rw [lt_div_iff₀ hτ₂] at hsqrt_lt
    have hsq := Real.mul_self_sqrt hD
    nlinarith

/-- **Uniform Local Symmetric-Energy Discrepancy Bound Along Trajectories**: along any $C^2$
trajectory $u$ on $[t_{\mathrm{prev}},
t_{\mathrm{curr}}]$ ($t_{\mathrm{curr}} = t_{\mathrm{prev}} + h$, $h \ge 0$) with Fréchet
derivative `DE` of `E`, whenever $0 \le \alpha$, $0 < \tau_1$, and the step size obeys
`h ≤ combinedRateStep α τ₁ τ₂ |deriv (E ∘ u) tCurr|`, the symmetric-energy discrepancy satisfies
`|symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| ≤ (1 / 2) * α * τ₁ + C_0 * h ^ 2` across both
monitor regimes. -/
theorem abs_symEnergy_sub_energy_le_of_combinedRateStep
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u u' u'' : ℝ → X}
    {tPrev tCurr h α τ₁ τ₂ M₁ M₂ M_DE L_DE : ℝ}
    (hh : 0 ≤ h) (htCurr : tCurr = tPrev + h)
    (hα : 0 ≤ α) (hτ₁ : 0 < τ₁)
    (hstep : h ≤ combinedRateStep α τ₁ τ₂ |deriv (E ∘ u) tCurr|)
    (hu : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tCurr, HasDerivAt u' (u'' s) s)
    (hM₁ : ‖u' tCurr‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Set.Icc tPrev tCurr, ‖u'' s‖ ≤ M₂)
    (hDE : ∀ x : X, HasFDerivAt E (DE x) x)
    (hM_DE : ‖DE (u tCurr)‖ ≤ M_DE)
    (hDE_lip : ∀ x y : X, ‖DE x - DE y‖ ≤ L_DE * ‖x - y‖) :
    |symEnergy E (u tCurr) (u tPrev) - E (u tCurr)| ≤
      (1 / 2) * α * τ₁ +
        ((1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * h) ^ 2) * h ^ 2 := by
  have hlink := abs_abs_symEnergy_sub_energy_le hh htCurr hu hu' hM₁ hM₂ hDE hM_DE hDE_lip
  have hprod : h * |deriv (E ∘ u) tCurr| ≤ α * τ₁ :=
    (mul_le_mul_of_nonneg_right hstep (abs_nonneg _)).trans
      (combinedRateStep_mul_rate_le hα hτ₁ (abs_nonneg _))
  linarith [(abs_le.mp hlink).2]

/-- **End-to-End Trajectory Expansion of `discreteSymEnergyRate`**:
along a $C^2$ trajectory $u : \mathbb{R} \to X$ on $[t_{n-2}, t_n]$ across consecutive steps
$\Delta t_{n-2} > 0$ and $\Delta t_{n-1} = \rho_{n-1}\Delta t_{n-2} > 0$, the discrete rate
estimator `discreteSymEnergyRate (symEnergy E (u tCurr) (u tPrev)) (symEnergy E (u tPrev)
(u tPrev2)) dtPrev` approximates $|3 / 2 - (2 \rho_{n-1})^{-1}| \cdot |(E \circ u)'(t_n)|$ to
order $O(\Delta t_{n-1})$, and therefore approximates $|(E \circ u)'(t_n)|$ to order
$O(\Delta t_{n-1})$ under quasi-uniform step ratios $|\rho_{n-1} - 1| \le C_\rho \Delta t_{n-1}$.
-/
theorem abs_discreteSymEnergyRate_trajectory_expansion_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u u' u'' : ℝ → X} {E'' : ℝ → ℝ}
    {tPrev2 tPrev tCurr dtPrev2 dtPrev ρPrev M₁ M₂ M_DE L_DE M_E2 : ℝ}
    (hdtPrev2 : 0 < dtPrev2) (hdtPrev : 0 < dtPrev)
    (htPrev : tPrev = tPrev2 + dtPrev2) (htCurr : tCurr = tPrev + dtPrev)
    (hρPrev : ρPrev = dtPrev / dtPrev2)
    (hu : ∀ s ∈ Set.Icc tPrev2 tCurr, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev2 tCurr, HasDerivAt u' (u'' s) s)
    (hM₁ : ∀ s ∈ Set.Icc tPrev2 tCurr, ‖u' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Set.Icc tPrev2 tCurr, ‖u'' s‖ ≤ M₂)
    (hDE : ∀ x : X, HasFDerivAt E (DE x) x)
    (hM_DE : ∀ s ∈ Set.Icc tPrev2 tCurr, ‖DE (u s)‖ ≤ M_DE)
    (hDE_lip : ∀ x y : X, ‖DE x - DE y‖ ≤ L_DE * ‖x - y‖)
    (hE' : ∀ s ∈ Set.Icc tPrev2 tCurr, HasDerivAt (fun τ ↦ DE (u τ) (u' τ)) (E'' s) s)
    (hM_E2 : ∀ s ∈ Set.Icc tPrev2 tCurr, |E'' s| ≤ M_E2) :
    let hMax := max dtPrev2 dtPrev
    let C₀ := (1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * hMax) ^ 2
    let C_rate := (1 / 2 + (2 * ρPrev)⁻¹) * M_E2 + C₀ * (1 + ρPrev⁻¹ ^ 2)
    let Dn := discreteSymEnergyRate
      (symEnergy E (u tCurr) (u tPrev)) (symEnergy E (u tPrev) (u tPrev2)) dtPrev
    |Dn - (|3 / 2 - (2 * ρPrev)⁻¹|) * (|deriv (E ∘ u) tCurr|)| ≤ C_rate * dtPrev ∧
      ∀ C_ρ : ℝ, |ρPrev - 1| ≤ C_ρ * dtPrev →
        |Dn - (|deriv (E ∘ u) tCurr|)| ≤
          (C_rate + (1 / 2) * C_ρ * ρPrev⁻¹ * (M_DE * M₁)) * dtPrev := by
  intro hMax C₀ C_rate Dn
  have htCurr_mem : tCurr ∈ Set.Icc tPrev2 tCurr := ⟨by linarith, le_rfl⟩
  have htPrev_mem : tPrev ∈ Set.Icc tPrev2 tCurr := ⟨by linarith, by linarith⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ tCurr htCurr_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tCurr htCurr_mem)
  have hM_DE_nn : 0 ≤ M_DE := (norm_nonneg _).trans (hM_DE tCurr htCurr_mem)
  have hE_comp : ∀ s ∈ Set.Icc tPrev2 tCurr, HasDerivAt (E ∘ u) (DE (u s) (u' s)) s :=
    fun s hs ↦ (hDE (u s)).comp_hasDerivAt s (hu s hs)
  have hderiv_curr : deriv (E ∘ u) tCurr = DE (u tCurr) (u' tCurr) :=
    (hE_comp tCurr htCurr_mem).deriv
  have hderiv_prev : deriv (E ∘ u) tPrev = DE (u tPrev) (u' tPrev) :=
    (hE_comp tPrev htPrev_mem).deriv
  have hC₀_mono : ∀ h ∈ Set.Icc (0 : ℝ) hMax,
      (1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * h) ^ 2 ≤ C₀ := by
    intro h hh
    dsimp only [C₀]
    have hsq : (M₁ + (1 / 2) * M₂ * h) ^ 2 ≤ (M₁ + (1 / 2) * M₂ * hMax) ^ 2 :=
      pow_le_pow_left₀
        (add_nonneg hM₁_nn (mul_nonneg (mul_nonneg (by norm_num) hM₂_nn) hh.1))
        (by nlinarith [hh.2]) 2
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 4) * max L_DE 0)
    linarith
  have hlinkCurr :
      |symEnergy E (u tCurr) (u tPrev) - (E ∘ u) tCurr -
          (1 / 2) * dtPrev * (DE (u tCurr) (u' tCurr))| ≤ C₀ * dtPrev ^ 2 := by
    have hraw := abs_symEnergy_linkage_le hdtPrev.le htCurr
      (fun s hs ↦ hu s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hu' s ⟨by linarith [hs.1], hs.2⟩)
      (hM₁ tCurr htCurr_mem)
      (fun s hs ↦ hM₂ s ⟨by linarith [hs.1], hs.2⟩)
      hDE (hM_DE tCurr htCurr_mem) hDE_lip
    rw [hderiv_curr] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (hC₀_mono dtPrev ⟨hdtPrev.le, le_max_right _ _⟩) (sq_nonneg _))
  have hlinkPrev :
      |symEnergy E (u tPrev) (u tPrev2) - (E ∘ u) tPrev -
          (1 / 2) * dtPrev2 * (DE (u tPrev) (u' tPrev))| ≤ C₀ * dtPrev2 ^ 2 := by
    have hraw := abs_symEnergy_linkage_le hdtPrev2.le htPrev
      (fun s hs ↦ hu s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hu' s ⟨hs.1, by linarith [hs.2]⟩)
      (hM₁ tPrev htPrev_mem)
      (fun s hs ↦ hM₂ s ⟨hs.1, by linarith [hs.2]⟩)
      hDE (hM_DE tPrev htPrev_mem) hDE_lip
    rw [hderiv_prev] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (hC₀_mono dtPrev2 ⟨hdtPrev2.le, le_max_left _ _⟩) (sq_nonneg _))
  have hexp := abs_discreteSymEnergyRate_expansion_le hdtPrev2 hdtPrev htPrev htCurr hρPrev
    hE_comp hE' hM_E2 hlinkCurr hlinkPrev
  rw [← hderiv_curr] at hexp
  have hDn_eq : Dn = |(symEnergy E (u tCurr) (u tPrev) - symEnergy E (u tPrev) (u tPrev2)) /
      dtPrev| := by
    dsimp only [Dn, discreteSymEnergyRate]
    rw [abs_div, abs_of_pos hdtPrev]
  have hmain :
      |Dn - (|3 / 2 - (2 * ρPrev)⁻¹|) * (|deriv (E ∘ u) tCurr|)| ≤ C_rate * dtPrev := by
    rw [hDn_eq, ← abs_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans hexp
  refine ⟨hmain, fun C_ρ hCρ ↦ ?_⟩
  have hρ_pos : 0 < ρPrev := by rw [hρPrev]; exact div_pos hdtPrev hdtPrev2
  have hCρ_nn : 0 ≤ C_ρ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hCρ) hdtPrev
  have hfac_diff : |(|3 / 2 - (2 * ρPrev)⁻¹|) - 1| ≤ (1 / 2) * C_ρ * ρPrev⁻¹ * dtPrev := by
    have halg : (3 / 2 - (2 * ρPrev)⁻¹) - 1 = (1 / 2) * (ρPrev - 1) * ρPrev⁻¹ := by
      field_simp [hρ_pos.ne']
      ring
    calc
      |(|3 / 2 - (2 * ρPrev)⁻¹|) - 1|
        = |(|3 / 2 - (2 * ρPrev)⁻¹|) - (|1|)| := by rw [abs_one]
      _ ≤ |(3 / 2 - (2 * ρPrev)⁻¹) - 1| := abs_abs_sub_abs_le_abs_sub _ _
      _ = (1 / 2) * |ρPrev - 1| * ρPrev⁻¹ := by
          rw [halg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (inv_pos.mpr hρ_pos)]
      _ ≤ (1 / 2) * (C_ρ * dtPrev) * ρPrev⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCρ (by positivity)) (inv_nonneg.mpr hρ_pos.le)
      _ = (1 / 2) * C_ρ * ρPrev⁻¹ * dtPrev := by ring
  have hderiv_bd : |deriv (E ∘ u) tCurr| ≤ M_DE * M₁ := by
    rw [hderiv_curr, ← Real.norm_eq_abs]
    exact ((DE (u tCurr)).le_opNorm (u' tCurr)).trans
      (mul_le_mul (hM_DE tCurr htCurr_mem) (hM₁ tCurr htCurr_mem) (norm_nonneg _) hM_DE_nn)
  have hshift :
      |(|3 / 2 - (2 * ρPrev)⁻¹|) * (|deriv (E ∘ u) tCurr|) - (|deriv (E ∘ u) tCurr|)| ≤
        ((1 / 2) * C_ρ * ρPrev⁻¹ * (M_DE * M₁)) * dtPrev := by
    calc
      |(|3 / 2 - (2 * ρPrev)⁻¹|) * (|deriv (E ∘ u) tCurr|) - (|deriv (E ∘ u) tCurr|)|
        = |(|3 / 2 - (2 * ρPrev)⁻¹|) - 1| * |deriv (E ∘ u) tCurr| := by
            rw [show |3 / 2 - (2 * ρPrev)⁻¹| * |deriv (E ∘ u) tCurr| - |deriv (E ∘ u) tCurr| =
              (|3 / 2 - (2 * ρPrev)⁻¹| - 1) * |deriv (E ∘ u) tCurr| by ring, abs_mul,
              abs_abs]
      _ ≤ ((1 / 2) * C_ρ * ρPrev⁻¹ * dtPrev) * (M_DE * M₁) :=
          mul_le_mul hfac_diff hderiv_bd (abs_nonneg _) (by positivity)
      _ = ((1 / 2) * C_ρ * ρPrev⁻¹ * (M_DE * M₁)) * dtPrev := by ring
  calc
    |Dn - (|deriv (E ∘ u) tCurr|)|
      = |(Dn - |3 / 2 - (2 * ρPrev)⁻¹| * |deriv (E ∘ u) tCurr|) +
          (|3 / 2 - (2 * ρPrev)⁻¹| * |deriv (E ∘ u) tCurr| - |deriv (E ∘ u) tCurr|)| := by
          congr 1; ring
    _ ≤ |Dn - (|3 / 2 - (2 * ρPrev)⁻¹|) * (|deriv (E ∘ u) tCurr|)| +
          |(|3 / 2 - (2 * ρPrev)⁻¹|) * (|deriv (E ∘ u) tCurr|) - (|deriv (E ∘ u) tCurr|)| :=
          abs_add_le _ _
    _ ≤ C_rate * dtPrev + ((1 / 2) * C_ρ * ρPrev⁻¹ * (M_DE * M₁)) * dtPrev :=
          add_le_add hmain hshift
    _ = (C_rate + (1 / 2) * C_ρ * ρPrev⁻¹ * (M_DE * M₁)) * dtPrev := by ring

end MonitorRules

end Papers.arxiv_2610_30454
