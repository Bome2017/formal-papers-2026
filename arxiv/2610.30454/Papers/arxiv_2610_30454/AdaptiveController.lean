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

public import Papers.arxiv_2610_30454.EnergyEquidistribution
public import Papers.arxiv_2610_30454.SAVDefectBounds

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Adaptive SSAV--$\mathrm{vBDF}2$ Controller, Stability, and $O(\Delta t_{\max}^2)$ Accuracy

Formalization of Section 4 of Suki Shergill and JF Williams,
*"Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows"*
(`arXiv:2610.30454v1`):

* **Algorithm 1: Adaptive SSAV--$\mathrm{vBDF}2$ with energy-rate
  proposal and symmetric-energy acceptance** (`adaptiveClampStep`, `adaptiveFloor`,
  `halveToFloor`, `exists_halveToFloor_eq_floor`, `adaptiveRejectLoop`, `adaptiveSSAVStep`):
  two-stage box-and-ratio step clamping, floor $\Delta t_n^{\mathrm{floor}} =
  \max(\Delta t_{\min}, \rho_{\min}\Delta t_{n-1})$ preserving $\rho_n \ge \rho_{\min}$, finite
  termination of the while-loop halving update via Archimedean binary scaling, and structural
  step-size/ratio invariants (`adaptiveSSAVStep_properties`).
* **Section 4.2: Energy stability of accepted steps**:
  - **Proposition 5: Practical monotonicity** (`\label{prop:practical-mono}`,
    `adaptiveSSAVStep_accept_dichotomy`, `symEnergy_antitone_along_accepted_steps`).
  - **Proposition 6: Uniform physical energy bound** (`\label{prop:uniform-physical}`,
    `physicalEnergy_uniform_le_of_accepted_chain`): uniform-in-$n$ bound
    $E(u^n) \le E(u^{n_0}) + \alpha \tau_1 + 2 C_0 \Delta t_{\max}^2$ independent of step count.
  - **Proposition 7: Per-step physical quasi-monotonicity** (`\label{prop:physical-quasi-mono}`,
    `physicalEnergy_per_step_quasi_monotone`, `physicalEnergy_jump_at_fixed_ratio_gt_one`):
    per-step bound $E(u^{n+1}) \le E(u^n) + \frac{1}{2}\alpha\tau_1 \max(1 - \rho_n^{-1}, 0) +
    C_1 \Delta t_n^2$, vanishing of the middle term when $\rho_n \le 1$, $O(\Delta t_n^2)$
    collapse when $|\rho_n - 1| = O(\Delta t_n)$, and an exact affine witness proving that at
    fixed $\rho > 1$ the $O(\tau_1)$ jump survives $\Delta t_n \to 0$.
* **Section 4.3: Global $O(\Delta t_{\max}^2)$ Accuracy** (`\label{prop:global-accuracy}`,
  `norm_ssavvBDF2_global_error_le`, `norm_ssavvBDF2_global_error_with_starter_le`,
  `exists_l2_nonuniform_ssavvBDF2_convergence`): global second-order Hilbert-space convergence
  $\|U_k - u(t_k)\|_H \le C \Delta t_{\max}^2$ and $|W_k - w(t_k)| \le C \Delta t_{\max}^2$ on
  arbitrary non-uniform variable-step meshes with $\rho_n \in [\rho_{\min}, \rho_{\max}] \subset
  (0, 1 + \sqrt{2})$, together with an unconditional non-uniform geometric-mesh (`ρ = 3/2`)
  instantiation in infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2610_30454.adaptiveClampStep`, `Papers.arxiv_2610_30454.adaptiveFloor`,
  `Papers.arxiv_2610_30454.halveToFloor`,
  `Papers.arxiv_2610_30454.exists_halveToFloor_eq_floor`,
  `Papers.arxiv_2610_30454.adaptiveRejectLoop`,
  `Papers.arxiv_2610_30454.adaptiveSSAVStep`,
  `Papers.arxiv_2610_30454.adaptiveClampStep_div_mem_Icc`,
  `Papers.arxiv_2610_30454.adaptiveClampStep_mem_Icc`,
  `Papers.arxiv_2610_30454.adaptiveSSAVStep_properties`.
- `Papers.arxiv_2610_30454.adaptiveSSAVStep_accept_dichotomy`,
  `Papers.arxiv_2610_30454.symEnergy_antitone_along_accepted_steps`,
  `Papers.arxiv_2610_30454.physicalEnergy_uniform_le_of_accepted_chain`,
  `Papers.arxiv_2610_30454.physicalEnergy_per_step_quasi_monotone`,
  `Papers.arxiv_2610_30454.physicalEnergy_jump_at_fixed_ratio_gt_one`.
- `Papers.arxiv_2610_30454.norm_ssavvBDF2_global_error_le`,
  `Papers.arxiv_2610_30454.norm_ssavvBDF2_global_error_with_starter_le`,
  `Papers.arxiv_2610_30454.exists_l2_nonuniform_ssavvBDF2_convergence`.

## Source correspondence

From `main.tex` (`arXiv:2610.30454v1`):

- Section 4.1 (`\label{alg:defect-controller}`, lines 759--836): `adaptiveClampStep`,
  `adaptiveFloor`, `halveToFloor`, `exists_halveToFloor_eq_floor`, `adaptiveRejectLoop`,
  `adaptiveSSAVStep`, `adaptiveClampStep_div_mem_Icc`, `adaptiveClampStep_mem_Icc`,
  `adaptiveSSAVStep_properties`.
- Section 4.2 (`\label{prop:practical-mono}`, lines 837--930):
  `adaptiveSSAVStep_accept_dichotomy`, `symEnergy_antitone_along_accepted_steps`,
  `physicalEnergy_uniform_le_of_accepted_chain`, `physicalEnergy_per_step_quasi_monotone`,
  `physicalEnergy_jump_at_fixed_ratio_gt_one`.
- Section 4.3 (`\label{prop:global-accuracy}`, lines 932--953):
  `norm_ssavvBDF2_global_error_le`, `norm_ssavvBDF2_global_error_with_starter_le`,
  `exists_l2_nonuniform_ssavvBDF2_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30454

open NumericalAnalysis

/-! ### Section 4.1: Algorithm 1 — Adaptive SSAV--$\mathrm{vBDF}2$ Defect Controller -/

section Controller

/-- Sequential box clamp to `[dtMin, dtMax]` followed by ratio clamp to
`[ρMin * dtPrev, ρMax * dtPrev]`. -/
def adaptiveClampStep (dtMin dtMax ρMin ρMax dtPrev dtProp : ℝ) : ℝ :=
  let dtBox := min dtMax (max dtMin dtProp)
  min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox)

/-- Rejection floor $\Delta t_n^{\mathrm{floor}} = \max(\Delta t_{\min}, \rho_{\min}\Delta t_{n-1})$
preserving the lower step-ratio bound under halving. -/
def adaptiveFloor (dtMin ρMin dtPrev : ℝ) : ℝ :=
  max dtMin (ρMin * dtPrev)

/-- Single halving update $\Delta t \mapsto \max(\Delta t^{\mathrm{floor}}, \frac{1}{2}\Delta t)$.
-/
noncomputable def halveToFloor (floor dt : ℝ) : ℝ :=
  max floor ((1 / 2) * dt)

/-- Ratio-bound guarantee of `adaptiveClampStep`: whenever `ρMin ≤ ρMax` and `0 < dtPrev`, the
clamped step `dt = adaptiveClampStep dtMin dtMax ρMin ρMax dtPrev dtProp` ALWAYS satisfies
`dt / dtPrev ∈ Set.Icc ρMin ρMax`. -/
theorem adaptiveClampStep_div_mem_Icc {dtMin dtMax ρMin ρMax dtPrev dtProp : ℝ}
    (hρ : ρMin ≤ ρMax) (hdtPrev : 0 < dtPrev) :
    adaptiveClampStep dtMin dtMax ρMin ρMax dtPrev dtProp / dtPrev ∈ Set.Icc ρMin ρMax := by
  dsimp only [adaptiveClampStep]
  let dtBox := min dtMax (max dtMin dtProp)
  have hlo : ρMin * dtPrev ≤ min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox) :=
    le_min (mul_le_mul_of_nonneg_right hρ hdtPrev.le) (le_max_left _ _)
  have hhi : min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox) ≤ ρMax * dtPrev :=
    min_le_left _ _
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hdtPrev]; exact hlo
  · rw [div_le_iff₀ hdtPrev]; exact hhi

/-- Compatibility box-and-ratio bound of `adaptiveClampStep`: when `0 ≤ dtPrev`, `dtMin ≤ dtMax`,
`ρMin ≤ ρMax`, and `[dtMin, dtMax]` intersects `[ρMin * dtPrev, ρMax * dtPrev]`, the clamped step
lies in BOTH intervals and at or above `adaptiveFloor dtMin ρMin dtPrev`. -/
theorem adaptiveClampStep_mem_Icc {dtMin dtMax ρMin ρMax dtPrev dtProp : ℝ}
    (hdtPrev : 0 ≤ dtPrev) (hdt : dtMin ≤ dtMax) (hρ : ρMin ≤ ρMax)
    (hcompat1 : dtMin ≤ ρMax * dtPrev) (hcompat2 : ρMin * dtPrev ≤ dtMax) :
    let dt := adaptiveClampStep dtMin dtMax ρMin ρMax dtPrev dtProp
    dt ∈ Set.Icc dtMin dtMax ∧
      dt ∈ Set.Icc (ρMin * dtPrev) (ρMax * dtPrev) ∧
      adaptiveFloor dtMin ρMin dtPrev ≤ dt := by
  intro dt
  dsimp only [dt, adaptiveClampStep, adaptiveFloor]
  let dtBox := min dtMax (max dtMin dtProp)
  have hBox_lo : dtMin ≤ dtBox := le_min hdt (le_max_left _ _)
  have hBox_hi : dtBox ≤ dtMax := min_le_left _ _
  have hdt_lo : dtMin ≤ min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox) :=
    le_min hcompat1 (hBox_lo.trans (le_max_right _ _))
  have hdt_hi : min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox) ≤ dtMax :=
    (min_le_right _ _).trans (max_le hcompat2 hBox_hi)
  have hr_lo : ρMin * dtPrev ≤ min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox) :=
    le_min (mul_le_mul_of_nonneg_right hρ hdtPrev) (le_max_left _ _)
  have hr_hi : min (ρMax * dtPrev) (max (ρMin * dtPrev) dtBox) ≤ ρMax * dtPrev :=
    min_le_left _ _
  exact ⟨⟨hdt_lo, hdt_hi⟩, ⟨hr_lo, hr_hi⟩, max_le hdt_lo hr_lo⟩

/-- Closed-form iterate of `halveToFloor` for `0 ≤ floor`: `k` halvings equal
`max floor ((1 / 2) ^ k * dt)`. -/
theorem halveToFloor_iterate_eq {floor dt : ℝ} (hfloor : 0 ≤ floor) (hdt : floor ≤ dt) (k : ℕ) :
    (halveToFloor floor)^[k] dt = max floor ((1 / 2 : ℝ) ^ k * dt) := by
  induction k generalizing dt with
  | zero => simp [max_eq_right hdt]
  | succ k ih =>
    have hge : floor ≤ halveToFloor floor dt := le_max_left _ _
    rw [Function.iterate_succ_apply, ih hge]
    dsimp only [halveToFloor]
    rcases le_total floor ((1 / 2) * dt) with hle | hle
    · rw [max_eq_right hle]
      congr 1
      ring
    · rw [max_eq_left hle]
      have hpow_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hfl : (1 / 2 : ℝ) ^ k * floor ≤ floor :=
        (mul_le_mul_of_nonneg_right hpow_le1 hfloor).trans_eq (one_mul floor)
      have hcomb : (1 / 2 : ℝ) ^ (k + 1) * dt ≤ floor := by
        calc
          (1 / 2 : ℝ) ^ (k + 1) * dt = (1 / 2 : ℝ) ^ k * ((1 / 2) * dt) := by ring
          _ ≤ (1 / 2 : ℝ) ^ k * floor := mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ floor := hfl
      rw [max_eq_left hfl, max_eq_left hcomb]

/-- **Guaranteed Finite Termination of Step Halving**: for any `0 < floor` and `dt : ℝ`, there
exists `K : ℕ` such that `(halveToFloor floor)^[K] dt = floor`. -/
theorem exists_halveToFloor_eq_floor {floor dt : ℝ} (hfloor : 0 < floor) (hdt : floor ≤ dt) :
    ∃ K : ℕ, (halveToFloor floor)^[K] dt = floor := by
  obtain ⟨K, hK⟩ := exists_nat_gt (dt / floor)
  use K
  rw [halveToFloor_iterate_eq hfloor.le hdt]
  refine max_eq_left ?_
  have h2K : (K : ℝ) < (2 : ℝ) ^ K := by
    exact_mod_cast Nat.lt_two_pow_self
  have hdt_lt : dt < floor * (2 : ℝ) ^ K := by
    have h1 : dt / floor < (2 : ℝ) ^ K := hK.trans h2K
    rwa [div_lt_iff₀ hfloor, mul_comm] at h1
  calc
    (1 / 2 : ℝ) ^ K * dt ≤ (1 / 2 : ℝ) ^ K * (floor * (2 : ℝ) ^ K) :=
      mul_le_mul_of_nonneg_left hdt_lt.le (by positivity)
    _ = floor * ((1 / 2 : ℝ) * 2) ^ K := by rw [mul_pow]; ring
    _ = floor := by norm_num

/-- Bounded execution of the symmetric-energy rejection loop: given `k` maximum halvings, step
evaluator `evalEsym : ℝ → ℝ`, current symmetric energy `esymCurr`, `floor`, and candidate `dt`,
halves `dt` while `evalEsym dt > esymCurr` and `dt > floor`. -/
noncomputable def adaptiveRejectAux (evalEsym : ℝ → ℝ) (esymCurr floor : ℝ) : ℕ → ℝ → ℝ
  | 0, dt => dt
  | k + 1, dt =>
    @ite _ (esymCurr < evalEsym dt ∧ floor < dt) (Classical.propDecidable _)
      (adaptiveRejectAux evalEsym esymCurr floor k (halveToFloor floor dt))
      dt

/-- Fuel-free symmetric-energy rejection loop: when `0 < floor ≤ dt₀`, chooses an Archimedean
halving bound `K` so `(halveToFloor floor)^[K] dt₀ = floor` and runs `adaptiveRejectAux` to exact
termination; returns `dt₀` otherwise. -/
noncomputable def adaptiveRejectLoop (evalEsym : ℝ → ℝ) (esymCurr floor dt₀ : ℝ) : ℝ :=
  @dite _ (0 < floor ∧ floor ≤ dt₀) (Classical.propDecidable _)
    (fun hfl ↦ adaptiveRejectAux evalEsym esymCurr floor
      (Classical.choose (exists_halveToFloor_eq_floor hfl.1 hfl.2)) dt₀)
    (fun _ ↦ dt₀)

private lemma adaptiveRejectAux_mem_and_stop
    {evalEsym : ℝ → ℝ} {esymCurr floor : ℝ} (hfloor : 0 ≤ floor) :
    ∀ (k : ℕ) (dt : ℝ),
      floor ≤ dt →
      adaptiveRejectAux evalEsym esymCurr floor k dt ∈ Set.Icc floor dt ∧
        ((halveToFloor floor)^[k] dt ≤ floor →
          evalEsym (adaptiveRejectAux evalEsym esymCurr floor k dt) ≤ esymCurr ∨
            adaptiveRejectAux evalEsym esymCurr floor k dt = floor)
  | 0, dt, hdt => by
    refine ⟨⟨hdt, le_rfl⟩, fun hk ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq] at hk
    exact Or.inr (le_antisymm hk hdt)
  | k + 1, dt, hdt => by
    dsimp only [adaptiveRejectAux]
    split_ifs with hcond
    · have hnext_ge : floor ≤ halveToFloor floor dt := le_max_left _ _
      have hnext_le : halveToFloor floor dt ≤ dt := max_le hdt (by linarith)
      obtain ⟨hmem, hstop⟩ := adaptiveRejectAux_mem_and_stop hfloor k (halveToFloor floor dt)
        hnext_ge
      refine ⟨⟨hmem.1, hmem.2.trans hnext_le⟩, fun hk ↦ hstop ?_⟩
      rwa [Function.iterate_succ_apply] at hk
    · refine ⟨⟨hdt, le_rfl⟩, fun _ ↦ ?_⟩
      by_cases he : evalEsym dt ≤ esymCurr
      · exact Or.inl he
      · have hle_fl : dt ≤ floor := by
          by_contra hgt
          exact hcond ⟨not_le.mp he, not_le.mp hgt⟩
        exact Or.inr (le_antisymm hle_fl hdt)

/-- Fundamental invariants of `adaptiveRejectLoop`: when `0 < floor ≤ dt₀`, the accepted step `dt`
satisfies `floor ≤ dt ≤ dt₀` AND the stopping condition
`evalEsym dt ≤ esymCurr ∨ dt = floor`. -/
theorem adaptiveRejectLoop_spec {evalEsym : ℝ → ℝ} {esymCurr floor dt₀ : ℝ}
    (hfloor : 0 < floor) (hdt₀ : floor ≤ dt₀) :
    let dt := adaptiveRejectLoop evalEsym esymCurr floor dt₀
    dt ∈ Set.Icc floor dt₀ ∧ (evalEsym dt ≤ esymCurr ∨ dt = floor) := by
  have hcond : 0 < floor ∧ floor ≤ dt₀ := ⟨hfloor, hdt₀⟩
  have hloop_eq : adaptiveRejectLoop evalEsym esymCurr floor dt₀ =
      adaptiveRejectAux evalEsym esymCurr floor
        (Classical.choose (exists_halveToFloor_eq_floor hcond.1 hcond.2)) dt₀ :=
    dite_eq_left_of_eq_true (eq_true hcond)
  dsimp only
  rw [hloop_eq]
  let K := Classical.choose (exists_halveToFloor_eq_floor hcond.1 hcond.2)
  have hK : (halveToFloor floor)^[K] dt₀ = floor :=
    Classical.choose_spec (exists_halveToFloor_eq_floor hcond.1 hcond.2)
  obtain ⟨hmem, hstop⟩ := adaptiveRejectAux_mem_and_stop hfloor.le K dt₀ hdt₀
  exact ⟨hmem, hstop hK.le⟩

/-- **Full Adaptive SSAV--$\mathrm{vBDF}2$ Controller Step**: given Hilbert-space gradient-flow
operators `M, L, Enl, G`, parameters `C, S`, controller parameters
`α, τ₁, τ₂, δ, dtMin, dtMax, ρMin, ρMax`, previous symmetric energy `esymPrev`, previous step size
`dtPrev`, and two-level states `(uCurr, wCurr), (uPrev, wPrev)`:
1. Computes `esymCurr = symEnergy (totalEnergy L Enl) uCurr uPrev` and
   `D_n = discreteSymEnergyRate esymCurr esymPrev dtPrev`;
2. Proposes `dtProp = regRateStep α τ₁ τ₂ δ D_n` and clamps `dt₀ = adaptiveClampStep ... dtProp`;
3. Runs `adaptiveRejectLoop` with floor `adaptiveFloor dtMin ρMin dtPrev` on the SSAV candidate
   `ssavvBDF2Step M L Enl G C S dt (dt / dtPrev) uCurr uPrev wCurr wPrev`;
4. Returns `((uNext, wNext), dt, dt / dtPrev)`. -/
noncomputable def adaptiveSSAVStep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H)
    (C S α τ₁ τ₂ δ dtMin dtMax ρMin ρMax esymPrev dtPrev : ℝ)
    (uCurr uPrev : H) (wCurr wPrev : ℝ) : (H × ℝ) × ℝ × ℝ :=
  let E := totalEnergy L Enl
  let esymCurr := symEnergy E uCurr uPrev
  let Dn := discreteSymEnergyRate esymCurr esymPrev dtPrev
  let dtProp := regRateStep α τ₁ τ₂ δ Dn
  let dt₀ := adaptiveClampStep dtMin dtMax ρMin ρMax dtPrev dtProp
  let floor := adaptiveFloor dtMin ρMin dtPrev
  let evalEsym : ℝ → ℝ := fun dt ↦
    let cand := ssavvBDF2Step M L Enl G C S dt (dt / dtPrev) uCurr uPrev wCurr wPrev
    symEnergy E cand.1 uCurr
  let dt := adaptiveRejectLoop evalEsym esymCurr floor dt₀
  let ρ := dt / dtPrev
  (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev, dt, ρ)

/-- **Structural Invariants of `adaptiveSSAVStep`**: whenever `0 < dtPrev`, `0 < dtMin ≤ dtMax`,
`ρMin ≤ ρMax`, and `[dtMin, dtMax]` intersects `[ρMin * dtPrev, ρMax * dtPrev]`, the output
`((uNext, wNext), dt, ρ)` satisfies `dt ∈ [dtMin, dtMax]`, `ρ = dt / dtPrev ∈ [ρMin, ρMax]`,
`adaptiveFloor dtMin ρMin dtPrev ≤ dt`, and the acceptance dichotomy
`symEnergy E uNext uCurr ≤ symEnergy E uCurr uPrev ∨ dt = adaptiveFloor ...`. -/
theorem adaptiveSSAVStep_properties
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {C S α τ₁ τ₂ δ dtMin dtMax ρMin ρMax esymPrev dtPrev : ℝ}
    {uCurr uPrev : H} {wCurr wPrev : ℝ}
    (hdtPrev : 0 < dtPrev) (hdtMin : 0 < dtMin) (hdt : dtMin ≤ dtMax)
    (hρ : ρMin ≤ ρMax)
    (hcompat1 : dtMin ≤ ρMax * dtPrev) (hcompat2 : ρMin * dtPrev ≤ dtMax) :
    let out := adaptiveSSAVStep M L Enl G C S α τ₁ τ₂ δ dtMin dtMax ρMin ρMax
      esymPrev dtPrev uCurr uPrev wCurr wPrev
    let uNext := out.1.1
    let dt := out.2.1
    let ρ := out.2.2
    let E := totalEnergy L Enl
    dt ∈ Set.Icc dtMin dtMax ∧
      ρ ∈ Set.Icc ρMin ρMax ∧
      adaptiveFloor dtMin ρMin dtPrev ≤ dt ∧
      (symEnergy E uNext uCurr ≤ symEnergy E uCurr uPrev ∨
        dt = adaptiveFloor dtMin ρMin dtPrev) := by
  dsimp only [adaptiveSSAVStep]
  let E := totalEnergy L Enl
  let esymCurr := symEnergy E uCurr uPrev
  let Dn := discreteSymEnergyRate esymCurr esymPrev dtPrev
  let dtProp := regRateStep α τ₁ τ₂ δ Dn
  let dt₀ := adaptiveClampStep dtMin dtMax ρMin ρMax dtPrev dtProp
  let floor := adaptiveFloor dtMin ρMin dtPrev
  have hfl_pos : 0 < floor := hdtMin.trans_le (le_max_left _ _)
  obtain ⟨hdt₀_box, hdt₀_rat, hfl_le_dt₀⟩ :=
    adaptiveClampStep_mem_Icc hdtPrev.le hdt hρ hcompat1 hcompat2 (dtProp := dtProp)
  let evalEsym : ℝ → ℝ := fun s ↦
    symEnergy E (ssavvBDF2Step M L Enl G C S s (s / dtPrev) uCurr uPrev wCurr wPrev).1 uCurr
  obtain ⟨hmem_loop, hdichot⟩ := adaptiveRejectLoop_spec (evalEsym := evalEsym)
    (esymCurr := esymCurr) hfl_pos hfl_le_dt₀
  let dt := adaptiveRejectLoop evalEsym esymCurr floor dt₀
  have hdt_lo : dtMin ≤ dt := (le_max_left dtMin (ρMin * dtPrev)).trans hmem_loop.1
  have hdt_hi : dt ≤ dtMax := hmem_loop.2.trans hdt₀_box.2
  have hρ_lo : ρMin ≤ dt / dtPrev := by
    rw [le_div_iff₀ hdtPrev]
    exact (le_max_right dtMin (ρMin * dtPrev)).trans hmem_loop.1
  have hρ_hi : dt / dtPrev ≤ ρMax := by
    rw [div_le_iff₀ hdtPrev]
    exact hmem_loop.2.trans hdt₀_rat.2
  exact ⟨⟨hdt_lo, hdt_hi⟩, ⟨hρ_lo, hρ_hi⟩, hmem_loop.1, hdichot⟩

end Controller

/-! ### Section 4.2: Energy Stability of Accepted Steps -/

section EnergyStability

/-- **Practical Monotonicity Above the Floor**: whenever an `adaptiveSSAVStep` is accepted strictly
above `adaptiveFloor dtMin ρMin dtPrev`, the symmetric energy is non-increasing:
`symEnergy E uNext uCurr ≤ symEnergy E uCurr uPrev`. -/
theorem adaptiveSSAVStep_accept_dichotomy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {C S α τ₁ τ₂ δ dtMin dtMax ρMin ρMax esymPrev dtPrev : ℝ}
    {uCurr uPrev : H} {wCurr wPrev : ℝ}
    (hdtPrev : 0 < dtPrev) (hdtMin : 0 < dtMin) (hdt : dtMin ≤ dtMax)
    (hρ : ρMin ≤ ρMax)
    (hcompat1 : dtMin ≤ ρMax * dtPrev) (hcompat2 : ρMin * dtPrev ≤ dtMax) :
    let out := adaptiveSSAVStep M L Enl G C S α τ₁ τ₂ δ dtMin dtMax ρMin ρMax
      esymPrev dtPrev uCurr uPrev wCurr wPrev
    adaptiveFloor dtMin ρMin dtPrev < out.2.1 →
      symEnergy (totalEnergy L Enl) out.1.1 uCurr ≤
        symEnergy (totalEnergy L Enl) uCurr uPrev := by
  intro out hgt
  obtain ⟨-, -, -, hdichot⟩ :=
    adaptiveSSAVStep_properties (M := M) (L := L) (Enl := Enl) (G := G)
      (C := C) (S := S) (α := α) (τ₁ := τ₁) (τ₂ := τ₂) (δ := δ) (esymPrev := esymPrev)
      (uCurr := uCurr) (uPrev := uPrev) (wCurr := wCurr) (wPrev := wPrev)
      hdtPrev hdtMin hdt hρ hcompat1 hcompat2
  rcases hdichot with hle | heq
  · exact hle
  · exfalso; exact hgt.ne' heq

/-- Telescoping monotonicity of `symEnergy` along any chain of steps accepted above the floor. -/
theorem symEnergy_antitone_along_accepted_steps
    {X : Type*} [AddCommGroup X] (E : X → ℝ) {U : ℕ → X} {n₀ N : ℕ}
    (haccept : ∀ k, n₀ ≤ k → k < N →
      symEnergy E (U (k + 1)) (U k) ≤ symEnergy E (U k) (U (k - 1))) :
    ∀ n, n₀ ≤ n → n ≤ N → symEnergy E (U n) (U (n - 1)) ≤ symEnergy E (U n₀) (U (n₀ - 1)) := by
  intro n hn₀ hnN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn₀
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : n₀ + m < N := by omega
    have hstep := haccept (n₀ + m) (Nat.le_add_right n₀ m) hm_lt
    rw [show n₀ + (m + 1) = n₀ + m + 1 by omega, Nat.add_sub_cancel]
    exact hstep.trans (ih (Nat.le_add_right n₀ m) (by omega))

/-- **Uniform Physical Energy Bound**: if every step between `n₀` and `N` satisfies
`symEnergy E (U (k + 1)) (U k) ≤ symEnergy E (U k) (U (k - 1))` and the local discrepancy bound
`|symEnergy E (U k) (U (k - 1)) - E (U k)| ≤ (1 / 2) * α * τ₁ + C₀ * dtMax ^ 2` holds at `n₀` and
`n`, then `E (U n) ≤ E (U n₀) + α * τ₁ + 2 * C₀ * dtMax ^ 2` uniformly in `n`. -/
theorem physicalEnergy_uniform_le_of_accepted_chain
    {X : Type*} [AddCommGroup X] {E : X → ℝ} {U : ℕ → X}
    {α τ₁ C₀ dtMax : ℝ} {n₀ n N : ℕ}
    (hn₀ : n₀ ≤ n) (hnN : n ≤ N)
    (haccept : ∀ k, n₀ ≤ k → k < N →
      symEnergy E (U (k + 1)) (U k) ≤ symEnergy E (U k) (U (k - 1)))
    (hloc_n₀ : |symEnergy E (U n₀) (U (n₀ - 1)) - E (U n₀)| ≤
      (1 / 2) * α * τ₁ + C₀ * dtMax ^ 2)
    (hloc_n : |symEnergy E (U n) (U (n - 1)) - E (U n)| ≤
      (1 / 2) * α * τ₁ + C₀ * dtMax ^ 2) :
    E (U n) ≤ E (U n₀) + α * τ₁ + 2 * C₀ * dtMax ^ 2 := by
  have hmono := symEnergy_antitone_along_accepted_steps E haccept n hn₀ hnN
  have hn_le : E (U n) - symEnergy E (U n) (U (n - 1)) ≤ (1 / 2) * α * τ₁ + C₀ * dtMax ^ 2 := by
    have h := neg_abs_le (symEnergy E (U n) (U (n - 1)) - E (U n))
    linarith
  have hn₀_le : symEnergy E (U n₀) (U (n₀ - 1)) - E (U n₀) ≤
      (1 / 2) * α * τ₁ + C₀ * dtMax ^ 2 :=
    (le_abs_self _).trans hloc_n₀
  linarith

/-- **Per-Step Physical Quasi-Monotonicity**: for any accepted step with
`symEnergy E uNext uCurr ≤ symEnergy E uCurr uPrev`, step sizes `0 < dtPrev`, `dt = ρ * dtPrev`
(`0 < ρ`), non-positive dissipation rate `edotCurr ≤ 0` obeying `dt * |edotCurr| ≤ α * τ₁`
(`0 ≤ α * τ₁`), Lipschitz energy derivative `|edotNext - edotCurr| ≤ M_E2 * dt`, and two-step
symmetric-energy linkage remainders bounded by `C₀ * h ^ 2`:
1. General ratio bound:
   `E uNext ≤ E uCurr + (1 / 2) * α * τ₁ * max (1 - ρ⁻¹) 0 +
     ((1 / 2) * M_E2 + C₀ * (1 + ρ⁻¹ ^ 2)) * dt ^ 2`;
2. Non-increasing step corollary (`ρ ≤ 1`): the `O(τ₁)` middle term vanishes identically;
3. Quasi-uniform ratio corollary (`|ρ - 1| ≤ C_ρ * dt`): the middle term collapses to
   `(1 / 2) * α * τ₁ * (C_ρ * ρ⁻¹) * dt`. -/
theorem physicalEnergy_per_step_quasi_monotone
    {X : Type*} [AddCommGroup X] {E : X → ℝ} {uPrev uCurr uNext : X}
    {dtPrev dt ρ edotCurr edotNext α τ₁ M_E2 C₀ : ℝ}
    (hdtPrev : 0 < dtPrev) (hρ : 0 < ρ) (hdt_eq : dt = ρ * dtPrev)
    (haccept : symEnergy E uNext uCurr ≤ symEnergy E uCurr uPrev)
    (hdiss : edotCurr ≤ 0)
    (hατ : 0 ≤ α * τ₁)
    (hrate_bd : dt * |edotCurr| ≤ α * τ₁)
    (hedot_lip : |edotNext - edotCurr| ≤ M_E2 * dt)
    (hlinkCurr : |symEnergy E uCurr uPrev - E uCurr - (1 / 2) * dtPrev * edotCurr| ≤
      C₀ * dtPrev ^ 2)
    (hlinkNext : |symEnergy E uNext uCurr - E uNext - (1 / 2) * dt * edotNext| ≤
      C₀ * dt ^ 2) :
    let C₁ := (1 / 2) * M_E2 + C₀ * (1 + ρ⁻¹ ^ 2)
    E uNext ≤ E uCurr + (1 / 2) * (α * τ₁) * max (1 - ρ⁻¹) 0 + C₁ * dt ^ 2 ∧
      (ρ ≤ 1 → E uNext ≤ E uCurr + C₁ * dt ^ 2) ∧
      ∀ C_ρ : ℝ, |ρ - 1| ≤ C_ρ * dt →
        E uNext ≤ E uCurr + ((1 / 2) * (α * τ₁) * (C_ρ * ρ⁻¹)) * dt + C₁ * dt ^ 2 := by
  intro C₁
  have hdt : 0 < dt := by rw [hdt_eq]; positivity
  have hdtPrev_eq : dtPrev = ρ⁻¹ * dt := by
    rw [hdt_eq]
    field_simp [hρ.ne']
  let RCurr := symEnergy E uCurr uPrev - E uCurr - (1 / 2) * dtPrev * edotCurr
  let RNext := symEnergy E uNext uCurr - E uNext - (1 / 2) * dt * edotNext
  have hdiff_le :
      E uNext - E uCurr ≤
        (1 / 2) * (dtPrev * edotCurr - dt * edotNext) + RCurr - RNext := by
    dsimp only [RCurr, RNext]
    linarith [haccept]
  have habs_edot : |edotCurr| = -edotCurr := abs_of_nonpos hdiss
  have hmid_decomp :
      (1 / 2) * (dtPrev * edotCurr - dt * edotNext) =
        (1 / 2) * (dt * |edotCurr|) * (1 - ρ⁻¹) - (1 / 2) * dt * (edotNext - edotCurr) := by
    rw [hdtPrev_eq, habs_edot]
    ring
  have hlip_term : -(1 / 2) * dt * (edotNext - edotCurr) ≤ (1 / 2) * M_E2 * dt ^ 2 := by
    have hneg := neg_abs_le (edotNext - edotCurr)
    have h1 : -(edotNext - edotCurr) ≤ M_E2 * dt := by linarith [hedot_lip]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2) * dt)
    linarith
  have hRCurr_bd : RCurr ≤ C₀ * ρ⁻¹ ^ 2 * dt ^ 2 := by
    have h1 : RCurr ≤ C₀ * dtPrev ^ 2 := (le_abs_self RCurr).trans hlinkCurr
    exact h1.trans_eq (by rw [hdtPrev_eq]; ring)
  have hRNext_bd : -RNext ≤ C₀ * dt ^ 2 := by
    have h1 := neg_abs_le RNext
    linarith [hlinkNext]
  have hlead_pos_part :
      (1 / 2) * (dt * |edotCurr|) * (1 - ρ⁻¹) ≤
        (1 / 2) * (α * τ₁) * max (1 - ρ⁻¹) 0 := by
    calc
      (1 / 2) * (dt * |edotCurr|) * (1 - ρ⁻¹)
        ≤ (1 / 2) * (dt * |edotCurr|) * max (1 - ρ⁻¹) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ (1 / 2) * (α * τ₁) * max (1 - ρ⁻¹) 0 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrate_bd (by positivity))
            (le_max_right _ _)
  have hmain : E uNext ≤ E uCurr + (1 / 2) * (α * τ₁) * max (1 - ρ⁻¹) 0 + C₁ * dt ^ 2 := by
    dsimp only [C₁]
    linarith [hdiff_le, hmid_decomp, hlead_pos_part, hlip_term, hRCurr_bd, hRNext_bd]
  refine ⟨hmain, fun hρ_le1 ↦ ?_, fun C_ρ hCρ ↦ ?_⟩
  · have hinv_ge1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ_le1
    have hmax0 : max (1 - ρ⁻¹) 0 = 0 := max_eq_right (by linarith)
    rw [hmax0, mul_zero, add_zero] at hmain
    exact hmain
  · have h1_sub : 1 - ρ⁻¹ = (ρ - 1) * ρ⁻¹ := by
      field_simp [hρ.ne']
    have hmax_le : max (1 - ρ⁻¹) 0 ≤ C_ρ * ρ⁻¹ * dt := by
      have hCρ_nn : 0 ≤ C_ρ :=
        nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hCρ) hdt
      refine max_le ?_ (by positivity)
      rw [h1_sub]
      calc
        (ρ - 1) * ρ⁻¹ ≤ |ρ - 1| * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hρ.le)
        _ ≤ (C_ρ * dt) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right hCρ (inv_nonneg.mpr hρ.le)
        _ = C_ρ * ρ⁻¹ * dt := by ring
    have hmul := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ (1 / 2) * (α * τ₁))
    linarith [hmain]

/-- **Sharpness Witness for Physical Energy Rise Under Symmetric-Energy Acceptance**:
for the coercive quadratic energy $E(x) = x^2$ on $\mathbb{R}$, at any fixed tolerance scale
$\tau > 0$ (`uPrev = -2 * Real.sqrt τ, uCurr = Real.sqrt τ, uNext = (3 / 2) * Real.sqrt τ`), the
symmetric energy strictly decreases (`symEnergy E uNext uCurr < symEnergy E uCurr uPrev`, so the
step passes the acceptance test) while the physical energy strictly increases by
`E uNext - E uCurr = (5 / 4) * τ > 0` independent of step size. -/
theorem physicalEnergy_jump_at_fixed_ratio_gt_one {τ : ℝ} (hτ : 0 < τ) :
    let E : ℝ → ℝ := fun x ↦ x ^ 2
    let s := Real.sqrt τ
    let uPrev : ℝ := -2 * s
    let uCurr : ℝ := s
    let uNext : ℝ := (3 / 2) * s
    symEnergy E uNext uCurr < symEnergy E uCurr uPrev ∧
      E uNext - E uCurr = (5 / 4) * τ ∧
      0 < E uNext - E uCurr := by
  intro E s uPrev uCurr uNext
  have hsq : s ^ 2 = τ := Real.sq_sqrt hτ.le
  have hsmul : ∀ x : ℝ, (2 : ℤ) • x = 2 * x := fun x ↦ by rw [two_zsmul, two_mul]
  have hesym_next : symEnergy E uNext uCurr = (25 / 8) * τ := by
    rw [symEnergy_def]
    dsimp only [E, uNext, uCurr]
    rw [hsmul]
    calc
      (1 / 2) * (((3 / 2) * s) ^ 2 + (2 * ((3 / 2) * s) - s) ^ 2)
        = (25 / 8) * s ^ 2 := by ring
      _ = (25 / 8) * τ := by rw [hsq]
  have hesym_curr : symEnergy E uCurr uPrev = (17 / 2) * τ := by
    rw [symEnergy_def]
    dsimp only [E, uCurr, uPrev]
    rw [hsmul]
    calc
      (1 / 2) * (s ^ 2 + (2 * s - -2 * s) ^ 2)
        = (17 / 2) * s ^ 2 := by ring
      _ = (17 / 2) * τ := by rw [hsq]
  have hdiff : E uNext - E uCurr = (5 / 4) * τ := by
    dsimp only [E, uNext, uCurr]
    calc
      ((3 / 2) * s) ^ 2 - s ^ 2 = (5 / 4) * s ^ 2 := by ring
      _ = (5 / 4) * τ := by rw [hsq]
  refine ⟨?_, hdiff, ?_⟩
  · rw [hesym_next, hesym_curr]
    linarith
  · rw [hdiff]
    linarith

/-- **End-to-End Uniform Physical Energy Bound Under the Combined Monitor Rule**: along a $C^2$
trajectory $u : \mathbb{R} \to X$ on $[0, T]$ with
Fréchet derivative `DE` of `E`, if the time partition `0 ≤ t 0 ≤ ... ≤ t N ≤ T` has steps bounded
by `dtMax` and governed by `combinedRateStep α τ₁ τ₂ |deriv (E ∘ u) (t k)|` (`0 ≤ α`, `0 < τ₁`),
and every step $n_0 \le k < N$ is accepted above the floor (`symEnergy E (u (t (k + 1))) (u (t k))
≤ symEnergy E (u (t k)) (u (t (k - 1)))`), then for all $1 \le n_0 \le n \le N$,
`E (u (t n)) ≤ E (u (t n₀)) + α * τ₁ + 2 * C₀ * dtMax ^ 2` uniformly in $n$. -/
theorem physicalEnergy_uniform_le_of_combinedRateStep
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u u' u'' : ℝ → X} {t : ℕ → ℝ}
    {T α τ₁ τ₂ dtMax M₁ M₂ M_DE L_DE : ℝ} {n₀ n N : ℕ}
    (hn₀1 : 1 ≤ n₀) (hn₀ : n₀ ≤ n) (hnN : n ≤ N)
    (ht0 : 0 ≤ t 0) (htN : t N ≤ T)
    (hgrid : ∀ k < N, 0 ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ dtMax)
    (hα : 0 ≤ α) (hτ₁ : 0 < τ₁)
    (hrule : ∀ k, 1 ≤ k → k ≤ N →
      t k - t (k - 1) ≤ combinedRateStep α τ₁ τ₂ |deriv (E ∘ u) (t k)|)
    (haccept : ∀ k, n₀ ≤ k → k < N →
      symEnergy E (u (t (k + 1))) (u (t k)) ≤ symEnergy E (u (t k)) (u (t (k - 1))))
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hM₁ : ∀ s ∈ Set.Icc 0 T, ‖u' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Set.Icc 0 T, ‖u'' s‖ ≤ M₂)
    (hDE : ∀ x : X, HasFDerivAt E (DE x) x)
    (hM_DE : ∀ s ∈ Set.Icc 0 T, ‖DE (u s)‖ ≤ M_DE)
    (hDE_lip : ∀ x y : X, ‖DE x - DE y‖ ≤ L_DE * ‖x - y‖) :
    let C₀ := (1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * dtMax) ^ 2
    E (u (t n)) ≤ E (u (t n₀)) + α * τ₁ + 2 * C₀ * dtMax ^ 2 := by
  intro C₀
  have ht_mono : ∀ j k, j ≤ k → k ≤ N → t j ≤ t k := by
    intro j k hjk hkN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hlt : j + d < N := by omega
      have h1 : t j ≤ t (j + d) := ih (Nat.le_add_right j d) (by omega)
      have h2 : 0 ≤ t (j + d + 1) - t (j + d) := (hgrid (j + d) hlt).1
      rw [show j + (d + 1) = j + d + 1 by omega]
      linarith
  have hloc : ∀ k, 1 ≤ k → k ≤ N →
      |symEnergy E (u (t k)) (u (t (k - 1))) - E (u (t k))| ≤
        (1 / 2) * α * τ₁ + C₀ * dtMax ^ 2 := by
    intro k hk1 hkN
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hk_lt : k - 1 < N := by omega
    obtain ⟨hh0, hh_max⟩ := hgrid (k - 1) hk_lt
    rw [hsub] at hh0 hh_max
    have htk_prev0 : 0 ≤ t (k - 1) := ht0.trans (ht_mono 0 (k - 1) (Nat.zero_le _) (by omega))
    have htk_T : t k ≤ T := (ht_mono k N hkN le_rfl).trans htN
    have htk_mem : t k ∈ Set.Icc 0 T := ⟨htk_prev0.trans (by linarith), htk_T⟩
    have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ (t k) htk_mem)
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (t k) htk_mem)
    have hM_DE_nn : 0 ≤ M_DE := (norm_nonneg _).trans (hM_DE (t k) htk_mem)
    have hraw := abs_symEnergy_sub_energy_le_of_combinedRateStep
      hh0 (by ring : t k = t (k - 1) + (t k - t (k - 1))) hα hτ₁ (hrule k hk1 hkN)
      (fun s hs ↦ hu s ⟨htk_prev0.trans hs.1, hs.2.trans htk_T⟩)
      (fun s hs ↦ hu' s ⟨htk_prev0.trans hs.1, hs.2.trans htk_T⟩)
      (hM₁ (t k) htk_mem)
      (fun s hs ↦ hM₂ s ⟨htk_prev0.trans hs.1, hs.2.trans htk_T⟩)
      hDE (hM_DE (t k) htk_mem) hDE_lip
    have hC₀_le : (1 / 4) * M_DE * M₂ +
        (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * (t k - t (k - 1))) ^ 2 ≤ C₀ := by
      dsimp only [C₀]
      have hsq : (M₁ + (1 / 2) * M₂ * (t k - t (k - 1))) ^ 2 ≤
          (M₁ + (1 / 2) * M₂ * dtMax) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (1 / 4) * max L_DE 0)
      linarith
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hrem_le : ((1 / 4) * M_DE * M₂ +
        (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * (t k - t (k - 1))) ^ 2) *
          (t k - t (k - 1)) ^ 2 ≤ C₀ * dtMax ^ 2 :=
      mul_le_mul hC₀_le (pow_le_pow_left₀ hh0 hh_max 2) (sq_nonneg _) hC₀_nn
    linarith [hraw, hrem_le]
  exact physicalEnergy_uniform_le_of_accepted_chain (U := fun k ↦ u (t k))
    hn₀ hnN haccept (hloc n₀ hn₀1 (hn₀.trans hnN)) (hloc n (hn₀1.trans hn₀) hnN)

/-- **End-to-End Per-Step Physical Quasi-Monotonicity Along Smooth Trajectories**: along a $C^2$
dissipative trajectory $u : \mathbb{R} \to X$
across consecutive intervals $[t_{n-1}, t_n]$ of length $\Delta t_{n-1} > 0$ and $[t_n, t_{n+1}]$
of length $\Delta t_n = \rho_n \Delta t_{n-1} > 0$, if the step is accepted (`symEnergy E (u tNext)
(u tCurr) ≤ symEnergy E (u tCurr) (u tPrev)`) and governed by `combinedRateStep α τ₁ τ₂
|deriv (E ∘ u) tCurr|` (`0 ≤ α`, `0 < τ₁`), then `E (u tNext) ≤ E (u tCurr) + (1 / 2) * α * τ₁ *
max (1 - ρ⁻¹) 0 + C₁ * dt ^ 2`, collapsing to `C₁ * dt ^ 2` when `ρ ≤ 1` and to `O(τ₁ * dt +
dt ^ 2)` when `|ρ - 1| ≤ C_ρ * dt`. -/
theorem physicalEnergy_per_step_quasi_monotone_of_trajectory
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {DE : X → X →L[ℝ] ℝ} {u u' u'' : ℝ → X} {E'' : ℝ → ℝ}
    {tPrev tCurr tNext dtPrev dt ρ α τ₁ τ₂ M₁ M₂ M_DE L_DE M_E2 : ℝ}
    (hdtPrev : 0 < dtPrev) (hρ : 0 < ρ) (hdt_eq : dt = ρ * dtPrev)
    (htCurr : tCurr = tPrev + dtPrev) (htNext : tNext = tCurr + dt)
    (haccept : symEnergy E (u tNext) (u tCurr) ≤ symEnergy E (u tCurr) (u tPrev))
    (hα : 0 ≤ α) (hτ₁ : 0 < τ₁)
    (hstep : dt ≤ combinedRateStep α τ₁ τ₂ |deriv (E ∘ u) tCurr|)
    (hdiss : deriv (E ∘ u) tCurr ≤ 0)
    (hu : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc tPrev tNext, HasDerivAt u' (u'' s) s)
    (hM₁ : ∀ s ∈ Set.Icc tPrev tNext, ‖u' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Set.Icc tPrev tNext, ‖u'' s‖ ≤ M₂)
    (hDE : ∀ x : X, HasFDerivAt E (DE x) x)
    (hM_DE : ∀ s ∈ Set.Icc tPrev tNext, ‖DE (u s)‖ ≤ M_DE)
    (hDE_lip : ∀ x y : X, ‖DE x - DE y‖ ≤ L_DE * ‖x - y‖)
    (hE' : ∀ s ∈ Set.Icc tCurr tNext, HasDerivAt (fun τ ↦ DE (u τ) (u' τ)) (E'' s) s)
    (hM_E2 : ∀ s ∈ Set.Icc tCurr tNext, |E'' s| ≤ M_E2) :
    let hMax := max dtPrev dt
    let C₀ := (1 / 4) * M_DE * M₂ + (1 / 4) * max L_DE 0 * (M₁ + (1 / 2) * M₂ * hMax) ^ 2
    let C₁ := (1 / 2) * M_E2 + C₀ * (1 + ρ⁻¹ ^ 2)
    E (u tNext) ≤ E (u tCurr) + (1 / 2) * (α * τ₁) * max (1 - ρ⁻¹) 0 + C₁ * dt ^ 2 ∧
      (ρ ≤ 1 → E (u tNext) ≤ E (u tCurr) + C₁ * dt ^ 2) ∧
      ∀ C_ρ : ℝ, |ρ - 1| ≤ C_ρ * dt →
        E (u tNext) ≤ E (u tCurr) + ((1 / 2) * (α * τ₁) * (C_ρ * ρ⁻¹)) * dt + C₁ * dt ^ 2 := by
  intro hMax C₀ C₁
  have hdt : 0 < dt := by rw [hdt_eq]; positivity
  have htCurr_mem : tCurr ∈ Set.Icc tPrev tNext := ⟨by linarith, by linarith⟩
  have htNext_mem : tNext ∈ Set.Icc tPrev tNext := ⟨by linarith, le_rfl⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ tCurr htCurr_mem)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ tCurr htCurr_mem)
  have hM_DE_nn : 0 ≤ M_DE := (norm_nonneg _).trans (hM_DE tCurr htCurr_mem)
  have hderiv_curr : deriv (E ∘ u) tCurr = DE (u tCurr) (u' tCurr) :=
    ((hDE (u tCurr)).comp_hasDerivAt tCurr (hu tCurr htCurr_mem)).deriv
  have hderiv_next : deriv (E ∘ u) tNext = DE (u tNext) (u' tNext) :=
    ((hDE (u tNext)).comp_hasDerivAt tNext (hu tNext htNext_mem)).deriv
  have hrate_bd : dt * |deriv (E ∘ u) tCurr| ≤ α * τ₁ :=
    (mul_le_mul_of_nonneg_right hstep (abs_nonneg _)).trans
      (combinedRateStep_mul_rate_le hα hτ₁ (abs_nonneg _))
  have hedot_lip : |deriv (E ∘ u) tNext - deriv (E ∘ u) tCurr| ≤ M_E2 * dt := by
    rw [hderiv_next, hderiv_curr]
    have hsub : ∀ s ∈ Set.Icc tCurr tNext,
        HasDerivWithinAt (fun τ ↦ DE (u τ) (u' τ)) (E'' s) (Set.Icc tCurr tNext) s :=
      fun s hs ↦ (hE' s hs).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hsub
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hM_E2 s (Set.Ico_subset_Icc_self hs))
      tNext ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by rw [htNext]; ring)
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
      |symEnergy E (u tCurr) (u tPrev) - E (u tCurr) -
          (1 / 2) * dtPrev * deriv (E ∘ u) tCurr| ≤ C₀ * dtPrev ^ 2 := by
    have hraw := abs_symEnergy_linkage_le hdtPrev.le htCurr
      (fun s hs ↦ hu s ⟨hs.1, by linarith [hs.2]⟩)
      (fun s hs ↦ hu' s ⟨hs.1, by linarith [hs.2]⟩)
      (hM₁ tCurr htCurr_mem)
      (fun s hs ↦ hM₂ s ⟨hs.1, by linarith [hs.2]⟩)
      hDE (hM_DE tCurr htCurr_mem) hDE_lip
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (hC₀_mono dtPrev ⟨hdtPrev.le, le_max_left _ _⟩) (sq_nonneg _))
  have hlinkNext :
      |symEnergy E (u tNext) (u tCurr) - E (u tNext) -
          (1 / 2) * dt * deriv (E ∘ u) tNext| ≤ C₀ * dt ^ 2 := by
    have hraw := abs_symEnergy_linkage_le hdt.le htNext
      (fun s hs ↦ hu s ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ hu' s ⟨by linarith [hs.1], hs.2⟩)
      (hM₁ tNext htNext_mem)
      (fun s hs ↦ hM₂ s ⟨by linarith [hs.1], hs.2⟩)
      hDE (hM_DE tNext htNext_mem) hDE_lip
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (hC₀_mono dt ⟨hdt.le, le_max_right _ _⟩) (sq_nonneg _))
  exact physicalEnergy_per_step_quasi_monotone hdtPrev hρ hdt_eq haccept hdiss
    (mul_nonneg hα hτ₁.le) hrate_bd hedot_lip hlinkCurr hlinkNext

end EnergyStability

/-! ### Section 4.3: Global $O(\Delta t_{\max}^2)$ Convergence of Adaptive SSAV--$\mathrm{vBDF}2$ -/

section GlobalConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Global $O(\Delta t_{\max}^2)$ Accuracy of SSAV--$\mathrm{vBDF}2$**: along a smooth exact
gradient-flow trajectory `u` on `[0, T]` with `w = savAuxVar Enl C ∘ u`, `0 < c₀ ≤ Enl v + C`,
bounded `G`, and Lipschitz `Enl, G`, for any non-uniform time mesh `0 = t 0 < t 1 < ... < t N ≤ T`
whose step ratios lie in `[ρMin, ρMax] ⊂ (0, 1 + √2)` and whose maximum step satisfies
`0 < dtMax ≤ vBDF2StepThreshold ρMax L_err`, every SSAV--$\mathrm{vBDF}2$ sequence `(U, W)`
satisfies `‖U k - u (t k)‖ ≤ C_stab * (‖(U 1 - u (t 1), W 1 - w (t 1))‖ + ‖(U 0 - u 0, W 0 - w 0)‖
+ K_err * T * dtMax ^ 2)` and the same bound for `|W k - w (t k)|` for all `k ≤ N`. -/
theorem norm_ssavvBDF2_global_error_le
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u u' u'' u''' : ℝ → H} {w w' w'' w''' : ℝ → ℝ}
    {C S T ρMin ρMax c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3 dtMax : ℝ}
    {N : ℕ} {t : ℕ → ℝ} {U : ℕ → H} {W : ℕ → ℝ}
    (hT : 0 ≤ T) (hρMin_pos : 0 < ρMin) (hρMinMax : ρMin ≤ ρMax)
    (hρStab : ρMax < vBDF2ZeroStabBound)
    (hc₀ : 0 < c₀) (hEnl_lb : ∀ v : H, c₀ ≤ Enl v + C)
    (hG_bd : ∀ v : H, ‖G v‖ ≤ M_G)
    (hEnl_lip : ∀ x y : H, |Enl x - Enl y| ≤ L_Enl * ‖x - y‖)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L_G * ‖x - y‖)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u'' (u''' s) s)
    (hode : ∀ s ∈ Set.Icc 0 T, u' s = M (chemPotential L G (u s)))
    (hw_eq : ∀ s ∈ Set.Icc 0 T, w s = savAuxVar Enl C (u s))
    (hw : ∀ s ∈ Set.Icc 0 T, HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w' (w'' s) s)
    (hw'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w'' (w''' s) s)
    (hw_ode : ∀ s ∈ Set.Icc 0 T,
      w' s = (1 / (2 * savAuxVar Enl C (u s))) * inner ℝ (G (u s)) (u' s))
    (hu1_bd : ∀ s ∈ Set.Icc 0 T, ‖u' s‖ ≤ M_u1)
    (hu2_bd : ∀ s ∈ Set.Icc 0 T, ‖u'' s‖ ≤ M_u2)
    (hu3_bd : ∀ s ∈ Set.Icc 0 T, ‖u''' s‖ ≤ M_u3)
    (hw0_bd : ∀ s ∈ Set.Icc 0 T, |w s| ≤ M_w0)
    (hw3_bd : ∀ s ∈ Set.Icc 0 T, |w''' s| ≤ M_w3)
    (hdtMax : 0 < dtMax)
    (hdtThresh : dtMax ≤
      vBDF2StepThreshold ρMax (ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0))
    (hN : 1 ≤ N) (ht0 : t 0 = 0) (htN : t N ≤ T)
    (hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax)
    (hratio : ∀ n, 1 ≤ n → n < N → (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc ρMin ρMax)
    (hsteps : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      IsSSAVvBDF2Step M L Enl G C S dt ρ (U n) (U (n - 1)) (W n) (W (n - 1))
        (U (n + 1)) (W (n + 1))) :
    let L_err := ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0
    let K_err := ssavDefectTrunc M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3
    let e : ℕ → H × ℝ := fun k ↦ (U k - u (t k), W k - w (t k))
    ∀ k ≤ N,
      ‖e k‖ ≤ vBDF2StabilityConst T ρMax L_err * (‖e 1‖ + ‖e 0‖ + K_err * T * dtMax ^ 2) ∧
        ‖U k - u (t k)‖ ≤
          vBDF2StabilityConst T ρMax L_err * (‖e 1‖ + ‖e 0‖ + K_err * T * dtMax ^ 2) ∧
        |W k - w (t k)| ≤
          vBDF2StabilityConst T ρMax L_err * (‖e 1‖ + ‖e 0‖ + K_err * T * dtMax ^ 2) := by
  intro L_err K_err e
  have hL_nn : 0 ≤ L_err := ssavDefectLip_nonneg M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0
  have hK_nn : 0 ≤ K_err :=
    ssavDefectTrunc_nonneg M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3
  have ht_mono : ∀ j k, j ≤ k → k ≤ N → t j ≤ t k := by
    intro j k hjk hkN
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have hlt : j + d < N := by omega
      have h1 : t j ≤ t (j + d) := ih (Nat.le_add_right j d) (by omega)
      have h2 : 0 < t (j + d + 1) - t (j + d) := (hgrid (j + d) hlt).1
      rw [show j + (d + 1) = j + d + 1 by omega]
      linarith
  have hdef : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      ‖vBDF2Coeff0 ρ • e (n + 1) + vBDF2Coeff1 ρ • e n + vBDF2Coeff2 ρ • e (n - 1)‖ ≤
        dt * L_err * (‖e (n + 1)‖ + ‖e n‖ + ‖e (n - 1)‖) + K_err * dt ^ 3 := by
    intro n hn1 hnN
    have hdtPrev : 0 < t n - t (n - 1) := by
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hlt : n - 1 < N := by omega
      have hp := (hgrid (n - 1) hlt).1
      rwa [hsub] at hp
    have hdt : 0 < t (n + 1) - t n := (hgrid n hnN).1
    have htPrev0 : 0 ≤ t (n - 1) := by
      have h0le := ht_mono 0 (n - 1) (Nat.zero_le _) (by omega)
      linarith [ht0]
    have htNextT : t (n + 1) ≤ T := (ht_mono (n + 1) N (by omega) le_rfl).trans htN
    exact norm_ssavvBDF2_defect_le hdtPrev hdt htPrev0
      (by ring : t n = t (n - 1) + (t n - t (n - 1)))
      (by ring : t (n + 1) = t n + (t (n + 1) - t n))
      htNextT rfl hρMin_pos (hratio n hn1 hnN) hc₀ hEnl_lb hG_bd hEnl_lip hG_lip
      hu hu' hu'' hode hw_eq hw hw' hw'' hw_ode hu1_bd hu2_bd hu3_bd hw0_bd hw3_bd
      (hsteps n hn1 hnN)
  have hprop := norm_error_le_of_vBDF2_defect_bound (E := H × ℝ)
    hT hρMin_pos hρMinMax hρStab hL_nn hK_nn hdtMax hdtThresh hN ht0 htN hgrid hratio hdef
  intro k hkN
  have hk_bd := hprop k hkN
  refine ⟨hk_bd, ?_, ?_⟩
  · exact (le_max_left ‖U k - u (t k)‖ |W k - w (t k)|).trans hk_bd
  · exact (le_max_right ‖U k - u (t k)‖ |W k - w (t k)|).trans hk_bd

/-- **Pure $O(\Delta t_{\max}^2)$ Global Convergence with Exact Initial Data & $\mathrm{BDF}1$
Starter** (`\label{prop:global-accuracy}` + Section 5.1 initialization): when `U 0 = u 0`,
`W 0 = w 0`, and `(U 1, W 1)` is computed by `IsSSAVBDF1Step` at `dt₀ = t 1 - t 0 ≤ dtMax`, there is
an explicit mesh-independent constant `C_global ≥ 0` such that
`‖U k - u (t k)‖ ≤ C_global * dtMax ^ 2` and `|W k - w (t k)| ≤ C_global * dtMax ^ 2` for ALL
`k ≤ N`! -/
theorem norm_ssavvBDF2_global_error_with_starter_le
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u u' u'' u''' : ℝ → H} {w w' w'' w''' : ℝ → ℝ}
    {C S T ρMin ρMax c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w2 M_w3 dtMax : ℝ}
    {N : ℕ} {t : ℕ → ℝ} {U : ℕ → H} {W : ℕ → ℝ}
    (hT : 0 ≤ T) (hρMin_pos : 0 < ρMin) (hρMinMax : ρMin ≤ ρMax)
    (hρStab : ρMax < vBDF2ZeroStabBound)
    (hc₀ : 0 < c₀) (hEnl_lb : ∀ v : H, c₀ ≤ Enl v + C)
    (hG_bd : ∀ v : H, ‖G v‖ ≤ M_G)
    (hEnl_lip : ∀ x y : H, |Enl x - Enl y| ≤ L_Enl * ‖x - y‖)
    (hG_lip : ∀ x y : H, ‖G x - G y‖ ≤ L_G * ‖x - y‖)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u'' (u''' s) s)
    (hode : ∀ s ∈ Set.Icc 0 T, u' s = M (chemPotential L G (u s)))
    (hw_eq : ∀ s ∈ Set.Icc 0 T, w s = savAuxVar Enl C (u s))
    (hw : ∀ s ∈ Set.Icc 0 T, HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w' (w'' s) s)
    (hw'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt w'' (w''' s) s)
    (hw_ode : ∀ s ∈ Set.Icc 0 T,
      w' s = (1 / (2 * savAuxVar Enl C (u s))) * inner ℝ (G (u s)) (u' s))
    (hu1_bd : ∀ s ∈ Set.Icc 0 T, ‖u' s‖ ≤ M_u1)
    (hu2_bd : ∀ s ∈ Set.Icc 0 T, ‖u'' s‖ ≤ M_u2)
    (hu3_bd : ∀ s ∈ Set.Icc 0 T, ‖u''' s‖ ≤ M_u3)
    (hw0_bd : ∀ s ∈ Set.Icc 0 T, |w s| ≤ M_w0)
    (hw2_bd : ∀ s ∈ Set.Icc 0 T, |w'' s| ≤ M_w2)
    (hw3_bd : ∀ s ∈ Set.Icc 0 T, |w''' s| ≤ M_w3)
    (hdtMax : 0 < dtMax)
    (hdtThresh : dtMax ≤
      vBDF2StepThreshold ρMax (ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0))
    (hN : 1 ≤ N) (ht0 : t 0 = 0) (htN : t N ≤ T)
    (hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax)
    (hratio : ∀ n, 1 ≤ n → n < N → (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc ρMin ρMax)
    (hinit_u : U 0 = u 0) (hinit_w : W 0 = w 0)
    (hstep0 : IsSSAVBDF1Step M L Enl G C S (t 1 - t 0) (U 0) (W 0) (U 1) (W 1))
    (hsteps : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      IsSSAVvBDF2Step M L Enl G C S dt ρ (U n) (U (n - 1)) (W n) (W (n - 1))
        (U (n + 1)) (W (n + 1))) :
    let L_err := ssavDefectLip M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0
    let K_err := ssavDefectTrunc M S ρMin c₀ M_G L_Enl L_G M_u1 M_u2 M_u3 M_w0 M_w3
    let rc₀ := Real.sqrt c₀
    let L_r := max L_Enl 0 / (2 * rc₀)
    let K₁_u := (1 / 2) * M_u2 + M_u1 * (‖M‖ * ((M_w0 * L_r / c₀) * M_G + max L_G 0 + |S|))
    let K₁_w := (1 / 2) * M_w2 + (M_G / (2 * rc₀)) * (K₁_u + (1 / 2) * M_u2) +
        M_u1 ^ 2 * (max L_G 0 / (2 * rc₀) + M_G * L_r / (2 * c₀))
    let C_global := vBDF2StabilityConst T ρMax L_err * (2 * max K₁_u K₁_w + K_err * T)
    ∀ k ≤ N,
      ‖U k - u (t k)‖ ≤ C_global * dtMax ^ 2 ∧
        |W k - w (t k)| ≤ C_global * dtMax ^ 2 := by
  intro L_err K_err rc₀ L_r K₁_u K₁_w C_global
  have hρMax_pos : 0 < ρMax := hρMin_pos.trans_le hρMinMax
  have hL_nn : 0 ≤ L_err := ssavDefectLip_nonneg M L S ρMax c₀ M_G L_Enl L_G M_u1 M_w0
  have hϑ0 : 0 ≤ vBDF2RatioFactor ρMax := vBDF2RatioFactor_nonneg hρMax_pos.le
  have hϑ1 : vBDF2RatioFactor ρMax < 1 := (vBDF2RatioFactor_lt_one_iff hρMax_pos.le).mpr hρStab
  have hdt0_pos : 0 < t 1 - t 0 := (hgrid 0 (by omega)).1
  have hdt0_le : t 1 - t 0 ≤ dtMax := (hgrid 0 (by omega)).2
  have ht1_eq : t 1 = t 1 - t 0 := by linarith [ht0]
  have ht1_le_T : t 1 ≤ T := by
    have hmono : ∀ m, 1 ≤ m → m ≤ N → t 1 ≤ t m := by
      intro m hm1 hmN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hlt : 1 + d < N := by omega
        have h1 : t 1 ≤ t (1 + d) := ih (by omega) (by omega)
        have h2 : 0 < t (1 + d + 1) - t (1 + d) := (hgrid (1 + d) hlt).1
        rw [show 1 + (d + 1) = 1 + d + 1 by omega]
        linarith
    exact (hmono N hN le_rfl).trans htN
  have hLip_mono : ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0 ≤ L_err :=
    ssavDefectLip_mono_rhoMax M L hρMax_pos.le S c₀ M_G L_Enl L_G M_u1 M_w0
  have hdt0_small : (t 1 - t 0) * ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0 ≤ 1 / 2 := by
    calc
      (t 1 - t 0) * ssavDefectLip M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0
        ≤ dtMax * L_err :=
          mul_le_mul hdt0_le hLip_mono
            (ssavDefectLip_nonneg M L S 0 c₀ M_G L_Enl L_G M_u1 M_w0) hdtMax.le
      _ ≤ ((1 - vBDF2RatioFactor ρMax) / (2 * (L_err + 1))) * L_err :=
          mul_le_mul_of_nonneg_right hdtThresh hL_nn
      _ ≤ (1 / (2 * (L_err + 1))) * L_err := by
          refine mul_le_mul_of_nonneg_right ?_ hL_nn
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
  have hstep0' : IsSSAVBDF1Step M L Enl G C S (t 1) (u 0) (w 0) (U 1) (W 1) := by
    rw [ht1_eq, ← hinit_u, ← hinit_w]
    exact hstep0
  have he1_bd : ‖(U 1 - u (t 1), W 1 - w (t 1))‖ ≤ 2 * max K₁_u K₁_w * dtMax ^ 2 := by
    have h1 := norm_ssavBDF1_error_le (by linarith : 0 < t 1) ht1_le_T hc₀ hEnl_lb hG_bd
      hEnl_lip hG_lip hu hu' hode hw_eq hw hw' hw_ode hu1_bd hu2_bd hw0_bd hw2_bd
      (by rwa [← ht1_eq] at hdt0_small) hstep0'
    have hMu2_nn : 0 ≤ M_u2 := (norm_nonneg _).trans (hu2_bd 0 ⟨le_rfl, hT⟩)
    have hMu1_nn : 0 ≤ M_u1 := (norm_nonneg _).trans (hu1_bd 0 ⟨le_rfl, hT⟩)
    have hMw0_nn : 0 ≤ M_w0 := (abs_nonneg _).trans (hw0_bd 0 ⟨le_rfl, hT⟩)
    have hMG_nn : 0 ≤ M_G := (norm_nonneg _).trans (hG_bd 0)
    have hK1u_nn : 0 ≤ K₁_u := by dsimp only [K₁_u, L_r, rc₀]; positivity
    have hsq : (t 1) ^ 2 ≤ dtMax ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have he0_eq : ‖(U 0 - u (t 0), W 0 - w (t 0))‖ = 0 := by
    rw [ht0, hinit_u, hinit_w, sub_self, sub_self]
    simp
  have hglob := norm_ssavvBDF2_global_error_le hT hρMin_pos hρMinMax hρStab hc₀ hEnl_lb hG_bd
    hEnl_lip hG_lip hu hu' hu'' hode hw_eq hw hw' hw'' hw_ode hu1_bd hu2_bd hu3_bd hw0_bd hw3_bd
    hdtMax hdtThresh hN ht0 htN hgrid hratio hsteps
  have hCstab_pos : 0 < vBDF2StabilityConst T ρMax L_err :=
    vBDF2StabilityConst_pos T hρMax_pos.le hρStab L_err
  intro k hkN
  obtain ⟨-, hu_bd, hw_bd⟩ := hglob k hkN
  have hrhs_le :
      vBDF2StabilityConst T ρMax L_err *
          (‖(U 1 - u (t 1), W 1 - w (t 1))‖ + ‖(U 0 - u (t 0), W 0 - w (t 0))‖ +
            K_err * T * dtMax ^ 2) ≤ C_global * dtMax ^ 2 := by
    rw [he0_eq, add_zero]
    have hsum : ‖(U 1 - u (t 1), W 1 - w (t 1))‖ + K_err * T * dtMax ^ 2 ≤
        (2 * max K₁_u K₁_w + K_err * T) * dtMax ^ 2 := by
      linarith [he1_bd]
    exact (mul_le_mul_of_nonneg_left hsum hCstab_pos.le).trans_eq (by dsimp only [C_global]; ring)
  exact ⟨hu_bd.trans hrhs_le, hw_bd.trans hrhs_le⟩

/-- **Concrete Non-Uniform Geometric-Grid Realization in $\ell^2(\mathbb{N}, \mathbb{R})$**:
on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, for the non-stationary gradient
flow `l2ExactSol t = e₀ + exp(-2 t) e₁`, on ANY geometric grid with constant ratio
`ρ = 3 / 2 ∈ (0, 1 + √2)` (`N ≥ 2`, so adjacent steps are genuinely unequal) and ANY `dt₀ > 0`,
there exists a discrete SSAV--$\mathrm{vBDF}2$ trajectory `(U, W)` (initialized by `IsSSAVBDF1Step`
at `k = 1` with `S = 0, C = 1`) conserving mode-`0` mass `⟨e₀, U k⟩ = 1` at every step! -/
theorem exists_l2_nonuniform_ssavvBDF2_convergence (N : ℕ) (dt₀ : ℝ) (hdt₀ : 0 < dt₀) :
    let H2 := lp (fun _ : ℕ ↦ ℝ) 2
    let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, dt₀ * (3 / 2 : ℝ) ^ j
    (∀ n, 1 ≤ n → (t (n + 1) - t n) / (t n - t (n - 1)) = 3 / 2) ∧
      (3 / 2 : ℝ) < vBDF2ZeroStabBound ∧
      ∃ U : ℕ → H2, ∃ W : ℕ → ℝ,
        U 0 = l2ExactSol 0 ∧
        W 0 = savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0) ∧
        IsSSAVBDF1Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0 dt₀
          (U 0) (W 0) (U 1) (W 1) ∧
        (∀ n, 1 ≤ n → n < N →
          IsSSAVvBDF2Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0
            (t (n + 1) - t n) (3 / 2) (U n) (U (n - 1)) (W n) (W (n - 1))
            (U (n + 1)) (W (n + 1))) ∧
        ∀ k ≤ N, inner ℝ l2MassVec (U k) = 1 := by
  intro H2 t
  have ht_diff : ∀ m : ℕ, t (m + 1) - t m = dt₀ * (3 / 2 : ℝ) ^ m := fun m ↦ by
    dsimp only [t]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hrat : ∀ n, 1 ≤ n → (t (n + 1) - t n) / (t n - t (n - 1)) = 3 / 2 := by
    intro n hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [show 1 + m = m + 1 by omega, Nat.add_sub_cancel, ht_diff (m + 1), ht_diff m]
    have hm_pos : (0 : ℝ) < dt₀ * (3 / 2 : ℝ) ^ m := by positivity
    rw [pow_succ]
    field_simp [hm_pos.ne']
  have hstab : (3 / 2 : ℝ) < vBDF2ZeroStabBound := by
    rw [vBDF2ZeroStabBound_def]
    have h1 : (1 / 2 : ℝ) < Real.sqrt 2 := by
      have hsq : (1 / 2 : ℝ) ^ 2 < 2 := by norm_num
      calc
        (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  obtain ⟨hMsym, hMnonpos, hm₀, hcomm⟩ := l2MobilityOp_properties
  have hex_bdf1 : ∃ p1 : H2 × ℝ,
      IsSSAVBDF1Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0 dt₀
        (l2ExactSol 0) (savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0)) p1.1 p1.2 := by
    obtain ⟨p1, hp1, -⟩ := existsUnique_l2_isSSAVvBDF2Step (S := 0) (dt := dt₀) (ρ := 0)
      le_rfl hdt₀ le_rfl (l2ExactSol 0) (l2ExactSol 0)
      (savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0)) (savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0))
    exact ⟨p1, (isSSAVBDF1Step_iff_zero_ratio _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hp1⟩
  let p1 := Classical.choose hex_bdf1
  have hp1_spec : IsSSAVBDF1Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0 dt₀
      (l2ExactSol 0) (savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0)) p1.1 p1.2 :=
    Classical.choose_spec hex_bdf1
  let stepFn : ℕ → (H2 × ℝ) × (H2 × ℝ) → (H2 × ℝ) × (H2 × ℝ) := fun m state ↦
    let next := ssavvBDF2Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0
      (t (m + 2) - t (m + 1)) (3 / 2) state.1.1 state.2.1 state.1.2 state.2.2
    (next, state.1)
  let P : ℕ → (H2 × ℝ) × (H2 × ℝ) := fun m ↦
    Nat.rec (p1, (l2ExactSol 0, savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0))) stepFn m
  let U : ℕ → H2 := fun k ↦ match k with
    | 0 => l2ExactSol 0
    | m + 1 => (P m).1.1
  let W : ℕ → ℝ := fun k ↦ match k with
    | 0 => savAuxVar l2QuadNlEnergy 1 (l2ExactSol 0)
    | m + 1 => (P m).1.2
  have hP_prev : ∀ m : ℕ, (P m).2 = (U m, W m) := fun m ↦ by
    cases m <;> rfl
  have hsteps : ∀ n, 1 ≤ n →
      IsSSAVvBDF2Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0
        (t (n + 1) - t n) (3 / 2) (U n) (U (n - 1)) (W n) (W (n - 1))
        (U (n + 1)) (W (n + 1)) := by
    intro n hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    have hdt_step : 0 < t (m + 2) - t (m + 1) := by
      rw [ht_diff (m + 1)]; positivity
    have hpos_bar : 0 < l2QuadNlEnergy (vBDF2Extrap (3 / 2) (U (m + 1)) (U m)) + 1 := by
      linarith [l2QuadNlEnergy_nonneg (vBDF2Extrap (3 / 2) (U (m + 1)) (U m))]
    have hLSsym : (l2LinearOp + (0 : ℝ) • ContinuousLinearMap.id ℝ H2).IsSymmetric := fun x y ↦ by
      simp only [zero_smul, add_zero]
      exact LinearMap.IsSymmetric.id x y
    have hLSnonneg : ∀ x : H2,
        0 ≤ inner ℝ x ((l2LinearOp + (0 : ℝ) • ContinuousLinearMap.id ℝ H2) x) := fun x ↦ by
      simp only [zero_smul, add_zero]
      change 0 ≤ inner ℝ x x
      rw [real_inner_self_eq_norm_sq]
      positivity
    obtain ⟨-, -, hstep_valid⟩ := existsUnique_isSSAVvBDF2Step_of_commuting
      (G := l2QuadNlGrad) hdt_step
      (by norm_num : (0 : ℝ) ≤ 3 / 2) hpos_bar hMsym hMnonpos hLSsym hLSnonneg hcomm
      (wCurr := W (m + 1)) (wPrev := W m)
    rw [show 1 + m = m + 1 by omega, show m + 1 + 1 = m + 2 by omega, Nat.add_sub_cancel]
    have hU_next : U (m + 2) =
        (ssavvBDF2Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0
          (t (m + 2) - t (m + 1)) (3 / 2) (U (m + 1)) (U m) (W (m + 1)) (W m)).1 := by
      change (P (m + 1)).1.1 = _
      dsimp only [P, stepFn]
      rw [hP_prev m]
    have hW_next : W (m + 2) =
        (ssavvBDF2Step l2MobilityOp l2LinearOp l2QuadNlEnergy l2QuadNlGrad 1 0
          (t (m + 2) - t (m + 1)) (3 / 2) (U (m + 1)) (U m) (W (m + 1)) (W m)).2 := by
      change (P (m + 1)).1.2 = _
      dsimp only [P, stepFn]
      rw [hP_prev m]
    rwa [hU_next, hW_next]
  have hmass_all : ∀ k : ℕ, inner ℝ l2MassVec (U k) = 1 ∧
      inner ℝ l2MassVec (U (k + 1)) = 1 := by
    intro k
    induction k with
    | zero =>
      have hm0 : inner ℝ l2MassVec (U 0) = 1 := l2ExactSol_gradientFlow.2.1 0
      have hm1 : inner ℝ l2MassVec (U 1) = 1 :=
        ssavBDF1_mass_conservation hMsym hm₀ hdt₀.ne' hp1_spec hm0
      exact ⟨hm0, hm1⟩
    | succ k ih =>
      have hdt_k : t (k + 2) - t (k + 1) ≠ 0 := by
        rw [ht_diff (k + 1)]; positivity
      have hnext := ssavvBDF2_mass_conservation hMsym hm₀ hdt_k (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (hsteps (k + 1) (by omega)) ih.2 ih.1
      exact ⟨ih.2, hnext⟩
  exact ⟨hrat, hstab, U, W, rfl, rfl, hp1_spec, fun n hn1 _ ↦ hsteps n hn1,
    fun k _ ↦ (hmass_all k).1⟩

end GlobalConvergence

end Papers.arxiv_2610_30454
