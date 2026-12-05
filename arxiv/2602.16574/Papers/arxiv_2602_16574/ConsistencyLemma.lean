module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16574.ContinuousProblem

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Consistency Error Estimate for Piecewise-Constant Controls (Lemma 1)

Trajectory and cost consistency estimates comparing the continuous Carathéodory trajectory and
cost functional `J_{x, t_n}(u)` against the semi-Lagrangian $P_1$-interpolated discrete Euler
trajectory and cost functionals `J_{h,k}^n` (`\eqref{ymenosytilde}`, Lemma 1 /
`\eqref{eq_lim0_cons}`) from de Frutos and Novo (*Optimal bounds for numerical approximations of
finite horizon problems based on dynamic programming approach*, `arXiv:2602.16574v1`), proved
under standard Lean axioms.

## Main declarations

1. **Elementary exponential and Euler discount bounds**: `deltaH_nonneg_of_mul_le_one`,
   `deltaH_le_one`, `exp_neg_sub_one_sub_le`, `one_sub_exp_neg_le`, `abs_pow_sub_pow_le`,
   `abs_deltaH_pow_sub_exp_le`.
2. **Trajectory consistency (`\eqref{ymenosytilde}`)**: `trajTimeErrorConst`,
   `trajSpaceErrorConst`, `norm_continuousTrajectory_pcControl_sub_discreteTraj_le`,
   `norm_continuousTrajectory_pcControl_sub_discreteTraj_Icc_le`.
3. **Cost consistency (Lemma 1 / `\eqref{eq_lim0_cons}`)**: `consistencyTimeConst`,
   `consistencySpaceConst`, `abs_continuousCost_sub_discreteCost_le`,
   `abs_continuousCost_sub_discreteCostPaper_le`.

## Source correspondence

* `finite_horizon_rev.tex`:
  * Section 4 (`Lemma \ref{lema1}`, `\eqref{eq_lim0_cons}`, `\eqref{eq:infty1}`–
    `\eqref{cota_x1_3}`, `\eqref{ymenosytilde}`, `\eqref{X2}`).

## Formalization Notes

Both the repaired discrete cost `discreteCost` (`δ_h^{N-n}` terminal weight) and the literal
paper expression `discreteCostPaper` (`e^{-λ(T - t_n)}` terminal weight) satisfy the $O(h + k)$
consistency bound in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open FiniteElement MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Elementary Exponential and Euler Discount Bounds -/

section ExponentialBounds

/-- Nonnegativity of `deltaH t₀ T N lam = 1 - lam * h` under the CFL condition `lam * h ≤ 1`. -/
theorem deltaH_nonneg_of_mul_le_one {t₀ T lam : ℝ} {N : ℕ}
    (hmul : lam * hstep t₀ T N ≤ 1) : 0 ≤ deltaH t₀ T N lam := by
  rw [deltaH_def]; linarith

/-- Upper bound `deltaH t₀ T N lam ≤ 1` for `lam ≥ 0` and `t₀ ≤ T`. -/
theorem deltaH_le_one {t₀ T lam : ℝ} {N : ℕ} (hlam : 0 ≤ lam) (ht : t₀ ≤ T) :
    deltaH t₀ T N lam ≤ 1 := by
  rw [deltaH_def, hstep_def]
  have hT : 0 ≤ T - t₀ := sub_nonneg.mpr ht
  linarith [mul_nonneg hlam (div_nonneg hT (Nat.cast_nonneg N))]

/-- Quadratic remainder bound `exp(-x) - (1 - x) ≤ x² / 2` for `0 ≤ x`. -/
theorem exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun t ↦ 1 - t + t * t / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).const_sub 1).add
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have h0x := (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)]))
    (le_refl (0 : ℝ)) hx hx
  norm_num [φ] at h0x
  linarith [sq x]

/-- First-order bound `1 - exp(-x) ≤ x` for all `x : ℝ`. -/
theorem one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- Power Lipschitz estimate `|a ^ m - b ^ m| ≤ m * |a - b|` for `a, b ∈ [0, 1]`. -/
theorem abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (m : ℕ) : |a ^ m - b ^ m| ≤ (m : ℝ) * |a - b| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbm : |b ^ m| ≤ 1 := by rw [abs_of_nonneg (pow_nonneg hb0 m)]; exact pow_le_one₀ hb0 hb1
    rw [show a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m by ring]
    calc |a * (a ^ m - b ^ m) + (a - b) * b ^ m|
        ≤ |a| * |a ^ m - b ^ m| + |a - b| * |b ^ m| := by
          simpa only [abs_mul] using abs_add_le (a * (a ^ m - b ^ m)) ((a - b) * b ^ m)
      _ ≤ 1 * ((m : ℝ) * |a - b|) + |a - b| * 1 :=
          add_le_add (mul_le_mul (by rwa [abs_of_nonneg ha0]) ih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hbm (abs_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma gridTime_succ_sub (t₀ T : ℝ) (N j : ℕ) :
    gridTime t₀ T N (j + 1) - gridTime t₀ T N j = hstep t₀ T N := by
  rw [gridTime_succ]; ring

private lemma abs_sub_gridTime_le {t₀ T : ℝ} {N j : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (gridTime t₀ T N j) (gridTime t₀ T N (j + 1))) :
    |s - gridTime t₀ T N j| ≤ hstep t₀ T N := by
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2, gridTime_succ_sub t₀ T N j]

private lemma nat_mul_hstep_le {t₀ T : ℝ} {N m : ℕ} (ht : t₀ ≤ T) (hN : 0 < N) (hm : m ≤ N) :
    (m : ℝ) * hstep t₀ T N ≤ T - t₀ := by
  have hh0 : 0 ≤ hstep t₀ T N := by
    rw [hstep_def]; exact div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc (m : ℝ) * hstep t₀ T N ≤ (N : ℝ) * hstep t₀ T N :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hh0
    _ = T - t₀ := by rw [hstep_def]; field_simp [hNpos.ne']

/-- Discount-power vs. exponential error bound:
`|δ_h ^ m - exp(-λ m h)| ≤ (1 / 2) * λ² * (T - t₀) * h` for `m ≤ N` and `0 ≤ δ_h`. -/
theorem abs_deltaH_pow_sub_exp_le {t₀ T lam : ℝ} {N m : ℕ} (ht : t₀ ≤ T) (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam) (hm : m ≤ N) :
    |(deltaH t₀ T N lam) ^ m - Real.exp (-lam * ((m : ℝ) * hstep t₀ T N))| ≤
      (1 / 2) * lam ^ 2 * (T - t₀) * hstep t₀ T N := by
  have hh0 : 0 ≤ hstep t₀ T N := by
    rw [hstep_def]; exact div_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg N)
  have he1 : Real.exp (-lam * hstep t₀ T N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow := abs_pow_sub_pow_le hδ0 (deltaH_le_one hlam0 ht) (Real.exp_nonneg _) he1 m
  have hstep_err : |deltaH t₀ T N lam - Real.exp (-lam * hstep t₀ T N)| ≤
      (lam * hstep t₀ T N) ^ 2 / 2 := by
    have hnonneg : 0 ≤ Real.exp (-lam * hstep t₀ T N) - deltaH t₀ T N lam := by
      rw [deltaH_def]; linarith [Real.add_one_le_exp (-lam * hstep t₀ T N)]
    rw [abs_sub_comm, abs_of_nonneg hnonneg, deltaH_def]
    simpa only [neg_mul] using exp_neg_sub_one_sub_le (mul_nonneg hlam0 hh0)
  have hm_mul := nat_mul_hstep_le ht hN hm
  rw [show Real.exp (-lam * ((m : ℝ) * hstep t₀ T N)) = (Real.exp (-lam * hstep t₀ T N)) ^ m by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  calc |(deltaH t₀ T N lam) ^ m - (Real.exp (-lam * hstep t₀ T N)) ^ m|
      ≤ (m : ℝ) * |deltaH t₀ T N lam - Real.exp (-lam * hstep t₀ T N)| := hpow
    _ ≤ (m : ℝ) * ((lam * hstep t₀ T N) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hstep_err (Nat.cast_nonneg m)
    _ = (1 / 2) * lam ^ 2 * ((m : ℝ) * hstep t₀ T N) * hstep t₀ T N := by ring
    _ ≤ (1 / 2) * lam ^ 2 * (T - t₀) * hstep t₀ T N := by gcongr

end ExponentialBounds

/-! ### 2. Continuous vs. Discrete Trajectory Error (`\eqref{ymenosytilde}`) -/

section TrajectoryConsistency

variable {d m : ℕ}

private lemma isDynTimeLip_nonneg {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]}
    {t₀ T Lft : ℝ} (h : IsDynTimeLip f U t₀ T Lft) (hU : U.Nonempty) (ht : t₀ < T) :
    0 ≤ Lft := by
  obtain ⟨u, hu⟩ := hU
  have h1 := (isDynTimeLip_iff.mp h) 0 u hu T
    (right_mem_Icc.mpr ht.le) t₀ (left_mem_Icc.mpr ht.le)
  rw [abs_of_pos (sub_pos.mpr ht)] at h1
  exact (mul_nonneg_iff_of_pos_right (sub_pos.mpr ht)).mp ((norm_nonneg _).trans h1)

private lemma isCostTimeLip_nonneg {L : Euc[d] → Euc[m] → ℝ → ℝ} {U : Set Euc[m]}
    {t₀ T LLt : ℝ} (h : IsCostTimeLip L U t₀ T LLt) (hU : U.Nonempty) (ht : t₀ < T) :
    0 ≤ LLt := by
  obtain ⟨u, hu⟩ := hU
  have h1 := (isCostTimeLip_iff.mp h) 0 u hu T
    (right_mem_Icc.mpr ht.le) t₀ (left_mem_Icc.mpr ht.le)
  rw [abs_of_pos (sub_pos.mpr ht)] at h1
  exact (mul_nonneg_iff_of_pos_right (sub_pos.mpr ht)).mp ((abs_nonneg _).trans h1)

private lemma pcControl_ae_eq_on_uIoc {t₀ T : ℝ} (ht : t₀ < T) {N l : ℕ} (hN : 0 < N)
    (hl : l < N) (u₀ : Euc[m]) (uSeq : ℕ → Euc[m]) :
    ∀ᵐ τ : ℝ, τ ∈ Set.uIoc (gridTime t₀ T N l) (gridTime t₀ T N (l + 1)) →
      pcControl t₀ T N u₀ uSeq τ = uSeq l := by
  have hlt : gridTime t₀ T N l < gridTime t₀ T N (l + 1) := by
    rw [gridTime_succ]; linarith [hstep_pos ht hN]
  have hne : ∀ᵐ τ : ℝ, τ ≠ gridTime t₀ T N (l + 1) := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with τ hτ_ne hτ_uIoc
  rw [Set.uIoc_of_le hlt.le] at hτ_uIoc
  exact pcControl_apply_Ico ht hN hl u₀ uSeq ⟨hτ_uIoc.1.le, hτ_uIoc.2.lt_of_ne hτ_ne⟩

/-- Explicit time-step coefficient for the trajectory error `‖y(t_j) - ŷ_j‖`. -/
def trajTimeErrorConst (d : ℕ) (σ t₀ T Mf Lfx Lft : ℝ) : ℝ :=
  Real.exp (σ * Lfx * (T - t₀)) * (T - t₀) * (Lft + Lfx * Real.sqrt d * Mf)

theorem trajTimeErrorConst_def (d : ℕ) (σ t₀ T Mf Lfx Lft : ℝ) :
    trajTimeErrorConst d σ t₀ T Mf Lfx Lft =
      Real.exp (σ * Lfx * (T - t₀)) * (T - t₀) * (Lft + Lfx * Real.sqrt d * Mf) := by rfl

theorem trajTimeErrorConst_nonneg (d : ℕ) {σ t₀ T Mf Lfx Lft : ℝ} (ht : t₀ ≤ T)
    (hMf : 0 ≤ Mf) (hLfx : 0 ≤ Lfx) (hLft : 0 ≤ Lft) :
    0 ≤ trajTimeErrorConst d σ t₀ T Mf Lfx Lft := by
  rw [trajTimeErrorConst_def]; have hT : 0 ≤ T - t₀ := sub_nonneg.mpr ht; positivity

/-- Explicit spatial mesh-diameter coefficient for the trajectory error `‖y(t_j) - ŷ_j‖`. -/
def trajSpaceErrorConst (σ t₀ T Lfx : ℝ) : ℝ :=
  Real.exp (σ * Lfx * (T - t₀)) * (T - t₀) * Lfx

theorem trajSpaceErrorConst_def (σ t₀ T Lfx : ℝ) :
    trajSpaceErrorConst σ t₀ T Lfx = Real.exp (σ * Lfx * (T - t₀)) * (T - t₀) * Lfx := by rfl

theorem trajSpaceErrorConst_nonneg {σ t₀ T Lfx : ℝ} (ht : t₀ ≤ T) (hLfx : 0 ≤ Lfx) :
    0 ≤ trajSpaceErrorConst σ t₀ T Lfx := by
  rw [trajSpaceErrorConst_def]; have hT : 0 ≤ T - t₀ := sub_nonneg.mpr ht; positivity

/-- Trajectory discrepancy `‖y(t_j) - ŷ_j‖ ≤ C_t h + C_k k` at all grid nodes `n ≤ j ≤ N` for a
piecewise-constant admissible control `pcControl t₀ T N u₀ uSeq` (`\eqref{ymenosytilde}`). -/
theorem norm_continuousTrajectory_pcControl_sub_discreteTraj_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {U : Set Euc[m]} {t₀ T Mf Lfx Lft : ℝ} {N n j : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_t : IsDynTimeLip f U t₀ T Lft) {u₀ : Euc[m]} (hu₀ : u₀ ∈ U)
    {uSeq : ℕ → Euc[m]} (huSeq : ∀ l, n ≤ l → l < N → uSeq l ∈ U)
    (hj_ge : n ≤ j) (hj_le : j ≤ N) :
    ‖continuousTrajectory f (gridTime t₀ T N n) T x (pcControl t₀ T N u₀ uSeq)
        (gridTime t₀ T N j) -
      discreteTraj f hmesh htri t₀ T N n x (fun l _ ↦ uSeq l) j‖ ≤
      trajTimeErrorConst d σ t₀ T Mf Lfx Lft * hstep t₀ T N +
        trajSpaceErrorConst σ t₀ T Lfx * simplexMeshDiam mesh := by
  let h := hstep t₀ T N
  let k := simplexMeshDiam mesh
  let t := gridTime t₀ T N
  let u := pcControl t₀ T N u₀ uSeq
  let uArr : ℕ → Euc[d] → Euc[m] := fun l _ ↦ uSeq l
  let y := continuousTrajectory f (t n) T x u
  let yHat := discreteTraj f hmesh htri t₀ T N n x uArr
  have hh_pos : 0 < h := hstep_pos ht hN
  have hk0 : 0 ≤ k := simplexMeshDiam_nonneg mesh
  have hσ0 : 0 ≤ σ := by linarith [hmesh.two_le_σ]
  have hMf0 : 0 ≤ Mf := hf_bdd.Mf_nonneg hU_ne ht.le
  have hLfx0 : 0 ≤ Lfx := hf_lip_x.nonneg hU_ne ht.le
  have hLft0 : 0 ≤ Lft := isDynTimeLip_nonneg hf_lip_t hU_ne ht
  have htn_mem : t n ∈ Set.Icc t₀ T := gridTime_mem_Icc ht.le hN hn.le
  have hu_adm : IsAdmissibleCtrl U (t n) T u := isAdmissibleCtrl_pcControl hu₀ huSeq hn ht
  have hf_car := isCaratheodoryLipschitzOn_dyn hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1 htn_mem.2
    hu_adm
  have hy_traj := continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1
    htn_mem.2 x hu_adm
  have hy_int : IntegrableOn (fun τ ↦ f (y τ) (u τ) τ) (Set.Icc (t n) T) :=
    hf_car.integrableOn_comp hy_traj.continuousOn
  have hy_mem : ∀ s ∈ Set.Icc (t n) T, y s ∈ closure Ω :=
    continuousTrajectory_mem_closure hconvΩ hinw hh_pos hU_comp hU_ne hf_bdd hf_lip_x
      htn_mem.1 htn_mem.2 hx hu_adm
  have hyHat_mem : ∀ l, n ≤ l → l ≤ N → yHat l ∈ closure Ω :=
    discreteTraj_mem_closure hmesh htri ht.le hN hconvΩ hinw hx
      (isDiscreteCtrl_iff.mpr fun l hl1 hl2 _ _ ↦ huSeq l hl1 hl2)
  let E : ℕ → ℝ := fun r ↦ ‖y (t (n + r)) - yHat (n + r)‖
  have hE0 : E 0 = 0 := by
    dsimp only [E, y, yHat]
    rw [Nat.add_zero, continuousTrajectory_initial hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1
      htn_mem.2 x hu_adm, discreteTraj_self, sub_self, norm_zero]
  let b : ℝ := ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k) * h
  have hb0 : 0 ≤ b := by positivity
  have hE_step : ∀ r < N - n, E (r + 1) ≤ (1 + σ * Lfx * h) * E r + b := by
    intro r hr
    let l := n + r
    have hnl : n ≤ l := Nat.le_add_right n r
    have hlN : l < N := by omega
    have htl_mem : t l ∈ Set.Icc (t n) T :=
      ⟨gridTime_mono ht.le N hnl, (gridTime_mem_Icc ht.le hN hlN.le).2⟩
    have htl1_mem : t (l + 1) ∈ Set.Icc (t n) T :=
      ⟨gridTime_mono ht.le N (by omega), (gridTime_mem_Icc ht.le hN hlN).2⟩
    have htl_lt : t l < t (l + 1) := by dsimp only [t]; rw [gridTime_succ]; linarith
    have hy_step_u :
        y (t (l + 1)) - y (t l) = ∫ τ in (t l)..(t (l + 1)), f (y τ) (uSeq l) τ := by
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le htl1_mem.1).mpr
        (hy_int.mono_set (Set.Icc_subset_Icc_right htl1_mem.2))
      have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le htl_mem.1).mpr
        (hy_int.mono_set (Set.Icc_subset_Icc_right htl_mem.2))
      rw [show y (t (l + 1)) - y (t l) = ∫ τ in (t l)..(t (l + 1)), f (y τ) (u τ) τ by
        dsimp only [y]
        rw [hy_traj.eq_add_intervalIntegral htl1_mem, hy_traj.eq_add_intervalIntegral htl_mem,
          add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hi1 hi0]]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [pcControl_ae_eq_on_uIoc ht hN hlN u₀ uSeq] with τ hτ hτ_mem
      rw [show u τ = uSeq l from hτ hτ_mem]
    have hyHat_step : yHat (l + 1) - yHat l =
        ∫ _ in (t l)..(t (l + 1)), interpDyn f hmesh htri (uArr l) (t l) (yHat l) := by
      dsimp only [yHat]
      rw [discreteTraj_succ _ _ _ _ _ _ hnl, add_sub_cancel_left, intervalIntegral.integral_const,
        show t (l + 1) - t l = h from gridTime_succ_sub t₀ T N l]
    have hi_fy : IntervalIntegrable (fun τ ↦ f (y τ) (uSeq l) τ) volume (t l) (t (l + 1)) := by
      have hsub := Set.Icc_subset_Icc htl_mem.1 htl1_mem.2
      exact (hf_bdd.continuousOn.comp
        ((hy_traj.continuousOn.mono hsub).prodMk (continuousOn_const.prodMk continuousOn_id))
        fun τ hτ ↦ ⟨Set.mem_univ _, huSeq l hnl hlN,
          Set.Icc_subset_Icc_left htn_mem.1 (hsub hτ)⟩).intervalIntegrable_of_Icc htl_lt.le
    have hi_c : IntervalIntegrable (fun _ : ℝ ↦ interpDyn f hmesh htri (uArr l) (t l) (yHat l))
        volume (t l) (t (l + 1)) := intervalIntegrable_const
    have hdiff_eq : y (t (l + 1)) - yHat (l + 1) = (y (t l) - yHat l) +
        ∫ τ in (t l)..(t (l + 1)),
          (f (y τ) (uSeq l) τ - interpDyn f hmesh htri (uArr l) (t l) (yHat l)) := by
      rw [intervalIntegral.integral_sub hi_fy hi_c, ← hy_step_u, ← hyHat_step]; abel
    have htl_t₀ : t l ∈ Set.Icc t₀ T := gridTime_mem_Icc ht.le hN hlN.le
    have htl_cl : y (t l) ∈ closure Ω := hy_mem (t l) htl_mem
    have h_uSeq : uSeq l ∈ U := huSeq l hnl hlN
    have h_interp_self : ‖f (y (t l)) (uSeq l) (t l) -
          interpDyn f hmesh htri (uArr l) (t l) (y (t l))‖ ≤ Lfx * k := by
      rw [interpDyn_def, norm_sub_rev]
      exact norm_p1NodalInterp_sub_self_le hLfx0
        (fun P _ Q _ ↦ (isDynStateLip_iff.mp hf_lip_x) P Q (uSeq l) h_uSeq (t l) htl_t₀) htl_cl
    have h_interp_lip : ‖interpDyn f hmesh htri (uArr l) (t l) (y (t l)) -
          interpDyn f hmesh htri (uArr l) (t l) (yHat l)‖ ≤ σ * Lfx * E r := by
      rw [interpDyn_def, interpDyn_def]
      exact norm_p1NodalInterp_sub_le hconvΩ hLfx0
        (fun P _ Q _ ↦ (isDynStateLip_iff.mp hf_lip_x) P Q (uSeq l) h_uSeq (t l) htl_t₀)
        htl_cl (hyHat_mem l hnl hlN.le)
    have hint_bd : ‖∫ τ in (t l)..(t (l + 1)),
            (f (y τ) (uSeq l) τ - interpDyn f hmesh htri (uArr l) (t l) (yHat l))‖ ≤
          (σ * Lfx * E r + ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k)) * h := by
      calc ‖∫ τ in (t l)..(t (l + 1)),
              (f (y τ) (uSeq l) τ - interpDyn f hmesh htri (uArr l) (t l) (yHat l))‖
          ≤ (σ * Lfx * E r + ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k)) *
              |t (l + 1) - t l| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
            rw [Set.uIoc_of_le htl_lt.le] at hτ
            have hτ_Icc : τ ∈ Set.Icc (t l) (t (l + 1)) := Set.Ioc_subset_Icc_self hτ
            have hτ_tn : τ ∈ Set.Icc (t n) T := Set.Icc_subset_Icc htl_mem.1 htl1_mem.2 hτ_Icc
            have hτ_tl : |τ - t l| ≤ h := abs_sub_gridTime_le hτ_Icc
            have h1 : ‖f (y τ) (uSeq l) τ - f (y τ) (uSeq l) (t l)‖ ≤ Lft * h :=
              ((isDynTimeLip_iff.mp hf_lip_t) (y τ) (uSeq l) h_uSeq τ
                (Set.Icc_subset_Icc_left htn_mem.1 hτ_tn) (t l) htl_t₀).trans
                (mul_le_mul_of_nonneg_left hτ_tl hLft0)
            have h2 : ‖f (y τ) (uSeq l) (t l) - f (y (t l)) (uSeq l) (t l)‖ ≤
                Lfx * Real.sqrt d * Mf * h := by
              have hy_diff := (continuousTrajectory_norm_sub_le hU_comp hU_ne hf_bdd hf_lip_x
                htn_mem.1 htn_mem.2 x hu_adm hτ_tn htl_mem).trans
                (mul_le_mul_of_nonneg_left hτ_tl (mul_nonneg (Real.sqrt_nonneg _) hMf0))
              exact (((isDynStateLip_iff.mp hf_lip_x) (y τ) (y (t l)) (uSeq l) h_uSeq (t l)
                htl_t₀).trans (mul_le_mul_of_nonneg_left hy_diff hLfx0)).trans_eq (by ring)
            have htri1 := norm_sub_le_norm_sub_add_norm_sub (f (y τ) (uSeq l) τ)
              (f (y (t l)) (uSeq l) (t l)) (interpDyn f hmesh htri (uArr l) (t l) (yHat l))
            have htri2 := norm_sub_le_norm_sub_add_norm_sub (f (y τ) (uSeq l) τ)
              (f (y τ) (uSeq l) (t l)) (f (y (t l)) (uSeq l) (t l))
            have htri3 := norm_sub_le_norm_sub_add_norm_sub (f (y (t l)) (uSeq l) (t l))
              (interpDyn f hmesh htri (uArr l) (t l) (y (t l)))
              (interpDyn f hmesh htri (uArr l) (t l) (yHat l))
            linarith
        _ = (σ * Lfx * E r + ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k)) * h := by
            rw [show t (l + 1) - t l = h from gridTime_succ_sub t₀ T N l, abs_of_pos hh_pos]
    calc E (r + 1)
        = ‖y (t (l + 1)) - yHat (l + 1)‖ := by simp only [E, l, Nat.add_assoc]
      _ ≤ E r + ‖∫ τ in (t l)..(t (l + 1)),
            (f (y τ) (uSeq l) τ - interpDyn f hmesh htri (uArr l) (t l) (yHat l))‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ E r + (σ * Lfx * E r + ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k)) * h :=
          add_le_add le_rfl hint_bd
      _ = (1 + σ * Lfx * h) * E r + b := by dsimp only [b]; ring
  let r := j - n
  have hgron := discrete_gronwall_step_affine_exp (by simp [hE0])
    (mul_nonneg (mul_nonneg hσ0 hLfx0) hh_pos.le) hb0 hE_step r (by omega)
  have hr_mul_h : (r : ℝ) * h ≤ T - t₀ := nat_mul_hstep_le ht.le hN (by omega)
  have hexp_le : Real.exp ((r : ℝ) * (σ * Lfx * h)) ≤ Real.exp (σ * Lfx * (T - t₀)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hσ0 hLfx0])
  have hrb_le : (r : ℝ) * b ≤ (T - t₀) * ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k) := by
    rw [show (r : ℝ) * b = ((r : ℝ) * h) * ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k) by
      dsimp only [b]; ring]
    exact mul_le_mul_of_nonneg_right hr_mul_h (by positivity)
  have hEj : ‖y (t j) - yHat j‖ = E r := by dsimp only [E]; rw [show n + r = j by omega]
  rw [hEj]
  calc E r
      ≤ Real.exp ((r : ℝ) * (σ * Lfx * h)) * ((r : ℝ) * b) := by rwa [hE0, zero_add] at hgron
    _ ≤ Real.exp (σ * Lfx * (T - t₀)) *
          ((T - t₀) * ((Lft + Lfx * Real.sqrt d * Mf) * h + Lfx * k)) :=
        mul_le_mul hexp_le hrb_le (by positivity) (Real.exp_nonneg _)
    _ = trajTimeErrorConst d σ t₀ T Mf Lfx Lft * h + trajSpaceErrorConst σ t₀ T Lfx * k := by
        rw [trajTimeErrorConst_def, trajSpaceErrorConst_def]; ring

/-- Trajectory discrepancy `‖y(s) - ŷ_j‖` uniformly for `s ∈ [t_j, t_{j+1}]` and `n ≤ j < N`. -/
theorem norm_continuousTrajectory_pcControl_sub_discreteTraj_Icc_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {U : Set Euc[m]} {t₀ T Mf Lfx Lft : ℝ} {N n j : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hf_lip_x : IsDynStateLip f U t₀ T Lfx)
    (hf_lip_t : IsDynTimeLip f U t₀ T Lft) {u₀ : Euc[m]} (hu₀ : u₀ ∈ U)
    {uSeq : ℕ → Euc[m]} (huSeq : ∀ l, n ≤ l → l < N → uSeq l ∈ U)
    (hj_ge : n ≤ j) (hj_lt : j < N) {s : ℝ}
    (hs : s ∈ Set.Icc (gridTime t₀ T N j) (gridTime t₀ T N (j + 1))) :
    ‖continuousTrajectory f (gridTime t₀ T N n) T x (pcControl t₀ T N u₀ uSeq) s -
      discreteTraj f hmesh htri t₀ T N n x (fun l _ ↦ uSeq l) j‖ ≤
      (Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) * hstep t₀ T N +
        trajSpaceErrorConst σ t₀ T Lfx * simplexMeshDiam mesh := by
  let t := gridTime t₀ T N
  let y := continuousTrajectory f (t n) T x (pcControl t₀ T N u₀ uSeq)
  have htn_mem : t n ∈ Set.Icc t₀ T := gridTime_mem_Icc ht.le hN hn.le
  have ht_sub : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc (t n) T :=
    Set.Icc_subset_Icc (gridTime_mono ht.le N hj_ge) (gridTime_mem_Icc ht.le hN hj_lt).2
  have hy_osc : ‖y s - y (t j)‖ ≤ Real.sqrt d * Mf * hstep t₀ T N :=
    (continuousTrajectory_norm_sub_le hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1 htn_mem.2 x
      (isAdmissibleCtrl_pcControl hu₀ huSeq hn ht) (ht_sub hs)
      (ht_sub (Set.left_mem_Icc.mpr (hs.1.trans hs.2)))).trans
      (mul_le_mul_of_nonneg_left (abs_sub_gridTime_le hs)
        (mul_nonneg (Real.sqrt_nonneg _) (hf_bdd.Mf_nonneg hU_ne ht.le)))
  have hnode := norm_continuousTrajectory_pcControl_sub_discreteTraj_le ht hN hn hmesh htri hconvΩ
    hinw hx hU_comp hU_ne hf_bdd hf_lip_x hf_lip_t hu₀ huSeq hj_ge hj_lt.le
  have htri := norm_sub_le_norm_sub_add_norm_sub (y s) (y (t j))
    (discreteTraj f hmesh htri t₀ T N n x (fun l _ ↦ uSeq l) j)
  linarith

end TrajectoryConsistency

/-! ### 3. Cost Consistency Estimate (Lemma 1 / `\eqref{eq_lim0_cons}`) -/

section CostConsistencyLemma1

variable {d m : ℕ}

/-- Explicit time-step coefficient for Lemma 1 (`\eqref{eq_lim0_cons}`). -/
def consistencyTimeConst (d : ℕ) (σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ) : ℝ :=
  (T - t₀) * (LLt + LLx * (Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) +
    ML * (lam + (1 / 2) * lam ^ 2 * (T - t₀))) +
    Lg * trajTimeErrorConst d σ t₀ T Mf Lfx Lft + Mg * ((1 / 2) * lam ^ 2 * (T - t₀))

theorem consistencyTimeConst_def (d : ℕ) (σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ) :
    consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg =
      (T - t₀) * (LLt + LLx * (Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) +
        ML * (lam + (1 / 2) * lam ^ 2 * (T - t₀))) +
        Lg * trajTimeErrorConst d σ t₀ T Mf Lfx Lft +
        Mg * ((1 / 2) * lam ^ 2 * (T - t₀)) := by rfl

theorem consistencyTimeConst_nonneg (d : ℕ) {σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ}
    (ht : t₀ ≤ T) (hlam : 0 ≤ lam) (hMf : 0 ≤ Mf) (hLfx : 0 ≤ Lfx) (hLft : 0 ≤ Lft)
    (hML : 0 ≤ ML) (hMg : 0 ≤ Mg) (hLLx : 0 ≤ LLx) (hLLt : 0 ≤ LLt) (hLg : 0 ≤ Lg) :
    0 ≤ consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg := by
  rw [consistencyTimeConst_def]
  have hT := sub_nonneg.mpr ht; have htr := trajTimeErrorConst_nonneg d ht hMf hLfx hLft (σ := σ)
  positivity

/-- Explicit spatial mesh-diameter coefficient for Lemma 1 (`\eqref{eq_lim0_cons}`). -/
def consistencySpaceConst (σ t₀ T Lfx LLx Lg : ℝ) : ℝ :=
  ((T - t₀) * LLx + Lg) * (trajSpaceErrorConst σ t₀ T Lfx + 1)

theorem consistencySpaceConst_def (σ t₀ T Lfx LLx Lg : ℝ) :
    consistencySpaceConst σ t₀ T Lfx LLx Lg =
      ((T - t₀) * LLx + Lg) * (trajSpaceErrorConst σ t₀ T Lfx + 1) := by rfl

theorem consistencySpaceConst_nonneg {σ t₀ T Lfx LLx Lg : ℝ} (ht : t₀ ≤ T)
    (hLfx : 0 ≤ Lfx) (hLLx : 0 ≤ LLx) (hLg : 0 ≤ Lg) :
    0 ≤ consistencySpaceConst σ t₀ T Lfx LLx Lg := by
  rw [consistencySpaceConst_def]
  have hT := sub_nonneg.mpr ht
  have htr := trajSpaceErrorConst_nonneg ht hLfx (σ := σ); positivity

private lemma intervalIntegral_gridTime_eq_sum_Ico {F : ℝ → ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    {N : ℕ} (hN : 0 < N) :
    ∀ k n : ℕ, n ≤ N → N - n = k → IntegrableOn F (Set.Icc (gridTime t₀ T N n) T) →
      (∫ s in (gridTime t₀ T N n)..T, F s) =
        ∑ j ∈ Finset.Ico n N, ∫ s in (gridTime t₀ T N j)..(gridTime t₀ T N (j + 1)), F s := by
  intro k; induction k with
  | zero =>
    intro n hn hk _
    have hnN : n = N := by omega
    subst hnN; simp [gridTime_N hN]
  | succ k ih =>
    intro n hn hk hF
    have hn_lt : n < N := by omega
    have htn1_le_T : gridTime t₀ T N (n + 1) ≤ T := (gridTime_mem_Icc ht hN hn_lt).2
    have hi1 : IntervalIntegrable F volume (gridTime t₀ T N n) (gridTime t₀ T N (n + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (gridTime_mono ht N (Nat.le_succ n))).mpr
        (hF.mono_set (Set.Icc_subset_Icc_right htn1_le_T))
    have hF' : IntegrableOn F (Set.Icc (gridTime t₀ T N (n + 1)) T) :=
      hF.mono_set (Set.Icc_subset_Icc_left (gridTime_mono ht N (Nat.le_succ n)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htn1_le_T).mpr hF'),
      ih (n + 1) hn_lt (by omega) hF', Finset.sum_eq_sum_Ico_succ_bot hn_lt]

private lemma abs_exp_sub_deltaH_pow_le {t₀ T lam : ℝ} {N n j : ℕ} {s : ℝ}
    (ht : t₀ ≤ T) (hN : 0 < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hnj : n ≤ j) (hjN : j < N)
    (hs : s ∈ Set.Icc (gridTime t₀ T N j) (gridTime t₀ T N (j + 1))) :
    |Real.exp (-lam * (s - gridTime t₀ T N n)) - (deltaH t₀ T N lam) ^ (j - n)| ≤
      (lam + (1 / 2) * lam ^ 2 * (T - t₀)) * hstep t₀ T N := by
  let t := gridTime t₀ T N
  have hs_tj : s - t j ≤ hstep t₀ T N := (le_abs_self _).trans (abs_sub_gridTime_le hs)
  have h1 : |Real.exp (-lam * (s - t n)) - Real.exp (-lam * (t j - t n))| ≤
      lam * hstep t₀ T N := by
    have hle : Real.exp (-lam * (s - t n)) ≤ Real.exp (-lam * (t j - t n)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have hfac : Real.exp (-lam * (t j - t n)) - Real.exp (-lam * (s - t n)) =
        Real.exp (-lam * (t j - t n)) * (1 - Real.exp (-lam * (s - t j))) := by
      conv_rhs => rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), hfac]
    have h1e : Real.exp (-lam * (t j - t n)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [gridTime_mono ht N hnj])
    have h2e : 1 - Real.exp (-lam * (s - t j)) ≤ lam * hstep t₀ T N := by
      have hsub := one_sub_exp_neg_le (lam * (s - t j))
      rw [show -(lam * (s - t j)) = -lam * (s - t j) by ring] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left hs_tj hlam0)
    have hnonneg : 0 ≤ 1 - Real.exp (-lam * (s - t j)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    exact (mul_le_mul h1e h2e hnonneg zero_le_one).trans_eq (one_mul _)
  have h2 : |Real.exp (-lam * (t j - t n)) - (deltaH t₀ T N lam) ^ (j - n)| ≤
      (1 / 2) * lam ^ 2 * (T - t₀) * hstep t₀ T N := by
    rw [show t j - t n = ((j - n : ℕ) : ℝ) * hstep t₀ T N by
      dsimp only [t]; rw [gridTime_def, gridTime_def, Nat.cast_sub hnj]; ring, abs_sub_comm]
    exact abs_deltaH_pow_sub_exp_le ht hN hlam0 hδ0 (by omega)
  have htri_ineq := abs_sub_le (Real.exp (-lam * (s - t n))) (Real.exp (-lam * (t j - t n)))
    ((deltaH t₀ T N lam) ^ (j - n))
  linarith

private lemma abs_continuousCost_sub_discreteCostPaper_sharp_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {U : Set Euc[m]}
    {t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ} {N n : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_t : IsCostTimeLip L U t₀ T LLt)
    (hg_lip : IsFinalCostLip g Lg) {u₀ : Euc[m]} (hu₀ : u₀ ∈ U)
    {uSeq : ℕ → Euc[m]} (huSeq : ∀ l, n ≤ l → l < N → uSeq l ∈ U) :
    |continuousCost f L g lam (gridTime t₀ T N n) T x (pcControl t₀ T N u₀ uSeq) -
      discreteCostPaper f L g hmesh htri t₀ T lam N n x (fun l _ ↦ uSeq l)| ≤
      (consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg -
          Mg * ((1 / 2) * lam ^ 2 * (T - t₀))) * hstep t₀ T N +
        consistencySpaceConst σ t₀ T Lfx LLx Lg * simplexMeshDiam mesh := by
  let h := hstep t₀ T N
  let k := simplexMeshDiam mesh
  let t := gridTime t₀ T N
  let u := pcControl t₀ T N u₀ uSeq
  let uArr : ℕ → Euc[d] → Euc[m] := fun l _ ↦ uSeq l
  let y := continuousTrajectory f (t n) T x u
  let yHat := discreteTraj f hmesh htri t₀ T N n x uArr
  have htn_mem : t n ∈ Set.Icc t₀ T := gridTime_mem_Icc ht.le hN hn.le
  have hu_adm : IsAdmissibleCtrl U (t n) T u := isAdmissibleCtrl_pcControl hu₀ huSeq hn ht
  have hyHat_mem : ∀ l, n ≤ l → l ≤ N → yHat l ∈ closure Ω :=
    discreteTraj_mem_closure hmesh htri ht.le hN hconvΩ hinw hx
      (isDiscreteCtrl_iff.mpr fun l hl1 hl2 _ _ ↦ huSeq l hl1 hl2)
  have hX1 : |(∫ s in (t n)..T, L (y s) (u s) s * Real.exp (-lam * (s - t n))) -
        h * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uArr j) (t j) (yHat j)| ≤
      (T - t₀) * (LLt + LLx * (Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) +
        ML * (lam + (1 / 2) * lam ^ 2 * (T - t₀))) * h +
        (T - t₀) * LLx * (trajSpaceErrorConst σ t₀ T Lfx + 1) * k := by
    have hh_pos : 0 < h := hstep_pos ht hN
    have hML0 : 0 ≤ ML := hc_bdd.ML_nonneg hU_ne ht.le
    have hLfx0 : 0 ≤ Lfx := hf_lip_x.nonneg hU_ne ht.le
    have hLLx0 : 0 ≤ LLx := hc_lip_x.nonneg hU_ne ht.le
    have hLLt0 : 0 ≤ LLt := isCostTimeLip_nonneg hc_lip_t hU_ne ht
    have hy_traj := continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip_x htn_mem.1
      htn_mem.2 x hu_adm
    have hsplit_int := intervalIntegral_gridTime_eq_sum_Ico ht.le hN (N - n) n hn.le rfl
      (integrableOn_continuousCost_integrand hU_comp hU_ne hf_bdd hf_lip_x hc_bdd htn_mem.1
        htn_mem.2 lam x hu_adm)
    have hsum_disc : h * ∑ j ∈ Finset.Ico n N, (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uArr j) (t j) (yHat j) =
        ∑ j ∈ Finset.Ico n N, ∫ _ in (t j)..(t (j + 1)), (deltaH t₀ T N lam) ^ (j - n) *
          interpCost L hmesh htri (uArr j) (t j) (yHat j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show t (j + 1) - t j = h from gridTime_succ_sub t₀ T N j]
    let Bt : ℝ := LLt + LLx * (Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) +
      ML * (lam + (1 / 2) * lam ^ 2 * (T - t₀))
    let Bs : ℝ := LLx * (trajSpaceErrorConst σ t₀ T Lfx + 1)
    have hB0 : 0 ≤ Bt * h + Bs * k := by
      have htr1 := trajTimeErrorConst_nonneg d ht.le (hf_bdd.Mf_nonneg hU_ne ht.le) hLfx0
        (isDynTimeLip_nonneg hf_lip_t hU_ne ht) (σ := σ)
      have htr2 := trajSpaceErrorConst_nonneg ht.le hLfx0 (σ := σ)
      have hk0 := simplexMeshDiam_nonneg mesh; have hMf0 := hf_bdd.Mf_nonneg hU_ne ht.le
      have hT0 : 0 ≤ T - t₀ := sub_nonneg.mpr ht.le; positivity
    have hterm_bd : ∀ j ∈ Finset.Ico n N,
        |(∫ s in (t j)..(t (j + 1)), L (y s) (u s) s * Real.exp (-lam * (s - t n))) -
          ∫ _ in (t j)..(t (j + 1)), (deltaH t₀ T N lam) ^ (j - n) *
            interpCost L hmesh htri (uArr j) (t j) (yHat j)| ≤ (Bt * h + Bs * k) * h := by
      intro j hj
      obtain ⟨hnj, hjN⟩ := Finset.mem_Ico.mp hj
      have htj_lt : t j < t (j + 1) := by dsimp only [t]; rw [gridTime_succ]; linarith
      have htj_mem : t j ∈ Set.Icc (t n) T :=
        ⟨gridTime_mono ht.le N hnj, (gridTime_mem_Icc ht.le hN hjN.le).2⟩
      have htj1_mem : t (j + 1) ∈ Set.Icc (t n) T :=
        ⟨gridTime_mono ht.le N (by omega), (gridTime_mem_Icc ht.le hN hjN).2⟩
      have hcongr_u : (∫ s in (t j)..(t (j + 1)), L (y s) (u s) s * Real.exp (-lam * (s - t n))) =
          ∫ s in (t j)..(t (j + 1)), L (y s) (uSeq j) s * Real.exp (-lam * (s - t n)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [pcControl_ae_eq_on_uIoc ht hN hjN u₀ uSeq] with s hs hs_mem
        rw [show u s = uSeq j from hs hs_mem]
      have hi_L : IntervalIntegrable (fun s ↦ L (y s) (uSeq j) s * Real.exp (-lam * (s - t n)))
          volume (t j) (t (j + 1)) := by
        have hsub := Set.Icc_subset_Icc htj_mem.1 htj1_mem.2
        have hcontL := hc_bdd.continuousOn_L.comp
          ((hy_traj.continuousOn.mono hsub).prodMk (continuousOn_const.prodMk continuousOn_id))
          fun s hs ↦
            ⟨Set.mem_univ _, huSeq j hnj hjN, Set.Icc_subset_Icc_left htn_mem.1 (hsub hs)⟩
        exact (hcontL.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
          ).intervalIntegrable_of_Icc htj_lt.le
      have hi_c : IntervalIntegrable (fun _ : ℝ ↦ (deltaH t₀ T N lam) ^ (j - n) *
            interpCost L hmesh htri (uArr j) (t j) (yHat j)) volume (t j) (t (j + 1)) :=
        intervalIntegrable_const
      rw [hcongr_u, ← intervalIntegral.integral_sub hi_L hi_c, ← Real.norm_eq_abs]
      calc ‖∫ s in (t j)..(t (j + 1)), (L (y s) (uSeq j) s * Real.exp (-lam * (s - t n)) -
              (deltaH t₀ T N lam) ^ (j - n) * interpCost L hmesh htri (uArr j) (t j) (yHat j))‖
          ≤ (Bt * h + Bs * k) * |t (j + 1) - t j| := ?_
        _ = (Bt * h + Bs * k) * h := by
            rw [show t (j + 1) - t j = h from gridTime_succ_sub t₀ T N j, abs_of_pos hh_pos]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le htj_lt.le] at hs
      have hs_Icc : s ∈ Set.Icc (t j) (t (j + 1)) := Set.Ioc_subset_Icc_self hs
      have hs_tn : s ∈ Set.Icc (t n) T := (Set.Icc_subset_Icc htj_mem.1 htj1_mem.2) hs_Icc
      have htj_t₀ : t j ∈ Set.Icc t₀ T := gridTime_mem_Icc ht.le hN hjN.le
      have hu_j : uSeq j ∈ U := huSeq j hnj hjN
      have hL_t : |L (y s) (uSeq j) s - L (y s) (uSeq j) (t j)| ≤ LLt * h :=
        ((isCostTimeLip_iff.mp hc_lip_t) (y s) (uSeq j) hu_j s
          (Set.Icc_subset_Icc_left htn_mem.1 hs_tn) (t j) htj_t₀).trans
          (mul_le_mul_of_nonneg_left (abs_sub_gridTime_le hs_Icc) hLLt0)
      have hL_x : |L (y s) (uSeq j) (t j) - L (yHat j) (uSeq j) (t j)| ≤
          LLx * ((Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) * h +
            trajSpaceErrorConst σ t₀ T Lfx * k) :=
        ((isCostStateLip_iff.mp hc_lip_x) (y s) (yHat j) (uSeq j) hu_j (t j) htj_t₀).trans
          (mul_le_mul_of_nonneg_left (norm_continuousTrajectory_pcControl_sub_discreteTraj_Icc_le
            ht hN hn hmesh htri hconvΩ hinw hx hU_comp hU_ne hf_bdd hf_lip_x hf_lip_t hu₀ huSeq
            hnj hjN hs_Icc) hLLx0)
      have hL_int : |L (yHat j) (uSeq j) (t j) -
          interpCost L hmesh htri (uArr j) (t j) (yHat j)| ≤ LLx * k := by
        rw [interpCost_def, ← Real.norm_eq_abs, norm_sub_rev]
        exact norm_p1NodalInterp_sub_self_le hLLx0
          (fun P _ Q _ ↦ (isCostStateLip_iff.mp hc_lip_x) P Q (uSeq j) hu_j (t j) htj_t₀)
          (hyHat_mem j hnj hjN.le)
      have hB_le : |interpCost L hmesh htri (uArr j) (t j) (yHat j)| ≤ ML := by
        rw [interpCost_def, ← Real.norm_eq_abs]
        exact norm_p1NodalInterp_le hML0
          (fun P _ ↦ by simpa only [Real.norm_eq_abs] using hc_bdd.abs_L_le P hu_j htj_t₀)
          (yHat j)
      have hAB : |L (y s) (uSeq j) s - interpCost L hmesh htri (uArr j) (t j) (yHat j)| ≤
          LLt * h + LLx * ((Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) * h +
            trajSpaceErrorConst σ t₀ T Lfx * k) + LLx * k := by
        have htri1 := abs_sub_le (L (y s) (uSeq j) s) (L (yHat j) (uSeq j) (t j))
          (interpCost L hmesh htri (uArr j) (t j) (yHat j))
        have htri2 := abs_sub_le (L (y s) (uSeq j) s) (L (y s) (uSeq j) (t j))
          (L (yHat j) (uSeq j) (t j))
        linarith
      have hterm1 : |(L (y s) (uSeq j) s - interpCost L hmesh htri (uArr j) (t j) (yHat j)) *
            Real.exp (-lam * (s - t n))| ≤
          LLt * h + LLx * ((Real.sqrt d * Mf + trajTimeErrorConst d σ t₀ T Mf Lfx Lft) * h +
            trajSpaceErrorConst σ t₀ T Lfx * k) + LLx * k := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hs_tn.1]))).trans hAB
      have hterm2 : |interpCost L hmesh htri (uArr j) (t j) (yHat j) *
            (Real.exp (-lam * (s - t n)) - (deltaH t₀ T N lam) ^ (j - n))| ≤
          ML * (lam + (1 / 2) * lam ^ 2 * (T - t₀)) * h := by
        rw [abs_mul]
        exact (mul_le_mul hB_le (abs_exp_sub_deltaH_pow_le ht.le hN hlam0 hδ0 hnj hjN hs_Icc)
          (abs_nonneg _) hML0).trans_eq (by ring)
      have htri_ineq := abs_sub_le (L (y s) (uSeq j) s * Real.exp (-lam * (s - t n)))
        (interpCost L hmesh htri (uArr j) (t j) (yHat j) * Real.exp (-lam * (s - t n)))
        (interpCost L hmesh htri (uArr j) (t j) (yHat j) * (deltaH t₀ T N lam) ^ (j - n))
      rw [← sub_mul, ← mul_sub] at htri_ineq
      rw [Real.norm_eq_abs, mul_comm ((deltaH t₀ T N lam) ^ (j - n))]
      calc _ ≤ _ := htri_ineq
        _ ≤ _ := add_le_add hterm1 hterm2
        _ = Bt * h + Bs * k := by dsimp only [Bt, Bs]; ring
    have hsum_card : ((N - n : ℕ) : ℝ) * h ≤ T - t₀ := nat_mul_hstep_le ht.le hN (Nat.sub_le N n)
    rw [hsplit_int, hsum_disc, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Ico n N, _|
        ≤ ∑ j ∈ Finset.Ico n N, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico n N, (Bt * h + Bs * k) * h := Finset.sum_le_sum hterm_bd
      _ = ((N - n : ℕ) : ℝ) * h * (Bt * h + Bs * k) := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (T - t₀) * (Bt * h + Bs * k) := mul_le_mul_of_nonneg_right hsum_card hB0
      _ = _ := by dsimp only [Bt, Bs]; ring
  have hX2 : |g (y T) * Real.exp (-lam * (T - t n)) -
        Real.exp (-lam * (T - t n)) * interpFinal g hmesh htri (yHat N)| ≤
      (Lg * trajTimeErrorConst d σ t₀ T Mf Lfx Lft) * h +
        Lg * (trajSpaceErrorConst σ t₀ T Lfx + 1) * k := by
    have hy_err : ‖y T - yHat N‖ ≤
        trajTimeErrorConst d σ t₀ T Mf Lfx Lft * h + trajSpaceErrorConst σ t₀ T Lfx * k := by
      rw [show y T = y (t N) from congrArg y (gridTime_N hN).symm]
      exact norm_continuousTrajectory_pcControl_sub_discreteTraj_le ht hN hn hmesh htri hconvΩ
        hinw hx hU_comp hU_ne hf_bdd hf_lip_x hf_lip_t hu₀ huSeq hn.le le_rfl
    have hg1 : |g (y T) - g (yHat N)| ≤
        Lg * (trajTimeErrorConst d σ t₀ T Mf Lfx Lft * h +
          trajSpaceErrorConst σ t₀ T Lfx * k) :=
      ((isFinalCostLip_iff.mp hg_lip) (y T) (yHat N)).trans
        (mul_le_mul_of_nonneg_left hy_err hg_lip.nonneg)
    have hg2 : |g (yHat N) - interpFinal g hmesh htri (yHat N)| ≤ Lg * k := by
      rw [interpFinal_def, ← Real.norm_eq_abs, norm_sub_rev]
      exact norm_p1NodalInterp_sub_self_le hg_lip.nonneg
        (fun P _ Q _ ↦ (isFinalCostLip_iff.mp hg_lip) P Q) (hyHat_mem N hn.le le_rfl)
    have htri_ineq := abs_sub_le (g (y T)) (g (yHat N)) (interpFinal g hmesh htri (yHat N))
    rw [mul_comm (g (y T)), ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * (T - t n)) * |g (y T) - interpFinal g hmesh htri (yHat N)|
        ≤ 1 * |g (y T) - interpFinal g hmesh htri (yHat N)| :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [htn_mem.2]))
            (abs_nonneg _)
      _ ≤ (Lg * trajTimeErrorConst d σ t₀ T Mf Lfx Lft) * h +
            Lg * (trajSpaceErrorConst σ t₀ T Lfx + 1) * k := by linarith
  rw [continuousCost_def, continuousCostOf_def, discreteCostPaper_def, add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hX1 hX2).trans_eq
    (by rw [consistencyTimeConst_def, consistencySpaceConst_def]; ring))

/-- Lemma 1 (`\eqref{eq_lim0_cons}`) for the literal paper discrete cost `discreteCostPaper`. -/
theorem abs_continuousCost_sub_discreteCostPaper_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {U : Set Euc[m]}
    {t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ} {N n : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_t : IsCostTimeLip L U t₀ T LLt)
    (hg_lip : IsFinalCostLip g Lg) {u₀ : Euc[m]} (hu₀ : u₀ ∈ U)
    {uSeq : ℕ → Euc[m]} (huSeq : ∀ l, n ≤ l → l < N → uSeq l ∈ U) :
    |continuousCost f L g lam (gridTime t₀ T N n) T x (pcControl t₀ T N u₀ uSeq) -
      discreteCostPaper f L g hmesh htri t₀ T lam N n x (fun l _ ↦ uSeq l)| ≤
      consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        consistencySpaceConst σ t₀ T Lfx LLx Lg * simplexMeshDiam mesh := by
  have hsharp := abs_continuousCost_sub_discreteCostPaper_sharp_le ht hN hn hlam0 hδ0 hmesh htri
    hconvΩ hinw hx hU_comp hU_ne hf_bdd hc_bdd hf_lip_x hf_lip_t hc_lip_x hc_lip_t hg_lip hu₀
    huSeq
  have hMg_drop : 0 ≤ Mg * ((1 / 2) * lam ^ 2 * (T - t₀)) * hstep t₀ T N :=
    mul_nonneg (mul_nonneg hc_bdd.Mg_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.le)))
      (hstep_pos ht hN).le
  linarith

/-- Lemma 1 (`\eqref{eq_lim0_cons}`) for the repaired discrete cost `discreteCost`. -/
theorem abs_continuousCost_sub_discreteCost_le [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {U : Set Euc[m]}
    {t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg : ℝ} {N n : ℕ} {x : Euc[d]}
    (ht : t₀ < T) (hN : 0 < N) (hn : n < N) (hlam0 : 0 ≤ lam) (hδ0 : 0 ≤ deltaH t₀ T N lam)
    (hmesh : IsConformingMesh Ω mesh σ Q) (htri : IsTriangulationSimplicialComplex Ω mesh)
    (hconvΩ : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T (hstep t₀ T N))
    (hx : x ∈ closure Ω) (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hf_bdd : IsDynBounded f U t₀ T Mf) (hc_bdd : IsCostBounded L g U t₀ T ML Mg)
    (hf_lip_x : IsDynStateLip f U t₀ T Lfx) (hf_lip_t : IsDynTimeLip f U t₀ T Lft)
    (hc_lip_x : IsCostStateLip L U t₀ T LLx) (hc_lip_t : IsCostTimeLip L U t₀ T LLt)
    (hg_lip : IsFinalCostLip g Lg) {u₀ : Euc[m]} (hu₀ : u₀ ∈ U)
    {uSeq : ℕ → Euc[m]} (huSeq : ∀ l, n ≤ l → l < N → uSeq l ∈ U) :
    |continuousCost f L g lam (gridTime t₀ T N n) T x (pcControl t₀ T N u₀ uSeq) -
      discreteCost f L g hmesh htri t₀ T lam N n x (fun l _ ↦ uSeq l)| ≤
      consistencyTimeConst d σ t₀ T lam Mf Lfx Lft ML Mg LLx LLt Lg * hstep t₀ T N +
        consistencySpaceConst σ t₀ T Lfx LLx Lg * simplexMeshDiam mesh := by
  have hsharp := abs_continuousCost_sub_discreteCostPaper_sharp_le ht hN hn hlam0 hδ0 hmesh htri
    hconvΩ hinw hx hU_comp hU_ne hf_bdd hc_bdd hf_lip_x hf_lip_t hc_lip_x hc_lip_t hg_lip hu₀
    huSeq
  let t := gridTime t₀ T N
  let uArr : ℕ → Euc[d] → Euc[m] := fun l _ ↦ uSeq l
  let yHat := discreteTraj f hmesh htri t₀ T N n x uArr
  have hIg_le : |interpFinal g hmesh htri (yHat N)| ≤ Mg := by
    rw [interpFinal_def, ← Real.norm_eq_abs]
    exact norm_p1NodalInterp_le hc_bdd.Mg_nonneg
      (fun P _ ↦ by simpa only [Real.norm_eq_abs] using hc_bdd.abs_g_le P) (yHat N)
  have hT_tn : T - t n = ((N - n : ℕ) : ℝ) * hstep t₀ T N := by
    conv_lhs => arg 1; rw [← gridTime_N (t₀ := t₀) (T := T) hN]
    dsimp only [t]; rw [gridTime_def, gridTime_def, Nat.cast_sub hn.le]; ring
  have hwt_diff : |Real.exp (-lam * (T - t n)) - (deltaH t₀ T N lam) ^ (N - n)| ≤
      (1 / 2) * lam ^ 2 * (T - t₀) * hstep t₀ T N := by
    rw [hT_tn, abs_sub_comm]; exact abs_deltaH_pow_sub_exp_le ht.le hN hlam0 hδ0 (Nat.sub_le N n)
  have hdiff_cost : |discreteCostPaper f L g hmesh htri t₀ T lam N n x uArr -
        discreteCost f L g hmesh htri t₀ T lam N n x uArr| ≤
      Mg * ((1 / 2) * lam ^ 2 * (T - t₀)) * hstep t₀ T N := by
    rw [discreteCostPaper_def, discreteCost_def, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
    have hT0 : 0 ≤ T - t₀ := sub_nonneg.mpr ht.le
    exact (mul_le_mul hwt_diff hIg_le (abs_nonneg _)
      (mul_nonneg (by positivity) (hstep_pos ht hN).le)).trans_eq (by ring)
  have htri_ineq := abs_sub_le (continuousCost f L g lam (t n) T x (pcControl t₀ T N u₀ uSeq))
    (discreteCostPaper f L g hmesh htri t₀ T lam N n x uArr)
    (discreteCost f L g hmesh htri t₀ T lam N n x uArr)
  linarith

end CostConsistencyLemma1

end Papers.arxiv_2602_16574

end
