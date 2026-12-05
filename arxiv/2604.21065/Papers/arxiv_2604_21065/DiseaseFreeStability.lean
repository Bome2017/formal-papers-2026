
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Gatti, Giacomo Como, "On the dynamic
   behavior of the network SIRS epidemic model", arXiv:2604.21065,
   https://arxiv.org/abs/2604.21065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2604_21065.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
/-!
# Stability of the Disease-Free Equilibrium (`arXiv:2604.21065v1`, Section IV-A, IV-B(i))

This module formalizes Section IV-A, Theorem 3(i) of Section IV-B, and Appendix E of Giulia
Gatti and
Giacomo Como, *"On the dynamic behavior of the network SIRS epidemic model"* (`arXiv:2604.21065v1`):
1. Left Perron eigenvector of $[\gamma]^{-1} W$ and linear Lyapunov function $V$ (Eq. (11)).
2. Lemma 4 (`\label{lemma:lyap_fun}`, Eq. (12) `\label{derivative_V}` and Appendix E).
3. Theorem 2 (`\label{theo:stability-DF}`, Section IV-A): global asymptotic stability ($R_0 \le 1$).
4. Theorem 3(i) (`\label{theo:stability-END}`(i), Section IV-B): instability of DFE ($R_0 > 1$).
-/
public section
namespace Papers.arxiv_2604_21065
open Filter Function Matrix Metric Real Set Topology
open scoped ContDiff Matrix NNReal Topology
noncomputable section
variable {V : Type*}
/-! ### 1. Left Perron Eigenvector of $[\gamma]^{-1} W$ and Linear Lyapunov Function $V$ -/
private theorem exists_pos_col_of_isIrreducible [Finite V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    (j : V) : ∃ i : V, 0 < W i j := by
  cases nonempty_fintype V; classical
  obtain ⟨k, hk_pos, hWk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hW.nonneg).mp hW j j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [pow_succ, Matrix.mul_apply] at hWk; by_contra! hle
  exact hWk.ne' (Finset.sum_eq_zero fun i _ ↦ by
    rw [le_antisymm (hle i) (hW.nonneg i j), mul_zero])
private theorem exists_zero_pos_edge_of_isIrreducible [Finite V] {W : Matrix V V ℝ} (hW :
    W.IsIrreducible) {y : V → ℝ} (hy : ∀ k, 0 ≤ y k) {i₀ j₀ : V} (hi₀ : y i₀ = 0) (hj₀ : 0 < y j₀) :
    ∃ i j : V, y i = 0 ∧ 0 < y j ∧ 0 < W i j := by
  cases nonempty_fintype V; classical
  by_contra! hno
  have hpow_zero : ∀ (k : ℕ) (i j : V), y i = 0 → 0 < y j → (W ^ k) i j = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro i j hi hj; have hij : i ≠ j := fun h ↦ by linarith [h ▸ hi]
      simp [hij]
    | succ k ih =>
      intro i j hi hj; rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases eq_or_lt_of_le (hy l) with hl0 | hlpos
      · rw [le_antisymm (hno l j hl0.symm hj) (hW.nonneg l j), mul_zero]
      · rw [ih i l hi hlpos, zero_mul]
  obtain ⟨k, _, hWk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hW.nonneg).mp hW i₀ j₀
  exact hWk.ne' (hpow_zero k i₀ j₀ hi₀ hj₀)
variable [Fintype V]
/-- Existence of a strictly positive left Perron eigenvector $\bar{v} > \mathbf{0}$ of
$M = [\gamma]^{-1} W$ with eigenvalue $R_0 = \rho([\gamma]^{-1} W)$ (Section IV-A, p. 3). -/
theorem exists_pos_leftPerronVec_scaledInteractionMatrix [DecidableEq V] [Nonempty V] {W : Matrix V
    V ℝ} (hW : W.IsIrreducible) {γ : V → ℝ} (hγ : ∀ i, 0 < γ i) : ∃ vBar : V → ℝ, (∀ i, 0 < vBar i)
    ∧ (scaledInteractionMatrix W γ)ᵀ *ᵥ vBar = basicReproductionNumber W γ • vBar ∧ ∀ j, ∑ i, vBar i
    * (γ i)⁻¹ * W i j = basicReproductionNumber W γ * vBar j := by
  obtain ⟨r, _, hr_eq, _, vBar, _, hvBar_pos, _, hMt, _⟩ := (isIrreducible_scaledInteractionMatrix
    hW hγ).exists_normalized_perron_eigenvectors
  have hMt' : (scaledInteractionMatrix W γ)ᵀ *ᵥ vBar = basicReproductionNumber W γ • vBar := by
    rwa [hr_eq, ← basicReproductionNumber_def] at hMt
  refine ⟨vBar, hvBar_pos, hMt', fun j ↦ ?_⟩
  have hj := congrFun hMt' j
  simp only [mulVec, dotProduct, transpose_apply, scaledInteractionMatrix_apply, Pi.smul_apply,
    smul_eq_mul] at hj
  rw [← hj]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Linear Lyapunov function $V(x, y, z) = \sum_{i \in V} \bar{v}_i \gamma_i^{-1} y_i$ (Eq. 11). -/
def dfeLyapunov (γ vBar : V → ℝ) (p : SIRSState V) : ℝ := ∑ i, vBar i * (γ i)⁻¹ * p.2.1 i
@[simp] theorem dfeLyapunov_apply (γ vBar : V → ℝ) (p : SIRSState V) :
    dfeLyapunov γ vBar p = ∑ i, vBar i * (γ i)⁻¹ * p.2.1 i := by rfl
theorem dfeLyapunov_diseaseFreeEquilibrium (γ vBar : V → ℝ) :
    dfeLyapunov γ vBar (diseaseFreeEquilibrium V) = 0 := by
  simp [dfeLyapunov]
theorem continuous_dfeLyapunov (γ vBar : V → ℝ) : Continuous (dfeLyapunov γ vBar) := by
  unfold dfeLyapunov; fun_prop
/-- Minimum positive weight $c_{\min} = \min_{i \in V} (\bar{v}_i \gamma_i^{-1})$. -/
def dfeWeightMin [Nonempty V] (γ vBar : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ vBar i * (γ i)⁻¹)
/-- Maximum positive weight $c_{\max} = \max_{i \in V} (\bar{v}_i \gamma_i^{-1})$. -/
def dfeWeightMax [Nonempty V] (γ vBar : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ vBar i * (γ i)⁻¹)
theorem dfeWeightMin_pos [Nonempty V] {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) :
    0 < dfeWeightMin γ vBar := by
  rw [dfeWeightMin, Finset.lt_inf'_iff]; exact fun i _ ↦ mul_pos (hv i) (inv_pos.mpr (hγ i))
theorem dfeWeightMax_pos [Nonempty V] {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) :
    0 < dfeWeightMax γ vBar := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact (mul_pos (hv i₀) (inv_pos.mpr (hγ i₀))).trans_le
    (Finset.le_sup' (f := fun i ↦ vBar i * (γ i)⁻¹) (Finset.mem_univ i₀))
theorem dfeLyapunov_nonneg {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i)
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) : 0 ≤ dfeLyapunov γ vBar p :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hv i).le (inv_nonneg.mpr (hγ i).le))
      ((mem_sirsStateSpace_iff.mp hp).1 i).2.1
theorem single_mul_le_dfeLyapunov {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i)
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) (i : V) :
    vBar i * (γ i)⁻¹ * p.2.1 i ≤ dfeLyapunov γ vBar p :=
  Finset.single_le_sum (fun j _ ↦
    mul_nonneg (mul_nonneg (hv j).le (inv_nonneg.mpr (hγ j).le))
      ((mem_sirsStateSpace_iff.mp hp).1 j).2.1) (Finset.mem_univ i)
theorem le_dfeLyapunov_of_mem_sirsStateSpace [Nonempty V] {γ vBar : V → ℝ} {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) :
    dfeWeightMin γ vBar * ∑ i, p.2.1 i ≤ dfeLyapunov γ vBar p := by
  rw [dfeLyapunov, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.inf'_le (f := fun j ↦ vBar j * (γ j)⁻¹) (Finset.mem_univ i))
    ((mem_sirsStateSpace_iff.mp hp).1 i).2.1
theorem dfeLyapunov_le_of_mem_sirsStateSpace [Nonempty V] {γ vBar : V → ℝ} {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) :
    dfeLyapunov γ vBar p ≤ dfeWeightMax γ vBar * ∑ i, p.2.1 i := by
  rw [dfeLyapunov, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.le_sup' (f := fun j ↦ vBar j * (γ j)⁻¹) (Finset.mem_univ i))
    ((mem_sirsStateSpace_iff.mp hp).1 i).2.1
theorem dfeLyapunov_eq_zero_iff {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i)
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) : dfeLyapunov γ vBar p = 0 ↔ p.2.1 = 0 := by
  rw [dfeLyapunov, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hv i).le (inv_nonneg.mpr (hγ i).le))
      ((mem_sirsStateSpace_iff.mp hp).1 i).2.1]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by simp [h]⟩
  exact (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left
    (mul_pos (hv i) (inv_pos.mpr (hγ i))).ne'
theorem dfeLyapunov_pos_of_ne_zero {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i)
    {p : SIRSState V} (hp : p ∈ sirsStateSpace V) (hy : p.2.1 ≠ 0) : 0 < dfeLyapunov γ vBar p :=
  (dfeLyapunov_nonneg hγ hv hp).lt_of_ne' fun h0 ↦ hy ((dfeLyapunov_eq_zero_iff hγ hv hp).mp h0)
private theorem inf_gamma_mul_dfeLyapunov_le_sum [Nonempty V] {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i)
    (hv : ∀ i, 0 < vBar i) {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    (Finset.univ.inf' Finset.univ_nonempty γ) * dfeLyapunov γ vBar p ≤ ∑ j, vBar j * p.2.1 j := by
  let γMin := Finset.univ.inf' Finset.univ_nonempty γ
  rw [dfeLyapunov, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : γMin * (γ j)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (hγ j)]; exact Finset.inf'_le γ (Finset.mem_univ j)
  calc γMin * (vBar j * (γ j)⁻¹ * p.2.1 j) = (γMin * (γ j)⁻¹) * (vBar j * p.2.1 j) := by ring
    _ ≤ 1 * (vBar j * p.2.1 j) :=
        mul_le_mul_of_nonneg_right h1
          (mul_nonneg (hv j).le ((mem_sirsStateSpace_iff.mp hp).1 j).2.1)
    _ = vBar j * p.2.1 j := one_mul _
/-! ### 2. Lemma 4 (`\label{lemma:lyap_fun}`, Section IV-A Equation (12) and Appendix E) -/
/-- Directional derivative $\dot{V}(p) = \sum_{i \in V} \bar{v}_i \gamma_i^{-1} \dot{y}_i$. -/
def dfeLyapunovDeriv (W : Matrix V V ℝ) (γ vBar : V → ℝ) (p : SIRSState V) : ℝ :=
  ∑ i, vBar i * (γ i)⁻¹ * ((W *ᵥ p.2.1) i * p.1 i - γ i * p.2.1 i)
theorem dfeLyapunovDeriv_eq_sum_sirsVectorField (W : Matrix V V ℝ) (γ δ vBar : V → ℝ)
    (p : SIRSState V) :
    ∑ i, vBar i * (γ i)⁻¹ * (sirsVectorField W γ δ p).2.1 i = dfeLyapunovDeriv W γ vBar p := by
  simp [dfeLyapunovDeriv]
/-- Quadratic dissipation term $\sum_{i, j} \bar{v}_i \gamma_i^{-1} (y_i + z_i) W_{ij} y_j$. -/
def dfeQuadraticDissipation (W : Matrix V V ℝ) (γ vBar : V → ℝ) (p : SIRSState V) : ℝ :=
  ∑ i, ∑ j, vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * W i j * p.2.1 j
theorem dfeQuadraticDissipation_eq_mulVec (W : Matrix V V ℝ) (γ vBar : V → ℝ) (p : SIRSState V) :
    dfeQuadraticDissipation W γ vBar p =
      ∑ i, vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * (W *ᵥ p.2.1) i := by
  unfold dfeQuadraticDissipation; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
omit [Fintype V] in
private theorem dfeQuadraticDissipation_term_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) (i j : V) :
    0 ≤ vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * W i j * p.2.1 j :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hv i).le (inv_nonneg.mpr (hγ i).le))
    (add_nonneg ((mem_sirsStateSpace_iff.mp hp).1 i).2.1
      ((mem_sirsStateSpace_iff.mp hp).1 i).2.2)) (hW i j))
    ((mem_sirsStateSpace_iff.mp hp).1 j).2.1
theorem dfeQuadraticDissipation_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) {γ vBar : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {p : SIRSState V} (hp : p ∈ sirsStateSpace V) :
    0 ≤ dfeQuadraticDissipation W γ vBar p :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    dfeQuadraticDissipation_term_nonneg hW hγ hv hp i j
theorem single_le_dfeQuadraticDissipation {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) (i j : V) :
    vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * W i j * p.2.1 j ≤
      dfeQuadraticDissipation W γ vBar p :=
  (Finset.single_le_sum (fun v _ ↦ dfeQuadraticDissipation_term_nonneg hW hγ hv hp i v)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    dfeQuadraticDissipation_term_nonneg hW hγ hv hp u v) (Finset.mem_univ i))
private theorem sum_vBar_inv_gamma_mulVec {W : Matrix V V ℝ} {γ vBar : V → ℝ} {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (y : V → ℝ) :
    ∑ i, vBar i * (γ i)⁻¹ * (W *ᵥ y) i = R₀ * ∑ j, vBar j * y j := by
  calc ∑ i, vBar i * (γ i)⁻¹ * (W *ᵥ y) i
      = ∑ i, ∑ j, (vBar i * (γ i)⁻¹ * W i j) * y j := Finset.sum_congr rfl fun i _ ↦ by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j, (∑ i, vBar i * (γ i)⁻¹ * W i j) * y j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = R₀ * ∑ j, vBar j * y j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hvBar j]; ring
/-- **Equation (12) and Equation (25)** -/
theorem dfeLyapunovDeriv_eq {W : Matrix V V ℝ} {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) :
    dfeLyapunovDeriv W γ vBar p =
      (R₀ - 1) * (∑ j, vBar j * p.2.1 j) - dfeQuadraticDissipation W γ vBar p := by
  have hx : ∀ i, p.1 i = 1 - (p.2.1 i + p.2.2 i) := fun i ↦ by
    linarith [(mem_sirsStateSpace_iff.mp hp).2 i]
  have h1 := sum_vBar_inv_gamma_mulVec hvBar p.2.1
  have h2 : ∑ i, vBar i * (γ i)⁻¹ * (γ i * p.2.1 i) = ∑ i, vBar i * p.2.1 i := Finset.sum_congr rfl
    fun i _ ↦ by
      rw [← mul_assoc, mul_assoc (vBar i), inv_mul_cancel₀ (hγ i).ne', mul_one]
  rw [dfeQuadraticDissipation_eq_mulVec]
  calc dfeLyapunovDeriv W γ vBar p
      = (∑ i, vBar i * (γ i)⁻¹ * (W *ᵥ p.2.1) i) - (∑ i, vBar i * (γ i)⁻¹ * (γ i * p.2.1 i)) -
          ∑ i, vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * (W *ᵥ p.2.1) i := by
        unfold dfeLyapunovDeriv; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]; ring
    _ = (R₀ - 1) * (∑ j, vBar j * p.2.1 j) -
          ∑ i, vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * (W *ᵥ p.2.1) i := by rw [h1, h2]; ring
/-- Trajectory derivative of $r \mapsto V(p(r))$ along a curve solving the network SIRS system. -/
theorem hasDerivWithinAt_dfeLyapunov {W : Matrix V V ℝ} {γ δ vBar : V → ℝ} {p : ℝ → SIRSState V}
    {s : Set ℝ} {t : ℝ} (hp : HasDerivWithinAt p (sirsVectorField W γ δ (p t)) s t) :
    HasDerivWithinAt (fun r ↦ dfeLyapunov γ vBar (p r)) (dfeLyapunovDeriv W γ vBar (p t)) s t := by
  have h_fn : (fun r ↦ dfeLyapunov γ vBar (p r)) =
      ∑ i : V, fun r ↦ vBar i * (γ i)⁻¹ * (p r).2.1 i := by ext r; simp [dfeLyapunov]
  rw [h_fn, ← dfeLyapunovDeriv_eq_sum_sirsVectorField W γ δ vBar (p t)]
  exact HasDerivWithinAt.sum fun i _ ↦
    (hasDerivWithinAt_pi.mp hp.snd.fst i).const_mul (vBar i * (γ i)⁻¹)
/-- When $R_0 \le 1$, $\dot{V}(p) \le -\bar{v}^T [\gamma]^{-1} [y + z] W y \le 0$. -/
theorem dfeLyapunovDeriv_le_neg_dfeQuadraticDissipation {W : Matrix V V ℝ} {γ vBar : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (hR₀ : R₀ ≤ 1) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) :
    dfeLyapunovDeriv W γ vBar p ≤ -dfeQuadraticDissipation W γ vBar p := by
  rw [dfeLyapunovDeriv_eq hγ hvBar hp]
  have hle : (R₀ - 1) * (∑ j, vBar j * p.2.1 j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hR₀)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j).le ((mem_sirsStateSpace_iff.mp hp).1 j).2.1)
  linarith
theorem dfeLyapunovDeriv_nonpos {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) {γ vBar : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (hR₀ : R₀ ≤ 1) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) : dfeLyapunovDeriv W γ vBar p ≤ 0 :=
  (dfeLyapunovDeriv_le_neg_dfeQuadraticDissipation hγ hv hvBar hR₀ hp).trans
    (neg_nonpos.mpr (dfeQuadraticDissipation_nonneg hW hγ hv hp))
/-- When $R_0 < 1$, $\dot{V}(p) \le -(1 - R_0) (\min_j \gamma_j) V(p)$ on $\mathcal{X}$. -/
theorem dfeLyapunovDeriv_le_neg_mul_of_lt_one [Nonempty V] {W : Matrix V V ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (hR₀ : R₀ < 1) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) :
    let γMin := Finset.univ.inf' Finset.univ_nonempty γ
    dfeLyapunovDeriv W γ vBar p ≤ -((1 - R₀) * γMin) * dfeLyapunov γ vBar p := by
  intro γMin; rw [dfeLyapunovDeriv_eq hγ hvBar hp]
  linarith [dfeQuadraticDissipation_nonneg hW hγ hv hp, mul_le_mul_of_nonneg_left
    (inf_gamma_mul_dfeLyapunov_le_sum hγ hv hp) (sub_pos.mpr hR₀).le]
/-- When $R_0 \le 1$ and $y_i > 0$ for all $i \in V$, $\dot{V}(p) < 0$ strictly on $\mathcal{X}$. -/
theorem dfeLyapunovDeriv_neg_of_pos [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsIrreducible)
    {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (hR₀ : R₀ ≤ 1) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) (hy : ∀ i, 0 < p.2.1 i) : dfeLyapunovDeriv W γ vBar p < 0 := by
  obtain ⟨j₀⟩ := ‹Nonempty V›; obtain ⟨i₀, hWi₀j₀⟩ := exists_pos_col_of_isIrreducible hW j₀
  have h_pos := mul_pos (mul_pos (mul_pos (mul_pos (hv i₀) (inv_pos.mpr (hγ i₀)))
    (add_pos_of_pos_of_nonneg (hy i₀) ((mem_sirsStateSpace_iff.mp hp).1 i₀).2.2)) hWi₀j₀) (hy j₀)
  have hquad := h_pos.trans_le (single_le_dfeQuadraticDissipation hW.nonneg hγ hv hp i₀ j₀)
  linarith [dfeLyapunovDeriv_le_neg_dfeQuadraticDissipation hγ hv hvBar hR₀ hp]
/-- **Lemma 4 (`\label{lemma:lyap_fun}`, Section IV-A and Appendix E `\label{app:lyap_fun}`)** -/
theorem lemma_lyap_fun [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsIrreducible) {γ δ vBar : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (hv : ∀ i, 0 < vBar i)
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = basicReproductionNumber W γ * vBar j) :
    (∀ p ∈ sirsStateSpace V, dfeLyapunovDeriv W γ vBar p =
      (basicReproductionNumber W γ - 1) * (∑ j, vBar j * p.2.1 j) -
        dfeQuadraticDissipation W γ vBar p) ∧
    (basicReproductionNumber W γ ≤ 1 →
      (∀ p ∈ sirsStateSpace V, dfeLyapunovDeriv W γ vBar p ≤ 0) ∧
      ∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p →
        ((∀ t ∈ Ici (0 : ℝ), dfeLyapunovDeriv W γ vBar (p t) = 0) ↔
          ∀ t ∈ Ici (0 : ℝ), (p t).2.1 = 0)) := by
  refine ⟨fun p hp ↦ dfeLyapunovDeriv_eq hγ hvBar hp, fun hR₀ ↦ ⟨fun p hp ↦ dfeLyapunovDeriv_nonpos
    hW.nonneg hγ hv hvBar hR₀ hp, fun p hp0 hp_sol ↦ ?_⟩⟩
  have hpX := mem_sirsStateSpace_of_isSIRSSolution hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ i).le)
    hp0 hp_sol
  refine ⟨fun hV0 ↦ ?_, fun hy0 t ht ↦ by simp [dfeLyapunovDeriv, hy0 t ht, mulVec]⟩
  suffices hy0 : (p 0).2.1 = 0 from fun t ht ↦ (y_eq_zero_of_isSIRSSolution hp_sol hy0 t ht).1
  by_contra hy_ne; obtain ⟨j₀, hj₀_ne⟩ : ∃ j, (p 0).2.1 j ≠ 0 := Function.ne_iff.mp hy_ne
  have hj₀_pos : 0 < (p 0).2.1 j₀ :=
    (((mem_sirsStateSpace_iff.mp hp0).1 j₀).2.1).lt_of_ne' hj₀_ne
  by_cases hall_pos : ∀ i : V, 0 < (p 0).2.1 i
  · have : Nonempty V := ⟨j₀⟩
    exact (dfeLyapunovDeriv_neg_of_pos hW hγ hv hvBar hR₀ hp0 hall_pos).ne (hV0 0 le_rfl)
  · push Not at hall_pos; obtain ⟨i₀, hi₀_le⟩ := hall_pos
    obtain ⟨i, j, hyi0, hyj0, hWij⟩ := exists_zero_pos_edge_of_isIrreducible hW
      (fun k ↦ ((mem_sirsStateSpace_iff.mp hp0).1 k).2.1)
      (le_antisymm hi₀_le ((mem_sirsStateSpace_iff.mp hp0).1 i₀).2.1) hj₀_pos
    have hle0 := dfeLyapunovDeriv_le_neg_dfeQuadraticDissipation hγ hv hvBar hR₀ hp0
    have hV0_0 : dfeLyapunovDeriv W γ vBar (p 0) = 0 := hV0 0 le_rfl
    have hquad0 : dfeQuadraticDissipation W γ vBar (p 0) = 0 := le_antisymm (by linarith)
      (dfeQuadraticDissipation_nonneg hW.nonneg hγ hv hp0)
    have hterm0 := le_antisymm ((single_le_dfeQuadraticDissipation hW.nonneg hγ hv hp0 i j).trans_eq
      hquad0) (dfeQuadraticDissipation_term_nonneg hW.nonneg hγ hv hp0 i j)
    have hpos := mul_pos (mul_pos (mul_pos (hv i) (inv_pos.mpr (hγ i))) hWij) hyj0
    have hxi0 : (p 0).1 i = 1 := by nlinarith [(mem_sirsStateSpace_iff.mp hp0).2 i]
    have hdyi0_pos : 0 < (sirsVectorField W γ δ (p 0)).2.1 i := by
      simp only [sirsVectorField_snd_fst, hxi0, hyi0, mul_one, mul_zero, sub_zero]
      exact (mul_pos hWij hyj0).trans_le (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hW.nonneg i k)
        ((mem_sirsStateSpace_iff.mp hp0).1 k).2.1) (Finset.mem_univ j))
    have h_slope : Tendsto (fun t ↦ t⁻¹ * (p t).2.1 i) (𝓝[>] (0 : ℝ))
        (𝓝 ((sirsVectorField W γ δ (p 0)).2.1 i)) := by
      have hsub : Ioi (0 : ℝ) ⊆ Ici 0 \ {0} := fun t (ht : 0 < t) ↦ ⟨ht.le, ht.ne'⟩
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_pi.mp (isSIRSSolution_iff.mp hp_sol 0 le_rfl).snd.fst i)).mono_left
        (nhdsWithin_mono 0 hsub)).congr fun t ↦ by simp [slope_def_field, hyi0, div_eq_inv_mul]
    have h_yj_cont : Tendsto (fun t ↦ (p t).2.1 j) (𝓝[>] (0 : ℝ)) (𝓝 ((p 0).2.1 j)) :=
      ((hasDerivWithinAt_pi.mp
        (isSIRSSolution_iff.mp hp_sol 0 le_rfl).snd.fst j).continuousWithinAt.mono
        Ioi_subset_Ici_self).tendsto
    have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t₁, ⟨ht₁_pos, ht₁_i⟩, ht₁_j⟩ := ((hev_t.and (h_slope.eventually (lt_mem_nhds
      hdyi0_pos))).and (h_yj_cont.eventually (lt_mem_nhds hyj0))).exists
    have hyi_t₁ : 0 < (p t₁).2.1 i := by
      have h := mul_pos ht₁_pos ht₁_i; rwa [← mul_assoc, mul_inv_cancel₀ ht₁_pos.ne', one_mul] at h
    have h_term_t₁ := mul_pos (mul_pos (mul_pos (mul_pos (hv i) (inv_pos.mpr (hγ i)))
      (add_pos_of_pos_of_nonneg hyi_t₁
        ((mem_sirsStateSpace_iff.mp (hpX t₁ ht₁_pos.le)).1 i).2.2)) hWij) ht₁_j
    have hquad_t₁ := h_term_t₁.trans_le (single_le_dfeQuadraticDissipation hW.nonneg hγ hv (hpX t₁
      ht₁_pos.le) i j)
    have hderiv_neg : dfeLyapunovDeriv W γ vBar (p t₁) < 0 := by
      linarith [dfeLyapunovDeriv_le_neg_dfeQuadraticDissipation hγ hv hvBar hR₀ (hpX t₁ ht₁_pos.le)]
    exact hderiv_neg.ne (hV0 t₁ ht₁_pos.le)
/-! ### 3. Theorem 2 (`\label{theo:stability-DF}`, Section IV-A): Global Asymptotic Stability -/
/-- Along any SIRS trajectory in $\mathcal{X}$, $y_i(t) \ge y_i(t_0) e^{-\gamma_i (t - t_0)}$. -/
theorem exp_neg_mul_le_y_of_isSIRSSolution_le {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ δ : V → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V}
    (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀)
    (ht : t₀ ≤ t) (i : V) : (p t₀).2.1 i * Real.exp (-γ i * (t - t₀)) ≤ (p t).2.1 i := by
  have hpX := mem_sirsStateSpace_of_isSIRSSolution hW hγ hδ hp0 hp
  have h_cont : ContinuousOn (fun s ↦ -(p s).2.1 i) (Ici t₀) := fun s hs ↦
    ((hasDerivWithinAt_pi.mp (isSIRSSolution_iff.mp hp s (ht₀.trans hs)).snd.fst
      i).continuousWithinAt.mono (Ici_subset_Ici.mpr ht₀)).neg
  have h_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt (fun r ↦ -(p r).2.1 i)
      (-(sirsVectorField W γ δ (p s)).2.1 i) (Ici s) s := fun s hs ↦
    ((hasDerivWithinAt_pi.mp (isSIRSSolution_iff.mp hp s (ht₀.trans hs)).snd.fst i).mono
      (Ici_subset_Ici.mpr (ht₀.trans hs))).neg
  have h_le : ∀ s ∈ Ici t₀, -(sirsVectorField W γ δ (p s)).2.1 i ≤ -(γ i) * (-(p s).2.1 i) :=
    fun s hs ↦ by
      have hs0 : 0 ≤ s := ht₀.trans hs
      have hWy_nn : 0 ≤ (W *ᵥ (p s).2.1) i * (p s).1 i := mul_nonneg (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hW i j) ((mem_sirsStateSpace_iff.mp (hpX s hs0)).1 j).2.1)
        ((mem_sirsStateSpace_iff.mp (hpX s hs0)).1 i).1
      simp only [sirsVectorField_snd_fst]; linarith
  linarith [ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul h_cont h_deriv h_le ht]
theorem exp_neg_mul_le_y_of_isSIRSSolution {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) {γ δ : V → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 ≤ δ i) {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V)
    (hp : IsSIRSSolution W γ δ p) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    (p 0).2.1 i * Real.exp (-γ i * t) ≤ (p t).2.1 i := by
  simpa using exp_neg_mul_le_y_of_isSIRSSolution_le hW hγ hδ hp0 hp le_rfl ht i
private theorem z_le_affine_exp_of_isSIRSSolution {W : Matrix V V ℝ} {γ δ : V → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hδ : ∀ i, 0 < δ i) {p : ℝ → SIRSState V} (hp : IsSIRSSolution W γ δ p)
    {T t Y : ℝ} (hT0 : 0 ≤ T) (ht : T ≤ t) (i : V) (hy : ∀ s ∈ Ici T, (p s).2.1 i ≤ Y) :
    (p t).2.2 i ≤ (p T).2.2 i * Real.exp (-δ i * (t - T)) + ((γ i * Y) / δ i) * (1 - Real.exp (-δ i
      * (t - T))) :=
  ODE.le_affine_exp_of_hasDerivWithinAt_le
    (V := fun r ↦ (p r).2.2 i) (V' := fun r ↦ γ i * (p r).2.1 i - δ i * (p r).2.2 i)
    (a := T) (μ := δ i) (c := γ i * Y) (hδ i)
    (fun s hs ↦ (hasDerivWithinAt_pi.mp
      (isSIRSSolution_iff.mp hp s (hT0.trans hs)).snd.snd i).continuousWithinAt.mono
      (Ici_subset_Ici.mpr hT0))
    (fun s hs ↦ sirsVectorField_snd_snd W γ δ (p s) i ▸
      ((hasDerivWithinAt_pi.mp
        (isSIRSSolution_iff.mp hp s (hT0.trans hs)).snd.snd i).mono (Ici_subset_Ici.mpr
        (hT0.trans hs))))
    (fun s hs ↦ by linarith [mul_le_mul_of_nonneg_left (hy s hs) (hγ i)]) ht
/-- When $R_0 \le 1$, $t \mapsto V(p(t))$ is antitone on $[0, \infty)$ along any SIRS solution. -/
theorem dfeLyapunov_antitoneOn {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) {γ δ vBar : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (hv : ∀ i, 0 < vBar i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (hR₀ : R₀ ≤ 1)
    {p : ℝ → SIRSState V} (hp0 : p 0 ∈ sirsStateSpace V) (hp : IsSIRSSolution W γ δ p) :
    AntitoneOn (fun t ↦ dfeLyapunov γ vBar (p t)) (Ici 0) := by
  have hpX := mem_sirsStateSpace_of_isSIRSSolution hW (fun i ↦ (hγ i).le) (fun i ↦ (hδ i).le) hp0 hp
  have hV_cont : ContinuousOn (fun t ↦ dfeLyapunov γ vBar (p t)) (Ici 0) :=
    (continuous_dfeLyapunov γ vBar).comp_continuousOn fun t ht ↦
      (isSIRSSolution_iff.mp hp t ht).continuousWithinAt
  intro a (ha : 0 ≤ a) b _ hab
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := fun t ↦ dfeLyapunov γ vBar (p t))
    (V' := fun t ↦ dfeLyapunovDeriv W γ vBar (p t)) (a := a) (lam := 0)
    (hV_cont.mono (Ici_subset_Ici.mpr ha))
    (fun s (hs : a ≤ s) ↦ (hasDerivWithinAt_dfeLyapunov (isSIRSSolution_iff.mp hp s
      (ha.trans hs))).mono (Ici_subset_Ici.mpr (ha.trans hs)))
    (fun s (hs : a ≤ s) ↦ by
      simpa using dfeLyapunovDeriv_nonpos hW hγ hv hvBar hR₀ (hpX s (ha.trans hs))) hab
omit [Fintype V] in
private theorem tendsto_diseaseFreeEquilibrium_of_tendsto_yz_zero {p : ℝ → SIRSState V}
    (hpX : ∀ t ∈ Ici (0 : ℝ), p t ∈ sirsStateSpace V)
    (hy : ∀ i : V, Tendsto (fun t ↦ (p t).2.1 i) atTop (𝓝 0))
    (hz : ∀ i : V, Tendsto (fun t ↦ (p t).2.2 i) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 (diseaseFreeEquilibrium V)) := by
  have hx : ∀ i : V, Tendsto (fun t ↦ (p t).1 i) atTop (𝓝 1) := fun i ↦ by
    have h_sub : Tendsto (fun t ↦ 1 - (p t).2.1 i - (p t).2.2 i) atTop (𝓝 (1 - 0 - 0)) :=
      (tendsto_const_nhds.sub (hy i)).sub (hz i)
    simp only [sub_zero] at h_sub
    exact h_sub.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (sirsStateSpace_x_eq (hpX t ht)
      i).symm⟩)
  rw [Prod.tendsto_iff, Prod.tendsto_iff, diseaseFreeEquilibrium_fst,
    diseaseFreeEquilibrium_snd_fst, diseaseFreeEquilibrium_snd_snd]
  exact ⟨tendsto_pi_nhds.mpr hx, tendsto_pi_nhds.mpr hy, tendsto_pi_nhds.mpr hz⟩
/-- Distance bounds between $p \in \mathcal{X}$ and $(\mathbf{1}, \mathbf{0}, \mathbf{0})$. -/
theorem add_yz_le_dist_diseaseFreeEquilibrium {p : SIRSState V} (hp : p ∈ sirsStateSpace V) (i : V)
    : p.2.1 i + p.2.2 i ≤ dist p (diseaseFreeEquilibrium V) := by
  have h1 : p.2.1 i + p.2.2 i = ‖(p - diseaseFreeEquilibrium V).1 i‖ := by
    simp only [Prod.fst_sub, diseaseFreeEquilibrium_fst, Pi.sub_apply, Pi.one_apply,
      Real.norm_eq_abs]
    rw [show p.1 i - 1 = -(p.2.1 i + p.2.2 i) by linarith [(mem_sirsStateSpace_iff.mp hp).2 i],
      abs_neg, abs_of_nonneg (add_nonneg ((mem_sirsStateSpace_iff.mp hp).1 i).2.1
        ((mem_sirsStateSpace_iff.mp hp).1 i).2.2)]
  rw [h1, dist_eq_norm]
  exact (norm_le_pi_norm (p - diseaseFreeEquilibrium V).1 i).trans (le_max_left _ _)
theorem dist_diseaseFreeEquilibrium_le_of_add_yz_le {p : SIRSState V} (hp : p ∈ sirsStateSpace V)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, p.2.1 i + p.2.2 i ≤ r) :
    dist p (diseaseFreeEquilibrium V) ≤ r := by
  rw [dist_eq_norm, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨pi_norm_le_iff_of_nonneg hr |>.mpr fun i ↦ ?_, pi_norm_le_iff_of_nonneg hr |>.mpr fun i ↦
    ?_, pi_norm_le_iff_of_nonneg hr |>.mpr fun i ↦ ?_⟩
  · simp only [Prod.fst_sub, diseaseFreeEquilibrium_fst, Pi.sub_apply, Pi.one_apply,
      Real.norm_eq_abs]
    rw [show p.1 i - 1 = -(p.2.1 i + p.2.2 i) by linarith [(mem_sirsStateSpace_iff.mp hp).2 i],
      abs_neg, abs_of_nonneg (add_nonneg ((mem_sirsStateSpace_iff.mp hp).1 i).2.1
        ((mem_sirsStateSpace_iff.mp hp).1 i).2.2)]
    exact h i
  · simp only [Prod.snd_sub, Prod.fst_sub, diseaseFreeEquilibrium_snd_fst, Pi.sub_apply,
      Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg ((mem_sirsStateSpace_iff.mp hp).1 i).2.1]
    linarith [((mem_sirsStateSpace_iff.mp hp).1 i).2.2, h i]
  · simp only [Prod.snd_sub, diseaseFreeEquilibrium_snd_snd, Pi.sub_apply, Pi.zero_apply,
      sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg ((mem_sirsStateSpace_iff.mp hp).1 i).2.2]
    linarith [((mem_sirsStateSpace_iff.mp hp).1 i).2.1, h i]
/-- When $R_0 \le 1$, the disease-free equilibrium $(\mathbf{1}, \mathbf{0}, \mathbf{0})$ is
Lyapunov stable on $\mathcal{X}$ (`ODE.IsLyapunovStableOn`). -/
theorem isLyapunovStableOn_diseaseFreeEquilibrium [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR₀ : basicReproductionNumber W γ ≤ 1) :
    ODE.IsLyapunovStableOn (sirsVectorField W γ δ) (sirsStateSpace V)
      (diseaseFreeEquilibrium V) := by
  cases isEmpty_or_nonempty V with
  | inl hEmpty =>
    rw [ODE.isLyapunovStableOn_iff]; refine fun ε hε ↦ ⟨ε, hε, fun _ _ _ x _ t _ ↦ ?_⟩
    have hsub : Subsingleton (SIRSState V) := inferInstance
    rw [hsub.elim (x t) (diseaseFreeEquilibrium V), dist_self]; exact hε
  | inr hNonempty =>
    obtain ⟨vBar, hv, _, hvBar⟩ := exists_pos_leftPerronVec_scaledInteractionMatrix hW hγ
    have hc_min : 0 < dfeWeightMin γ vBar := dfeWeightMin_pos hγ hv
    let K : ℝ := ∑ i : V, vBar i * (γ i)⁻¹
    have hK_pos : 0 < K := Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (inv_pos.mpr (hγ i)))
      Finset.univ_nonempty
    let A : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ γ i / δ i)
    have hA_pos : 0 < A := by
      obtain ⟨i₀⟩ := hNonempty
      exact (div_pos (hγ i₀) (hδ i₀)).trans_le (Finset.le_sup' (f := fun i ↦ γ i / δ i)
        (Finset.mem_univ i₀))
    let C : ℝ := 1 + (1 + A) * (K / dfeWeightMin γ vBar)
    have hC_pos : 0 < C := by positivity
    rw [ODE.isLyapunovStableOn_iff]; intro ε hε
    refine ⟨ε / (2 * C), div_pos hε (mul_pos zero_lt_two hC_pos), fun p₀ hp₀ hdist₀ p hp_sol t ht ↦
      ?_⟩
    obtain ⟨hp_zero, hpX, hp_sirs⟩ := ODE.isGlobalForwardODESol_iff.mp hp_sol
    have hp0 : p 0 ∈ sirsStateSpace V := hp_zero ▸ hp₀
    have hanti := dfeLyapunov_antitoneOn hW.nonneg hγ hδ hv hvBar hR₀ hp0
      (isSIRSSolution_iff.mpr hp_sirs)
    have hV0_le : dfeLyapunov γ vBar (p 0) ≤ K * dist p₀ (diseaseFreeEquilibrium V) := by
      rw [hp_zero, dfeLyapunov, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hy_le : p₀.2.1 i ≤ dist p₀ (diseaseFreeEquilibrium V) := by
        linarith [((mem_sirsStateSpace_iff.mp hp₀).1 i).2.2,
          add_yz_le_dist_diseaseFreeEquilibrium hp₀ i]
      exact mul_le_mul_of_nonneg_left hy_le (mul_nonneg (hv i).le (inv_nonneg.mpr (hγ i).le))
    let Y_max : ℝ := (K / dfeWeightMin γ vBar) * dist p₀ (diseaseFreeEquilibrium V)
    have hY_nonneg : 0 ≤ Y_max := mul_nonneg (div_nonneg hK_pos.le hc_min.le) dist_nonneg
    have hy_bound : ∀ s ∈ Ici (0 : ℝ), ∀ i : V, (p s).2.1 i ≤ Y_max := fun s hs i ↦ by
      have hVi : dfeWeightMin γ vBar * (p s).2.1 i ≤ dfeLyapunov γ vBar (p s) :=
        (mul_le_mul_of_nonneg_right (Finset.inf'_le (f := fun j ↦ vBar j * (γ j)⁻¹) (Finset.mem_univ
        i)) ((mem_sirsStateSpace_iff.mp (hpX s hs)).1 i).2.1).trans
          (single_mul_le_dfeLyapunov hγ hv (hpX s hs) i)
      dsimp [Y_max]; rw [div_mul_eq_mul_div, le_div_iff₀' hc_min]
      exact hVi.trans ((hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs).trans hV0_le)
    have hz_bound : ∀ i : V, (p t).2.2 i ≤ dist p₀ (diseaseFreeEquilibrium V) + A * Y_max := fun i ↦
      by
      have haff := z_le_affine_exp_of_isSIRSSolution (fun j ↦ (hγ j).le) hδ
        (isSIRSSolution_iff.mpr hp_sirs) (le_rfl : (0 : ℝ) ≤ 0) ht i
        (fun s hs ↦ hy_bound s hs i)
      rw [sub_zero] at haff
      have hexp_le_one : Real.exp (-δ i * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hδ i,
        ht])
      have hexp_pos : 0 < Real.exp (-δ i * t) := Real.exp_pos _
      have hz0_le : (p 0).2.2 i ≤ dist p₀ (diseaseFreeEquilibrium V) := by
        rw [hp_zero]
        linarith [((mem_sirsStateSpace_iff.mp hp₀).1 i).2.1,
          add_yz_le_dist_diseaseFreeEquilibrium hp₀ i]
      have hdiv_nn : 0 ≤ (γ i * Y_max) / δ i := div_nonneg (mul_nonneg (hγ i).le hY_nonneg) (hδ
        i).le
      have hdiv_le : (γ i * Y_max) / δ i ≤ A * Y_max := by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (Finset.le_sup' (f := fun j ↦ γ j
          / δ j) (Finset.mem_univ i)) hY_nonneg
      have h1 := add_le_add
        (mul_le_mul_of_nonneg_left hexp_le_one ((mem_sirsStateSpace_iff.mp hp0).1 i).2.2)
        (mul_le_mul_of_nonneg_left (by linarith : 1 - Real.exp (-δ i * t) ≤ 1) hdiv_nn)
      linarith
    have hdist_le : dist (p t) (diseaseFreeEquilibrium V) ≤ C * dist p₀ (diseaseFreeEquilibrium V)
      := by
      refine dist_diseaseFreeEquilibrium_le_of_add_yz_le (hpX t ht) (mul_nonneg hC_pos.le
        dist_nonneg) fun i ↦ ?_
      have hsum := add_le_add (hy_bound t ht i) (hz_bound i); dsimp [C, Y_max] at hsum ⊢; linarith
    have hlt : C * dist p₀ (diseaseFreeEquilibrium V) < ε / 2 := by
      calc C * dist p₀ (diseaseFreeEquilibrium V)
          < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hdist₀ hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    linarith [half_lt_self hε]
/-- **Theorem 2 (`\label{theo:stability-DF}`, Section IV-A)**:
When $R_0 \le 1$, the disease-free equilibrium $(\mathbf{1}, \mathbf{0}, \mathbf{0})$ is globally
asymptotically stable on $\mathcal{X}$. -/
theorem theo_stability_DF [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsIrreducible) {γ δ : V → ℝ}
    (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i) (hR₀ : basicReproductionNumber W γ ≤ 1) :
    ODE.IsLyapunovStableOn (sirsVectorField W γ δ) (sirsStateSpace V)
      (diseaseFreeEquilibrium V) ∧
    ∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p →
      Tendsto p atTop (𝓝 (diseaseFreeEquilibrium V)) := by
  refine ⟨isLyapunovStableOn_diseaseFreeEquilibrium hW hγ hδ hR₀, fun p hp0 hp ↦ ?_⟩
  cases isEmpty_or_nonempty V with
  | inl hEmpty =>
    have hsub : Subsingleton (SIRSState V) := inferInstance
    exact tendsto_const_nhds.congr fun t ↦ hsub.elim (diseaseFreeEquilibrium V) (p t)
  | inr hNonempty =>
    have hpX := mem_sirsStateSpace_of_isSIRSSolution hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ
      i).le) hp0 hp
    obtain ⟨vBar, hv, _, hvBar⟩ := exists_pos_leftPerronVec_scaledInteractionMatrix hW hγ
    have hanti := dfeLyapunov_antitoneOn hW.nonneg hγ hδ hv hvBar hR₀ hp0 hp
    have hV_bdd : BddBelow ((fun t ↦ dfeLyapunov γ vBar (p t)) '' Ici 0) := ⟨0, fun _ ⟨t, ht, hEq⟩ ↦
      hEq ▸ dfeLyapunov_nonneg hγ hv (hpX t ht)⟩
    let L : ℝ := sInf ((fun t ↦ dfeLyapunov γ vBar (p t)) '' Ici 0)
    have hV_tendsto : Tendsto (fun t ↦ dfeLyapunov γ vBar (p t)) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hne : ((fun t ↦ dfeLyapunov γ vBar (p t)) '' Ici (0 : ℝ)).Nonempty :=
        ⟨dfeLyapunov γ vBar (p 0), 0, le_rfl, rfl⟩
      obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
      refine ⟨T, fun t ht ↦ ?_⟩; have ht0 : 0 ≤ t := hT0.trans ht
      have hle_t : L ≤ dfeLyapunov γ vBar (p t) := csInf_le hV_bdd ⟨t, ht0, rfl⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_t)]; linarith [hanti hT0 ht0 ht]
    have hV'_uc : UniformContinuousOn (fun t ↦ dfeLyapunovDeriv W γ vBar (p t)) (Ici 0) := by
      obtain ⟨M₀, hM₀⟩ := (isCompact_sirsStateSpace.image (contDiff_sirsVectorField W γ δ (n :=
        1)).continuous).isBounded.exists_norm_le
      let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
      have hp_lip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖p t - p s‖ ≤ M * |t - s| := fun s hs t ht
        ↦ by
          simpa only [Real.norm_eq_abs] using (convex_Ici (0 :
            ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r hr ↦ isSIRSSolution_iff.mp hp r hr)
            (fun r hr ↦ (hM₀ _ ⟨p r, hpX r hr, rfl⟩).trans (le_max_left M₀ 1)) hs ht
      have hV'_uc_X := isCompact_sirsStateSpace.uniformContinuousOn_of_continuous
        (f := dfeLyapunovDeriv W γ vBar) (by unfold dfeLyapunovDeriv; fun_prop)
      rw [Metric.uniformContinuousOn_iff] at hV'_uc_X ⊢
      intro ε hε; obtain ⟨δ₀, hδ₀, hucX⟩ := hV'_uc_X ε hε
      refine ⟨δ₀ / M, div_pos hδ₀ hM_pos, fun s hs t ht hst ↦ hucX (p s) (hpX s hs) (p t) (hpX t ht)
        ?_⟩
      rw [dist_comm, dist_eq_norm]
      calc ‖p t - p s‖ ≤ M * |t - s| := hp_lip s hs t ht
        _ < M * (δ₀ / M) := mul_lt_mul_of_pos_left
            (by simpa [Real.dist_eq, abs_sub_comm] using hst) hM_pos
        _ = δ₀ := mul_div_cancel₀ δ₀ hM_pos.ne'
    have hV'_zero : Tendsto (fun t ↦ dfeLyapunovDeriv W γ vBar (p t)) atTop (𝓝 0) :=
      ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
        ((continuous_dfeLyapunov γ vBar).comp_continuousOn fun t ht ↦
          (isSIRSSolution_iff.mp hp t ht).continuousWithinAt)
        hV_tendsto
        (fun t ht ↦ (hasDerivWithinAt_dfeLyapunov (isSIRSSolution_iff.mp hp t ht)).mono
          (Ici_subset_Ici.mpr ht))
        hV'_uc
    have hquad_zero : Tendsto (fun t ↦ dfeQuadraticDissipation W γ vBar (p t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hV'_zero.neg)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ dfeQuadraticDissipation_nonneg hW.nonneg hγ hv (hpX t
      ht)⟩) (eventually_atTop.mpr ⟨0, fun t ht ↦ by
          linarith [dfeLyapunovDeriv_le_neg_dfeQuadraticDissipation hγ hv hvBar hR₀ (hpX t ht)]⟩)
    have hy_zero : ∀ j : V, Tendsto (fun t ↦ (p t).2.1 j) atTop (𝓝 0) := fun j ↦ by
      obtain ⟨i, hWij⟩ := exists_pos_col_of_isIrreducible hW j
      have h_term_zero : Tendsto (fun t ↦ vBar i * (γ i)⁻¹ * ((p t).2.1 i + (p t).2.2 i) * W i j *
        (p t).2.1 j) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        hquad_zero (eventually_atTop.mpr ⟨0, fun t ht ↦ dfeQuadraticDissipation_term_nonneg
        hW.nonneg hγ hv (hpX t ht) i j⟩) (eventually_atTop.mpr ⟨0, fun t ht ↦
        single_le_dfeQuadraticDissipation hW.nonneg hγ hv (hpX t ht) i j⟩)
      rw [Metric.tendsto_atTop]; by_contra! hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
      let τ : ℝ := 1 / (2 * γ j)
      have hτ_pos : 0 < τ := div_pos zero_lt_one (mul_pos zero_lt_two (hγ j))
      let c : ℝ := W i j * ε / 8; have hc_pos : 0 < c := div_pos (mul_pos hWij hε) (by norm_num)
      let η : ℝ := min (1 / 2) (min (c / (γ i + 1)) (c * τ / 2))
      have hη_pos : 0 < η := lt_min one_half_pos (lt_min (div_pos hc_pos (by linarith [hγ i]))
        (div_pos (mul_pos hc_pos hτ_pos) zero_lt_two))
      have hw_pos : 0 < vBar i * (γ i)⁻¹ * W i j := mul_pos (mul_pos (hv i) (inv_pos.mpr (hγ i)))
        hWij
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp h_term_zero (vBar i * (γ i)⁻¹ * W i j * η * (ε /
        2)) (mul_pos (mul_pos hw_pos hη_pos) (half_pos hε))
      obtain ⟨t₀, ht₀_ge, ht₀_dist⟩ := hfreq (max T₁ 0)
      have ht₀_0 : 0 ≤ t₀ := (le_max_right T₁ 0).trans ht₀_ge
      have ht₀_T₁ : T₁ ≤ t₀ := (le_max_left T₁ 0).trans ht₀_ge
      have hyj_t₀ : ε ≤ (p t₀).2.1 j := by
        simpa [Real.dist_eq, abs_of_nonneg ((mem_sirsStateSpace_iff.mp (hpX t₀ ht₀_0)).1 j).2.1]
          using ht₀_dist
      have hyj_stay : ∀ t ∈ Icc t₀ (t₀ + τ), ε / 2 ≤ (p t).2.1 j := fun t ht ↦ by
        have hexp_ge : 1 / 2 ≤ Real.exp (-γ j * (t - t₀)) := by
          have h2 : γ j * (t - t₀) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t -
            t₀ ≤ τ) (hγ j).le).trans_eq (by change γ j * (1 / (2 * γ j)) = 1 / 2; field_simp [(hγ
            j).ne'])
          linarith [Real.add_one_le_exp (-γ j * (t - t₀))]
        have hmul := mul_le_mul hyj_t₀ hexp_ge (by norm_num)
          ((mem_sirsStateSpace_iff.mp (hpX t₀ ht₀_0)).1 j).2.1
        linarith [exp_neg_mul_le_y_of_isSIRSSolution_le hW.nonneg
          (fun k ↦ (hγ k).le) (fun k ↦ (hδ k).le) hp0 hp ht₀_0 ht.1 j]
      have hyz_lt : ∀ t ∈ Icc t₀ (t₀ + τ), (p t).2.1 i + (p t).2.2 i < η := fun t ht ↦ by
        have ht0 : 0 ≤ t := ht₀_0.trans ht.1; have hprod := hT₁ t (ht₀_T₁.trans ht.1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (dfeQuadraticDissipation_term_nonneg hW.nonneg hγ
          hv (hpX t ht0) i j)] at hprod
        have hyj_t : ε / 2 ≤ (p t).2.1 j := hyj_stay t ht; by_contra! hge
        have h1 : vBar i * (γ i)⁻¹ * W i j * η ≤
            vBar i * (γ i)⁻¹ * ((p t).2.1 i + (p t).2.2 i) * W i j := by nlinarith
        linarith [mul_le_mul h1 hyj_t (half_pos hε).le ((mul_nonneg hw_pos.le hη_pos.le).trans h1)]
      have h_grow : ∀ s ∈ Ico t₀ (t₀ + τ), c ≤ (sirsVectorField W γ δ (p s)).2.1 i := fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀_0.trans hs.1
        have hyz_s : (p s).2.1 i + (p s).2.2 i < η := hyz_lt s (Ico_subset_Icc_self hs)
        have hη_half : η ≤ 1 / 2 := le_min_iff.mp le_rfl |>.1
        have hη_γ : η ≤ c / (γ i + 1) := (le_min_iff.mp (le_min_iff.mp le_rfl).2).1
        have hxi_s : 1 / 2 ≤ (p s).1 i := by
          linarith [(mem_sirsStateSpace_iff.mp (hpX s hs0)).2 i]
        have hWy_s : W i j * (ε / 2) ≤ (W *ᵥ (p s).2.1) i := (mul_le_mul_of_nonneg_left (hyj_stay s
          (Ico_subset_Icc_self hs)) (hW.nonneg i j)).trans (Finset.single_le_sum (fun k _ ↦
          mul_nonneg (hW.nonneg i k) ((mem_sirsStateSpace_iff.mp (hpX s hs0)).1 k).2.1)
          (Finset.mem_univ j))
        have hγ1_pos : 0 < γ i + 1 := by linarith [hγ i]
        have hγyi_s : γ i * (p s).2.1 i ≤ c := by
          calc γ i * (p s).2.1 i ≤ (γ i + 1) * η := by
                nlinarith [hγ i, ((mem_sirsStateSpace_iff.mp (hpX s hs0)).1 i).2.1,
                  ((mem_sirsStateSpace_iff.mp (hpX s hs0)).1 i).2.2]
            _ ≤ (γ i + 1) * (c / (γ i + 1)) := mul_le_mul_of_nonneg_left hη_γ hγ1_pos.le
            _ = c := mul_div_cancel₀ c hγ1_pos.ne'
        simp only [sirsVectorField_snd_fst]
        have hprod_ge := mul_le_mul hWy_s hxi_s (by positivity) ((mul_nonneg (hW.nonneg i j)
          (half_pos hε).le).trans hWy_s)
        dsimp [c] at hγyi_s ⊢; linarith
      have h_upper_cont : ContinuousOn (fun r ↦ c * (r - t₀) - (p r).2.1 i) (Icc t₀ (t₀ + τ)) :=
        fun s hs ↦ (continuousOn_const.mul (continuousOn_id.sub continuousOn_const) s hs).sub
          ((hasDerivWithinAt_pi.mp
            (isSIRSSolution_iff.mp hp s (ht₀_0.trans hs.1)).snd.fst i).continuousWithinAt.mono
            (fun r (hr : r ∈ Icc t₀ (t₀ + τ)) ↦ ht₀_0.trans hr.1))
      have h_upper_deriv : ∀ s ∈ Ico t₀ (t₀ + τ), HasDerivWithinAt (fun r ↦ c * (r - t₀) - (p r).2.1
        i) (c - (sirsVectorField W γ δ (p s)).2.1 i) (Ici s) s := fun s hs ↦ by
        have hs0 : 0 ≤ s := ht₀_0.trans hs.1
        have h1 : HasDerivWithinAt (fun r ↦ c * (r - t₀)) c (Ici s) s := by
          simpa using (((hasDerivAt_id s).sub_const t₀).const_mul c).hasDerivWithinAt
        exact h1.sub ((hasDerivWithinAt_pi.mp (isSIRSSolution_iff.mp hp s hs0).snd.fst i).mono
          (Ici_subset_Ici.mpr hs0))
      have h_gr_i := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) h_upper_cont
        h_upper_deriv (fun s hs ↦ by simpa using sub_nonpos.mpr (h_grow s hs))
        ⟨le_add_of_nonneg_right hτ_pos.le, le_rfl⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, sub_self, add_sub_cancel_left] at h_gr_i
      have h_end := hyz_lt (t₀ + τ) ⟨le_add_of_nonneg_right hτ_pos.le, le_rfl⟩
      have hη_cτ : η ≤ c * τ / 2 := (le_min_iff.mp (le_min_iff.mp le_rfl).2).2
      linarith [((mem_sirsStateSpace_iff.mp (hpX t₀ ht₀_0)).1 i).2.1,
        ((mem_sirsStateSpace_iff.mp (hpX (t₀ + τ) (add_nonneg ht₀_0 hτ_pos.le))).1 i).2.2,
        mul_pos hc_pos hτ_pos]
    have hz_zero : ∀ i : V, Tendsto (fun t ↦ (p t).2.2 i) atTop (𝓝 0) := fun i ↦ by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (hy_zero i) ((δ i * ε) / (2 * γ i)) (div_pos
        (mul_pos (hδ i) hε) (mul_pos zero_lt_two (hγ i)))
      let T : ℝ := max T₁ 0; have hT0 : 0 ≤ T := le_max_right T₁ 0
      have h_exp : Tendsto (fun t ↦ Real.exp (-δ i * (t - T))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (hδ i))
        (tendsto_atTop_add_const_right atTop (-T) tendsto_id))
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp h_exp (ε / 2) (half_pos hε)
      refine ⟨max T T₂, fun t ht ↦ ?_⟩
      have ht_T : T ≤ t := (le_max_left T T₂).trans ht; have ht0 : 0 ≤ t := hT0.trans ht_T
      have haff := z_le_affine_exp_of_isSIRSSolution (fun j ↦ (hγ j).le) hδ hp hT0 ht_T i fun s hs ↦
        by
          have hy_s := hT₁ s ((le_max_left T₁ 0).trans hs)
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg ((mem_sirsStateSpace_iff.mp (hpX s (hT0.trans hs))).1 i).2.1] at hy_s
          exact hy_s.le
      have hexp_lt : Real.exp (-δ i * (t - T)) < ε / 2 := by
        have h := hT₂ t ((le_max_right T T₂).trans ht)
        rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h
      have hdiv : (γ i * ((δ i * ε) / (2 * γ i))) / δ i = ε / 2 := by
        field_simp [(hγ i).ne', (hδ i).ne']
      rw [hdiv] at haff
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((mem_sirsStateSpace_iff.mp (hpX t ht0)).1 i).2.2]
      nlinarith [Real.exp_pos (-δ i * (t - T)), (mem_sirsStateSpace_le_one (hpX T hT0) i).2.2]
    exact tendsto_diseaseFreeEquilibrium_of_tendsto_yz_zero hpX hy_zero hz_zero
/-! ### 4. Theorem 3(i) (`\label{theo:stability-END}`(i), Section IV-B): Instability ($R_0 > 1$) -/
/-- When $R_0 > 1$ and $y_i + z_i \le \frac{R_0 - 1}{2 R_0}$ on $\mathcal{X}$,
$\dot{V}(p) \ge \frac{(R_0 - 1) \min_j \gamma_j}{2} V(p)$ (Section IV-B, p. 4). -/
theorem dfeLyapunovDeriv_ge_of_gt_one [Nonempty V] {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {γ vBar : V → ℝ} (hγ : ∀ i, 0 < γ i) (hv : ∀ i, 0 < vBar i) {R₀ : ℝ}
    (hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = R₀ * vBar j) (hR₀ : 1 < R₀) {p : SIRSState V}
    (hp : p ∈ sirsStateSpace V) (h_close : ∀ i, p.2.1 i + p.2.2 i ≤ (R₀ - 1) / (2 * R₀)) :
    ((R₀ - 1) * (Finset.univ.inf' Finset.univ_nonempty γ) / 2) * dfeLyapunov γ vBar p ≤
      dfeLyapunovDeriv W γ vBar p := by
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  have hquad_le : dfeQuadraticDissipation W γ vBar p ≤ ((R₀ - 1) / 2) * ∑ j, vBar j * p.2.1 j := by
    rw [dfeQuadraticDissipation_eq_mulVec]
    calc ∑ i, vBar i * (γ i)⁻¹ * (p.2.1 i + p.2.2 i) * (W *ᵥ p.2.1) i
        ≤ ∑ i, ((R₀ - 1) / (2 * R₀)) * (vBar i * (γ i)⁻¹ * (W *ᵥ p.2.1) i) := Finset.sum_le_sum fun
          i _ ↦ by
            have h1 : 0 ≤ vBar i * (γ i)⁻¹ := mul_nonneg (hv i).le (inv_nonneg.mpr (hγ i).le)
            have h2 : 0 ≤ (W *ᵥ p.2.1) i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j)
              ((mem_sirsStateSpace_iff.mp hp).1 j).2.1
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_close i) h1) h2
            linarith
      _ = ((R₀ - 1) / (2 * R₀)) * (R₀ * ∑ j, vBar j * p.2.1 j) := by
          rw [← Finset.mul_sum, sum_vBar_inv_gamma_mulVec hvBar]
      _ = ((R₀ - 1) / 2) * ∑ j, vBar j * p.2.1 j := by
          have hne : R₀ ≠ 0 := hR₀_pos.ne'; field_simp [hne]
  rw [dfeLyapunovDeriv_eq hγ hvBar hp]
  linarith [mul_le_mul_of_nonneg_left (inf_gamma_mul_dfeLyapunov_le_sum hγ hv hp)
    (show 0 ≤ (R₀ - 1) / 2 by linarith)]
/-- **Theorem 3(i) (`\label{theo:stability-END}`(i), Section IV-B)**:
When $R_0 > 1$, the disease-free equilibrium $(\mathbf{1}, \mathbf{0}, \mathbf{0})$ is unstable and
its region of attraction in $\mathcal{X}$ is $\{p \in \mathcal{X} : y = \mathbf{0}\}$. -/
theorem theo_stability_END_instability_DFE [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W.IsIrreducible) {γ δ : V → ℝ} (hγ : ∀ i, 0 < γ i) (hδ : ∀ i, 0 < δ i)
    (hR₀ : 1 < basicReproductionNumber W γ) :
    let R₀ := basicReproductionNumber W γ
    let ε₀ := (R₀ - 1) / (2 * R₀)
    0 < ε₀ ∧
    (∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p → (p 0).2.1 ≠ 0 →
      ∃ t ≥ (0 : ℝ), ε₀ < dist (p t) (diseaseFreeEquilibrium V)) ∧
    ¬ ODE.IsLyapunovStableOn (sirsVectorField W γ δ) (sirsStateSpace V)
      (diseaseFreeEquilibrium V) ∧
    (∀ p : ℝ → SIRSState V, p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p →
      (Tendsto p atTop (𝓝 (diseaseFreeEquilibrium V)) ↔ (p 0).2.1 = 0)) := by
  intro R₀ ε₀
  have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr hR₀) (mul_pos zero_lt_two (zero_lt_one.trans hR₀))
  obtain ⟨vBar, hv, _, hvBar⟩ := exists_pos_leftPerronVec_scaledInteractionMatrix hW hγ
  let γMin : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγMin_pos : 0 < γMin := by rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hγ i
  let α : ℝ := (R₀ - 1) * γMin / 2
  have hα_pos : 0 < α := div_pos (mul_pos (sub_pos.mpr hR₀) hγMin_pos) zero_lt_two
  let V_max : ℝ := ∑ i : V, vBar i * (γ i)⁻¹
  have hescape_from : ∀ (p : ℝ → SIRSState V), p 0 ∈ sirsStateSpace V → IsSIRSSolution W γ δ p → (p
    0).2.1 ≠ 0 → ∀ T ≥ (0 : ℝ), ∃ t ≥ T, ε₀ < dist (p t) (diseaseFreeEquilibrium V) := by
    intro p hp0 hp hy0 T hT0
    have hpX := mem_sirsStateSpace_of_isSIRSSolution hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ
      i).le) hp0 hp
    by_contra! hstay
    have hyT_ne : (p T).2.1 ≠ 0 := by
      obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hy0
      have hiT_pos : 0 < (p T).2.1 i :=
        (mul_pos (((mem_sirsStateSpace_iff.mp hp0).1 i).2.1.lt_of_ne' hi_ne)
          (Real.exp_pos _)).trans_le
          (exp_neg_mul_le_y_of_isSIRSSolution hW.nonneg (fun j ↦ (hγ j).le) (fun j ↦ (hδ j).le)
            hp0 hp hT0 i)
      exact fun h0 ↦ hiT_pos.ne' (congrFun h0 i)
    have hVT_pos : 0 < dfeLyapunov γ vBar (p T) := dfeLyapunov_pos_of_ne_zero hγ hv (hpX T hT0)
      hyT_ne
    have h_exp_grow : ∀ t ≥ T, dfeLyapunov γ vBar (p T) * (1 + α * (t - T)) ≤ dfeLyapunov γ vBar (p
      t) := fun t ht ↦ by
      have h_cont : ContinuousOn (fun s ↦ -dfeLyapunov γ vBar (p s)) (Ici T) :=
        ((continuous_dfeLyapunov γ vBar).comp_continuousOn fun s (hs : T ≤ s) ↦
          (isSIRSSolution_iff.mp hp s (hT0.trans hs)).continuousWithinAt.mono
            (Ici_subset_Ici.mpr hT0)).neg
      have h_deriv : ∀ s ∈ Ici T, HasDerivWithinAt (fun r ↦ -dfeLyapunov γ vBar (p r))
        (-dfeLyapunovDeriv W γ vBar (p s)) (Ici s) s := fun s hs ↦ ((hasDerivWithinAt_dfeLyapunov
        (isSIRSSolution_iff.mp hp s (hT0.trans hs))).mono (Ici_subset_Ici.mpr (hT0.trans hs))).neg
      have h_le : ∀ s ∈ Ici T, -dfeLyapunovDeriv W γ vBar (p s) ≤ -(-α) * (-dfeLyapunov γ vBar (p
        s)) := fun s hs ↦ by
        have hs0 : 0 ≤ s := hT0.trans hs
        have hclose : ∀ i, (p s).2.1 i + (p s).2.2 i ≤ ε₀ := fun i ↦
          (add_yz_le_dist_diseaseFreeEquilibrium (hpX s hs0) i).trans (hstay s hs)
        have hge : α * dfeLyapunov γ vBar (p s) ≤ dfeLyapunovDeriv W γ vBar (p s) :=
          dfeLyapunovDeriv_ge_of_gt_one hW.nonneg hγ hv hvBar hR₀ (hpX s hs0) hclose
        linarith
      have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul h_cont h_deriv h_le ht
      simp only [neg_neg] at hgr
      have hexp_ge : 1 + α * (t - T) ≤ Real.exp (α * (t - T)) := by
        linarith [Real.add_one_le_exp (α * (t - T))]
      linarith [mul_le_mul_of_nonneg_left hexp_ge hVT_pos.le]
    have hV_upper : ∀ t ≥ (0 : ℝ), dfeLyapunov γ vBar (p t) ≤ V_max := fun t ht ↦ by
      unfold dfeLyapunov V_max; refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa using mul_le_mul_of_nonneg_left (mem_sirsStateSpace_le_one (hpX t ht) i).2.1 (mul_nonneg
        (hv i).le (inv_nonneg.mpr (hγ i).le))
    let Δ : ℝ := (V_max + 1) / (dfeLyapunov γ vBar (p T) * α)
    have hV_max_pos : 0 < V_max := Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (inv_pos.mpr (hγ i)))
      Finset.univ_nonempty
    have hΔ_pos : 0 < Δ := div_pos (by linarith) (mul_pos hVT_pos hα_pos)
    have ht₁_ge_T : T ≤ T + Δ := le_add_of_nonneg_right hΔ_pos.le
    have hcancel : dfeLyapunov γ vBar (p T) * (1 + α * (T + Δ - T)) = dfeLyapunov γ vBar (p T) +
      V_max + 1 := by
      have hne : dfeLyapunov γ vBar (p T) * α ≠ 0 := (mul_pos hVT_pos hα_pos).ne'
      dsimp only [Δ]; rw [add_sub_cancel_left, mul_add, mul_one, ← mul_assoc,
        mul_div_cancel₀ _ hne, ← add_assoc]
    linarith [h_exp_grow (T + Δ) ht₁_ge_T, hV_upper (T + Δ) (hT0.trans ht₁_ge_T)]
  refine ⟨hε₀_pos, fun p hp0 hp hy0 ↦ hescape_from p hp0 hp hy0 0 le_rfl, ?_, ?_⟩
  · intro hstable; rw [ODE.isLyapunovStableOn_iff] at hstable
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hstable ε₀ hε₀_pos; let η : ℝ := min (δ₀ / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) one_half_pos
    have hη_le_one : η ≤ 1 := (le_min_iff.mp le_rfl).2.trans (by norm_num)
    let p₀ : SIRSState V := (fun _ ↦ 1 - η, fun _ ↦ η, fun _ ↦ 0)
    have hp₀_mem : p₀ ∈ sirsStateSpace V :=
      mem_sirsStateSpace_iff.mpr
        ⟨fun _ ↦ ⟨by dsimp [p₀]; linarith, hη_pos.le, le_rfl⟩, fun _ ↦ by dsimp [p₀]; ring⟩
    have hp₀_dist : dist p₀ (diseaseFreeEquilibrium V) < δ₀ :=
      (dist_diseaseFreeEquilibrium_le_of_add_yz_le hp₀_mem hη_pos.le
        (fun _ ↦ by dsimp [p₀]; linarith)).trans_lt
        ((le_min_iff.mp le_rfl).1.trans_lt (half_lt_self hδ₀_pos))
    have hp₀_y_ne : p₀.2.1 ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty V›; exact fun h ↦ hη_pos.ne' (congrFun h i₀)
    obtain ⟨p, hp0_eq, hp_sol, _⟩ := lemma_well_pos hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ
      i).le) hp₀_mem
    have hp_sirs : IsSIRSSolution W γ δ p :=
      isSIRSSolution_iff.mpr fun t ht ↦ (hp_sol t ht).2.hasDerivWithinAt
    have hp_global : ODE.IsGlobalForwardODESol (sirsVectorField W γ δ) (sirsStateSpace V) p₀ p :=
      ODE.isGlobalForwardODESol_iff.mpr
        ⟨hp0_eq, fun t ht ↦ (hp_sol t ht).1, isSIRSSolution_iff.mp hp_sirs⟩
    obtain ⟨t, ht, hgt⟩ := hescape_from p (hp0_eq.symm ▸ hp₀_mem) hp_sirs (hp0_eq.symm ▸ hp₀_y_ne) 0
      le_rfl
    exact hgt.not_ge (hδ₀ p₀ hp₀_mem hp₀_dist p hp_global t ht).le
  · intro p hp0 hp
    have hpX := mem_sirsStateSpace_of_isSIRSSolution hW.nonneg (fun i ↦ (hγ i).le) (fun i ↦ (hδ
      i).le) hp0 hp
    refine ⟨fun hlim ↦ ?_, fun hy0 ↦ ?_⟩
    · by_contra hy_ne; obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim ε₀ hε₀_pos
      obtain ⟨t, ht_ge, ht_gt⟩ := hescape_from p hp0 hp hy_ne (max T 0) (le_max_right T 0)
      exact ht_gt.not_ge (hT t ((le_max_left T 0).trans ht_ge)).le
    · have hyz_sol := y_eq_zero_of_isSIRSSolution hp hy0
      have hz_lim : ∀ i : V, Tendsto (fun t ↦ (p t).2.2 i) atTop (𝓝 0) := fun i ↦ by
        have hexp : Tendsto (fun t ↦ (p 0).2.2 i * Real.exp (-δ i * t)) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr
            (hδ i)) tendsto_id)).const_mul ((p 0).2.2 i)
        exact hexp.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ congrFun (hyz_sol t ht).2.1.symm i⟩)
      have hy_lim : ∀ i : V, Tendsto (fun t ↦ (p t).2.1 i) atTop (𝓝 0) := fun i ↦
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (congrFun (hyz_sol t ht).1
        i).symm⟩)
      exact tendsto_diseaseFreeEquilibrium_of_tendsto_yz_zero hpX hy_lim hz_lim

/-- **Counterexample to the stray `≤ 0` in Equation (12) (`\label{derivative_V}`, Lemma 4,
`CDC26-SIRS-long.tex:546`)**:
On $V = \mathrm{Fin}\, 1$ with irreducible $W = [2]$, $\gamma = \delta = [1]$ ($R_0 = 2 > 1$),
left Perron eigenvector $\bar{v} = [1]$, and state $p = ([3/4], [1/4], [0]) \in \mathcal{X}$, the
identity $\dot{V}(p) = (R_0 - 1)\bar{v}^T y - \bar{v}^T [\gamma]^{-1} [y + z] W y$ holds, yet
$\dot{V}(p) = 1/8 > 0$, showing $\dot{V} \le 0$ requires the hypothesis $R_0 \le 1$ stated in the
following sentence of Lemma 4. -/
theorem eq_derivative_V_le_zero_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := ![![2]]
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let vBar : Fin 1 → ℝ := fun _ ↦ 1
    let p : SIRSState (Fin 1) := (fun _ ↦ 3 / 4, fun _ ↦ 1 / 4, fun _ ↦ 0)
    W.IsIrreducible ∧ p ∈ sirsStateSpace (Fin 1) ∧ basicReproductionNumber W γ = 2 ∧
    (∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = basicReproductionNumber W γ * vBar j) ∧
    dfeLyapunovDeriv W γ vBar p = 1 / 8 ∧ ¬ (dfeLyapunovDeriv W γ vBar p ≤ 0) := by
  intro W γ vBar p
  have hW_nn : ∀ i j : Fin 1, 0 ≤ W i j := fun i j ↦ by
    fin_cases i; fin_cases j; norm_num [W]
  have hW_irr : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hW_nn]
    intro i j; fin_cases i; fin_cases j; exact ⟨1, by decide, by rw [pow_one]; norm_num [W]⟩
  have hp_mem : p ∈ sirsStateSpace (Fin 1) := by
    rw [mem_sirsStateSpace_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i; norm_num [p])
  have hM_eq : scaledInteractionMatrix W γ = W := by
    ext i j; fin_cases i; fin_cases j; simp [scaledInteractionMatrix_apply, γ]
  have hR₀ : basicReproductionNumber W γ = 2 := by
    rw [basicReproductionNumber_def, hM_eq]
    refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hW_irr (by norm_num)
      (u := fun _ : Fin 1 ↦ 1) (fun _ ↦ zero_lt_one) ?_
    ext i; fin_cases i; simp [mulVec, dotProduct, W]
  have hvBar : ∀ j, ∑ i, vBar i * (γ i)⁻¹ * W i j = basicReproductionNumber W γ * vBar j := by
    intro j; fin_cases j; rw [hR₀]; simp [vBar, γ, W]
  have hV' : dfeLyapunovDeriv W γ vBar p = 1 / 8 := by
    rw [dfeLyapunovDeriv_eq (fun _ ↦ zero_lt_one) hvBar hp_mem, hR₀]
    norm_num [dfeQuadraticDissipation, vBar, γ, W, p]
  exact ⟨hW_irr, hp_mem, hR₀, hvBar, hV', by linarith⟩
end
end Papers.arxiv_2604_21065
