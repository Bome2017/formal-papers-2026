module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Shenghao Sun, Xinrong Li,
   Jiyuan Tao, "Heaviside Low-Rank Support Matrix Machine", arXiv:2603.00491 (v1),
   https://arxiv.org/abs/2603.00491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00491.KKT

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Necessary Optimality Condition for HL-SMM (`arXiv:2603.00491v1`)

This module formalizes Theorem 1 (`Necessary optimality condition`, lines 531–577) from
Subsection 3.2 (`\subsection{Optimality Conditions}`) of Xianchao Xiu, Shenghao Sun, Xinrong Li,
and Jiyuan Tao, *Heaviside Low-Rank Support Matrix Machine* (`arXiv:2603.00491v1`), proving that
every local minimizer $(\hat{\mathbf{W}}, \mathbf{z})$ of `\eqref{RSMM3}` satisfying Assumption 1
(`SatisfiesRankCQ`) is a KKT point (`IsKKTPoint`) for every $\beta \ge 0$, together with a
non-degenerate intended-domain witness (`exists_nondegenerate_rsmm3_kkt_and_localMin`).

## Main declarations

- `Papers.«arxiv-2603.00491».isKKTPoint_of_isLocalMinRSMM3`: Theorem 1 (necessary optimality
  condition under Assumption 1 for all $\beta \ge 0$, handling $\beta = 0$, strict rank deficiency
  $\mathrm{rank}(\hat{\mathbf{W}}) < r$, and boundary rank $\mathrm{rank}(\hat{\mathbf{W}}) = r$).
- `Papers.«arxiv-2603.00491».exists_nondegenerate_rsmm3_kkt_and_localMin`: non-degenerate witness
  with $p = 3, q = 2, r = 1, m = 1, \beta = 1$ and $\hat{\mathbf{W}} \ne \mathbf{0}$ satisfying
  `SatisfiesRankCQ`, `IsKKTPoint`, and `IsLocalMinRSMM3` simultaneously.
- `Papers.«arxiv-2603.00491».exists_nondegenerate_augmented_rsmm3_kkt_and_localMin`: full
  bias-absorption witness with `augmentSample`, `augmentWeight`, $y_1 = 1 \in \{-1, 1\}$,
  $1 \le r = 1 < \min(2, 2)$, $\mathbf{W} \ne \mathbf{0}$, and $b \ne 0$.

## Source correspondence

- `\subsection{Optimality Conditions}`, Theorem 1 (`manuscript.tex`,
  lines 531–577): necessary KKT optimality condition under Assumption `\label{ass1}`.
-/

@[expose] public section

namespace Papers.arxiv_2603_00491

open Filter Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Matrix Bilinear Identities, Feasible Curves, and Farkas Multipliers -/

section FeasibleCurvesAndFarkas

private lemma frobeniusBilin_mul_orthogonal_eq {p q : ℕ}
    (B : Matrix (Fin p) (Fin q) ℝ) (U : Matrix (Fin p) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin q) (Fin q) ℝ) :
    Matrix.frobeniusBilin (Fin p) (Fin q) B (U * M * Vᵀ) =
      ∑ a : Fin p, ∑ b : Fin q, (Uᵀ * B * V) a b * M a b := by
  rw [Matrix.frobeniusBilin_apply]
  have hentry (x : Fin p) (y : Fin q) :
      B x y * (U * M * Vᵀ) x y = ∑ a : Fin p, ∑ b : Fin q, U x a * B x y * V y b * M a b := by
    calc B x y * (U * M * Vᵀ) x y
        = B x y * ∑ b : Fin q, (U * M) x b * Vᵀ b y := by rw [Matrix.mul_apply]
      _ = ∑ b : Fin q, B x y * ((∑ a : Fin p, U x a * M a b) * V y b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ b : Fin q, ∑ a : Fin p, U x a * B x y * V y b * M a b := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : Fin p, ∑ b : Fin q, U x a * B x y * V y b * M a b := Finset.sum_comm
  simp_rw [hentry]
  calc ∑ x : Fin p, ∑ y : Fin q, ∑ a : Fin p, ∑ b : Fin q, U x a * B x y * V y b * M a b
      = ∑ a : Fin p, ∑ x : Fin p, ∑ y : Fin q, ∑ b : Fin q, U x a * B x y * V y b * M a b := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
            (t := (Finset.univ : Finset (Fin p)))]
          exact Finset.sum_comm
    _ = ∑ a : Fin p, ∑ b : Fin q, ∑ x : Fin p, ∑ y : Fin q, U x a * B x y * V y b * M a b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hinner (x : Fin p) : (∑ y : Fin q, ∑ b : Fin q, U x a * B x y * V y b * M a b) =
              ∑ b : Fin q, ∑ y : Fin q, U x a * B x y * V y b * M a b := Finset.sum_comm
          simp_rw [hinner]; exact Finset.sum_comm
    _ = ∑ a : Fin p, ∑ b : Fin q, (Uᵀ * B * V) a b * M a b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          calc ∑ x : Fin p, ∑ y : Fin q, U x a * B x y * V y b * M a b
              = (∑ x : Fin p, ∑ y : Fin q, U x a * B x y * V y b) * M a b := by
                  simp_rw [← Finset.sum_mul]
            _ = (∑ y : Fin q, (∑ x : Fin p, Uᵀ a x * B x y) * V y b) * M a b := by
                  congr 1; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.transpose_apply]
            _ = (Uᵀ * B * V) a b * M a b := by simp only [Matrix.mul_apply]

private lemma frobeniusBilin_matrixMeasurementAdjoint {p q m : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin q) ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (X : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.frobeniusBilin (Fin p) (Fin q) (matrixMeasurementAdjoint A lam) X =
      ∑ j : Fin m, lam j * Matrix.frobeniusBilin (Fin p) (Fin q) (A j) X := by
  calc Matrix.frobeniusBilin (Fin p) (Fin q) (matrixMeasurementAdjoint A lam) X
      = ∑ a : Fin p, ∑ b : Fin q, ∑ j : Fin m, lam j * (A j a b * X a b) := by
          rw [matrixMeasurementAdjoint_def, Matrix.frobeniusBilin_apply]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.sum_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.smul_apply, smul_eq_mul]; ring
    _ = ∑ j : Fin m, ∑ a : Fin p, ∑ b : Fin q, lam j * (A j a b * X a b) := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
            (t := (Finset.univ : Finset (Fin m)))]
          exact Finset.sum_comm
    _ = ∑ j : Fin m, lam j * Matrix.frobeniusBilin (Fin p) (Fin q) (A j) X := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.frobeniusBilin_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]

private lemma sum_mul_single {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (a₀ : Fin p) (b₀ : Fin q) (c : ℝ) :
    ∑ a : Fin p, ∑ b : Fin q, M a b * Matrix.single a₀ b₀ c a b = M a₀ b₀ * c := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [Matrix.single, Ne.symm ha]) (fun h ↦ absurd (Finset.mem_univ a₀) h),
      Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [Matrix.single, Ne.symm hb])
        (fun h ↦ absurd (Finset.mem_univ b₀) h)]
  simp [Matrix.single]

private lemma frobeniusBilin_self_nonneg_of_feasible_curve {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ}
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hmin : IsLocalMinRSMM3 A r β (W, z))
    {γ : ℝ → Matrix (Fin p) (Fin q) ℝ} {H : Matrix (Fin p) (Fin q) ℝ}
    (hγ0 : γ 0 = W) (hγ_cont : ContinuousAt γ 0)
    (hγ_rk : ∀ᶠ t in 𝓝[>] (0 : ℝ), (γ t).rank ≤ r)
    (hγ_active : ∀ i : {i : Fin m // z i = 0}, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (γ t - W) ≤ 0)
    (hγ_deriv : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - W)) (𝓝[>] 0) (𝓝 H)) :
    0 ≤ Matrix.frobeniusBilin (Fin p) (Fin q) W H := by
  let zγ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ allOnesVec m + matrixMeasurementOp A (γ t)
  have hzγ0 : zγ 0 = z := by dsimp [zγ]; rw [hγ0]; exact mem_hlSmmAffineSet_iff.mp hmin.1.1
  have hzγ_cont : ContinuousAt zγ 0 := continuousAt_const.add
    ((LinearMap.continuous_of_finiteDimensional (matrixMeasurementOp A)).continuousAt.comp hγ_cont)
  have hzγ_sub (t : ℝ) (i : Fin m) :
      zγ t i - z i = Matrix.frobeniusBilin (Fin p) (Fin q) (A i) (γ t - W) := by
    rw [← hzγ0]; dsimp only [zγ]; rw [PiLp.add_apply, PiLp.add_apply,
      matrixMeasurementOp_apply, matrixMeasurementOp_apply, hγ0, map_sub]; ring
  have hcoord_cont (i : Fin m) : ContinuousAt (fun t ↦ zγ t i) 0 := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hzγ_cont ε hε
    exact ⟨δ, hδ, fun {t} ht ↦ ((EuclideanSpace.abs_apply_le_pi_norm (zγ t - zγ 0) i).trans
      (EuclideanSpace.pi_norm_le_norm _)).trans_lt (hball ht)⟩
  have hloss_i (i : Fin m) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), heavisideStep (zγ t i) = heavisideStep (z i) := by
    rcases lt_trichotomy (z i) 0 with hneg | hzero | hpos
    · filter_upwards [nhdsWithin_le_nhds ((hcoord_cont i).eventually
        (Iio_mem_nhds (by simpa [hzγ0] using hneg)))] with t ht
      rw [heavisideStep_of_nonpos ht.le, heavisideStep_of_nonpos hneg.le]
    · filter_upwards [hγ_active ⟨i, hzero⟩] with t ht
      rw [heavisideStep_of_nonpos (by linarith [hzγ_sub t i]), heavisideStep_of_nonpos hzero.le]
    · filter_upwards [nhdsWithin_le_nhds ((hcoord_cont i).eventually
        (Ioi_mem_nhds (by simpa [hzγ0] using hpos)))] with t ht
      rw [heavisideStep_of_pos ht, heavisideStep_of_pos hpos]
  have hloss_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), heavisideLoss (zγ t) = heavisideLoss z := by
    filter_upwards [Filter.eventually_all.mpr hloss_i] with t ht
    simp only [heavisideLoss_def]; exact Finset.sum_congr rfl fun i _ ↦ ht i
  have hcont_pair : Tendsto (fun t ↦ (γ t, zγ t)) (𝓝[>] (0 : ℝ)) (𝓝 (W, z)) := by
    simpa [hγ0, hzγ0] using (hγ_cont.prodMk hzγ_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hslope_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ 2 * Matrix.frobeniusBilin (Fin p) (Fin q) W (t⁻¹ • (γ t - W)) +
        t * Matrix.matrixFrobNorm (t⁻¹ • (γ t - W)) ^ 2 := by
    filter_upwards [hcont_pair.eventually (eventually_nhdsWithin_iff.mp hmin.2),
      hγ_rk, hloss_eq, (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ))]
      with t hmin_t hrk hloss ht0
    have hobj := hmin_t ⟨rfl, hrk⟩; rw [hlSmmObj_def, hlSmmObj_def, hloss] at hobj
    have hexpand : 2 * Matrix.frobeniusBilin (Fin p) (Fin q) W (t⁻¹ • (γ t - W)) +
        t * Matrix.matrixFrobNorm (t⁻¹ • (γ t - W)) ^ 2 =
        t⁻¹ * (Matrix.matrixFrobNorm (γ t) ^ 2 - Matrix.matrixFrobNorm W ^ 2) := by
      rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq,
        Matrix.frobeniusBilin_apply]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have ht_ne : t ≠ 0 := ne_of_gt ht0; field_simp [ht_ne]; ring
    rw [hexpand]; exact mul_nonneg (inv_nonneg.mpr ht0.le) (by linarith)
  have hquad_lim : Tendsto (fun t : ℝ ↦ t * Matrix.matrixFrobNorm (t⁻¹ • (γ t - W)) ^ 2)
      (𝓝[>] 0) (𝓝 (0 * Matrix.matrixFrobNorm H ^ 2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul
      (((Matrix.continuous_matrixFrobNorm.tendsto H).comp hγ_deriv).pow 2)
  have hlim_tot := ((((LinearMap.continuous_of_finiteDimensional
    (Matrix.frobeniusBilin (Fin p) (Fin q) W)).tendsto H).comp hγ_deriv).const_mul 2).add
    (by simpa using hquad_lim)
  rw [add_zero] at hlim_tot; linarith [ge_of_tendsto hlim_tot hslope_nonneg]

private lemma frobeniusBilin_self_nonneg_of_ray {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ}
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hmin : IsLocalMinRSMM3 A r β (W, z)) {H : Matrix (Fin p) (Fin q) ℝ}
    (hrk : ∀ t : ℝ, (W + t • H).rank ≤ r)
    (hact : ∀ i : {i : Fin m // z i = 0}, Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) H ≤ 0) :
    0 ≤ Matrix.frobeniusBilin (Fin p) (Fin q) W H :=
  frobeniusBilin_self_nonneg_of_feasible_curve hmin (by simp)
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    (Eventually.of_forall hrk)
    (fun i ↦ by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
      change Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (W + t • H - W) ≤ 0
      rw [add_sub_cancel_left, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (hact i))
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
      change H = t⁻¹ • (W + t • H - W)
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]))

private lemma exists_kkt_multiplier_of_embed {p q m : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 < β)
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    {ι : Type*} [Finite ι] (embed : (ι → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (hcone : ∀ ξ : ι → ℝ,
      (∀ i : {i : Fin m // z i = 0}, Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embed ξ) ≤ 0) →
      0 ≤ Matrix.frobeniusBilin (Fin p) (Fin q) W (embed ξ)) :
    ∃ lam : EuclideanSpace ℝ (Fin m),
      (∀ ξ : ι → ℝ, Matrix.frobeniusBilin (Fin p) (Fin q) (gradWLagrangian A W lam) (embed ξ) = 0) ∧
      (∃ d ∈ heavisideLossSubdiff z, lam = β • d) := by
  have := Fintype.ofFinite ι
  let I₀ := {i : Fin m // z i = 0}
  let mkDual (B : Matrix (Fin p) (Fin q) ℝ) (s : ℝ) : StrongDual ℝ (ι → ℝ) :=
    let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun ξ ↦ s * Matrix.frobeniusBilin (Fin p) (Fin q) B (embed ξ)
        map_add' := fun _ _ ↦ by simp [map_add, mul_add]
        map_smul' := fun _ _ ↦ by simp [map_smul, mul_left_comm] }
    ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
  obtain ⟨c, hc_nonneg, hc_sum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg
    (fun i : I₀ ↦ mkDual (A i.1) (-1)) (mkDual W 1) fun ξ hξ ↦ by
      have h0 := hcone ξ fun i ↦ by
        have hi := hξ i
        simp only [mkDual, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          neg_one_mul, Left.nonneg_neg_iff] at hi; exact hi
      simp only [mkDual, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact h0
  let lam : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j : Fin m ↦ if hj : z j = 0 then c ⟨j, hj⟩ else 0)
  refine ⟨lam, fun ξ ↦ ?_, β⁻¹ • lam, fun i ↦ ?_, ?_⟩
  · have hval := congrArg (fun φ : StrongDual ℝ (ι → ℝ) ↦ φ ξ) hc_sum
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mkDual, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      neg_one_mul, one_mul] at hval
    have hadj : Matrix.frobeniusBilin (Fin p) (Fin q) (matrixMeasurementAdjoint A lam) (embed ξ) =
        ∑ i : I₀, c i * Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embed ξ) := by
      rw [frobeniusBilin_matrixMeasurementAdjoint]
      calc ∑ j : Fin m, lam j * Matrix.frobeniusBilin (Fin p) (Fin q) (A j) (embed ξ)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ z j = 0),
              lam j * Matrix.frobeniusBilin (Fin p) (Fin q) (A j) (embed ξ) :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
              have hne : z j ≠ 0 := fun hz ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
              simp [lam, hne]).symm
        _ = ∑ i : I₀, c i * Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embed ξ) :=
            (Finset.sum_bij (fun (i : I₀) _ ↦ i.1)
              (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ by simp [lam, i.2])).symm
    rw [gradWLagrangian_def, map_add, LinearMap.add_apply, hadj, ← hval, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ ↦ by ring
  · refine ⟨fun hne ↦ by simp [lam, hne], fun hz ↦ ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul, lam, dite_eq_left hz]
    exact mul_nonneg (inv_nonneg.mpr hβ.le) (hc_nonneg ⟨i, hz⟩)
  · rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]

end FeasibleCurvesAndFarkas

/-! ### 2. Case $\beta = 0$ and Strict-Rank-Deficient Case ($\mathrm{rank}(\hat{\mathbf{W}}) < r$)
-/

section BetaZeroAndRankLt

private lemma isKKTPoint_of_beta_zero {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD W) (hmin : IsLocalMinRSMM3 A r 0 (W, z)) : IsKKTPoint A r 0 W z := by
  have hW0 : W = 0 := by
    by_contra hne
    have hpos : 0 < Matrix.matrixFrobNorm W ^ 2 := sq_pos_of_pos (lt_of_le_of_ne
      (Matrix.matrixFrobNorm_nonneg W) (Ne.symm (mt Matrix.matrixFrobNorm_eq_zero_iff.mp hne)))
    let Wc : ℝ → Matrix (Fin p) (Fin q) ℝ := fun t ↦ (1 - t) • W
    let zc : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ allOnesVec m + matrixMeasurementOp A (Wc t)
    have hcont : ContinuousAt (fun t : ℝ ↦ (Wc t, zc t)) 0 :=
      (((continuous_const.sub continuous_id).smul continuous_const).continuousAt).prodMk
        (continuousAt_const.add ((LinearMap.continuous_of_finiteDimensional
          (matrixMeasurementOp A)).continuousAt.comp
          ((continuous_const.sub continuous_id).smul continuous_const).continuousAt))
    have h0 : (Wc 0, zc 0) = (W, z) := by
      dsimp [Wc, zc]; rw [sub_zero, one_smul]
      exact Prod.ext rfl (mem_hlSmmAffineSet_iff.mp hmin.1.1)
    have hev_min := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (by rw [h0]; exact eventually_nhdsWithin_iff.mp hmin.2)
    obtain ⟨t, ht_min, ht0, ht_half⟩ := (Filter.Eventually.and hev_min
      (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ))
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
    have hrk_t : (Wc t).rank ≤ r := by
      have heq : Wc t = ((1 - t) • (1 : Matrix (Fin p) (Fin p) ℝ)) * W := by
        dsimp [Wc]; rw [Matrix.smul_mul, Matrix.one_mul]
      rw [heq]; exact (Matrix.rank_mul_le_right _ W).trans (mem_rankConstraintSet_iff.mp hmin.1.2)
    have hobj_t := ht_min ⟨rfl, hrk_t⟩
    have ht_norm : Matrix.matrixFrobNorm (Wc t) = (1 - t) * Matrix.matrixFrobNorm W := by
      dsimp [Wc]; rw [Matrix.matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    dsimp only at hobj_t; rw [hlSmmObj_def, hlSmmObj_def, ht_norm] at hobj_t
    have hdiff_pos : 0 < t * (2 - t) * Matrix.matrixFrobNorm W ^ 2 :=
      mul_pos (mul_pos ht0 (by linarith)) hpos
    nlinarith
  refine ⟨hmin.1, D, 0, hD, ?_, 0, fun i ↦ ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩, by simp⟩
  rw [gradWLagrangian_def, map_zero, add_zero, hW0, neg_zero]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [rankRegularNormalCone_of_rank_eq D (by simp)]; exact ⟨0, by simp [svdNormalConeBlock_def]⟩
  · rw [rankRegularNormalCone_of_rank_lt D (by simpa using hrpos)]; exact mem_singleton 0

private abbrev LtIdx (p q s : ℕ) := Fin p × {j : Fin q // j.1 < s}

private def liftLtLinear {p q : ℕ} (D : Matrix.FullSVD p q) (s : ℕ) :
    (LtIdx p q s → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun K :=
    D.U * (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then K (a, ⟨b, hb⟩) else 0) * D.Vᵀ
  map_add' K₁ K₂ := by
    have hm :
        (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then (K₁ + K₂) (a, ⟨b, hb⟩) else 0) =
        (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then K₁ (a, ⟨b, hb⟩) else 0) +
          (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then K₂ (a, ⟨b, hb⟩) else 0) := by
      ext a b; rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hb : b.1 < s <;> simp [hb]
    rw [hm, Matrix.mul_add, Matrix.add_mul]
  map_smul' c K := by
    have hm :
        (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then (c • K) (a, ⟨b, hb⟩) else 0) =
        c • (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then K (a, ⟨b, hb⟩) else 0) := by
      ext a b; rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hb : b.1 < s <;> simp [hb]
    rw [hm, Matrix.mul_smul, Matrix.smul_mul]; rfl

private lemma rank_add_liftLtLinear_le {p q s : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank = s)
    (K : LtIdx p q s → ℝ) (t : ℝ) :
    (W + t • liftLtLinear D s K).rank ≤ s := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨-, -, hnonneg, -, hWeval⟩
  let M : Matrix (Fin p) (Fin q) ℝ := D.sigmaMatrix +
    t • (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then K (a, ⟨b, hb⟩) else 0)
  have hM_zero : ∀ (a : Fin p) (b : Fin q), s ≤ b.1 → M a b = 0 := by
    intro a b hb; dsimp only [M]; rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      dite_eq_right (not_lt.mpr hb), smul_eq_mul, mul_zero, add_zero,
      Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hab : a.1 = b.1
    · rw [dite_eq_left hab]; have hs_le_a : W.rank ≤ a.1 := by omega
      have hpos_iff := hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
        ⟨a.1, Nat.lt_min.mpr ⟨a.2, hab ▸ b.2⟩⟩
      exact le_antisymm (not_lt.mp fun hp ↦ absurd hs_le_a (not_le.mpr (hpos_iff.mp hp)))
        (hnonneg _)
    · rw [dite_eq_right hab]
  let L : Matrix (Fin p) (Fin (min q s)) ℝ := Matrix.of fun a k ↦ M a ⟨k.1, (Nat.lt_min.mp k.2).1⟩
  let R : Matrix (Fin (min q s)) (Fin q) ℝ := Matrix.of fun k b ↦ if k.1 = b.1 then 1 else 0
  have hLR : M = L * R := by
    ext a b; rw [Matrix.mul_apply]; by_cases hb : b.1 < s
    · rw [Fintype.sum_eq_single (⟨b.1, Nat.lt_min.mpr ⟨b.2, hb⟩⟩ : Fin (min q s))]
      · simp [L, R]
      · intro k hk; have hne : k.1 ≠ b.1 := fun h ↦ hk (Fin.ext h); simp [R, hne]
    · rw [hM_zero a b (not_lt.mp hb)]; refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hne : k.1 ≠ b.1 := fun h ↦ hb (h ▸ (Nat.lt_min.mp k.2).2); simp [R, hne]
  have hdecomp : W + t • liftLtLinear D s K = D.U * M * D.Vᵀ := by
    rw [hWeval, Matrix.FullSVD.eval_def]
    dsimp only [M, liftLtLinear, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hdecomp, hLR]
  refine (Matrix.rank_mul_le_left _ D.Vᵀ).trans ((Matrix.rank_mul_le_right D.U _).trans ?_)
  exact ((Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width (A := L)).trans_eq (Fintype.card_fin _))).trans (min_le_right q s)

private lemma rank_add_liftLt_single_le {p q s : ℕ} {D : Matrix.FullSVD p q}
    {W : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W) (hW : W.rank = s)
    (K : LtIdx p q s → ℝ) (t c : ℝ) (a₀ : Fin p) (b₀ : Fin q) :
    (W + t • liftLtLinear D s K + c • (D.U * Matrix.single a₀ b₀ (1 : ℝ) * D.Vᵀ)).rank ≤
      s + 1 := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨-, -, hnonneg, -, hWeval⟩
  let M : Matrix (Fin p) (Fin q) ℝ := D.sigmaMatrix +
    t • (Matrix.of fun a (b : Fin q) ↦ if hb : b.1 < s then K (a, ⟨b, hb⟩) else 0)
  have hM_zero : ∀ (a : Fin p) (b : Fin q), s ≤ b.1 → M a b = 0 := by
    intro a b hb; dsimp only [M]; rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      dite_eq_right (not_lt.mpr hb), smul_eq_mul, mul_zero, add_zero,
      Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hab : a.1 = b.1
    · rw [dite_eq_left hab]; have hs_le_a : W.rank ≤ a.1 := by omega
      have hpos_iff := hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
        ⟨a.1, Nat.lt_min.mpr ⟨a.2, hab ▸ b.2⟩⟩
      exact le_antisymm (not_lt.mp fun hp ↦ absurd hs_le_a (not_le.mpr (hpos_iff.mp hp)))
        (hnonneg _)
    · rw [dite_eq_right hab]
  let L : Matrix (Fin p) (Fin (min q s) ⊕ Fin 1) ℝ := Matrix.of fun a idx ↦ match idx with
    | Sum.inl k => M a ⟨k.1, (Nat.lt_min.mp k.2).1⟩
    | Sum.inr _ => if a₀ = a then c else 0
  let R : Matrix (Fin (min q s) ⊕ Fin 1) (Fin q) ℝ := Matrix.of fun idx b ↦ match idx with
    | Sum.inl k => if k.1 = b.1 then 1 else 0
    | Sum.inr _ => if b₀ = b then 1 else 0
  have hLR : M + Matrix.single a₀ b₀ c = L * R := by
    ext a b; rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    have hsing : Matrix.single a₀ b₀ c a b =
        (if a₀ = a then c else 0) * (if b₀ = b then 1 else 0) := by
      by_cases ha : a₀ = a <;> by_cases hb : b₀ = b <;> simp [Matrix.single, ha, hb]
    rw [hsing]; congr 1; by_cases hb : b.1 < s
    · rw [Fintype.sum_eq_single (⟨b.1, Nat.lt_min.mpr ⟨b.2, hb⟩⟩ : Fin (min q s))]
      · simp [L, R]
      · intro k hk; have hne : k.1 ≠ b.1 := fun h ↦ hk (Fin.ext h); simp [R, hne]
    · rw [hM_zero a b (not_lt.mp hb)]; refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hne : k.1 ≠ b.1 := fun h ↦ hb (h ▸ (Nat.lt_min.mp k.2).2); simp [R, hne]
  have hdecomp : W + t • liftLtLinear D s K + c • (D.U * Matrix.single a₀ b₀ (1 : ℝ) * D.Vᵀ) =
      D.U * (M + Matrix.single a₀ b₀ c) * D.Vᵀ := by
    rw [hWeval, Matrix.FullSVD.eval_def]
    dsimp only [M, liftLtLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have hsing : c • (D.U * Matrix.single a₀ b₀ (1 : ℝ) * D.Vᵀ) =
        D.U * Matrix.single a₀ b₀ c * D.Vᵀ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext a b; simp [Matrix.single]
    rw [hsing]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, add_assoc]
  rw [hdecomp, hLR]
  refine (Matrix.rank_mul_le_left _ D.Vᵀ).trans ((Matrix.rank_mul_le_right D.U _).trans
    ((Matrix.rank_mul_le_left L R).trans ((Matrix.rank_le_card_width (A := L)).trans ?_)))
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

private lemma eq_zero_of_orthogonal_single_eq_zero {p q : ℕ} {D : Matrix.FullSVD p q}
    {W B : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD W)
    (h : ∀ (a : Fin p) (b : Fin q),
      Matrix.frobeniusBilin (Fin p) (Fin q) B
        (D.U * Matrix.single a b (1 : ℝ) * D.Vᵀ) = 0) : B = 0 := by
  have hconj : D.Uᵀ * B * D.V = 0 := by
    ext a b; rw [Matrix.zero_apply]; have hab := h a b
    rw [frobeniusBilin_mul_orthogonal_eq, sum_mul_single, mul_one] at hab; exact hab
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨hU, hV, -, -, -⟩
  calc B = (D.U * D.Uᵀ) * B * (D.V * D.Vᵀ) := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hU,
            (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
    _ = D.U * (D.Uᵀ * B * D.V) * D.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hconj, Matrix.mul_zero, Matrix.zero_mul]

private lemma isKKTPoint_of_rank_lt {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 < β)
    {D : Matrix.FullSVD p q} {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD W) (hlt : W.rank < r)
    (hlind : LinearIndependent ℝ (fun i : Fin m ↦ reducedTestMatrix D W.rank A i))
    (hmin : IsLocalMinRSMM3 A r β (W, z)) : IsKKTPoint A r β W z := by
  let s := W.rank
  obtain ⟨lam, horth_lt, hlam⟩ := exists_kkt_multiplier_of_embed hβ (liftLtLinear D s)
    (fun (K : LtIdx p q s → ℝ)
      (hK : ∀ i : {i : Fin m // z i = 0},
        Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (liftLtLinear D s K) ≤ 0) ↦
      frobeniusBilin_self_nonneg_of_ray hmin
        (fun t ↦ (rank_add_liftLtLinear_le hD rfl K t).trans hlt.le) hK)
  have hgrad0 : gradWLagrangian A W lam = 0 := by
    refine eq_zero_of_orthogonal_single_eq_zero hD fun a₀ b₀ ↦ ?_
    let e₀ : Matrix (Fin p) (Fin q) ℝ := D.U * Matrix.single a₀ b₀ (1 : ℝ) * D.Vᵀ
    let embedExt : (LtIdx p q s ⊕ Unit → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ :=
      { toFun := fun pK ↦ liftLtLinear D s (fun idx ↦ pK (Sum.inl idx)) + pK (Sum.inr ()) • e₀
        map_add' := fun x y ↦ by
          rw [show (fun idx ↦ (x + y) (Sum.inl idx)) =
            (fun idx ↦ x (Sum.inl idx)) + (fun idx ↦ y (Sum.inl idx)) from rfl,
            map_add, Pi.add_apply, add_smul]; abel
        map_smul' := fun c x ↦ by
          rw [show (fun idx ↦ (c • x) (Sum.inl idx)) =
            c • (fun idx ↦ x (Sum.inl idx)) from rfl,
            map_smul, Pi.smul_apply, smul_add]
          simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    obtain ⟨lam', horth'_both, -⟩ := exists_kkt_multiplier_of_embed hβ embedExt
      (fun (pK : LtIdx p q s ⊕ Unit → ℝ)
        (hpK : ∀ i : {i : Fin m // z i = 0},
          Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embedExt pK) ≤ 0) ↦
        frobeniusBilin_self_nonneg_of_ray hmin (fun t ↦ by
          have hsplit : W + t • embedExt pK =
              W + t • liftLtLinear D s (fun idx ↦ pK (Sum.inl idx)) +
                (t * pK (Sum.inr ())) • e₀ := by
            dsimp only [embedExt, LinearMap.coe_mk, AddHom.coe_mk]
            rw [smul_add, mul_smul, add_assoc]
          rw [hsplit]; exact (rank_add_liftLt_single_le hD rfl _ t _ a₀ b₀).trans (by omega)) hpK)
    have hlam_eq : lam' = lam := by
      have hlin_comb : ∑ i : Fin m, (lam' i - lam i) • reducedTestMatrix D s A i = 0 := by
        ext a b; rw [Matrix.sum_apply, Matrix.zero_apply]
        let K_ab : LtIdx p q s → ℝ := Pi.single (a, b) (1 : ℝ)
        have hlift_ab : liftLtLinear D s K_ab = D.U * Matrix.single a b.1 (1 : ℝ) * D.Vᵀ := by
          have hm : (Matrix.of fun x (y : Fin q) ↦
              if hy : y.1 < s then K_ab (x, ⟨y, hy⟩) else 0) = Matrix.single a b.1 (1 : ℝ) := by
            ext x y; rw [Matrix.of_apply]; simp only [K_ab, Matrix.single, Pi.single_apply]
            by_cases hy : y.1 < s <;> simp_all [Fin.ext_iff, Subtype.ext_iff, eq_comm]; omega
          dsimp only [liftLtLinear, LinearMap.coe_mk, AddHom.coe_mk]; rw [hm]
        have h1 : Matrix.frobeniusBilin (Fin p) (Fin q) (gradWLagrangian A W lam')
            (liftLtLinear D s K_ab) = 0 := by
          simpa [embedExt] using horth'_both (Sum.elim K_ab 0)
        have h2 := horth_lt K_ab
        have hsub : Matrix.frobeniusBilin (Fin p) (Fin q)
            (matrixMeasurementAdjoint A (lam' - lam)) (liftLtLinear D s K_ab) = 0 := by
          have : matrixMeasurementAdjoint A (lam' - lam) =
              gradWLagrangian A W lam' - gradWLagrangian A W lam := by
            rw [gradWLagrangian_def, gradWLagrangian_def, map_sub]; abel
          rw [this, map_sub, LinearMap.sub_apply, h1, h2, sub_zero]
        rw [frobeniusBilin_matrixMeasurementAdjoint, hlift_ab] at hsub
        simp_rw [frobeniusBilin_mul_orthogonal_eq, sum_mul_single, mul_one] at hsub
        simpa [Matrix.smul_apply, smul_eq_mul, reducedTestMatrix_apply] using hsub
      ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlind _ hlin_comb j)
    rw [← hlam_eq]
    have h01 := horth'_both (Sum.elim 0 fun _ ↦ 1)
    dsimp only [embedExt, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr] at h01
    rwa [map_zero, zero_add, one_smul] at h01
  refine ⟨hmin.1, D, lam, hD, ?_, hlam⟩
  rw [rankRegularNormalCone_of_rank_lt D hlt, hgrad0, neg_zero]; exact mem_singleton 0

end BetaZeroAndRankLt

/-! ### 3. Boundary Case ($\mathrm{rank}(\hat{\mathbf{W}}) = r$) and Main Theorem 1 -/

section BoundaryAndMain

private abbrev TanIdx (p q r : ℕ) :=
  (Fin r × Fin r) ⊕ ({i : Fin p // r ≤ i.1} × Fin r) ⊕ (Fin r × {j : Fin q // r ≤ j.1})

private def tanBlock {p q r : ℕ} (ξ : TanIdx p q r → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun (a : Fin p) (b : Fin q) ↦
    if ha : a.1 < r then
      if hb : b.1 < r then ξ (Sum.inl (⟨a.1, ha⟩, ⟨b.1, hb⟩))
      else ξ (Sum.inr (Sum.inr (⟨a.1, ha⟩, ⟨b, Nat.not_lt.mp hb⟩)))
    else
      if hb : b.1 < r then ξ (Sum.inr (Sum.inl (⟨a, Nat.not_lt.mp ha⟩, ⟨b.1, hb⟩))) else 0

private def embedTanLinear {p q r : ℕ} (D : Matrix.FullSVD p q) :
    (TanIdx p q r → ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ where
  toFun ξ := D.U * tanBlock ξ * D.Vᵀ
  map_add' ξ₁ ξ₂ := by
    have hm : tanBlock (ξ₁ + ξ₂) = tanBlock ξ₁ + tanBlock ξ₂ := by
      ext a b; rw [Matrix.add_apply]; dsimp only [tanBlock]
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp [ha, hb]
    rw [hm, Matrix.mul_add, Matrix.add_mul]
  map_smul' c ξ := by
    have hm : tanBlock (c • ξ) = c • tanBlock ξ := by
      ext a b; rw [Matrix.smul_apply]; dsimp only [tanBlock]; rw [Matrix.of_apply, Matrix.of_apply]
      by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp [ha, hb]
    rw [hm, Matrix.mul_smul, Matrix.smul_mul]; rfl

private lemma tendsto_matrix_mul {α : Type*} {l : Filter α} {m n k : ℕ}
    {A : α → Matrix (Fin m) (Fin n) ℝ} {B : α → Matrix (Fin n) (Fin k) ℝ}
    {A₀ : Matrix (Fin m) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin k) ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x ↦ A x * B x) l (𝓝 (A₀ * B₀)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  have hsum (s : Finset (Fin n)) :
      Tendsto (fun x ↦ ∑ r ∈ s, A x i r * B x r j) l (𝓝 (∑ r ∈ s, A₀ i r * B₀ r j)) := by
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) a).mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB a) j))).add ih
  exact hsum Finset.univ

private noncomputable def tanCurve {p q r : ℕ} (D : Matrix.FullSVD p q) (hr_le : r ≤ min p q)
    (ξ : TanIdx p q r → ℝ) (t : ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  let S : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun k : Fin r ↦ D.s ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩
  let C : Matrix (Fin r) (Fin r) ℝ := S + t • Matrix.of fun i j ↦ ξ (Sum.inl (i, j))
  let L : Matrix (Fin p) (Fin r) ℝ := Matrix.of fun (a : Fin p) (k : Fin r) ↦
    if ha : a.1 < r then C ⟨a.1, ha⟩ k else t * ξ (Sum.inr (Sum.inl (⟨a, Nat.not_lt.mp ha⟩, k)))
  let R : Matrix (Fin r) (Fin q) ℝ := Matrix.of fun (k : Fin r) (b : Fin q) ↦
    if hb : b.1 < r then C k ⟨b.1, hb⟩ else t * ξ (Sum.inr (Sum.inr (k, ⟨b, Nat.not_lt.mp hb⟩)))
  D.U * (L * C⁻¹ * R) * D.Vᵀ

private lemma rank_tanCurve_le {p q r : ℕ} (D : Matrix.FullSVD p q) (hr_le : r ≤ min p q)
    (ξ : TanIdx p q r → ℝ) (t : ℝ) : (tanCurve D hr_le ξ t).rank ≤ r := by
  dsimp [tanCurve]
  refine (Matrix.rank_mul_le_left _ D.Vᵀ).trans ((Matrix.rank_mul_le_right D.U _).trans
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans ?_)))
  exact (Matrix.rank_le_card_width (A := _)).trans_eq (Fintype.card_fin r)

private lemma tanCurve_props {p q r : ℕ} {D : Matrix.FullSVD p q} {W : Matrix (Fin p) (Fin q) ℝ}
    (hD : D.IsFullSVD W) (hW : W.rank = r) (hr_le : r ≤ min p q) (ξ : TanIdx p q r → ℝ) :
    tanCurve D hr_le ξ 0 = W ∧ ContinuousAt (tanCurve D hr_le ξ) 0 ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ • (tanCurve D hr_le ξ t - W)) (𝓝[>] 0) (𝓝 (embedTanLinear D ξ)) := by
  rcases (Matrix.FullSVD.isFullSVD_def D W).mp hD with ⟨-, -, hnonneg, -, hWeval⟩
  let S : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun k : Fin r ↦ D.s ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩
  let B₁₁ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ ξ (Sum.inl (i, j))
  have hS_det : S.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]; intro k _
    exact ((hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
      ⟨k.1, lt_of_lt_of_le k.2 hr_le⟩).mpr (by simp [hW])).ne'
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det)
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det)
  let L₀ : Matrix (Fin p) (Fin r) ℝ :=
    Matrix.of fun (a : Fin p) (k : Fin r) ↦ if ha : a.1 < r then S ⟨a.1, ha⟩ k else 0
  let L₁ : Matrix (Fin p) (Fin r) ℝ := Matrix.of fun (a : Fin p) (k : Fin r) ↦
    if ha : a.1 < r then B₁₁ ⟨a.1, ha⟩ k else ξ (Sum.inr (Sum.inl (⟨a, Nat.not_lt.mp ha⟩, k)))
  let R₀ : Matrix (Fin r) (Fin q) ℝ :=
    Matrix.of fun (k : Fin r) (b : Fin q) ↦ if hb : b.1 < r then S k ⟨b.1, hb⟩ else 0
  let R₁ : Matrix (Fin r) (Fin q) ℝ := Matrix.of fun (k : Fin r) (b : Fin q) ↦
    if hb : b.1 < r then B₁₁ k ⟨b.1, hb⟩ else ξ (Sum.inr (Sum.inr (k, ⟨b, Nat.not_lt.mp hb⟩)))
  have hL₀Sinv (a : Fin p) (j : Fin r) :
      (L₀ * S⁻¹) a j = if ha : a.1 < r then (if ⟨a.1, ha⟩ = j then (1 : ℝ) else 0) else 0 := by
    rw [Matrix.mul_apply]; by_cases ha : a.1 < r
    · rw [dite_eq_left ha]
      have hrow : (∑ k : Fin r, L₀ a k * S⁻¹ k j) = (S * S⁻¹) ⟨a.1, ha⟩ j := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [L₀]; rw [Matrix.of_apply, dite_eq_left ha]
      rw [hrow, hSSinv, Matrix.one_apply]
    · rw [dite_eq_right ha]; exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [L₀]; rw [Matrix.of_apply, dite_eq_right ha, zero_mul]
  have hSinvR₀ (j : Fin r) (b : Fin q) :
      (S⁻¹ * R₀) j b = if hb : b.1 < r then (if j = ⟨b.1, hb⟩ then (1 : ℝ) else 0) else 0 := by
    rw [Matrix.mul_apply]; by_cases hb : b.1 < r
    · rw [dite_eq_left hb]
      have hcol : (∑ k : Fin r, S⁻¹ j k * R₀ k b) = (S⁻¹ * S) j ⟨b.1, hb⟩ := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [R₀]; rw [Matrix.of_apply, dite_eq_left hb]
      rw [hcol, hSinvS, Matrix.one_apply]
    · rw [dite_eq_right hb]; exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [R₀]; rw [Matrix.of_apply, dite_eq_right hb, mul_zero]
  have h0_eq : L₀ * S⁻¹ * R₀ = D.sigmaMatrix := by
    ext a b; rw [Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases ha : a.1 < r
    · rw [Fintype.sum_eq_single ⟨a.1, ha⟩ (fun j hj ↦ by rw [hL₀Sinv, dite_eq_left ha,
        ite_eq_right (Ne.symm hj), zero_mul]), hL₀Sinv, dite_eq_left ha, ite_eq_left rfl, one_mul]
      dsimp only [R₀, S]; rw [Matrix.of_apply]
      by_cases hb : b.1 < r
      · rw [dite_eq_left hb]; by_cases hab : a.1 = b.1
        · have hij : (⟨a.1, ha⟩ : Fin r) = ⟨b.1, hb⟩ := Fin.ext hab
          rw [dite_eq_left hab, hij, Matrix.diagonal_apply_eq]; congr 1; exact Fin.ext hab.symm
        · rw [dite_eq_right hab, Matrix.diagonal_apply_ne _ fun h ↦ hab (congrArg Fin.val h)]
      · rw [dite_eq_right hb, dite_eq_right (fun (hab : a.1 = b.1) ↦ hb (hab ▸ ha))]
    · rw [Finset.sum_eq_zero (fun j _ ↦ by rw [hL₀Sinv, dite_eq_right ha, zero_mul])]
      symm; by_cases hab : a.1 = b.1
      · rw [dite_eq_left hab]
        have hpos_iff := hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank
          ⟨a.1, Nat.lt_min.mpr ⟨a.2, hab ▸ b.2⟩⟩
        exact le_antisymm
          (not_lt.mp fun hp ↦ by have hlt_rk : a.1 < W.rank := hpos_iff.mp hp; omega) (hnonneg _)
      · rw [dite_eq_right hab]
  have h1_eq : L₁ * S⁻¹ * R₀ + L₀ * S⁻¹ * R₁ - L₀ * S⁻¹ * B₁₁ * S⁻¹ * R₀ = tanBlock ξ := by
    ext a b; rw [Matrix.sub_apply, Matrix.add_apply]; dsimp only [tanBlock]; rw [Matrix.of_apply]
    have hL₁_term : (L₁ * S⁻¹ * R₀) a b = if hb : b.1 < r then
        if ha : a.1 < r then B₁₁ ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else ξ (Sum.inr (Sum.inl (⟨a, Nat.not_lt.mp ha⟩, ⟨b.1, hb⟩))) else 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; by_cases hb : b.1 < r
      · rw [dite_eq_left hb, Fintype.sum_eq_single ⟨b.1, hb⟩
          (fun j hj ↦ by rw [hSinvR₀, dite_eq_left hb, ite_eq_right hj, mul_zero]),
          hSinvR₀, dite_eq_left hb, ite_eq_left rfl, mul_one]
        dsimp only [L₁]; rw [Matrix.of_apply]
      · rw [dite_eq_right hb]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hSinvR₀, dite_eq_right hb, mul_zero]
    have hR₁_term : (L₀ * S⁻¹ * R₁) a b = if ha : a.1 < r then
        if hb : b.1 < r then B₁₁ ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else ξ (Sum.inr (Sum.inr (⟨a.1, ha⟩, ⟨b, Nat.not_lt.mp hb⟩))) else 0 := by
      rw [Matrix.mul_apply]; by_cases ha : a.1 < r
      · rw [dite_eq_left ha, Fintype.sum_eq_single ⟨a.1, ha⟩
          (fun j hj ↦ by rw [hL₀Sinv, dite_eq_left ha, ite_eq_right (Ne.symm hj), zero_mul]),
          hL₀Sinv, dite_eq_left ha, ite_eq_left rfl, one_mul]
        dsimp only [R₁]; rw [Matrix.of_apply]
      · rw [dite_eq_right ha]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hL₀Sinv, dite_eq_right ha, zero_mul]
    have hquad_term : (L₀ * S⁻¹ * B₁₁ * S⁻¹ * R₀) a b =
        if ha : a.1 < r then (if hb : b.1 < r then B₁₁ ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0) else 0 := by
      rw [show L₀ * S⁻¹ * B₁₁ * S⁻¹ * R₀ = (L₀ * S⁻¹) * (B₁₁ * (S⁻¹ * R₀)) by
        simp only [Matrix.mul_assoc], Matrix.mul_apply]; by_cases ha : a.1 < r
      · rw [dite_eq_left ha, Fintype.sum_eq_single ⟨a.1, ha⟩
          (fun j hj ↦ by rw [hL₀Sinv, dite_eq_left ha, ite_eq_right (Ne.symm hj), zero_mul]),
          hL₀Sinv, dite_eq_left ha, ite_eq_left rfl, one_mul, Matrix.mul_apply]
        by_cases hb : b.1 < r
        · rw [dite_eq_left hb, Fintype.sum_eq_single ⟨b.1, hb⟩
            (fun j hj ↦ by rw [hSinvR₀, dite_eq_left hb, ite_eq_right hj, mul_zero]),
            hSinvR₀, dite_eq_left hb, ite_eq_left rfl, mul_one]
        · rw [dite_eq_right hb]; exact Finset.sum_eq_zero fun j _ ↦ by
            rw [hSinvR₀, dite_eq_right hb, mul_zero]
      · rw [dite_eq_right ha]; exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hL₀Sinv, dite_eq_right ha, zero_mul]
    rw [hL₁_term, hR₁_term, hquad_term]
    by_cases ha : a.1 < r <;> by_cases hb : b.1 < r <;> simp [ha, hb, B₁₁]
  let C : ℝ → Matrix (Fin r) (Fin r) ℝ := fun t ↦ S + t • B₁₁
  have hC0 : C 0 = S := by simp [C]
  have hC_cont : Continuous C := continuous_const.add (continuous_id.smul continuous_const)
  have hCinv_cont : ContinuousAt (fun t ↦ (C t)⁻¹) 0 := by
    have hdet0 : (C 0).det ≠ 0 := by rwa [hC0]
    have hinv_eq : ∀ t : ℝ, (C t).det ≠ 0 → (C t)⁻¹ = ((C t).det)⁻¹ • (C t).adjugate := fun t ht ↦
      Matrix.inv_eq_right_inv (by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
        inv_mul_cancel₀ ht, one_smul])
    have hlim : Tendsto (fun t ↦ ((C t).det)⁻¹ • (C t).adjugate) (𝓝 0) (𝓝 ((C 0)⁻¹)) := by
      rw [hinv_eq 0 hdet0]
      exact (hC_cont.matrix_det.continuousAt.inv₀ hdet0).smul hC_cont.matrix_adjugate.continuousAt
    refine hlim.congr' ?_
    filter_upwards [hC_cont.matrix_det.continuousAt.eventually_ne hdet0] with t ht
    exact (hinv_eq t ht).symm
  let L : ℝ → Matrix (Fin p) (Fin r) ℝ := fun t ↦ Matrix.of fun (a : Fin p) (k : Fin r) ↦
    if ha : a.1 < r then C t ⟨a.1, ha⟩ k else t * ξ (Sum.inr (Sum.inl (⟨a, Nat.not_lt.mp ha⟩, k)))
  let R : ℝ → Matrix (Fin r) (Fin q) ℝ := fun t ↦ Matrix.of fun (k : Fin r) (b : Fin q) ↦
    if hb : b.1 < r then C t k ⟨b.1, hb⟩ else t * ξ (Sum.inr (Sum.inr (k, ⟨b, Nat.not_lt.mp hb⟩)))
  have hL_split (t : ℝ) : L t = L₀ + t • L₁ := by
    ext a k; rw [Matrix.add_apply, Matrix.smul_apply]; dsimp only [L, L₀, L₁, C]
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]; by_cases ha : a.1 < r <;> simp [ha]
  have hR_split (t : ℝ) : R t = R₀ + t • R₁ := by
    ext k b; rw [Matrix.add_apply, Matrix.smul_apply]; dsimp only [R, R₀, R₁, C]
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]; by_cases hb : b.1 < r <;> simp [hb]
  have hcurve_eq (t : ℝ) : tanCurve D hr_le ξ t = D.U * (L t * (C t)⁻¹ * R t) * D.Vᵀ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcurve_eq 0, hC0, hL_split 0, hR_split 0, zero_smul, add_zero, zero_smul, add_zero,
      h0_eq, hWeval, Matrix.FullSVD.eval_def]
  · have hL_cont : ContinuousAt L 0 :=
      (continuousAt_const.add (continuous_id.continuousAt.smul continuousAt_const)).congr
        (Eventually.of_forall fun t ↦ (hL_split t).symm)
    have hR_cont : ContinuousAt R 0 :=
      (continuousAt_const.add (continuous_id.continuousAt.smul continuousAt_const)).congr
        (Eventually.of_forall fun t ↦ (hR_split t).symm)
    exact tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds
      (tendsto_matrix_mul (tendsto_matrix_mul hL_cont hCinv_cont) hR_cont)) tendsto_const_nhds
  · let Mslope : ℝ → Matrix (Fin p) (Fin q) ℝ := fun t ↦
      L₁ * (C t)⁻¹ * R₀ + L₀ * (C t)⁻¹ * R₁ - L₀ * (C t)⁻¹ * B₁₁ * S⁻¹ * R₀ +
        t • (L₁ * (C t)⁻¹ * R₁)
    have hCinv_lim : Tendsto (fun t ↦ (C t)⁻¹) (𝓝[>] 0) (𝓝 S⁻¹) := by
      rw [← hC0]; exact hCinv_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hMslope_lim : Tendsto Mslope (𝓝[>] 0) (𝓝 (tanBlock ξ)) := by
      have ht1 := tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_const_nhds (x := L₁)) hCinv_lim) (tendsto_const_nhds (x := R₀))
      have ht2 := tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_const_nhds (x := L₀)) hCinv_lim) (tendsto_const_nhds (x := R₁))
      have ht3 := tendsto_matrix_mul (tendsto_matrix_mul (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_const_nhds (x := L₀)) hCinv_lim)
        (tendsto_const_nhds (x := B₁₁))) (tendsto_const_nhds (x := S⁻¹)))
        (tendsto_const_nhds (x := R₀))
      have ht4 : Tendsto (fun t : ℝ ↦ t • (L₁ * (C t)⁻¹ * R₁)) (𝓝[>] 0)
          (𝓝 (0 : Matrix (Fin p) (Fin q) ℝ)) := by
        simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).smul
          (tendsto_matrix_mul (tendsto_matrix_mul (tendsto_const_nhds (x := L₁)) hCinv_lim)
            (tendsto_const_nhds (x := R₁)))
      simpa [Mslope, h1_eq] using ((ht1.add ht2).sub ht3).add ht4
    refine (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hMslope_lim)
      tendsto_const_nhds).congr' ?_
    have hdet0 : (C 0).det ≠ 0 := by rwa [hC0]
    filter_upwards [nhdsWithin_le_nhds (hC_cont.matrix_det.continuousAt.eventually_ne hdet0),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hdet_t (ht0 : 0 < t)
    have hCinv_mul : (C t)⁻¹ * C t = 1 :=
      Matrix.nonsing_inv_mul (C t) (isUnit_iff_ne_zero.mpr hdet_t)
    have hinv_diff : (C t)⁻¹ - S⁻¹ = -(t • ((C t)⁻¹ * B₁₁ * S⁻¹)) := by
      calc (C t)⁻¹ - S⁻¹ = (C t)⁻¹ * (1 - C t * S⁻¹) := by
              rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hCinv_mul, Matrix.one_mul]
        _ = (C t)⁻¹ * (S * S⁻¹ - (S + t • B₁₁) * S⁻¹) := by rw [hSSinv]
        _ = -(t • ((C t)⁻¹ * B₁₁ * S⁻¹)) := by
              rw [Matrix.add_mul, Matrix.smul_mul, sub_add_cancel_left, Matrix.mul_neg,
                Matrix.mul_smul, Matrix.mul_assoc]
    have h0_diff : L₀ * (C t)⁻¹ * R₀ - D.sigmaMatrix = -(t • (L₀ * (C t)⁻¹ * B₁₁ * S⁻¹ * R₀)) := by
      rw [← h0_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, hinv_diff]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have hinner_id : t⁻¹ • (L₀ * (C t)⁻¹ * R₀ + t • (L₁ * (C t)⁻¹ * R₀) +
        t • (L₀ * (C t)⁻¹ * R₁) + (t * t) • (L₁ * (C t)⁻¹ * R₁) - D.sigmaMatrix) = Mslope t := by
      have hrearr : L₀ * (C t)⁻¹ * R₀ + t • (L₁ * (C t)⁻¹ * R₀) + t • (L₀ * (C t)⁻¹ * R₁) +
          (t * t) • (L₁ * (C t)⁻¹ * R₁) - D.sigmaMatrix = t • Mslope t := by
        have hstep : L₀ * (C t)⁻¹ * R₀ + t • (L₁ * (C t)⁻¹ * R₀) + t • (L₀ * (C t)⁻¹ * R₁) +
            (t * t) • (L₁ * (C t)⁻¹ * R₁) - D.sigmaMatrix =
            (L₀ * (C t)⁻¹ * R₀ - D.sigmaMatrix) + t • (L₁ * (C t)⁻¹ * R₀) +
              t • (L₀ * (C t)⁻¹ * R₁) + (t * t) • (L₁ * (C t)⁻¹ * R₁) := by abel
        rw [hstep, h0_diff]; dsimp only [Mslope]; simp only [smul_add, smul_sub, mul_smul]; abel
      rw [hrearr, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rw [hcurve_eq t, hL_split t, hR_split t, hWeval, Matrix.FullSVD.eval_def, ← hinner_id]
    have hprod : (L₀ + t • L₁) * (C t)⁻¹ * (R₀ + t • R₁) =
        L₀ * (C t)⁻¹ * R₀ + t • (L₁ * (C t)⁻¹ * R₀) + t • (L₀ * (C t)⁻¹ * R₁) +
          (t * t) • (L₁ * (C t)⁻¹ * R₁) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      rw [← mul_smul t t]; abel
    rw [hprod, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul]

private lemma tanBlock_single_eq {p q r : ℕ} (a : Fin p) (b : Fin q) (hab : a.1 < r ∨ b.1 < r) :
    ∃ ξ : TanIdx p q r → ℝ, tanBlock ξ = Matrix.single a b (1 : ℝ) := by
  by_cases ha : a.1 < r
  · by_cases hb : b.1 < r
    · refine ⟨Pi.single (Sum.inl (⟨a.1, ha⟩, ⟨b.1, hb⟩)) 1, ?_⟩
      ext x y; simp only [tanBlock, Matrix.of_apply, Matrix.single, Pi.single_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
    · refine ⟨Pi.single (Sum.inr (Sum.inr (⟨a.1, ha⟩, ⟨b, Nat.not_lt.mp hb⟩))) 1, ?_⟩
      ext x y; simp only [tanBlock, Matrix.of_apply, Matrix.single, Pi.single_apply]
      split_ifs <;> simp_all [Fin.ext_iff, Subtype.ext_iff]; omega
  · have hb : b.1 < r := hab.resolve_left ha
    refine ⟨Pi.single (Sum.inr (Sum.inl (⟨a, Nat.not_lt.mp ha⟩, ⟨b.1, hb⟩))) 1, ?_⟩
    ext x y; simp only [tanBlock, Matrix.of_apply, Matrix.single, Pi.single_apply]
    split_ifs <;> simp_all [Fin.ext_iff, Subtype.ext_iff]; omega

private lemma exists_strict_tanCoords {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {D : Matrix.FullSVD p q}
    (hlind : LinearIndependent ℝ (fun i : Fin m ↦ tangentTestMatrix D r A i)) :
    ∃ ξ₀ : TanIdx p q r → ℝ, ∀ i : Fin m,
      Matrix.frobeniusBilin (Fin p) (Fin q) (A i) (embedTanLinear D ξ₀) = -1 := by
  let Ψ : (TanIdx p q r → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun ξ i ↦ Matrix.frobeniusBilin (Fin p) (Fin q) (A i) (embedTanLinear D ξ)
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        rw [map_add, map_add (Matrix.frobeniusBilin (Fin p) (Fin q) _)]; rfl
      map_smul' := fun c ξ ↦ funext fun i ↦ by
        change Matrix.frobeniusBilin (Fin p) (Fin q) (A i) (embedTanLinear D (c • ξ)) =
          c * Matrix.frobeniusBilin (Fin p) (Fin q) (A i) (embedTanLinear D ξ)
        rw [map_smul, map_smul (Matrix.frobeniusBilin (Fin p) (Fin q) _), smul_eq_mul] }
  have htop : LinearMap.range Ψ = ⊤ := by
    by_contra hne
    obtain ⟨Λ, hΛ0, hker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range Ψ)
      (lt_top_iff_ne_top.2 hne)
    obtain ⟨v, rfl⟩ := (LinearEquiv.piRing ℝ ℝ (Fin m) ℝ).symm.surjective Λ
    have hv_zero (ξ : TanIdx p q r → ℝ) :
        ∑ i : Fin m,
          v i * Matrix.frobeniusBilin (Fin p) (Fin q) (A i) (embedTanLinear D ξ) = 0 := by
      simpa [Ψ, mul_comm] using LinearMap.mem_ker.1 (hker ⟨ξ, rfl⟩)
    have hlin_comb : ∑ i : Fin m, v i • tangentTestMatrix D r A i = 0 := by
      ext a b; rw [Matrix.sum_apply, Matrix.zero_apply]
      by_cases hab : a.1 < r ∨ b.1 < r
      · obtain ⟨ξ, hξ⟩ := tanBlock_single_eq a b hab
        have h := hv_zero ξ
        dsimp only [embedTanLinear, LinearMap.coe_mk, AddHom.coe_mk] at h
        simp_rw [hξ, frobeniusBilin_mul_orthogonal_eq, sum_mul_single, mul_one] at h
        simpa [Matrix.smul_apply, smul_eq_mul, tangentTestMatrix_apply, hab] using h
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Matrix.smul_apply, tangentTestMatrix_apply, ite_eq_right hab, smul_zero]
    exact hΛ0 (by simp [show v = 0 from funext (Fintype.linearIndependent_iff.1 hlind v hlin_comb)])
  obtain ⟨ξ₀, hξ₀⟩ : (fun _ : Fin m ↦ (-1 : ℝ)) ∈ LinearMap.range Ψ := by rw [htop]; trivial
  exact ⟨ξ₀, fun i ↦ congr_fun hξ₀ i⟩

private lemma isKKTPoint_of_rank_eq {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 < β)
    {D : Matrix.FullSVD p q} {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD W) (hW : W.rank = r)
    (hlind : LinearIndependent ℝ (fun i : Fin m ↦ tangentTestMatrix D r A i))
    (hmin : IsLocalMinRSMM3 A r β (W, z)) : IsKKTPoint A r β W z := by
  have hr_le : r ≤ min p q := hW ▸ le_min
    (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  obtain ⟨ξ₀, hξ₀⟩ := exists_strict_tanCoords hlind
  obtain ⟨lam, horth_tan, hlam⟩ := exists_kkt_multiplier_of_embed hβ (embedTanLinear D)
    fun (ξ : TanIdx p q r → ℝ)
      (hξ : ∀ i : {i : Fin m // z i = 0},
        Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embedTanLinear D ξ) ≤ 0) ↦ by
      refine le_of_forall_pos_le_add (a := 0)
        (b := Matrix.frobeniusBilin (Fin p) (Fin q) W (embedTanLinear D ξ)) fun ε hε ↦ ?_
      let δ : ℝ := ε / (|Matrix.frobeniusBilin (Fin p) (Fin q) W (embedTanLinear D ξ₀)| + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      let ξ_δ := ξ + δ • ξ₀
      obtain ⟨hγ0, hγ_cont, hγ_deriv⟩ := tanCurve_props hD hW hr_le ξ_δ
      have hnonneg_δ := frobeniusBilin_self_nonneg_of_feasible_curve hmin hγ0 hγ_cont
        (Eventually.of_forall fun t ↦ rank_tanCurve_le D hr_le ξ_δ t) (fun i ↦ by
          have hstrict :
              Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embedTanLinear D ξ_δ) < 0 := by
            dsimp only [ξ_δ]
            rw [map_add, map_smul, map_add (Matrix.frobeniusBilin (Fin p) (Fin q) _),
              map_smul (Matrix.frobeniusBilin (Fin p) (Fin q) _), smul_eq_mul, hξ₀ i.1]
            linarith [hξ i]
          have hlim_i : Tendsto (fun t : ℝ ↦ t⁻¹ * Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1)
              (tanCurve D hr_le ξ_δ t - W)) (𝓝[>] 0)
              (𝓝 (Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1) (embedTanLinear D ξ_δ))) := by
            refine (((LinearMap.continuous_of_finiteDimensional
              (Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1))).tendsto
                (embedTanLinear D ξ_δ)).comp hγ_deriv).congr' (Eventually.of_forall fun t ↦ ?_)
            dsimp only [Function.comp_def]
            rw [map_smul (Matrix.frobeniusBilin (Fin p) (Fin q) (A i.1)), smul_eq_mul]
          filter_upwards [hlim_i.eventually (Iio_mem_nhds hstrict),
            self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_neg (ht0 : 0 < t)
          have hmul := mul_neg_of_pos_of_neg ht0 ht_neg
          rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul; exact hmul.le) hγ_deriv
      dsimp only [ξ_δ] at hnonneg_δ
      rw [map_add, map_smul, map_add (Matrix.frobeniusBilin (Fin p) (Fin q) _),
        map_smul (Matrix.frobeniusBilin (Fin p) (Fin q) _), smul_eq_mul] at hnonneg_δ
      have hbound : δ * |Matrix.frobeniusBilin (Fin p) (Fin q) W (embedTanLinear D ξ₀)| ≤ ε := by
        dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have hpos_le : δ * Matrix.frobeniusBilin (Fin p) (Fin q) W (embedTanLinear D ξ₀) ≤ ε :=
        ((le_abs_self _).trans_eq (by rw [abs_mul, abs_of_pos hδ])).trans hbound
      linarith
  refine ⟨hmin.1, D, lam, hD, ?_, hlam⟩
  rw [mem_rankRegularNormalCone_iff_forall_mul_eq_zero hD hW]; intro a b hab
  obtain ⟨ξ, hξ⟩ := tanBlock_single_eq a b hab
  have hneg := horth_tan ξ
  dsimp only [embedTanLinear, LinearMap.coe_mk, AddHom.coe_mk] at hneg
  rw [hξ, frobeniusBilin_mul_orthogonal_eq, sum_mul_single, mul_one] at hneg
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, hneg, neg_zero]

/-- **Theorem 1 (`Necessary optimality condition`, lines 531–577)**: for every $\beta \ge 0$, if
Assumption 1 (`SatisfiesRankCQ`) holds at a feasible local minimizer
$(\hat{\mathbf{W}}, \mathbf{z})$ of `\eqref{RSMM3}`, then $(\hat{\mathbf{W}}, \mathbf{z})$ is
a KKT point (`IsKKTPoint`). -/
theorem isKKTPoint_of_isLocalMinRSMM3 {p q m r : ℕ}
    {A : Fin m → Matrix (Fin p) (Fin q) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix.FullSVD p q} {W : Matrix (Fin p) (Fin q) ℝ} {z : EuclideanSpace ℝ (Fin m)}
    (hD : D.IsFullSVD W) (hcq : SatisfiesRankCQ A r D W)
    (hmin : IsLocalMinRSMM3 A r β (W, z)) : IsKKTPoint A r β W z := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact isKKTPoint_of_beta_zero hD hmin
  · rcases lt_or_eq_of_le (mem_rankConstraintSet_iff.mp hmin.1.2) with hlt | heq
    · exact isKKTPoint_of_rank_lt hβ_pos hD hlt (hcq.2 hlt) hmin
    · exact isKKTPoint_of_rank_eq hβ_pos hD heq (heq ▸ hcq.1 heq) hmin

/-- Intended-domain non-vacuity witness for Theorems 1 and 2: with $p = 3$, $q = 2$, $r = 1$,
$m = 1$, $\beta = 1$, and a nonzero rank-$1$ matrix $\hat{\mathbf{W}} \ne \mathbf{0}$,
`SatisfiesRankCQ`, `IsKKTPoint`, and `IsLocalMinRSMM3` hold simultaneously. -/
theorem exists_nondegenerate_rsmm3_kkt_and_localMin :
    ∃ (A : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.FullSVD 3 2)
      (W : Matrix (Fin 3) (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      W ≠ 0 ∧ W.rank = 1 ∧ D.IsFullSVD W ∧ SatisfiesRankCQ A 1 D W ∧
        IsKKTPoint A 1 1 W z ∧ IsLocalMinRSMM3 A 1 1 (W, z) := by
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let A₀ : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
  let z₀ : EuclideanSpace ℝ (Fin 1) := 0
  let D₀ : Matrix.FullSVD 3 2 := ⟨1, ![1, 0], 1⟩
  have hW₀_ne : W₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [W₀] at this
  have hD₀ : D₀.IsFullSVD W₀ := by
    refine ⟨Submonoid.one_mem _, Submonoid.one_mem _,
      fun i ↦ by dsimp [D₀]; fin_cases i <;> norm_num,
      fun i j hij ↦ by dsimp [D₀]; fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
    ext i j; rw [Matrix.FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [W₀, D₀, Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hW₀_rk : W₀.rank = 1 := by
    have h0 := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨0, by decide⟩).mp
      (by simp [D₀])
    have h1 : ¬ ((1 : ℕ) < W₀.rank) := fun hlt ↦ by
      have hp := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨1, by decide⟩).mpr hlt
      have hs1 : D₀.toThin.s ⟨1, by decide⟩ = 0 := rfl
      linarith
    omega
  have hfeas₀ : (W₀, z₀) ∈ hlSmmFeasibleSet A₀ 1 :=
    ⟨by ext i; fin_cases i; simp [W₀, A₀, z₀, Matrix.frobeniusBilin_apply, Fin.sum_univ_two],
      by rw [mem_rankConstraintSet_iff, hW₀_rk]⟩
  have hcq₀ : SatisfiesRankCQ A₀ 1 D₀ W₀ :=
    ⟨fun _ ↦ by rw [hW₀_rk, Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
                simpa [tangentTestMatrix_apply, D₀, A₀, Matrix.mul_apply, Fin.sum_univ_two,
                  Fin.sum_univ_three] using congrFun (congrFun hg 0) 0,
      fun hlt ↦ absurd hW₀_rk hlt.ne⟩
  let lam₀ : EuclideanSpace ℝ (Fin 1) := allOnesVec 1
  have hgrad₀ : gradWLagrangian A₀ W₀ lam₀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradWLagrangian_def, matrixMeasurementAdjoint_def, W₀, A₀, lam₀]
  have hlam₀ : ∃ d ∈ heavisideLossSubdiff z₀, lam₀ = (1 : ℝ) • d :=
    ⟨lam₀, fun i ↦ by fin_cases i; simp [z₀, lam₀], by simp⟩
  have hkkt₀ : IsKKTPoint A₀ 1 1 W₀ z₀ := by
    refine ⟨hfeas₀, D₀, lam₀, hD₀, ?_, hlam₀⟩
    rw [hgrad₀, neg_zero, rankRegularNormalCone_of_rank_eq D₀ hW₀_rk]
    exact ⟨0, by simp [svdNormalConeBlock_def]⟩
  exact ⟨A₀, D₀, W₀, z₀, hW₀_ne, hW₀_rk, hD₀, hcq₀, hkkt₀,
    IsKKTPoint.isLocalMinRSMM3_of_gradWLagrangian_eq_zero zero_le_one hfeas₀ hgrad₀ hlam₀⟩

/-- Full bias-absorption non-vacuity witness for Theorems 1 and 2 (`\eqref{RSMM3}`): with
$p = q = 2$, $1 \le r = 1 < \min(p, q)$, $m = 1$, $y_1 = 1 \in \{-1, 1\}$, $\mathbf{W} \ne 0$,
$b \ne 0$, $\mathbf{A}_1 = \mathrm{augmentSample}\, 0\, \mathbf{X}\, \mathbf{y}\, 0$, and
$\hat{\mathbf{W}} = \mathrm{augmentWeight}\, 0\, \mathbf{W}\, b$, `SatisfiesRankCQ`, `IsKKTPoint`,
and `IsLocalMinRSMM3` hold simultaneously. -/
theorem exists_nondegenerate_augmented_rsmm3_kkt_and_localMin :
    ∃ (X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 1))
      (W : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ) (D : Matrix.FullSVD 3 2)
      (z : EuclideanSpace ℝ (Fin 1)),
      (∀ i, y i = 1 ∨ y i = -1) ∧ W ≠ 0 ∧ b ≠ 0 ∧
        (augmentWeight (0 : Fin 2) W b).rank = 1 ∧
        D.IsFullSVD (augmentWeight (0 : Fin 2) W b) ∧
        SatisfiesRankCQ (augmentSample (0 : Fin 2) X y) 1 D (augmentWeight (0 : Fin 2) W b) ∧
        IsKKTPoint (augmentSample (0 : Fin 2) X y) 1 1 (augmentWeight (0 : Fin 2) W b) z ∧
        IsLocalMinRSMM3 (augmentSample (0 : Fin 2) X y) 1 1
          (augmentWeight (0 : Fin 2) W b, z) := by
  let X₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 / 4 else 0
  let y₀ : EuclideanSpace ℝ (Fin 1) := allOnesVec 1
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 12 / 25 else 0
  let b₀ : ℝ := 16 / 25
  let What : Matrix (Fin 3) (Fin 2) ℝ := augmentWeight (0 : Fin 2) W₀ b₀
  let A₀ : Fin 1 → Matrix (Fin 3) (Fin 2) ℝ := augmentSample (0 : Fin 2) X₀ y₀
  let z₀ : EuclideanSpace ℝ (Fin 1) := 0
  let U₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 0, 2 => 4 / 5
    | 1, 1 => 1
    | 2, 0 => 4 / 5
    | 2, 2 => -3 / 5
    | _, _ => 0
  let D₀ : Matrix.FullSVD 3 2 := ⟨U₀, ![4 / 5, 0], 1⟩
  have hU₀ : U₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hWhat_eq : What = Matrix.of (fun (i : Fin 3) (j : Fin 2) ↦
      if i = 0 ∧ j = 0 then 12 / 25 else if i = 2 ∧ j = 0 then 16 / 25 else 0) := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [show What = augmentWeight (0 : Fin 2) W₀ b₀ from rfl, augmentWeight_last]
      fin_cases j <;> simp [b₀]
    · rw [show What = augmentWeight (0 : Fin 2) W₀ b₀ from rfl, augmentWeight_castSucc]
      fin_cases r <;> fin_cases j <;> simp [W₀]
  have hA₀_eq : A₀ 0 = Matrix.of (fun (i : Fin 3) (j : Fin 2) ↦
      if i = 0 ∧ j = 0 then -3 / 4 else if i = 2 ∧ j = 0 then -1 else 0) := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · rw [show A₀ = augmentSample (0 : Fin 2) X₀ y₀ from rfl, augmentSample_last]
      fin_cases j <;> simp [y₀]
    · rw [show A₀ = augmentSample (0 : Fin 2) X₀ y₀ from rfl, augmentSample_castSucc]
      fin_cases r <;> fin_cases j <;> simp [X₀, y₀]; norm_num
  have hD₀ : D₀.IsFullSVD What := by
    refine ⟨hU₀, Submonoid.one_mem _,
      fun i ↦ by dsimp [D₀]; fin_cases i <;> norm_num,
      fun i j hij ↦ by dsimp [D₀]; fin_cases i <;> fin_cases j <;> simp_all; norm_num, ?_⟩
    rw [hWhat_eq]
    ext i j; rw [Matrix.FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [U₀, D₀, Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hWhat_rk : What.rank = 1 := by
    have h0 := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨0, by decide⟩).mp
      (by simp [D₀])
    have h1 : ¬ ((1 : ℕ) < What.rank) := fun hlt ↦ by
      have hp := (hD₀.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨1, by decide⟩).mpr hlt
      have hs1 : D₀.toThin.s ⟨1, by decide⟩ = 0 := rfl
      linarith
    omega
  have hfeas₀ : (What, z₀) ∈ hlSmmFeasibleSet A₀ 1 :=
    ⟨by ext i; fin_cases i
        simp [hWhat_eq, hA₀_eq, z₀, Matrix.frobeniusBilin_apply, Fin.sum_univ_two,
          Fin.sum_univ_three]; norm_num,
      by rw [mem_rankConstraintSet_iff, hWhat_rk]⟩
  have hcq₀ : SatisfiesRankCQ A₀ 1 D₀ What :=
    ⟨fun _ ↦ by
      rw [hWhat_rk, Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      have h00 := congrFun (congrFun hg 0) 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul, tangentTestMatrix_apply, D₀, U₀, hA₀_eq, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.isValue, Fin.val_zero, Nat.zero_lt_one, or_self, ↓reduceIte] at h00
      norm_num at h00; exact h00,
      fun hlt ↦ absurd hWhat_rk hlt.ne⟩
  let lam₀ : EuclideanSpace ℝ (Fin 1) := (16 / 25 : ℝ) • allOnesVec 1
  have hgrad₀ : gradWLagrangian A₀ What lam₀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradWLagrangian_def, matrixMeasurementAdjoint_def, hWhat_eq, hA₀_eq, lam₀]; norm_num
  have hlam₀ : ∃ d ∈ heavisideLossSubdiff z₀, lam₀ = (1 : ℝ) • d :=
    ⟨lam₀, fun i ↦ by fin_cases i; simp [z₀, lam₀]; norm_num, by simp⟩
  have hkkt₀ : IsKKTPoint A₀ 1 1 What z₀ := by
    refine ⟨hfeas₀, D₀, lam₀, hD₀, ?_, hlam₀⟩
    rw [hgrad₀, neg_zero, rankRegularNormalCone_of_rank_eq D₀ hWhat_rk]
    exact ⟨0, by simp [svdNormalConeBlock_def]⟩
  have hW₀_ne : W₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [W₀] at this
  exact ⟨X₀, y₀, W₀, b₀, D₀, z₀, fun i ↦ Or.inl rfl, hW₀_ne, by norm_num [b₀], hWhat_rk, hD₀,
    hcq₀, hkkt₀,
    IsKKTPoint.isLocalMinRSMM3_of_gradWLagrangian_eq_zero zero_le_one hfeas₀ hgrad₀ hlam₀⟩

end BoundaryAndMain

end Papers.arxiv_2603_00491
