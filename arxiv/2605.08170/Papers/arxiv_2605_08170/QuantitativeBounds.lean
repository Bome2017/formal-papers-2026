module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_08170.Defs
public import Papers.arxiv_2605_08170.SobolevFoundations
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Papers.arxiv_2605_08170.BurgersSetup
import Papers.arxiv_2605_08170.CubeApproximation
import Papers.arxiv_2605_08170.SobolevCompactness

/-!
# Repaired Quantitative Approximation Error Bounds for Sobolev Neural Operators

This module formalizes the corrected quantitative approximation theorems for Section 4
(, Theorem 3 , `main.tex:214-328`) of
Nicole Hao, *Quantitative Sobolev Approximation Bounds for Neural Operators with Empirical
Validation on Burgers' Equation* (`arXiv:2605.08170v2`) under standard Lean axioms.

As proved in `Section4Counterexample.lean` (`README.md ## Formalization Notes` Item 1), even under
all hypotheses of v2 Theorem 3 (Lipschitz `𝒢 : H^s(D) → H^{s'}(D')`, `L^2`-Lipschitz on compact
`H^s`-bounded `𝒦`, `s > d/2`, `s' > t + d'/2`, `d/s ≥ d'/(s'-t)`), the Step 4 claim that
finite-dimensional ReLU approximation cost is independent of the growing modal dimension
`N = Θ(ε^{-d/s})` fails and no `O(ε^{-d/s})` parameter scaling holds in general.
Here we formalize the repaired quantitative bounds:

1. `repaired_quantitative_bound_hilbert_lipschitz`: explicit parameter-complexity bound for
   `L`-Lipschitz operators `𝒢 : X → Y` between separable real Hilbert spaces under algebraic
   input and output basis-truncation decay rates `O(N^{-r_in})` and `O(M^{-r_out})`.
2. `repaired_quantitative_bound_sobolev`: specialization to Sobolev operators
   `𝒢 : H^s(Ω₁) → H^t(Ω₂)`.
3. `repaired_quantitative_bound_one_mode_lipschitz`: exact `O(ε^{-1})` (`O(ε^{-d/s})` for
   `d = s = 1`, matching the Burgers benchmark exponent `s / d = 1` at `main.tex:383, 748`)
   parameter bound when `𝒦` lies in a 1-dimensional modal subspace and `𝒢 '' 𝒦` has finite modal
   rank.
4. `exists_joint_witness_repaired_quantitative_bound_sobolev` and
   `exists_joint_witness_repaired_quantitative_bound_one_mode_lipschitz`: non-degenerate joint
   non-vacuity witnesses on `HilbertSobolevSpace unitIntervalOpen 1`.

## Main declarations

* `Papers.arxiv_2605_08170.repaired_quantitative_bound_hilbert_lipschitz`: repaired quantitative
  approximation bound on separable real Hilbert spaces.
* `Papers.arxiv_2605_08170.repaired_quantitative_bound_sobolev`: repaired quantitative
  approximation bound for Sobolev operators `H^s(Ω₁) → H^t(Ω₂)`.
* `Papers.arxiv_2605_08170.repaired_quantitative_bound_one_mode_lipschitz`: exact `O(ε^{-1})`
  scaling rate in the 1-mode finite-rank regime.
* `Papers.arxiv_2605_08170.exists_joint_witness_repaired_quantitative_bound_sobolev`,
  `Papers.arxiv_2605_08170.exists_joint_witness_repaired_quantitative_bound_one_mode_lipschitz`:
  joint non-vacuity checks on `H^1((0,1))`.

## Source correspondence

* Section 4 (, Theorem 3 ,
  `main.tex:219-319`, repaired statement addressing `README.md ## Formalization Notes` Item 1):
  `repaired_quantitative_bound_hilbert_lipschitz`, `repaired_quantitative_bound_sobolev`,
  `repaired_quantitative_bound_one_mode_lipschitz`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open MeasureTheory Metric NeuralNetwork Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section RepairedQuantitativeBounds

private lemma finiteProjection_norm_sub_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (N : ℕ) (x y : H) :
    ‖b.finiteProjection N x - b.finiteProjection N y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact ((b.finiteProjection N).le_of_opNorm_le (b.norm_finiteProjection_le N) (x - y)).trans_eq
    (one_mul _)

private lemma inner_basis_abs_le_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (k : ℕ) (f : H) :
    |⟪b k, f⟫_ℝ| ≤ ‖f‖ := by
  calc |⟪b k, f⟫_ℝ| ≤ ‖b k‖ * ‖f‖ := abs_real_inner_le_norm (b k) f
    _ = 1 * ‖f‖ := by rw [b.orthonormal.1 k]
    _ = ‖f‖ := one_mul _

private lemma ceil_rpow_decay_le {C ε r : ℝ} {K : ℕ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hr : 0 < r)
    (hK : (Nat.ceil ((C / ε) ^ (1 / r)) + 1 : ℝ) ≤ (K : ℝ)) :
    C * (K : ℝ) ^ (-r) ≤ ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : (1 : ℝ) ≤ (Nat.ceil ((C / ε) ^ (1 / r)) + 1 : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.ceil ((C / ε) ^ (1 / r)) : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · simp [hε.le]
  · have hbase_pos : 0 < C / ε := div_pos hC_pos hε
    have hceil_le : (C / ε) ^ (1 / r) ≤ (K : ℝ) := by
      have h1 : (C / ε) ^ (1 / r) ≤ (Nat.ceil ((C / ε) ^ (1 / r)) : ℝ) := Nat.le_ceil _
      linarith
    have hpow_le : C / ε ≤ (K : ℝ) ^ r := by
      calc C / ε = ((C / ε) ^ (1 / r)) ^ r := by
            rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
        _ ≤ (K : ℝ) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hceil_le hr.le
    rw [Real.rpow_neg hK_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hK_pos r)]
    have hmul := (div_le_iff₀ hε).mp hpow_le
    linarith [mul_comm ε ((K : ℝ) ^ r)]

private lemma exists_approx_of_fixed_truncation
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {L : ℝ≥0} {𝒢 : X → Y} (h𝒢 : LipschitzWith L 𝒢)
    {K : Set X} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hK_bdd : ∀ f ∈ K, ‖f‖ ≤ B)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ G : FiniteRankNeuralOperator X Y,
      G.inModes = N ∧ G.outModes = M ∧
      (∀ f ∈ K,
        ‖bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)) - G.eval f‖ < δ) ∧
      (G.paramCount : ℝ) ≤
        2 * ((M : ℝ) + 1) ^ 2 *
          (28 * ((N : ℝ) + 1) ^ 2 *
            ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / δ) : ℝ) + 1) ^ N) := by
  let eN : Fin N ≃ Fin ((N - 1) + 1) := finCongr (Nat.sub_add_cancel hN).symm
  let eM : Fin M ≃ Fin ((M - 1) + 1) := finCongr (Nat.sub_add_cancel hM).symm
  let embN : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] X :=
    (bX.finiteInclusion (N - 1)).comp (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eN).toLinearIsometry
  let projM : Y →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      eM.symm).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (bY.coordinateCutoff (M - 1))
  let F_red : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) :=
    fun c ↦ projM (𝒢 (embN c))
  have hF_lip : LipschitzWith L F_red := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro c₁ c₂
    rw [dist_eq_norm, dist_eq_norm]
    have hproj_norm : ‖projM (𝒢 (embN c₁) - 𝒢 (embN c₂))‖ ≤ ‖𝒢 (embN c₁) - 𝒢 (embN c₂)‖ := by
      dsimp [projM]
      rw [LinearIsometryEquiv.norm_map]
      exact ((bY.coordinateCutoff (M - 1)).le_of_opNorm_le
        (bY.norm_coordinateCutoff_le (M - 1)) _).trans_eq (one_mul _)
    calc ‖F_red c₁ - F_red c₂‖
        = ‖projM (𝒢 (embN c₁) - 𝒢 (embN c₂))‖ := by dsimp [F_red]; rw [map_sub]
      _ ≤ ‖𝒢 (embN c₁) - 𝒢 (embN c₂)‖ := hproj_norm
      _ ≤ (L : ℝ) * ‖embN c₁ - embN c₂‖ := by
          simpa [dist_eq_norm] using h𝒢.dist_le_mul (embN c₁) (embN c₂)
      _ = (L : ℝ) * ‖c₁ - c₂‖ := by rw [← map_sub, embN.norm_map]
  obtain ⟨Φ, hin, hout, hΦ_approx, hΦ_pc⟩ :=
    exists_relu_multi_approx_lipschitz_cube L hB hδ hF_lip
  let G : FiniteRankNeuralOperator X Y :=
    { net := Φ
      encoder := fun i ↦ bX (eN (i.cast hin)).1
      decoder := fun j ↦ bY (eM (j.cast hout)).1 }
  have hG_in : G.inModes = N := by rw [FiniteRankNeuralOperator.inModes_def]; exact hin
  have hG_out : G.outModes = M := by rw [FiniteRankNeuralOperator.outModes_def]; exact hout
  have hG_pc : G.paramCount = Φ.paramCount := by rw [FiniteRankNeuralOperator.paramCount_def]
  refine ⟨G, hG_in, hG_out, ?_, hG_pc ▸ hΦ_pc⟩
  intro f hfK
  let x_in : Fin N → ℝ := fun i ↦ ⟪bX (eN i).1, f⟫_ℝ
  have hx_box : ∀ i : Fin N, |x_in i| ≤ B := fun i ↦
    (inner_basis_abs_le_norm bX (eN i).1 f).trans (hK_bdd f hfK)
  have hemb_eq : embN (WithLp.toLp 2 x_in) = bX.finiteProjection (N - 1) f := by
    change (bX.finiteInclusion (N - 1))
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eN) (WithLp.toLp 2 x_in)) =
      bX.finiteProjection (N - 1) f
    rw [bX.finiteInclusion_apply, bX.finiteProjection_apply,
      ← eN.sum_comp (fun idx : Fin ((N - 1) + 1) ↦
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eN) (WithLp.toLp 2 x_in)).ofLp idx • bX idx.1),
      ← eN.sum_comp (fun idx : Fin ((N - 1) + 1) ↦ bX.repr f idx.1 • bX idx.1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp [x_in, bX.repr_apply_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hdec_eq : G.eval f = bY.finiteInclusion (M - 1)
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eM)
        (WithLp.toLp 2 (Φ.realizeAt relu hin hout x_in))) := by
    rw [FiniteRankNeuralOperator.eval_apply, bY.finiteInclusion_apply]
    let eOut : Fin Φ.outDim ≃ Fin ((M - 1) + 1) := (finCongr hout).trans eM
    rw [← eOut.sum_comp (fun idx : Fin ((M - 1) + 1) ↦
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eM)
        (WithLp.toLp 2 (Φ.realizeAt relu hin hout x_in))) idx • bY idx.1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff : Φ.realize relu (fun i : Fin Φ.inDim ↦ ⟪G.encoder i, f⟫_ℝ) j =
        Φ.realizeAt relu hin hout x_in (j.cast hout) := by
      rw [ANN.realizeAt_apply]
      have harg : (fun i : Fin Φ.inDim ↦ ⟪G.encoder i, f⟫_ℝ) = castVec hin x_in := by
        ext i
        simp [G, x_in, castVec_apply]
      rw [harg]
      simp
    rw [hcoeff]
    have hidx : eM.symm (eOut j) = j.cast hout := Equiv.symm_apply_apply eM (j.cast hout)
    simp [G, eOut]
  have hQ_eq : bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)) =
      bY.finiteInclusion (M - 1)
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eM) (F_red (WithLp.toLp 2 x_in))) := by
    rw [← hemb_eq]
    dsimp [F_red, projM]
    have hsymm_id : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eM)
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eM.symm)
          ((bY.coordinateCutoff (M - 1)) (𝒢 (embN (WithLp.toLp 2 x_in))))) =
        (bY.coordinateCutoff (M - 1)) (𝒢 (embN (WithLp.toLp 2 x_in))) := by
      ext i
      simp [LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [hsymm_id, bY.finiteInclusion_coordinateCutoff]
  rw [hQ_eq, hdec_eq, ← map_sub, (bY.finiteInclusion (M - 1)).norm_map, ← map_sub,
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eM).norm_map]
  exact hΦ_approx x_in hx_box

/-- **Repaired Section 4 Quantitative Approximation Bound on Hilbert Spaces (`Section 4`,
Theorem 3 , `main.tex:219-319`)**:
given separable real Hilbert spaces `X, Y` with countable orthonormal bases `bX, bY`, an
`L`-Lipschitz operator `𝒢 : X → Y`, a bounded subset `K ⊆ X` (`‖f‖ ≤ B` for all `f ∈ K`), and
algebraic input and output basis-truncation decay rates `C_in * N^{-r_in}` and
`C_out * M^{-r_out}` on `K`, for every `ε > 0` there exists a `FiniteRankNeuralOperator X Y` `G`
achieving `‖𝒢 f - G.eval f‖ < ε` uniformly on `K`, with explicit parameter count bound determined
by the reduced modal dimensions `N = ⌈(6 L C_in / ε)^{1 / r_in}⌉ + 1` and
`M = ⌈(3 C_out / ε)^{1 / r_out}⌉ + 1`. -/
theorem repaired_quantitative_bound_hilbert_lipschitz
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (bX : HilbertBasis ℕ ℝ X) (bY : HilbertBasis ℕ ℝ Y)
    {L : ℝ≥0} {𝒢 : X → Y} (h𝒢 : LipschitzWith L 𝒢)
    {K : Set X} {B C_in C_out r_in r_out : ℝ}
    (hB : 0 ≤ B) (hCin : 0 ≤ C_in) (hCout : 0 ≤ C_out)
    (hrin : 0 < r_in) (hrout : 0 < r_out)
    (hK_bdd : ∀ f ∈ K, ‖f‖ ≤ B)
    (h_in_decay : ∀ N : ℕ, 1 ≤ N → ∀ f ∈ K,
      ‖f - bX.finiteProjection (N - 1) f‖ ≤ C_in * (N : ℝ) ^ (-r_in))
    (h_out_decay : ∀ M : ℕ, 1 ≤ M → ∀ f ∈ K,
      ‖𝒢 f - bY.finiteProjection (M - 1) (𝒢 f)‖ ≤ C_out * (M : ℝ) ^ (-r_out))
    {ε : ℝ} (hε : 0 < ε) :
    let N : ℕ := Nat.ceil ((6 * (L : ℝ) * C_in / ε) ^ (1 / r_in)) + 1
    let M : ℕ := Nat.ceil ((3 * C_out / ε) ^ (1 / r_out)) + 1
    ∃ G : FiniteRankNeuralOperator X Y,
      G.inModes = N ∧ G.outModes = M ∧
      (∀ f ∈ K, ‖𝒢 f - G.eval f‖ < ε) ∧
      (G.paramCount : ℝ) ≤
        2 * ((M : ℝ) + 1) ^ 2 *
          (28 * ((N : ℝ) + 1) ^ 2 *
            ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / (ε / 3)) : ℝ) + 1) ^ N) := by
  intro N M
  have hN_pos : 1 ≤ N := by dsimp [N]; omega
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  obtain ⟨G, hG_in, hG_out, hStep3_all, hG_pc⟩ :=
    exists_approx_of_fixed_truncation bX bY h𝒢 hB (by linarith : 0 < ε / 3) hK_bdd hN_pos hM_pos
  refine ⟨G, hG_in, hG_out, fun f hfK ↦ ?_, hG_pc⟩
  have hStep3 := hStep3_all f hfK
  have hStep1 : ‖𝒢 f - 𝒢 (bX.finiteProjection (N - 1) f)‖ ≤ ε / 6 := by
    have hLip1 : ‖𝒢 f - 𝒢 (bX.finiteProjection (N - 1) f)‖ ≤
        (L : ℝ) * ‖f - bX.finiteProjection (N - 1) f‖ := by
      simpa [dist_eq_norm] using h𝒢.dist_le_mul f (bX.finiteProjection (N - 1) f)
    have hdec1 : (L : ℝ) * C_in * (N : ℝ) ^ (-r_in) ≤ ε / 6 := by
      have hceil : (Nat.ceil ((6 * (L : ℝ) * C_in / ε) ^ (1 / r_in)) + 1 : ℝ) ≤ (N : ℝ) := by
        dsimp [N]; push_cast; linarith
      have hdiv_eq : (L : ℝ) * C_in / (ε / 6) = 6 * (L : ℝ) * C_in / ε := by field_simp [hε.ne']
      have h1 := ceil_rpow_decay_le (mul_nonneg L.coe_nonneg hCin) (by linarith : 0 < ε / 6) hrin
        (by simpa [hdiv_eq] using hceil)
      linarith [mul_assoc (L : ℝ) C_in ((N : ℝ) ^ (-r_in))]
    calc ‖𝒢 f - 𝒢 (bX.finiteProjection (N - 1) f)‖
        ≤ (L : ℝ) * ‖f - bX.finiteProjection (N - 1) f‖ := hLip1
      _ ≤ (L : ℝ) * (C_in * (N : ℝ) ^ (-r_in)) :=
          mul_le_mul_of_nonneg_left (h_in_decay N hN_pos f hfK) L.coe_nonneg
      _ = (L : ℝ) * C_in * (N : ℝ) ^ (-r_in) := by ring
      _ ≤ ε / 6 := hdec1
  have hStep2a : ‖𝒢 f - bY.finiteProjection (M - 1) (𝒢 f)‖ ≤ ε / 3 := by
    have hceil : (Nat.ceil ((3 * C_out / ε) ^ (1 / r_out)) + 1 : ℝ) ≤ (M : ℝ) := by
      dsimp [M]; push_cast; linarith
    have hdiv_eq : C_out / (ε / 3) = 3 * C_out / ε := by field_simp [hε.ne']
    exact (h_out_decay M hM_pos f hfK).trans
      (ceil_rpow_decay_le hCout (by linarith : 0 < ε / 3) hrout (by simpa [hdiv_eq] using hceil))
  have hStep2b :
      ‖bY.finiteProjection (M - 1) (𝒢 f) -
        bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f))‖ ≤ ε / 6 :=
    (finiteProjection_norm_sub_le bY (M - 1) (𝒢 f) (𝒢 (bX.finiteProjection (N - 1) f))).trans hStep1
  have htri :
      𝒢 f - G.eval f =
        (𝒢 f - bY.finiteProjection (M - 1) (𝒢 f)) +
        (bY.finiteProjection (M - 1) (𝒢 f) -
          bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f))) +
        (bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)) - G.eval f) := by
    abel
  calc ‖𝒢 f - G.eval f‖
      = ‖(𝒢 f - bY.finiteProjection (M - 1) (𝒢 f)) +
          (bY.finiteProjection (M - 1) (𝒢 f) -
            bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f))) +
          (bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)) - G.eval f)‖ := by
        rw [htri]
    _ ≤ ‖(𝒢 f - bY.finiteProjection (M - 1) (𝒢 f)) +
          (bY.finiteProjection (M - 1) (𝒢 f) -
            bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)))‖ +
        ‖bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)) - G.eval f‖ :=
      norm_add_le _ _
    _ ≤ ‖𝒢 f - bY.finiteProjection (M - 1) (𝒢 f)‖ +
        ‖bY.finiteProjection (M - 1) (𝒢 f) -
          bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f))‖ +
        ‖bY.finiteProjection (M - 1) (𝒢 (bX.finiteProjection (N - 1) f)) - G.eval f‖ := by
      gcongr
      exact norm_add_le _ _
    _ < ε / 3 + ε / 6 + ε / 3 := by linarith
    _ < ε := by linarith

/-- **Repaired Section 4 Quantitative Approximation Bound in Sobolev Spaces (`Section 4`,
Theorem 3 , `main.tex:219-319`)**:
specialization of `repaired_quantitative_bound_hilbert_lipschitz` to `L`-Lipschitz Sobolev
operators `𝒢 : H^s(Ω₁) → H^t(Ω₂)` with algebraic input and output basis-truncation decay rates. -/
theorem repaired_quantitative_bound_sobolev
    {d₁ d₂ : ℕ} {Ω₁ : Opens (EuclideanSpace ℝ (Fin d₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin d₂))} {s t : ℕ}
    (b₁ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₁ s))
    (b₂ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₂ t))
    {L : ℝ≥0} {𝒢 : HilbertSobolevSpace Ω₁ s → HilbertSobolevSpace Ω₂ t}
    (h𝒢 : LipschitzWith L 𝒢)
    {K : Set (HilbertSobolevSpace Ω₁ s)} {B C_in C_out r_in r_out : ℝ}
    (hB : 0 ≤ B) (hCin : 0 ≤ C_in) (hCout : 0 ≤ C_out)
    (hrin : 0 < r_in) (hrout : 0 < r_out)
    (hK_bdd : ∀ f ∈ K, ‖f‖ ≤ B)
    (h_in_decay : ∀ N : ℕ, 1 ≤ N → ∀ f ∈ K,
      ‖f - b₁.finiteProjection (N - 1) f‖ ≤ C_in * (N : ℝ) ^ (-r_in))
    (h_out_decay : ∀ M : ℕ, 1 ≤ M → ∀ f ∈ K,
      ‖𝒢 f - b₂.finiteProjection (M - 1) (𝒢 f)‖ ≤ C_out * (M : ℝ) ^ (-r_out))
    {ε : ℝ} (hε : 0 < ε) :
    let N : ℕ := Nat.ceil ((6 * (L : ℝ) * C_in / ε) ^ (1 / r_in)) + 1
    let M : ℕ := Nat.ceil ((3 * C_out / ε) ^ (1 / r_out)) + 1
    ∃ G : FiniteRankNeuralOperator (HilbertSobolevSpace Ω₁ s) (HilbertSobolevSpace Ω₂ t),
      G.inModes = N ∧ G.outModes = M ∧
      (∀ f ∈ K, ‖𝒢 f - G.eval f‖ < ε) ∧
      (G.paramCount : ℝ) ≤
        2 * ((M : ℝ) + 1) ^ 2 *
          (28 * ((N : ℝ) + 1) ^ 2 *
            ((Nat.ceil (4 * B * (L : ℝ) * (N : ℝ) * ((M : ℝ) + 1) / (ε / 3)) : ℝ) + 1) ^ N) :=
  repaired_quantitative_bound_hilbert_lipschitz b₁ b₂ h𝒢 hB hCin hCout hrin hrout
    hK_bdd h_in_decay h_out_decay hε

/-- **Exact `O(ε^{-1})` Parameter Complexity in the 1-Mode Finite-Rank Regime (`Section 4`,
`main.tex:219-319, 383, 748`)**: when `K ⊂ H^s(Ω₁)` lies in the 1-dimensional span of `b₁ 0`
with norm bound `B ≥ 0`, `𝒢 : H^s(Ω₁) → H^t(Ω₂)` is `L`-Lipschitz, and `𝒢 '' K` lies in the
span of the first `M₀ ≥ 1` output modes `{b₂ 0, ..., b₂ (M₀ - 1)}`, there is an explicit constant
`C > 0` such that for every `0 < ε ≤ 1`, a single-input-mode finite-rank ReLU neural operator `G`
achieves uniform error `< ε` on `K` with `(G.paramCount : ℝ) ≤ C * ε⁻¹`. -/
theorem repaired_quantitative_bound_one_mode_lipschitz
    {d₁ d₂ : ℕ} {Ω₁ : Opens (EuclideanSpace ℝ (Fin d₁))}
    {Ω₂ : Opens (EuclideanSpace ℝ (Fin d₂))} {s t : ℕ}
    (b₁ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₁ s))
    (b₂ : HilbertBasis ℕ ℝ (HilbertSobolevSpace Ω₂ t))
    {L : ℝ≥0} {𝒢 : HilbertSobolevSpace Ω₁ s → HilbertSobolevSpace Ω₂ t}
    (h𝒢 : LipschitzWith L 𝒢)
    {K : Set (HilbertSobolevSpace Ω₁ s)} {B : ℝ} {M₀ : ℕ}
    (hB : 0 ≤ B) (hM₀ : 1 ≤ M₀)
    (hK_bdd : ∀ f ∈ K, ‖f‖ ≤ B)
    (hK_one : ∀ f ∈ K, b₁.finiteProjection 0 f = f)
    (hG_fin : ∀ f ∈ K, b₂.finiteProjection (M₀ - 1) (𝒢 f) = 𝒢 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ G : FiniteRankNeuralOperator (HilbertSobolevSpace Ω₁ s) (HilbertSobolevSpace Ω₂ t),
        (∀ f ∈ K, ‖𝒢 f - G.eval f‖ < ε) ∧
        (G.paramCount : ℝ) ≤ C * ε⁻¹ := by
  let C : ℝ := 2 * ((M₀ : ℝ) + 1) ^ 2 * (112 * (4 * B * (L : ℝ) * ((M₀ : ℝ) + 1) + 2))
  refine ⟨C, by dsimp [C]; positivity, fun ε hε hε1 ↦ ?_⟩
  obtain ⟨G, _, _, happrox0, hpc⟩ :=
    exists_approx_of_fixed_truncation b₁ b₂ h𝒢 hB hε hK_bdd (le_refl 1) hM₀
  refine ⟨G, fun f hfK ↦ ?_, ?_⟩
  · have h1 := happrox0 f hfK
    rw [Nat.sub_self, hK_one f hfK, hG_fin f hfK] at h1
    exact h1
  · simp only [Nat.cast_one] at hpc
    have h1_le_inv : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have hceil_le : ((Nat.ceil (4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε) : ℝ) + 1) ^ 1 ≤
        (4 * B * (L : ℝ) * ((M₀ : ℝ) + 1) + 2) * ε⁻¹ := by
      rw [pow_one]
      have hnonneg : 0 ≤ 4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε := by positivity
      have hlt : (Nat.ceil (4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε) : ℝ) <
          4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε + 1 := Nat.ceil_lt_add_one hnonneg
      have hdiv : 4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε =
          (4 * B * (L : ℝ) * ((M₀ : ℝ) + 1)) * ε⁻¹ := by field_simp [hε.ne']
      linarith
    have hinner :
        28 * ((1 : ℝ) + 1) ^ 2 *
          ((Nat.ceil (4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε) : ℝ) + 1) ^ 1 ≤
        (112 * (4 * B * (L : ℝ) * ((M₀ : ℝ) + 1) + 2)) * ε⁻¹ := by
      calc 28 * ((1 : ℝ) + 1) ^ 2 *
            ((Nat.ceil (4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε) : ℝ) + 1) ^ 1
          = 112 * ((Nat.ceil (4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε) : ℝ) + 1) ^ 1 := by ring
        _ ≤ 112 * ((4 * B * (L : ℝ) * ((M₀ : ℝ) + 1) + 2) * ε⁻¹) := by linarith
        _ = (112 * (4 * B * (L : ℝ) * ((M₀ : ℝ) + 1) + 2)) * ε⁻¹ := by ring
    calc (G.paramCount : ℝ)
        ≤ 2 * ((M₀ : ℝ) + 1) ^ 2 *
            (28 * ((1 : ℝ) + 1) ^ 2 *
              ((Nat.ceil (4 * B * (L : ℝ) * 1 * ((M₀ : ℝ) + 1) / ε) : ℝ) + 1) ^ 1) := hpc
      _ ≤ 2 * ((M₀ : ℝ) + 1) ^ 2 *
            ((112 * (4 * B * (L : ℝ) * ((M₀ : ℝ) + 1) + 2)) * ε⁻¹) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C * ε⁻¹ := by dsimp [C]; ring

end RepairedQuantitativeBounds

/-! ### Joint Non-Vacuity Checks on `HilbertSobolevSpace unitIntervalOpen 1` -/

section JointNonVacuity

private lemma abs_relu_le_abs (t : ℝ) : |NeuralNetwork.relu t| ≤ |t| := by
  simpa [Real.dist_eq] using NeuralNetwork.lipschitzWith_relu.dist_le_mul t 0

/-- **Joint Non-Vacuity Check for `repaired_quantitative_bound_sobolev`**: on
`HilbertSobolevSpace unitIntervalOpen 1`, there exist a countable orthonormal basis `b`, a
nonempty infinite compact subset `K`, and a non-constant `3`-Lipschitz nonlinear operator
`𝒢 : H^1((0,1)) → H^1((0,1))` jointly satisfying every hypothesis of
`repaired_quantitative_bound_sobolev` (`B = 1`, `C_in = 1`, `C_out = 3`, `r_in = 1`, `r_out = 1`)
and delivering the repaired quantitative approximation bound for every `ε > 0`. -/
theorem exists_joint_witness_repaired_quantitative_bound_sobolev :
    ∃ (b : HilbertBasis ℕ ℝ (HilbertSobolevSpace unitIntervalOpen 1))
      (𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1)
      (K : Set (HilbertSobolevSpace unitIntervalOpen 1)),
      K.Nonempty ∧
      IsCompact K ∧
      (∀ f₀ ∈ K, ∃ f₁ ∈ K, f₁ ≠ f₀) ∧
      𝒢 (b 0) ≠ 0 ∧
      LipschitzWith (3 : ℝ≥0) 𝒢 ∧
      (∀ f ∈ K, ‖f‖ ≤ 1) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ f ∈ K,
        ‖f - b.finiteProjection (N - 1) f‖ ≤ 1 * (N : ℝ) ^ (-1 : ℝ)) ∧
      (∀ M : ℕ, 1 ≤ M → ∀ f ∈ K,
        ‖𝒢 f - b.finiteProjection (M - 1) (𝒢 f)‖ ≤ 3 * (M : ℝ) ^ (-1 : ℝ)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        let N : ℕ := Nat.ceil ((6 * ((3 : ℝ≥0) : ℝ) * 1 / ε) ^ (1 / (1 : ℝ))) + 1
        let M : ℕ := Nat.ceil ((3 * 3 / ε) ^ (1 / (1 : ℝ))) + 1
        ∃ G : FiniteRankNeuralOperator
            (HilbertSobolevSpace unitIntervalOpen 1)
            (HilbertSobolevSpace unitIntervalOpen 1),
          G.inModes = N ∧ G.outModes = M ∧
          (∀ f ∈ K, ‖𝒢 f - G.eval f‖ < ε) ∧
          (G.paramCount : ℝ) ≤
            2 * ((M : ℝ) + 1) ^ 2 *
              (28 * ((N : ℝ) + 1) ^ 2 *
                ((Nat.ceil (4 * 1 * ((3 : ℝ≥0) : ℝ) * (N : ℝ) * ((M : ℝ) + 1) /
                  (ε / 3)) : ℝ) + 1) ^ N)) := by
  obtain ⟨b⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace Nat.one_pos unitIntervalOpen_nonempty 1
  let u : ℕ → HilbertSobolevSpace unitIntervalOpen 1 := fun n ↦ ((n : ℝ) + 1)⁻¹ • b n
  let K : Set (HilbertSobolevSpace unitIntervalOpen 1) := insert 0 (Set.range u)
  let 𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1 :=
    fun f ↦ (2 : ℝ) • f + (NeuralNetwork.relu ⟪b 0, f⟫_ℝ) • b 1
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := by
    have hcoeff : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcoeff
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      b.orthonormal.1 n, mul_one]
  have hu01_ne : u 0 ≠ u 1 := by
    intro heq
    have hinner : ⟪b 0, u 0⟫_ℝ = ⟪b 0, u 1⟫_ℝ := congrArg (fun x ↦ ⟪b 0, x⟫_ℝ) heq
    simp only [u, Nat.cast_zero, zero_add, inv_one, one_smul, Nat.cast_one] at hinner
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow, inner_smul_right,
      b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero] at hinner
    exact one_ne_zero hinner
  have hG0_ne : 𝒢 (b 0) ≠ 0 := by
    intro heq
    have hinner : ⟪b 0, 𝒢 (b 0)⟫_ℝ = ⟪b 0, 0⟫_ℝ := congrArg (fun x ↦ ⟪b 0, x⟫_ℝ) heq
    simp only [𝒢, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 0, one_pow, b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero,
      add_zero, inner_zero_right] at hinner
    norm_num at hinner
  have hLip : LipschitzWith (3 : ℝ≥0) 𝒢 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : 𝒢 f - 𝒢 g =
        (2 : ℝ) • (f - g) +
          (NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ) • b 1 := by
      dsimp [𝒢]
      rw [smul_sub, sub_smul]
      abel
    have hrelu : |NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ| ≤ ‖f - g‖ := by
      have h1 : |NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ| ≤
          |⟪b 0, f⟫_ℝ - ⟪b 0, g⟫_ℝ| := by
        simpa [Real.dist_eq] using
          NeuralNetwork.lipschitzWith_relu.dist_le_mul ⟪b 0, f⟫_ℝ ⟪b 0, g⟫_ℝ
      rw [← inner_sub_right] at h1
      exact h1.trans (inner_basis_abs_le_norm b 0 (f - g))
    calc ‖𝒢 f - 𝒢 g‖
        = ‖(2 : ℝ) • (f - g) +
            (NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ) • b 1‖ := by
          rw [hdiff]
      _ ≤ ‖(2 : ℝ) • (f - g)‖ +
            ‖(NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ) • b 1‖ :=
          norm_add_le _ _
      _ = 2 * ‖f - g‖ + |NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            Real.norm_eq_abs, b.orthonormal.1 1]
      _ ≤ 2 * ‖f - g‖ + ‖f - g‖ := by linarith
      _ = ((3 : ℝ≥0) : ℝ) * ‖f - g‖ := by norm_num; ring
  have hK_bdd : ∀ f ∈ K, ‖f‖ ≤ 1 := by
    intro f hf
    rcases hf with rfl | ⟨n, rfl⟩
    · simp
    · dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
        b.orthonormal.1 n, mul_one]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
  have hu_tail : ∀ (K₀ : ℕ) (n : ℕ), 1 ≤ K₀ →
      ‖u n - b.finiteProjection (K₀ - 1) (u n)‖ ≤ (K₀ : ℝ) ^ (-1 : ℝ) := by
    intro K₀ n hK₀
    dsimp [u]
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
    by_cases hn : n < K₀
    · have hb0 : b n - b.finiteProjection (K₀ - 1) (b n) = 0 := by
        rw [b.finiteProjection_basis (K₀ - 1) n]
        simp [show n < (K₀ - 1) + 1 by omega]
      rw [hb0, norm_zero, mul_zero, Real.rpow_neg_one]
      positivity
    · have hb0 : b n - b.finiteProjection (K₀ - 1) (b n) = b n := by
        rw [b.finiteProjection_basis (K₀ - 1) n]
        simp [show ¬ (n < (K₀ - 1) + 1) by omega]
      rw [hb0, b.orthonormal.1 n, mul_one, Real.rpow_neg_one]
      exact inv_anti₀ (by exact_mod_cast hK₀) (by exact_mod_cast (by omega : K₀ ≤ n + 1))
  have hb1_tail : ∀ M : ℕ, 1 ≤ M →
      ‖b 1 - b.finiteProjection (M - 1) (b 1)‖ ≤ (M : ℝ) ^ (-1 : ℝ) := by
    intro M hM
    rcases Nat.eq_or_lt_of_le hM with rfl | hM2
    · rw [Nat.sub_self, b.finiteProjection_basis 0 1]
      simp [b.orthonormal.1 1]
    · rw [b.finiteProjection_basis (M - 1) 1]
      simp only [show 1 < (M - 1) + 1 by omega, ↓reduceIte, sub_self, norm_zero, Real.rpow_neg_one]
      positivity
  have h_in : ∀ N : ℕ, 1 ≤ N → ∀ f ∈ K,
      ‖f - b.finiteProjection (N - 1) f‖ ≤ 1 * (N : ℝ) ^ (-1 : ℝ) := by
    intro N hN f hf
    rcases hf with rfl | ⟨n, rfl⟩
    · rw [map_zero, sub_zero, norm_zero, one_mul, Real.rpow_neg_one]
      positivity
    · rw [one_mul]
      exact hu_tail N n hN
  have h_out : ∀ M : ℕ, 1 ≤ M → ∀ f ∈ K,
      ‖𝒢 f - b.finiteProjection (M - 1) (𝒢 f)‖ ≤ 3 * (M : ℝ) ^ (-1 : ℝ) := by
    intro M hM f hf
    rcases hf with rfl | ⟨n, rfl⟩
    · have hG0 : 𝒢 0 = 0 := by simp [𝒢]
      rw [hG0, map_zero, sub_zero, norm_zero, Real.rpow_neg_one]
      positivity
    · have hdecomp : 𝒢 (u n) - b.finiteProjection (M - 1) (𝒢 (u n)) =
          (2 : ℝ) • (u n - b.finiteProjection (M - 1) (u n)) +
            (NeuralNetwork.relu ⟪b 0, u n⟫_ℝ) • (b 1 - b.finiteProjection (M - 1) (b 1)) := by
        dsimp [𝒢]
        simp only [map_add, map_smul, smul_sub]
        abel
      have hcoef : |NeuralNetwork.relu ⟪b 0, u n⟫_ℝ| ≤ 1 :=
        (abs_relu_le_abs _).trans
          ((inner_basis_abs_le_norm b 0 (u n)).trans
            (hK_bdd (u n) (Set.mem_insert_of_mem _ (Set.mem_range_self n))))
      calc ‖𝒢 (u n) - b.finiteProjection (M - 1) (𝒢 (u n))‖
          = ‖(2 : ℝ) • (u n - b.finiteProjection (M - 1) (u n)) +
              (NeuralNetwork.relu ⟪b 0, u n⟫_ℝ) • (b 1 - b.finiteProjection (M - 1) (b 1))‖ := by
            rw [hdecomp]
        _ ≤ ‖(2 : ℝ) • (u n - b.finiteProjection (M - 1) (u n))‖ +
              ‖(NeuralNetwork.relu ⟪b 0, u n⟫_ℝ) • (b 1 - b.finiteProjection (M - 1) (b 1))‖ :=
            norm_add_le _ _
        _ = 2 * ‖u n - b.finiteProjection (M - 1) (u n)‖ +
              |NeuralNetwork.relu ⟪b 0, u n⟫_ℝ| * ‖b 1 - b.finiteProjection (M - 1) (b 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              Real.norm_eq_abs]
        _ ≤ 2 * (M : ℝ) ^ (-1 : ℝ) + 1 * (M : ℝ) ^ (-1 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left (hu_tail M n hM) (by norm_num))
              (mul_le_mul hcoef (hb1_tail M hM) (norm_nonneg _) zero_le_one)
        _ = 3 * (M : ℝ) ^ (-1 : ℝ) := by ring
  refine ⟨b, 𝒢, K, ⟨0, Set.mem_insert 0 _⟩, hu_lim.isCompact_insert_range, ?_, hG0_ne, hLip,
    hK_bdd, h_in, h_out, fun {ε} hε ↦ ?_⟩
  · intro f₀ _
    by_cases h0 : f₀ = u 0
    · exact ⟨u 1, Set.mem_insert_of_mem _ (Set.mem_range_self 1), fun h ↦ hu01_ne (h0 ▸ h.symm)⟩
    · exact ⟨u 0, Set.mem_insert_of_mem _ (Set.mem_range_self 0), fun h ↦ h0 h.symm⟩
  · exact repaired_quantitative_bound_sobolev b b hLip zero_le_one zero_le_one
      (by norm_num) zero_lt_one zero_lt_one hK_bdd h_in h_out hε

/-- **Joint Non-Vacuity Check for `repaired_quantitative_bound_one_mode_lipschitz`**: on
`HilbertSobolevSpace unitIntervalOpen 1`, there exist a countable orthonormal basis `b`, a
nonempty compact 1-mode segment `K`, and a non-constant `3`-Lipschitz nonlinear operator `𝒢` with
2-mode output image jointly satisfying every hypothesis of
`repaired_quantitative_bound_one_mode_lipschitz` (`B = 1`, `M₀ = 2`) and delivering the exact
`O(ε⁻¹)` parameter bound. -/
theorem exists_joint_witness_repaired_quantitative_bound_one_mode_lipschitz :
    ∃ (b : HilbertBasis ℕ ℝ (HilbertSobolevSpace unitIntervalOpen 1))
      (𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1)
      (K : Set (HilbertSobolevSpace unitIntervalOpen 1)),
      K.Nonempty ∧
      b 0 ∈ K ∧
      b 0 ≠ 0 ∧
      𝒢 (b 0) ≠ 0 ∧
      LipschitzWith (3 : ℝ≥0) 𝒢 ∧
      (∀ f ∈ K, ‖f‖ ≤ 1) ∧
      (∀ f ∈ K, b.finiteProjection 0 f = f) ∧
      (∀ f ∈ K, b.finiteProjection (2 - 1) (𝒢 f) = 𝒢 f) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ G : FiniteRankNeuralOperator
            (HilbertSobolevSpace unitIntervalOpen 1)
            (HilbertSobolevSpace unitIntervalOpen 1),
          (∀ f ∈ K, ‖𝒢 f - G.eval f‖ < ε) ∧
          (G.paramCount : ℝ) ≤ C * ε⁻¹) := by
  obtain ⟨b⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace Nat.one_pos unitIntervalOpen_nonempty 1
  let K : Set (HilbertSobolevSpace unitIntervalOpen 1) := (fun t : ℝ ↦ t • b 0) '' Icc 0 1
  let 𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1 :=
    fun f ↦ (NeuralNetwork.relu ⟪b 0, f⟫_ℝ) • b 0 + (2 * ⟪b 0, f⟫_ℝ) • b 1
  have hb0_mem : b 0 ∈ K := ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ (b 0)⟩
  have hb0_ne : b 0 ≠ 0 := by
    intro h0
    have hn := b.orthonormal.1 0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hG0_ne : 𝒢 (b 0) ≠ 0 := by
    intro h0
    have hinner : ⟪b 0, 𝒢 (b 0)⟫_ℝ = ⟪b 0, 0⟫_ℝ := congrArg (fun x ↦ ⟪b 0, x⟫_ℝ) h0
    simp only [𝒢, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 0, one_pow, NeuralNetwork.relu_eq_self_of_nonneg zero_le_one, mul_one,
      b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero, add_zero, inner_zero_right] at hinner
    exact one_ne_zero hinner
  have hLip : LipschitzWith (3 : ℝ≥0) 𝒢 := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : 𝒢 f - 𝒢 g =
        (NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ) • b 0 +
          (2 * ⟪b 0, f - g⟫_ℝ) • b 1 := by
      dsimp [𝒢]
      rw [sub_smul, inner_sub_right, mul_sub, sub_smul]
      abel
    have hrelu : |NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ| ≤ ‖f - g‖ := by
      have h1 : |NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ| ≤
          |⟪b 0, f⟫_ℝ - ⟪b 0, g⟫_ℝ| := by
        simpa [Real.dist_eq] using
          NeuralNetwork.lipschitzWith_relu.dist_le_mul ⟪b 0, f⟫_ℝ ⟪b 0, g⟫_ℝ
      rw [← inner_sub_right] at h1
      exact h1.trans (inner_basis_abs_le_norm b 0 (f - g))
    have h2abs : |2 * ⟪b 0, f - g⟫_ℝ| = 2 * |⟪b 0, f - g⟫_ℝ| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    calc ‖𝒢 f - 𝒢 g‖
        = ‖(NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ) • b 0 +
            (2 * ⟪b 0, f - g⟫_ℝ) • b 1‖ := by rw [hdiff]
      _ ≤ ‖(NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ) • b 0‖ +
            ‖(2 * ⟪b 0, f - g⟫_ℝ) • b 1‖ := norm_add_le _ _
      _ = |NeuralNetwork.relu ⟪b 0, f⟫_ℝ - NeuralNetwork.relu ⟪b 0, g⟫_ℝ| * 1 +
            2 * |⟪b 0, f - g⟫_ℝ| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h2abs,
            b.orthonormal.1 0, b.orthonormal.1 1]
      _ ≤ ‖f - g‖ + 2 * ‖f - g‖ := by
          have := inner_basis_abs_le_norm b 0 (f - g)
          linarith
      _ = ((3 : ℝ≥0) : ℝ) * ‖f - g‖ := by norm_num; ring
  have hK_bdd : ∀ f ∈ K, ‖f‖ ≤ 1 := by
    rintro f ⟨t, ht, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, b.orthonormal.1 0, mul_one]
    exact ht.2
  have hK_one : ∀ f ∈ K, b.finiteProjection 0 f = f := by
    rintro f ⟨t, _, rfl⟩
    rw [map_smul, b.finiteProjection_basis 0 0]
    simp
  have hG_fin : ∀ f ∈ K, b.finiteProjection (2 - 1) (𝒢 f) = 𝒢 f := by
    intro f _
    dsimp [𝒢]
    rw [map_add, map_smul, map_smul, b.finiteProjection_basis 1 0, b.finiteProjection_basis 1 1]
    simp
  refine ⟨b, 𝒢, K, ⟨b 0, hb0_mem⟩, hb0_mem, hb0_ne, hG0_ne, hLip, hK_bdd, hK_one, hG_fin, ?_⟩
  exact repaired_quantitative_bound_one_mode_lipschitz b b hLip zero_le_one
    (by decide : 1 ≤ 2) hK_bdd hK_one hG_fin

end JointNonVacuity

end Papers.arxiv_2605_08170
