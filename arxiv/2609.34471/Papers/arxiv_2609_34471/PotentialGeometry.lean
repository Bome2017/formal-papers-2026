module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34471.ScalarPotential
public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Potential Geometry, Rounding, Capped Trace, and Hessian Formulas

Formalization of the nearest-sign rounding lemma, the capped trace dimension bound, and the
second-derivative formula along orthogonal directions for the reciprocal-sinh potential from
Section 3 of Victor Reis and Zhao Song, *Three Standard Deviations Suffice While One Does Not*
(`arXiv:2609.34471v1`), under standard Lean axioms.

## Main declarations

- **Residual norm & rounding**: `Papers.arxiv_2609_34471.residualSq`,
  `Papers.arxiv_2609_34471.residualSq_zero`, `Papers.arxiv_2609_34471.residualSq_nonneg`,
  `Papers.arxiv_2609_34471.residualSq_line`, `Papers.arxiv_2609_34471.nearestSignRound`,
  `Papers.arxiv_2609_34471.isSignVector_nearestSignRound`,
  `Papers.arxiv_2609_34471.sum_abs_nearestSignRound_sub_le_residualSq`,
  `Papers.arxiv_2609_34471.norm_mulVec_nearestSignRound_le`.
- **Capped trace bound**: `Papers.arxiv_2609_34471.dim_subspace_le_capped_sum`.
- **Smooth potential & directional Hessian**: `Papers.arxiv_2609_34471.smoothPotential`,
  `Papers.arxiv_2609_34471.smoothPotentialLineDeriv`,
  `Papers.arxiv_2609_34471.hasDerivAt_smoothPotential_line_near_zero`,
  `Papers.arxiv_2609_34471.hasDerivAt_smoothPotentialLineDeriv_zero`,
  `Papers.arxiv_2609_34471.second_deriv_smoothPotential`,
  `Papers.arxiv_2609_34471.quadratic_lower_bound_of_isLocalMin_smoothPotential`.

## Source correspondence

- `zhao_victor_spencer_single.tex` (`arXiv:2609.34471v1`,
  lines 289–306 and 626–723):
  - Section 3, Lemma (`\label{lem:sinh_rounding}`, lines 289–306): `residualSq`,
    `nearestSignRound`, `sum_abs_nearestSignRound_sub_le_residualSq`,
    `norm_mulVec_nearestSignRound_le`.
  - Section 3.2, Lemma (`\label{lem:sinh_capped_trace}`, lines 630–662):
    `dim_subspace_le_capped_sum`.
  - Section 3.3, Lemma (`\label{lem:sinh_hessian}`, Eq. `\label{eq:sinh_hessian}`, lines 664–723):
    `smoothPotential`, `smoothPotentialLineDeriv`,
    `hasDerivAt_smoothPotential_line_near_zero`, `hasDerivAt_smoothPotentialLineDeriv_zero`,
    `second_deriv_smoothPotential`, `quadratic_lower_bound_of_isLocalMin_smoothPotential`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34471

/-! ### 1. Residual Norm and Nearest-Sign Rounding -/

section Rounding

/-- Residual squared distance $R(z) = n - \|z\|_2^2$ of $z \in \mathbb{R}^n$ to the vertices
of $[-1, 1]^n$. -/
def residualSq {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  (n : ℝ) - ∑ j : Fin n, z j ^ 2

/-- Definitional unfolding of `residualSq`. -/
lemma residualSq_def {n : ℕ} (z : Fin n → ℝ) :
    residualSq z = (n : ℝ) - ∑ j : Fin n, z j ^ 2 :=
  rfl

/-- At the origin $0 \in \mathbb{R}^n$, `residualSq` equals $n$. -/
lemma residualSq_zero {n : ℕ} :
    residualSq (fun _ : Fin n ↦ (0 : ℝ)) = n := by
  simp [residualSq_def]

/-- For every point $z \in [-1, 1]^n$, `residualSq z` is nonnegative. -/
lemma residualSq_nonneg {n : ℕ} {z : Fin n → ℝ} (hz : ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ residualSq z := by
  rw [residualSq_def, sub_nonneg]
  calc ∑ j : Fin n, z j ^ 2
      ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have ⟨h1, h2⟩ := hz j; nlinarith
    _ = n := by simp

/-- Along a line $z + \lambda v$ with $v \perp z$, `residualSq` decreases quadratically as
$R(z + \lambda v) = R(z) - \lambda^2 \|v\|_2^2$. -/
lemma residualSq_line {n : ℕ} {z v : Fin n → ℝ} (horth : ∑ j, z j * v j = 0) (lam : ℝ) :
    residualSq (z + lam • v) = residualSq z - lam ^ 2 * ∑ j, v j ^ 2 := by
  rw [residualSq_def, residualSq_def]
  have hsum : ∑ j : Fin n, (z + lam • v) j ^ 2 =
      ∑ j : Fin n, z j ^ 2 + 2 * lam * ∑ j : Fin n, z j * v j +
        lam ^ 2 * ∑ j : Fin n, v j ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hpt : ∀ j : Fin n, (z j + lam * v j) ^ 2 =
        z j ^ 2 + 2 * lam * (z j * v j) + lam ^ 2 * v j ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, horth]
  ring

/-- Nearest-sign rounding of $z \in \mathbb{R}^n$, setting coordinate $j$ to $1$ if $z_j \ge 0$
and $-1$ otherwise. -/
noncomputable def nearestSignRound {n : ℕ} (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  if 0 ≤ z j then 1 else -1

/-- Function-level definitional unfolding of `nearestSignRound`. -/
lemma nearestSignRound_def {n : ℕ} (z : Fin n → ℝ) :
    nearestSignRound z = fun j ↦ if 0 ≤ z j then 1 else -1 :=
  rfl

/-- Pointwise evaluation formula for `nearestSignRound`. -/
@[simp, grind =]
lemma nearestSignRound_apply {n : ℕ} (z : Fin n → ℝ) (j : Fin n) :
    nearestSignRound z j = if 0 ≤ z j then 1 else -1 :=
  rfl

/-- Nearest-sign rounding always yields a $\{-1, 1\}$-valued sign vector. -/
lemma isSignVector_nearestSignRound {n : ℕ} (z : Fin n → ℝ) :
    Discrepancy.IsSignVector (nearestSignRound z) := fun j ↦ by
  rw [nearestSignRound_apply]; split_ifs <;> simp

/-- For $z \in [-1, 1]^n$, the $\ell_1$ rounding error $\sum_j |x_j - z_j|$ is at most
`residualSq z`. -/
lemma sum_abs_nearestSignRound_sub_le_residualSq {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin n, |nearestSignRound z j - z j| ≤ residualSq z := by
  rw [residualSq_def, show (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hm1, hp1⟩ := hz j
  rw [nearestSignRound_apply]
  split_ifs with h0
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · push Not at h0; rw [abs_of_nonpos (by linarith)]; nlinarith

/-- Nearest-sign rounding inequality: for $A \in [-1, 1]^{d \times n}$ and $z \in [-1, 1]^n$,
$\|A x\|_\infty \le \|A z\|_\infty + R(z)$ where $x$ is `nearestSignRound z`. -/
theorem norm_mulVec_nearestSignRound_le {d n : ℕ} {A : Matrix (Fin d) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1) {z : Fin n → ℝ}
    (hz : ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1) :
    ‖A.mulVec (nearestSignRound z)‖ ≤ ‖A.mulVec z‖ + residualSq z := by
  have hdiff : ‖A.mulVec (nearestSignRound z - z)‖ ≤ ∑ j : Fin n, |nearestSignRound z j - z j| := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, A i j * (nearestSignRound z - z) j|
        ≤ ∑ j : Fin n, |A i j * (nearestSignRound z - z) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, |nearestSignRound z j - z j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, Pi.sub_apply]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (hA i j))
  calc ‖A.mulVec (nearestSignRound z)‖
      = ‖A.mulVec z + A.mulVec (nearestSignRound z - z)‖ := by
        rw [Matrix.mulVec_sub, add_sub_cancel]
    _ ≤ ‖A.mulVec z‖ + ‖A.mulVec (nearestSignRound z - z)‖ := norm_add_le _ _
    _ ≤ ‖A.mulVec z‖ + ∑ j : Fin n, |nearestSignRound z j - z j| := by gcongr
    _ ≤ ‖A.mulVec z‖ + residualSq z := by
        gcongr; exact sum_abs_nearestSignRound_sub_le_residualSq hz

end Rounding

/-! ### 2. Capped Trace Dimension Bound -/

section CappedTrace

/-- Capped trace bound: if $A \in [-1, 1]^{m \times n}$, $V \subseteq \mathbb{R}^n$ is supported
on $J$, and weights $w_i \ge 0$ satisfy $\sum_i w_i \langle a_i, v\rangle^2 \ge L \|v\|_2^2$ on
$V$ with $L > 0$, then $\dim V \le \frac{|J|}{L} \sum_{i=1}^m \min(w_i, L / |J|)$. -/
theorem dim_subspace_le_capped_sum {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : Finset (Fin n))
    (hsupp : ∀ v ∈ V, ∀ j : Fin n, j ∉ J → v.ofLp j = 0)
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {L : ℝ} (hL : 0 < L)
    (hcurv : ∀ v ∈ V,
      L * ‖v‖ ^ 2 ≤ ∑ i : Fin m, w i * (inner ℝ (WithLp.toLp 2 (A i)) v) ^ 2) :
    (Module.finrank ℝ V : ℝ) ≤
      ((J.card : ℝ) / L) * ∑ i : Fin m, min (w i) (L / (J.card : ℝ)) := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have hV : V = ⊥ := eq_bot_iff.mpr fun v hv ↦
      PiLp.ext fun j ↦ hsupp v hv j (Finset.notMem_empty j)
    simp [hV]
  · have hJ_pos : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJ.card_pos
    let H : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ L / (J.card : ℝ) ≤ w i
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      V ⊓ ⨅ i ∈ H, LinearMap.ker (innerSL ℝ (WithLp.toLp 2 (A i))).toLinearMap
    let T : V →ₗ[ℝ] (H → ℝ) :=
      { toFun := fun v i ↦ inner ℝ (WithLp.toLp 2 (A i.1)) v.1
        map_add' := fun u v ↦ by ext i; simp [inner_add_right]
        map_smul' := fun r v ↦ by ext i; simp [inner_smul_right] }
    have hker_eq : Submodule.map V.subtype (LinearMap.ker T) = W := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right, Submodule.mem_inf, Submodule.mem_iInf,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, W, T]
      exact ⟨fun ⟨hxV, hT⟩ ↦ ⟨hxV, fun i hi ↦ congr_fun hT ⟨i, hi⟩⟩,
        fun ⟨hxV, hxH⟩ ↦ ⟨hxV, funext fun i ↦ hxH i.1 i.2⟩⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker T) = Module.finrank ℝ W := by
      rw [← hker_eq]
      exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective
        (LinearMap.ker T)).finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hrange : Module.finrank ℝ (LinearMap.range T) ≤ H.card :=
      (Submodule.finrank_le (LinearMap.range T)).trans_eq
        (by simp [Module.finrank_fintype_fun_eq_card])
    have hdimV : (Module.finrank ℝ V : ℝ) ≤ (Module.finrank ℝ W : ℝ) + (H.card : ℝ) := by
      exact_mod_cast (show Module.finrank ℝ V ≤ Module.finrank ℝ W + H.card by omega)
    let b := stdOrthonormalBasis ℝ W
    let u : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ (Fin n) := fun ℓ ↦ (b ℓ).1
    have hu_mem_W : ∀ ℓ, u ℓ ∈ W := fun ℓ ↦ (b ℓ).2
    have hu_mem_V : ∀ ℓ, u ℓ ∈ V := fun ℓ ↦ (Submodule.mem_inf.mp (hu_mem_W ℓ)).1
    have hu_ker : ∀ ℓ, ∀ i ∈ H, inner ℝ (WithLp.toLp 2 (A i)) (u ℓ) = 0 := fun ℓ i hi ↦ by
      have hmem := (Submodule.mem_inf.mp (hu_mem_W ℓ)).2
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply] at hmem
      exact hmem i hi
    have hu_norm : ∀ ℓ, ‖u ℓ‖ = 1 := fun ℓ ↦
      (Submodule.norm_coe (b ℓ)).trans (b.orthonormal.1 ℓ)
    have hu_orth : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun ℓ₁ ℓ₂ ↦ by
      simpa only [u, Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal ℓ₁ ℓ₂
    have hℓ_bound : ∀ ℓ, L ≤ ∑ i ∈ Finset.univ.filter (· ∉ H),
        w i * (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2 := fun ℓ ↦ by
      have hcurv_ℓ := hcurv (u ℓ) (hu_mem_V ℓ)
      rw [hu_norm ℓ, one_pow, mul_one,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)] at hcurv_ℓ
      have hH_zero : ∑ i ∈ Finset.univ.filter (· ∈ H),
          w i * (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hu_ker ℓ i (Finset.mem_filter.mp hi).2, sq, mul_zero, mul_zero]
      linarith
    have hW_sum : (Module.finrank ℝ W : ℝ) * L ≤ ∑ i ∈ Finset.univ.filter (· ∉ H),
        w i * ∑ ℓ : Fin (Module.finrank ℝ W), (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2 := by
      calc (Module.finrank ℝ W : ℝ) * L
          = ∑ _ℓ : Fin (Module.finrank ℝ W), L := by simp
        _ ≤ ∑ ℓ, ∑ i ∈ Finset.univ.filter (· ∉ H),
              w i * (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ hℓ_bound ℓ
        _ = ∑ i ∈ Finset.univ.filter (· ∉ H), ∑ ℓ : Fin (Module.finrank ℝ W),
              w i * (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
    have hbessel : ∀ i : Fin m,
        ∑ ℓ : Fin (Module.finrank ℝ W), (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2 ≤
          (J.card : ℝ) := fun i ↦ by
      let aJ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j ∈ J then A i j else 0
      have hinner_eq : ∀ ℓ, inner ℝ (WithLp.toLp 2 (A i)) (u ℓ) = inner ℝ (u ℓ) aJ := fun ℓ ↦ by
        rw [real_inner_comm]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [← Finset.sum_subset (Finset.subset_univ J),
          ← Finset.sum_subset (Finset.subset_univ J)]
        · exact Finset.sum_congr rfl fun j hj ↦ by simp [aJ, hj]
        · intro j _ hj; simp [aJ, hj]
        · intro j _ hj; simp [hsupp (u ℓ) (hu_mem_V ℓ) j hj]
      have hnorm_aJ : ‖aJ‖ ^ 2 ≤ (J.card : ℝ) := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, aJ]
        calc ∑ j : Fin n, (if j ∈ J then A i j else 0) ^ 2
            = ∑ j ∈ J, A i j ^ 2 := by
              rw [← Finset.sum_subset (Finset.subset_univ J)]
              · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
              · intro j _ hj; simp [hj]
          _ ≤ ∑ _j ∈ J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have ⟨h1, h2⟩ := hA i j; nlinarith
          _ = J.card := by simp
      calc ∑ ℓ : Fin (Module.finrank ℝ W), (inner ℝ (WithLp.toLp 2 (A i)) (u ℓ)) ^ 2
          = ∑ ℓ : Fin (Module.finrank ℝ W), ‖inner ℝ (u ℓ) aJ‖ ^ 2 :=
            Finset.sum_congr rfl fun ℓ _ ↦ by rw [hinner_eq ℓ, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖aJ‖ ^ 2 := hu_orth.sum_inner_products_le aJ (s := Finset.univ)
        _ ≤ J.card := hnorm_aJ
    have hW_cap : (Module.finrank ℝ W : ℝ) * L ≤
        (J.card : ℝ) * ∑ i ∈ Finset.univ.filter (· ∉ H), w i := by
      calc (Module.finrank ℝ W : ℝ) * L
          ≤ ∑ i ∈ Finset.univ.filter (· ∉ H), w i * (J.card : ℝ) :=
            hW_sum.trans (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hbessel i) (hw i))
        _ = (J.card : ℝ) * ∑ i ∈ Finset.univ.filter (· ∉ H), w i := by
            rw [← Finset.sum_mul, mul_comm]
    have hsplit : ∑ i : Fin m, min (w i) (L / (J.card : ℝ)) =
        (H.card : ℝ) * (L / (J.card : ℝ)) + ∑ i ∈ Finset.univ.filter (· ∉ H), w i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
      congr 1
      · rw [show Finset.univ.filter (· ∈ H) = H by ext i; simp]
        calc ∑ i ∈ H, min (w i) (L / (J.card : ℝ))
            = ∑ _i ∈ H, (L / (J.card : ℝ)) :=
              Finset.sum_congr rfl fun i hi ↦ min_eq_right (Finset.mem_filter.mp hi).2
          _ = (H.card : ℝ) * (L / (J.card : ℝ)) := by simp
      · refine Finset.sum_congr rfl fun i hi ↦ min_eq_left ?_
        by_contra! hlt
        exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt.le⟩)
    rw [hsplit, mul_add]
    have hcancel : ((J.card : ℝ) / L) * ((H.card : ℝ) * (L / (J.card : ℝ))) = (H.card : ℝ) := by
      field_simp
    have hW_div : (Module.finrank ℝ W : ℝ) ≤
        ((J.card : ℝ) / L) * ∑ i ∈ Finset.univ.filter (· ∉ H), w i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL]
      exact hW_cap
    linarith

end CappedTrace

/-! ### 3. Second Derivative Formula for the Smooth Potential -/

section SmoothPotentialHessian

/-- The smooth reciprocal-sinh potential $\Phi(z) = \frac{1}{s(z)} \sum_{i=1}^m \phi\!\left(
\frac{\Delta - \langle a_i, z\rangle}{\sqrt{s(z)}}\right)$ with $s(z) = R(z) - 4$. -/
noncomputable def smoothPotential {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  (1 / (residualSq z - 4)) *
    ∑ i : Fin m, phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4))

/-- Definitional unfolding of `smoothPotential`. -/
lemma smoothPotential_def {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ) (z : Fin n → ℝ) :
    smoothPotential a Δ z = (1 / (residualSq z - 4)) *
      ∑ i : Fin m, phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) :=
  rfl

/-- Explicit directional first derivative of $\lambda \mapsto \Phi(z + \lambda v)$. -/
noncomputable def smoothPotentialLineDeriv {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    (z v : Fin n → ℝ) (lam : ℝ) : ℝ :=
  let s := residualSq (z + lam • v) - 4
  let ds := -2 * ∑ j : Fin n, (z j + lam * v j) * v j
  (-ds / s ^ 2) *
      ∑ i : Fin m, phi ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) / Real.sqrt s) +
    (1 / s) * ∑ i : Fin m,
      deriv phi ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) / Real.sqrt s) *
        ((-(∑ j : Fin n, a i j * v j)) / Real.sqrt s -
          ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) * ds) / (2 * s * Real.sqrt s))

/-- Definitional unfolding of `smoothPotentialLineDeriv`. -/
lemma smoothPotentialLineDeriv_def {m n : ℕ} (a : Fin m → Fin n → ℝ) (Δ : ℝ)
    (z v : Fin n → ℝ) (lam : ℝ) :
    smoothPotentialLineDeriv a Δ z v lam =
      let s := residualSq (z + lam • v) - 4
      let ds := -2 * ∑ j : Fin n, (z j + lam * v j) * v j
      (-ds / s ^ 2) *
          ∑ i : Fin m, phi ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) / Real.sqrt s) +
        (1 / s) * ∑ i : Fin m,
          deriv phi ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) / Real.sqrt s) *
            ((-(∑ j : Fin n, a i j * v j)) / Real.sqrt s -
              ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) * ds) / (2 * s * Real.sqrt s)) :=
  rfl

private lemma hasDerivAt_residualSq_sub_four {n : ℕ} (z v : Fin n → ℝ) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ residualSq (z + t • v) - 4)
      (-2 * ∑ j : Fin n, (z j + lam * v j) * v j) lam := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, (z j + t * v j) ^ 2)
      (∑ j : Fin n, 2 * (z j + lam * v j) * v j) lam :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ z j + t * v j) (v j) lam := by
        simpa using ((hasDerivAt_id' lam).mul_const (v j)).const_add (z j)
      convert hlin.pow 2 using 1; ring
  convert (hsum.const_sub (n : ℝ)).sub_const 4 using 1
  · ext t; simp [residualSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp_rw [mul_assoc, ← Finset.mul_sum]; ring

private lemma hasDerivAt_rowGap {n : ℕ} (ai : Fin n → ℝ) (Δ : ℝ) (z v : Fin n → ℝ) (lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Δ - ∑ j : Fin n, ai j * (z j + t * v j))
      (-(∑ j : Fin n, ai j * v j)) lam := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, ai j * (z j + t * v j))
      (∑ j : Fin n, ai j * v j) lam :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ z j + t * v j) (v j) lam := by
        simpa using ((hasDerivAt_id' lam).mul_const (v j)).const_add (z j)
      exact hlin.const_mul (ai j)
  exact hsum.const_sub Δ

private lemma gap_div_sqrt_deriv_alg {s r g g' ds : ℝ} (hs : s ≠ 0) (hr : r ≠ 0)
    (hsq : r ^ 2 = s) :
    (g' * r - g * (ds / (2 * r))) / r ^ 2 = g' / r - (g * ds) / (2 * s * r) := by
  field_simp; rw [hsq]; ring

private lemma deriv_prod_qTerm_alg {s r g aiv V2 dphi d2phi : ℝ} (hs : s ≠ 0) (hr : r ≠ 0)
    (hsq : r ^ 2 = s) :
    (d2phi * (-aiv / r)) * (-aiv / r) + dphi * ((g * V2) / (s * r)) =
      d2phi * (aiv ^ 2 / s) + dphi * ((g * V2) / (s * r)) := by
  field_simp; rw [← hsq]; ring

private lemma hessian_term_alg {s r g aiv V2 phi_q dphi d2phi : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    (1 / s ^ 2) * (d2phi * aiv ^ 2) - (1 / s ^ 2) * ((-(g / r) * dphi - 2 * phi_q) * V2) =
      ((2 * V2) / s ^ 2) * phi_q +
        (1 / s) * (d2phi * (aiv ^ 2 / s) + dphi * ((g * V2) / (s * r))) := by
  field_simp; ring

private lemma hasDerivAt_gap_div_sqrt {n : ℕ} (ai : Fin n → ℝ) (Δ : ℝ) (z v : Fin n → ℝ)
    {lam : ℝ} (hs : 0 < residualSq (z + lam • v) - 4) :
    HasDerivAt
      (fun t : ℝ ↦ (Δ - ∑ j : Fin n, ai j * (z j + t * v j)) /
        Real.sqrt (residualSq (z + t • v) - 4))
      ((-(∑ j : Fin n, ai j * v j)) / Real.sqrt (residualSq (z + lam • v) - 4) -
        ((Δ - ∑ j : Fin n, ai j * (z j + lam * v j)) *
          (-2 * ∑ j : Fin n, (z j + lam * v j) * v j)) /
          (2 * (residualSq (z + lam • v) - 4) * Real.sqrt (residualSq (z + lam • v) - 4)))
      lam := by
  have hsqrt_pos : 0 < Real.sqrt (residualSq (z + lam • v) - 4) := Real.sqrt_pos.mpr hs
  have hden := (hasDerivAt_residualSq_sub_four z v lam).sqrt hs.ne'
  convert (hasDerivAt_rowGap ai Δ z v lam).fun_div hden hsqrt_pos.ne' using 1
  exact (gap_div_sqrt_deriv_alg hs.ne' hsqrt_pos.ne' (Real.sq_sqrt hs.le)).symm

private lemma hasDerivAt_smoothPotential_line_at {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (Δ : ℝ) (z v : Fin n → ℝ) {lam : ℝ} (hs : 0 < residualSq (z + lam • v) - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * (z j + lam * v j) < Δ) :
    HasDerivAt (fun t : ℝ ↦ smoothPotential a Δ (z + t • v))
      (smoothPotentialLineDeriv a Δ z v lam) lam := by
  have hsqrt_pos : 0 < Real.sqrt (residualSq (z + lam • v) - 4) := Real.sqrt_pos.mpr hs
  have hinvS : HasDerivAt (fun t : ℝ ↦ 1 / (residualSq (z + t • v) - 4))
      (-(-2 * ∑ j : Fin n, (z j + lam * v j) * v j) /
        (residualSq (z + lam • v) - 4) ^ 2) lam := by
    convert (hasDerivAt_const lam (1 : ℝ)).fun_div
      (hasDerivAt_residualSq_sub_four z v lam) hs.ne' using 1
    ring
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin m, phi ((Δ - ∑ j : Fin n, a i j * (z j + t * v j)) /
        Real.sqrt (residualSq (z + t • v) - 4)))
      (∑ i : Fin m,
        deriv phi ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) /
          Real.sqrt (residualSq (z + lam • v) - 4)) *
          ((-(∑ j : Fin n, a i j * v j)) / Real.sqrt (residualSq (z + lam • v) - 4) -
            ((Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) *
              (-2 * ∑ j : Fin n, (z j + lam * v j) * v j)) /
              (2 * (residualSq (z + lam • v) - 4) *
                Real.sqrt (residualSq (z + lam • v) - 4)))) lam := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hq_pos : 0 < (Δ - ∑ j : Fin n, a i j * (z j + lam * v j)) /
        Real.sqrt (residualSq (z + lam • v) - 4) := div_pos (sub_pos.mpr (hgap i)) hsqrt_pos
    simpa only [Function.comp_def] using
      ((hasDerivAt_phi hq_pos).differentiableAt.hasDerivAt).comp lam
        (hasDerivAt_gap_div_sqrt (a i) Δ z v hs)
  convert hinvS.fun_mul hsum using 1
  · ext t; simp [smoothPotential_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rw [smoothPotentialLineDeriv_def]

/-- In a neighborhood of `0`, the smooth potential along `lam ↦ z + lam • v` has derivative
`smoothPotentialLineDeriv a Δ z v lam` whenever `0 < residualSq z - 4` and all row gaps at `z`
are positive. -/
theorem hasDerivAt_smoothPotential_line_near_zero {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (Δ : ℝ) {z : Fin n → ℝ} (v : Fin n → ℝ) (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ) :
    ∀ᶠ lam in nhds (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ smoothPotential a Δ (z + t • v))
        (smoothPotentialLineDeriv a Δ z v lam) lam := by
  have hcont_s : Continuous (fun lam : ℝ ↦ residualSq (z + lam • v) - 4) := by
    have hEq : (fun lam : ℝ ↦ residualSq (z + lam • v) - 4) =
        fun lam ↦ (n : ℝ) - ∑ j : Fin n, (z j + lam * v j) ^ 2 - 4 := by
      ext lam; simp [residualSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEq]; fun_prop
  have hev_s : ∀ᶠ lam in nhds (0 : ℝ), 0 < residualSq (z + lam • v) - 4 :=
    hcont_s.continuousAt.eventually (Ioi_mem_nhds (by simpa using hs))
  have hev_gap : ∀ᶠ lam in nhds (0 : ℝ),
      ∀ i : Fin m, ∑ j : Fin n, a i j * (z j + lam * v j) < Δ := by
    rw [Filter.eventually_all]
    intro i
    have hcont_g : Continuous (fun lam : ℝ ↦ ∑ j : Fin n, a i j * (z j + lam * v j)) := by fun_prop
    exact hcont_g.continuousAt.eventually (Iio_mem_nhds (by simpa using hgap i))
  filter_upwards [hev_s, hev_gap] with lam hlam_s hlam_gap
  exact hasDerivAt_smoothPotential_line_at a Δ z v hlam_s hlam_gap

/-- Derivative of `smoothPotentialLineDeriv a Δ z v` at `0` for any orthogonal direction
`v ⊥ z`. -/
theorem hasDerivAt_smoothPotentialLineDeriv_zero {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (Δ : ℝ) {z v : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ)
    (horth : ∑ j : Fin n, z j * v j = 0) :
    HasDerivAt (smoothPotentialLineDeriv a Δ z v)
      ((1 / (residualSq z - 4) ^ 2) *
        (∑ i : Fin m,
          deriv (deriv phi) ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
            (∑ j : Fin n, a i j * v j) ^ 2 -
          ∑ i : Fin m,
            psi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
              ∑ j : Fin n, v j ^ 2)) 0 := by
  let s0 : ℝ := residualSq z - 4
  let V2 : ℝ := ∑ j : Fin n, v j ^ 2
  let sFun : ℝ → ℝ := fun t ↦ residualSq (z + t • v) - 4
  let dsFun : ℝ → ℝ := fun t ↦ -2 * ∑ j : Fin n, (z j + t * v j) * v j
  let gFun : Fin m → ℝ → ℝ := fun i t ↦ Δ - ∑ j : Fin n, a i j * (z j + t * v j)
  let qFun : Fin m → ℝ → ℝ := fun i t ↦ gFun i t / Real.sqrt (sFun t)
  have hs0 : sFun 0 = s0 := by simp [sFun, s0]
  have hs_ne : s0 ≠ 0 := hs.ne'
  have hsqrt_pos : 0 < Real.sqrt s0 := Real.sqrt_pos.mpr hs
  have hds0 : dsFun 0 = 0 := by simp [dsFun, horth]
  have hg0 : ∀ i, gFun i 0 = Δ - ∑ j : Fin n, a i j * z j := fun i ↦ by simp [gFun]
  have hq0 : ∀ i, qFun i 0 = (Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0 :=
    fun i ↦ by simp [qFun, gFun, hs0]
  have hds_deriv : HasDerivAt dsFun (-2 * V2) (0 : ℝ) := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin n, (z j + t * v j) * v j) V2 (0 : ℝ) :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ z j + t * v j) (v j) (0 : ℝ) := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (z j)
        convert hlin.mul_const (v j) using 1; ring
    exact hsum.const_mul (-2)
  have hs_deriv0 : HasDerivAt sFun (0 : ℝ) (0 : ℝ) := by
    convert hasDerivAt_residualSq_sub_four z v (0 : ℝ) using 1; simp [horth]
  have hs2_deriv : HasDerivAt (fun t : ℝ ↦ sFun t ^ 2) (0 : ℝ) (0 : ℝ) := by
    convert hs_deriv0.pow 2 using 1; simp
  have hcoeff1 : HasDerivAt (fun t : ℝ ↦ -dsFun t / sFun t ^ 2) ((2 * V2) / s0 ^ 2) (0 : ℝ) := by
    convert hds_deriv.fun_neg.fun_div hs2_deriv
      (by simpa [hs0] using pow_ne_zero 2 hs_ne) using 1
    simp only [hs0, hds0]; field_simp; ring
  have hq_deriv : ∀ i : Fin m,
      HasDerivAt (qFun i) (-(∑ j : Fin n, a i j * v j) / Real.sqrt s0) (0 : ℝ) := fun i ↦ by
    convert hasDerivAt_gap_div_sqrt (a i) Δ z v (lam := (0 : ℝ))
      (by simpa [sFun, hs0] using hs) using 1
    simp [s0, horth]
  have hsum_phi : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin m, phi (qFun i t))
      (∑ i : Fin m, deriv phi (qFun i 0) * (-(∑ j : Fin n, a i j * v j) / Real.sqrt s0))
      (0 : ℝ) := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hq_pos : 0 < qFun i 0 := hq0 i ▸ div_pos (sub_pos.mpr (hgap i)) hsqrt_pos
    simpa only [Function.comp_def] using
      ((hasDerivAt_phi hq_pos).differentiableAt.hasDerivAt).comp (0 : ℝ) (hq_deriv i)
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (-dsFun t / sFun t ^ 2) * ∑ i : Fin m, phi (qFun i t))
      (((2 * V2) / s0 ^ 2) * ∑ i : Fin m, phi (qFun i 0)) (0 : ℝ) := by
    convert hcoeff1.fun_mul hsum_phi using 1; simp [hs0, hds0]
  have hinvS : HasDerivAt (fun t : ℝ ↦ 1 / sFun t) (0 : ℝ) (0 : ℝ) := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hs_deriv0
      (by simpa [hs0] using hs_ne) using 1
    simp
  have hsqrt_deriv0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (sFun t)) (0 : ℝ) (0 : ℝ) := by
    simpa [hs0] using hs_deriv0.sqrt (by simpa [hs0] using hs_ne)
  have hterm2_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin m, deriv phi (qFun i t) *
        ((-(∑ j : Fin n, a i j * v j)) / Real.sqrt (sFun t) -
          (gFun i t * dsFun t) / (2 * sFun t * Real.sqrt (sFun t))))
      (∑ i : Fin m,
        (deriv (deriv phi) (qFun i 0) * ((∑ j : Fin n, a i j * v j) ^ 2 / s0) +
          deriv phi (qFun i 0) * ((gFun i 0 * V2) / (s0 * Real.sqrt s0)))) (0 : ℝ) := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hq_pos : 0 < qFun i 0 := hq0 i ▸ div_pos (sub_pos.mpr (hgap i)) hsqrt_pos
    have hleft : HasDerivAt (fun t : ℝ ↦ deriv phi (qFun i t))
        (deriv (deriv phi) (qFun i 0) * (-(∑ j : Fin n, a i j * v j) / Real.sqrt s0))
        (0 : ℝ) := by
      simpa only [Function.comp_def] using
        ((hasDerivAt_deriv_phi hq_pos).differentiableAt.hasDerivAt).comp (0 : ℝ) (hq_deriv i)
    have hpart1 : HasDerivAt
        (fun t : ℝ ↦ -(∑ j : Fin n, a i j * v j) / Real.sqrt (sFun t)) (0 : ℝ) (0 : ℝ) := by
      convert (hasDerivAt_const (0 : ℝ) (-(∑ j : Fin n, a i j * v j))).fun_div
        hsqrt_deriv0 (by simpa [hs0] using hsqrt_pos.ne') using 1
      simp
    have hnum_part2 : HasDerivAt (fun t : ℝ ↦ gFun i t * dsFun t)
        (gFun i 0 * (-2 * V2)) (0 : ℝ) := by
      convert (hasDerivAt_rowGap (a i) Δ z v (0 : ℝ)).fun_mul hds_deriv using 1; simp [gFun, hds0]
    have hden_part2 : HasDerivAt (fun t : ℝ ↦ 2 * sFun t * Real.sqrt (sFun t)) (0 : ℝ) (0 : ℝ) := by
      convert (hs_deriv0.const_mul 2).fun_mul hsqrt_deriv0 using 1; simp [hs0]
    have hden_ne : 2 * sFun 0 * Real.sqrt (sFun 0) ≠ 0 := by rw [hs0]; positivity
    have hpart2 : HasDerivAt
        (fun t : ℝ ↦ (gFun i t * dsFun t) / (2 * sFun t * Real.sqrt (sFun t)))
        (-(gFun i 0 * V2) / (s0 * Real.sqrt s0)) (0 : ℝ) := by
      convert hnum_part2.fun_div hden_part2 hden_ne using 1
      simp only [hs0, hds0, mul_zero, sub_zero]; field_simp
    have hright : HasDerivAt
        (fun t : ℝ ↦ -(∑ j : Fin n, a i j * v j) / Real.sqrt (sFun t) -
          (gFun i t * dsFun t) / (2 * sFun t * Real.sqrt (sFun t)))
        ((gFun i 0 * V2) / (s0 * Real.sqrt s0)) (0 : ℝ) := by
      convert hpart1.fun_sub hpart2 using 1; ring
    convert hleft.fun_mul hright using 1
    simp only [hs0, hds0, mul_zero, zero_div, sub_zero]
    exact (deriv_prod_qTerm_alg hs_ne hsqrt_pos.ne' (Real.sq_sqrt hs.le)).symm
  have hterm2 := hinvS.fun_mul hterm2_sum
  convert hterm1.fun_add hterm2 using 1
  · ext t
    dsimp only [sFun, dsFun, gFun, qFun]
    rw [smoothPotentialLineDeriv_def]
  · simp only [hs0, zero_mul, zero_add]
    simp_rw [hg0, hq0, psi_def]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    trans ∑ i : Fin m, (((2 * V2) / s0 ^ 2) *
        phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0) +
      (1 / s0) * (deriv (deriv phi) ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0) *
          ((∑ j : Fin n, a i j * v j) ^ 2 / s0) +
        deriv phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0) *
          (((Δ - ∑ j : Fin n, a i j * z j) * V2) / (s0 * Real.sqrt s0))))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact hessian_term_alg (s := s0) (r := Real.sqrt s0) (g := Δ - ∑ j : Fin n, a i j * z j)
        (aiv := ∑ j : Fin n, a i j * v j) (V2 := V2)
        (phi_q := phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0))
        (dphi := deriv phi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0))
        (d2phi := deriv (deriv phi) ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt s0))
        hs_ne hsqrt_pos.ne'
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma hasDerivAt_deriv_smoothPotential_line_zero {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (Δ : ℝ) {z v : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ)
    (horth : ∑ j : Fin n, z j * v j = 0) :
    HasDerivAt (deriv (fun t : ℝ ↦ smoothPotential a Δ (z + t • v)))
      ((1 / (residualSq z - 4) ^ 2) *
        (∑ i : Fin m,
          deriv (deriv phi) ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
            (∑ j : Fin n, a i j * v j) ^ 2 -
          ∑ i : Fin m,
            psi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
              ∑ j : Fin n, v j ^ 2)) (0 : ℝ) := by
  have hev : ∀ᶠ lam in nhds (0 : ℝ),
      deriv (fun t : ℝ ↦ smoothPotential a Δ (z + t • v)) lam =
        smoothPotentialLineDeriv a Δ z v lam := by
    filter_upwards [hasDerivAt_smoothPotential_line_near_zero a Δ v hs hgap] with lam hlam
    exact hlam.deriv
  exact (hasDerivAt_smoothPotentialLineDeriv_zero a Δ hs hgap horth).congr_of_eventuallyEq hev

/-- Second-derivative formula along any orthogonal direction `v ⊥ z` when `0 < residualSq z - 4`
and all row gaps `∑ j, a i j * z j < Δ` are positive. -/
theorem second_deriv_smoothPotential {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (Δ : ℝ) {z v : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ)
    (horth : ∑ j : Fin n, z j * v j = 0) :
    (residualSq z - 4) ^ 2 *
        deriv (deriv (fun lam : ℝ ↦ smoothPotential a Δ (z + lam • v))) 0 =
      ∑ i : Fin m,
        deriv (deriv phi) ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
          (∑ j : Fin n, a i j * v j) ^ 2 -
        ∑ i : Fin m,
          psi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
            ∑ j : Fin n, v j ^ 2 := by
  rw [(hasDerivAt_deriv_smoothPotential_line_zero a Δ hs hgap horth).deriv,
    ← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hs.ne'), one_mul]

private lemma isLocalMin_nonneg_deriv_deriv {f : ℝ → ℝ} {f'' : ℝ}
    (hf : ∀ᶠ x in nhds (0 : ℝ), DifferentiableAt ℝ f x)
    (hd : HasDerivAt (deriv f) f'' (0 : ℝ)) (hmin : IsLocalMin f (0 : ℝ)) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hneg
  rw [hd.deriv] at hneg
  have hf0 : deriv f 0 = 0 := hmin.deriv_eq_zero
  have hev_deriv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv f t < 0 := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [Set.mem_Ioi] at ht_pos
    rw [zero_add, hf0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun ⟨_, h⟩ ↦ h)
      fun ⟨h, _⟩ ↦ absurd h (inv_pos.mpr ht_pos).not_gt
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hf
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.mem_nhdsWithin_iff.mp hev_deriv
  let r : ℝ := min ε₁ (min ε₂ ε₃) / 2
  have hr_pos : 0 < r := by positivity
  have hr_half : r < min ε₁ (min ε₂ ε₃) := half_lt_self (by positivity)
  have hr_lt₁ : r < ε₁ := hr_half.trans_le (min_le_left _ _)
  have hr_lt₂ : r < ε₂ := hr_half.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt₃ : r < ε₃ := hr_half.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcont : ContinuousOn f (Set.Icc 0 r) := fun t ht ↦
    (hball₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hr_lt₁)).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) r), deriv f t < 0 := fun t ht ↦ by
    rw [interior_Icc, Set.mem_Ioo] at ht
    exact hball₃ ⟨Metric.mem_ball.mpr
      (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hr_lt₃), ht.1⟩
  have hlt_fr : f r < f 0 := strictAntiOn_of_deriv_neg (convex_Icc 0 r) hcont hderiv
    (Set.mem_Icc.mpr ⟨le_rfl, hr_pos.le⟩) (Set.mem_Icc.mpr ⟨hr_pos.le, le_rfl⟩) hr_pos
  have hle_fr : f 0 ≤ f r :=
    hball₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt₂)
  linarith

/-- Quadratic lower bound at a local minimizer along any orthogonal direction `v ⊥ z`. -/
theorem quadratic_lower_bound_of_isLocalMin_smoothPotential {m n : ℕ}
    (a : Fin m → Fin n → ℝ) (Δ : ℝ) {z v : Fin n → ℝ} (hs : 0 < residualSq z - 4)
    (hgap : ∀ i : Fin m, ∑ j : Fin n, a i j * z j < Δ)
    (horth : ∑ j : Fin n, z j * v j = 0)
    (hmin : IsLocalMin (fun lam : ℝ ↦ smoothPotential a Δ (z + lam • v)) 0) :
    ∑ i : Fin m,
        psi ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
          ∑ j : Fin n, v j ^ 2 ≤
      ∑ i : Fin m,
        deriv (deriv phi) ((Δ - ∑ j : Fin n, a i j * z j) / Real.sqrt (residualSq z - 4)) *
          (∑ j : Fin n, a i j * v j) ^ 2 := by
  have hev_diff : ∀ᶠ lam in nhds (0 : ℝ),
      DifferentiableAt ℝ (fun t : ℝ ↦ smoothPotential a Δ (z + t • v)) lam := by
    filter_upwards [hasDerivAt_smoothPotential_line_near_zero a Δ v hs hgap] with lam hlam
    exact hlam.differentiableAt
  have hnonneg : 0 ≤ deriv (deriv (fun lam : ℝ ↦ smoothPotential a Δ (z + lam • v))) 0 :=
    isLocalMin_nonneg_deriv_deriv hev_diff
      (hasDerivAt_deriv_smoothPotential_line_zero a Δ hs hgap horth) hmin
  have hmul : 0 ≤ (residualSq z - 4) ^ 2 *
      deriv (deriv (fun lam : ℝ ↦ smoothPotential a Δ (z + lam • v))) 0 :=
    mul_nonneg (sq_nonneg _) hnonneg
  rw [second_deriv_smoothPotential a Δ hs hgap horth] at hmul
  linarith

end SmoothPotentialHessian

end Papers.arxiv_2609_34471
