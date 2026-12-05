module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Verma, Riley Chen, Matthias
   Chung, "Latent Twin Operator", arXiv:2609.35531 (v1), https://arxiv.org/abs/2609.35531.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35531.Quadrature
public import Papers.arxiv_2609_35531.QuadratureCounterexample

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Main Discretization-Error and Discretization-Invariance Theorems

This module proves Theorem 2.3 (`thm:eps-disc`), Corollary 2.4 (`cor:optimized-disc`),
Corollary 2.5 (`cor:disc-invariance`), the i.i.d. uniform context-point rate remark
(`main.tex:296-299`), and a joint non-vacuity witness on a non-constant periodic $C^2$ field from
Verma, Chen, and Chung, *Latent Twin Operator* (`arXiv:2609.35531v1`), using only standard Lean
axioms.

## Main declarations

* `discErrorConst`, `thm_explicit_discretization_error`: **Theorem 2.3 (`thm:eps-disc`)**, proving
  $\epsilon_{\mathrm{disc}}(N) \le \frac{1}{2} D M \ell^2 + C_{\mathcal{K}}
  \frac{\delta(c_{\mathrm{ctx}})}{\ell}$ for every bandwidth $\ell > 0$ under Assumption 2.2.
* `optimalBandwidth`, `optimizedDiscConst`, `optimalBandwidth_isMin`,
  `cor_optimized_discretization_rate`: **Corollary 2.4 (`cor:optimized-disc`)**, proving the
  $\epsilon_{\mathrm{disc}}(N) \le C \, \delta(c_{\mathrm{ctx}})^{2/3}$ rate at $\ell = \ell^\star$
  and optimality of $\ell^\star$.
* `cor_discretization_invariance`, `cor_discretization_invariance_sup`: **Corollary 2.5
  (`cor:disc-invariance`)**, substituting the $\mathcal{O}(N^{-2/(3D)})$ rate into the Latent
  Twin approximation bound (5).
* `cor_iid_uniform_rate`, `cor_iid_uniform_rate_prob`: the high-probability
  $\mathcal{O}((\log N / N)^{2/(3D)})$ rate remark (`main.tex:296-299`).
* `nonvacuity_assumption_and_main_theorems`: joint non-vacuity witness exhibiting a non-constant
  periodic $C^2$ field and quasi-uniform equal-volume partitions for all $N = 2k$.
-/

public section

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction BigOperators

namespace Papers.arxiv_2609_35531

/-! ### Auxiliary geometric positivity and oscillation helpers -/

/-- The fill distance of any finite nonempty context set on a positive-dimensional periodic torus
is strictly positive. -/
theorem fillDistance_pos_of_pos_dim {D N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hD : 0 < D) (hN : 0 < N) (c : Fin N → PeriodicTorus D L) :
    0 < Metric.fillDistance (Set.range c) Set.univ := by
  let i₀ : Fin D := ⟨0, hD⟩
  have hLi₀ : 0 < L i₀ := Fact.out
  have hinf_torus : Infinite (PeriodicTorus D L) := by
    let φ : Set.Ico (0 : ℝ) (L i₀) → PeriodicTorus D L := fun t ↦
      torusQuot D L (WithLp.toLp 2 (fun i ↦ if i = i₀ then t.1 else 0))
    have hinj : Function.Injective φ := by
      intro a b hab
      have hcoord : (φ a) i₀ = (φ b) i₀ := congrArg (fun x : PeriodicTorus D L ↦ x i₀) hab
      simp only [φ, torusQuot_apply, ite_true] at hcoord
      have ha : a.1 ∈ Set.Ico (0 : ℝ) (0 + L i₀) := by simp
      have hb : b.1 ∈ Set.Ico (0 : ℝ) (0 + L i₀) := by simp
      have h1 := AddCircle.equivIco_coe_of_mem ha
      have h2 := AddCircle.equivIco_coe_of_mem hb
      apply Subtype.ext
      have hval := congrArg (fun θ : AddCircle (L i₀) ↦ (AddCircle.equivIco (L i₀) 0 θ : ℝ)) hcoord
      simpa [h1, h2] using hval
    have : Infinite (Set.Ico (0 : ℝ) (L i₀)) :=
      (Set.Ico_infinite hLi₀).to_subtype
    exact Infinite.of_injective φ hinj
  have hfin : (Set.range c).Finite := Set.finite_range c
  have hnotuniv : Set.range c ≠ Set.univ := fun heq ↦
    (Set.infinite_univ (α := PeriodicTorus D L)) (heq ▸ hfin)
  obtain ⟨y, hy⟩ : ∃ y : PeriodicTorus D L, y ∉ Set.range c := by
    by_contra hall
    push Not at hall
    exact hnotuniv (Set.eq_univ_iff_forall.mpr hall)
  have hne : (Set.range c).Nonempty := ⟨c ⟨0, hN⟩, ⟨_, rfl⟩⟩
  have hpos : 0 < Metric.infDist y (Set.range c) :=
    (hfin.isClosed.notMem_iff_infDist_pos hne).mp hy
  exact hpos.trans_le
    (Metric.le_fillDistance_of_mem (isCompact_periodicTorus D L).isBounded (Set.mem_univ y))

private theorem norm_setConvRecon_sub_self_le_osc {D p N : ℕ} {L : Fin D → ℝ}
    [∀ i, Fact (0 < L i)] (hN : 0 < N) {M : ℝ} (ℓ : ℝ)
    {u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)}
    (hu : IsC2WithHessianBound D p L M u) (hM : 0 ≤ M)
    (c : Fin N → PeriodicTorus D L) (x : PeriodicTorus D L) :
    ‖setConvRecon hN ℓ c u x - u x‖ ≤ oscConst D L M := by
  have hρ : 0 < densityChannel ℓ c x := densityChannel_pos hN ℓ c x
  have hsub : setConvRecon hN ℓ c u x - u x =
      (densityChannel ℓ c x)⁻¹ •
        ∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - u x) := by
    rw [setConvRecon_apply, normalizedSignalChannel_apply, add_zero, rawSignalChannel_apply]
    have hsum_sub :
        ∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - u x) =
          (∑ j : Fin N, gaussianKernel ℓ x (c j) • u (c j)) -
            densityChannel ℓ c x • u x := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, densityChannel_apply]
    rw [hsum_sub, smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  have hsum_le :
      ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - u x)‖ ≤
        densityChannel ℓ c x * oscConst D L M := by
    calc
      ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - u x)‖
          ≤ ∑ j : Fin N, ‖gaussianKernel ℓ x (c j) • (u (c j) - u x)‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, gaussianKernel ℓ x (c j) * ‖u (c j) - u x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
      _ ≤ ∑ j : Fin N, gaussianKernel ℓ x (c j) * oscConst D L M :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [oscConst_def]
          exact mul_le_mul_of_nonneg_left (norm_sub_le_osc_of_isC2WithHessianBound hu hM (c j) x)
            (gaussianKernel_nonneg _ _ _)
      _ = densityChannel ℓ c x * oscConst D L M := by
        rw [← Finset.sum_mul, densityChannel_apply]
  calc
    (densityChannel ℓ c x)⁻¹ * ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • (u (c j) - u x)‖
        ≤ (densityChannel ℓ c x)⁻¹ * (densityChannel ℓ c x * oscConst D L M) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hρ.le)
    _ = oscConst D L M := by field_simp [hρ.ne']

/-! ### Theorem 2.3: Explicit discretization error for the SetConv instantiation -/

/-- Explicit positive constant $C_{\mathcal{K}} > 0$ for Theorem 2.3 (`thm:eps-disc`), depending
only on the spatial dimension $D$, torus periods $L$, and Hessian bound $M$. -/
noncomputable def discErrorConst (D : ℕ) (L : Fin D → ℝ) (M : ℝ) : ℝ :=
  quadKernelConst D L M +
    2 * Real.sqrt ((∑ i : Fin D, L i ^ 2) / (2 * (D : ℝ))) * lipConst D L M + 1

/-- Definitional unfolding of `discErrorConst`. -/
theorem discErrorConst_def (D : ℕ) (L : Fin D → ℝ) (M : ℝ) :
    discErrorConst D L M =
      quadKernelConst D L M +
        2 * Real.sqrt ((∑ i : Fin D, L i ^ 2) / (2 * (D : ℝ))) * lipConst D L M + 1 := by
  rfl

/-- Strict positivity of `discErrorConst D L M` for any $M \ge 0$. -/
theorem discErrorConst_pos (D : ℕ) (L : Fin D → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 < discErrorConst D L M := by
  rw [discErrorConst_def, quadKernelConst_def]
  have h1 : 0 ≤ oscConst D L M := oscConst_nonneg D L hM
  have h2 : 0 ≤ lipConst D L M := lipConst_nonneg D L hM
  positivity

/-- **Theorem 2.3 (Explicit discretization error for the SetConv instantiation, `thm:eps-disc`,
`main.tex:270-276`)**: under Assumption 2.2, for every bandwidth $\ell > 0$,
$$\epsilon_{\mathrm{disc}}(N) \le
  \frac{1}{2} D M \ell^2 + C_{\mathcal{K}} \frac{\delta(c_{\mathrm{ctx}})}{\ell},$$
with $C_{\mathcal{K}} = \mathrm{discErrorConst}(D, L, M) > 0$ independent of $N$, $\ell$, and
$c_{\mathrm{ctx}}$. -/
theorem thm_explicit_discretization_error {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hN : 0 < N) {M ℓ : ℝ} (hM : 0 ≤ M) (hℓ : 0 < ℓ)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V) :
    discretizationError hN ℓ c K ≤
      (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 +
        discErrorConst D L M * (Metric.fillDistance (Set.range c) Set.univ / ℓ) := by
  set δ : ℝ := Metric.fillDistance (Set.range c) Set.univ
  have hδ : 0 ≤ δ := Metric.fillDistance_nonneg _ _
  have hC_pos : 0 < discErrorConst D L M := discErrorConst_pos D L hM
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 + discErrorConst D L M * (δ / ℓ) := by
    positivity
  rw [discretizationError_def]
  refine Real.sSup_le ?_ hrhs_nn
  rintro _ ⟨u, huK, rfl⟩
  have hu := hK u huK
  refine (BoundedContinuousFunction.norm_le hrhs_nn).mpr fun x ↦ ?_
  change ‖setConvRecon hN ℓ c u x - u x‖ ≤ _
  by_cases hD0 : D = 0
  · subst hD0
    have hosc0 : oscConst 0 L M = 0 := by simp [oscConst_def]
    have hle := norm_setConvRecon_sub_self_le_osc hN ℓ hu hM c x
    rw [hosc0] at hle
    exact hle.trans hrhs_nn
  · have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
    set ℓ₀ : ℝ := Real.sqrt ((∑ i : Fin D, L i ^ 2) / (2 * (D : ℝ)))
    by_cases hℓle : ℓ ≤ ℓ₀
    · have htri : ‖setConvRecon hN ℓ c u x - u x‖ ≤
          ‖normalizedSignalChannel ℓ 0 c u x - continuousSmooth D p L ℓ u x‖ +
            ‖continuousSmooth D p L ℓ u x - u x‖ := by
        rw [setConvRecon_apply]
        have heq : normalizedSignalChannel ℓ 0 c u x - u x =
            (normalizedSignalChannel ℓ 0 c u x - continuousSmooth D p L ℓ u x) +
              (continuousSmooth D p L ℓ u x - u x) := by abel
        rw [heq]
        exact norm_add_le _ _
      have hquad := quadrature_error_bound_zero_eps hN hM hℓ hu hV x
      have hbias := smoothing_bias_bound hu hM hℓ x
      have hlip_nn : 0 ≤ lipConst D L M := lipConst_nonneg D L hM
      have hδ_le : δ ≤ ℓ₀ * (δ / ℓ) := by
        have : δ = ℓ * (δ / ℓ) := by field_simp [hℓ.ne']
        conv_lhs => rw [this]
        exact mul_le_mul_of_nonneg_right hℓle (div_nonneg hδ hℓ.le)
      have hquad_le :
          quadKernelConst D L M * (δ / ℓ) + 2 * lipConst D L M * δ ≤
            discErrorConst D L M * (δ / ℓ) := by
        rw [discErrorConst_def]
        have hterm2 : 2 * lipConst D L M * δ ≤ (2 * ℓ₀ * lipConst D L M) * (δ / ℓ) := by
          calc
            2 * lipConst D L M * δ
                ≤ 2 * lipConst D L M * (ℓ₀ * (δ / ℓ)) :=
              mul_le_mul_of_nonneg_left hδ_le (by positivity)
            _ = (2 * ℓ₀ * lipConst D L M) * (δ / ℓ) := by ring
        have hextra : 0 ≤ (1 : ℝ) * (δ / ℓ) := by positivity
        linarith
      linarith
    · push Not at hℓle
      have htriv := norm_setConvRecon_sub_self_le_osc hN ℓ hu hM c x
      have hℓ₀_sq : ℓ₀ ^ 2 = (∑ i : Fin D, L i ^ 2) / (2 * (D : ℝ)) :=
        Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have hsq_le : ℓ₀ ^ 2 ≤ ℓ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hℓle.le 2
      have hosc_le : oscConst D L M ≤ (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 := by
        rw [oscConst_def]
        have heq : ((∑ i : Fin D, L i ^ 2) / 4) * M = (1 / 2 : ℝ) * (D : ℝ) * M * ℓ₀ ^ 2 := by
          rw [hℓ₀_sq]
          field_simp [hD_pos.ne']
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2nd_nn : 0 ≤ discErrorConst D L M * (δ / ℓ) := by positivity
      linarith

/-! ### Corollary 2.4: Optimized discretization rate -/

/-- The optimal bandwidth $\ell^\star = (C_{\mathcal{K}} \delta / (D M))^{1/3}$ from
Corollary 2.4 (`cor:optimized-disc`, `main.tex:280`). -/
noncomputable def optimalBandwidth (D : ℕ) (L : Fin D → ℝ) (M δ : ℝ) : ℝ :=
  (discErrorConst D L M * δ / ((D : ℝ) * M)) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `optimalBandwidth`. -/
theorem optimalBandwidth_def (D : ℕ) (L : Fin D → ℝ) (M δ : ℝ) :
    optimalBandwidth D L M δ =
      (discErrorConst D L M * δ / ((D : ℝ) * M)) ^ ((1 : ℝ) / 3) := by
  rfl

/-- Strict positivity of `optimalBandwidth` when $D > 0$, $M > 0$, and $\delta > 0$. -/
theorem optimalBandwidth_pos {D : ℕ} (hD : 0 < D) (L : Fin D → ℝ) {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) :
    0 < optimalBandwidth D L M δ := by
  rw [optimalBandwidth_def]
  have hC : 0 < discErrorConst D L M := discErrorConst_pos D L hM.le
  have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The explicit resolution-independent constant
$C = \frac{3}{2} (D M)^{1/3} C_{\mathcal{K}}^{2/3} > 0$ in Corollary 2.4 (`cor:optimized-disc`). -/
noncomputable def optimizedDiscConst (D : ℕ) (L : Fin D → ℝ) (M : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ((D : ℝ) * M) ^ ((1 : ℝ) / 3) * (discErrorConst D L M) ^ ((2 : ℝ) / 3)

/-- Definitional unfolding of `optimizedDiscConst`. -/
theorem optimizedDiscConst_def (D : ℕ) (L : Fin D → ℝ) (M : ℝ) :
    optimizedDiscConst D L M =
      (3 / 2 : ℝ) * ((D : ℝ) * M) ^ ((1 : ℝ) / 3) * (discErrorConst D L M) ^ ((2 : ℝ) / 3) := by
  rfl

/-- Strict positivity of `optimizedDiscConst` when $D > 0$ and $M > 0$. -/
theorem optimizedDiscConst_pos {D : ℕ} (hD : 0 < D) (L : Fin D → ℝ) {M : ℝ} (hM : 0 < M) :
    0 < optimizedDiscConst D L M := by
  rw [optimizedDiscConst_def]
  have hC : 0 < discErrorConst D L M := discErrorConst_pos D L hM.le
  have hD' : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have h1 : 0 < ((D : ℝ) * M) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < (discErrorConst D L M) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hC _
  positivity

/-- Exact algebraic evaluation of the trade-off objective at $\ell = \ell^\star$. -/
theorem optimalBandwidth_eval {D : ℕ} (hD : 0 < D) (L : Fin D → ℝ) {M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) :
    (1 / 2 : ℝ) * (D : ℝ) * M * (optimalBandwidth D L M δ) ^ 2 +
      discErrorConst D L M * (δ / optimalBandwidth D L M δ) =
    optimizedDiscConst D L M * δ ^ ((2 : ℝ) / 3) := by
  set A : ℝ := (D : ℝ) * M
  set B : ℝ := discErrorConst D L M
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hD) hM
  have hB : 0 < B := discErrorConst_pos D L hM.le
  set ℓ : ℝ := optimalBandwidth D L M δ
  have hℓ_eq : ℓ = (B * δ / A) ^ ((1 : ℝ) / 3) := rfl
  have hℓ_pos : 0 < ℓ := optimalBandwidth_pos hD L hM hδ
  have hterm1 : (1 / 2 : ℝ) * A * ℓ ^ 2 =
      (1 / 2 : ℝ) * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
    have hsq : ℓ ^ 2 = (B * δ / A) ^ ((2 : ℝ) / 3) := by
      rw [hℓ_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hsq, Real.div_rpow (by positivity) hA.le, Real.mul_rpow hB.le hδ.le]
    have hA_pow : A / A ^ ((2 : ℝ) / 3) = A ^ ((1 : ℝ) / 3) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hA _).ne', ← Real.rpow_add hA]
      norm_num
    calc
      (1 / 2 : ℝ) * A * (B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) / A ^ ((2 : ℝ) / 3))
          = (1 / 2 : ℝ) * (A / A ^ ((2 : ℝ) / 3)) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
        ring
      _ = (1 / 2 : ℝ) * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
        rw [hA_pow]
  have hterm2 : B * (δ / ℓ) = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
    rw [hℓ_eq, Real.div_rpow (by positivity) hA.le, Real.mul_rpow hB.le hδ.le]
    have hB_pow : B / B ^ ((1 : ℝ) / 3) = B ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hB _).ne', ← Real.rpow_add hB]
      norm_num
    have hδ_pow : δ / δ ^ ((1 : ℝ) / 3) = δ ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hδ _).ne', ← Real.rpow_add hδ]
      norm_num
    have hA_ne : A ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
    have hB_ne : B ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
    have hδ_ne : δ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
    calc
      B * (δ / (B ^ ((1 : ℝ) / 3) * δ ^ ((1 : ℝ) / 3) / A ^ ((1 : ℝ) / 3)))
          = A ^ ((1 : ℝ) / 3) * (B / B ^ ((1 : ℝ) / 3)) * (δ / δ ^ ((1 : ℝ) / 3)) := by
        field_simp [hA_ne, hB_ne, hδ_ne]
      _ = A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
        rw [hB_pow, hδ_pow]
  rw [optimizedDiscConst_def]
  have hassoc : (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 = (1 / 2 : ℝ) * A * ℓ ^ 2 := by
    dsimp only [A]
    ring
  rw [hassoc]
  linarith

/-- Optimality of $\ell^\star$: for every $\ell > 0$, the trade-off bound is minimized at
$\ell = \ell^\star$ (`main.tex:660`). -/
theorem optimalBandwidth_isMin {D : ℕ} (hD : 0 < D) (L : Fin D → ℝ) {M δ ℓ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hℓ : 0 < ℓ) :
    optimizedDiscConst D L M * δ ^ ((2 : ℝ) / 3) ≤
      (1 / 2 : ℝ) * (D : ℝ) * M * ℓ ^ 2 + discErrorConst D L M * (δ / ℓ) := by
  set A : ℝ := (D : ℝ) * M
  set B : ℝ := discErrorConst D L M
  have hA : 0 < A := mul_pos (Nat.cast_pos.mpr hD) hM
  have hB : 0 < B := discErrorConst_pos D L hM.le
  set a : ℝ := ((1 / 2 : ℝ) * A * ℓ ^ 2) ^ ((1 : ℝ) / 3)
  set b : ℝ := ((1 / 2 : ℝ) * B * (δ / ℓ)) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have ha3 : a ^ 3 = (1 / 2 : ℝ) * A * ℓ ^ 2 := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hb3 : b ^ 3 = (1 / 2 : ℝ) * B * (δ / ℓ) := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hamgm : 3 * a * b ^ 2 ≤ a ^ 3 + 2 * b ^ 3 := by
    have hfact : a ^ 3 + 2 * b ^ 3 - 3 * a * b ^ 2 = (a + 2 * b) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ (a + 2 * b) * (a - b) ^ 2 := by positivity
    linarith
  have hab2 : 3 * a * b ^ 2 = optimizedDiscConst D L M * δ ^ ((2 : ℝ) / 3) := by
    have hprod : a * b ^ 2 =
        (1 / 2 : ℝ) * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
      have ha_rw : a = (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) *
          (ℓ ^ 2) ^ ((1 : ℝ) / 3) := by
        dsimp only [a]
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hA.le]
      have hb2 : b ^ 2 = ((1 / 2 : ℝ) * B * (δ / ℓ)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast b 2, ← Real.rpow_mul (by positivity)]
        norm_num
      have hb2_rw : b ^ 2 = (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) *
          (δ ^ ((2 : ℝ) / 3) / ℓ ^ ((2 : ℝ) / 3)) := by
        rw [hb2, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hB.le, Real.div_rpow hδ.le hℓ.le]
      rw [ha_rw, hb2_rw]
      have hhalf : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) = (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have hℓ_cancel : (ℓ ^ 2) ^ ((1 : ℝ) / 3) / ℓ ^ ((2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le]
        norm_num
        exact (Real.rpow_pos_of_pos hℓ _).ne'
      calc
        (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) * (ℓ ^ 2) ^ ((1 : ℝ) / 3) *
            ((1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) *
              (δ ^ ((2 : ℝ) / 3) / ℓ ^ ((2 : ℝ) / 3)))
            = ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3) * (1 / 2 : ℝ) ^ ((2 : ℝ) / 3)) *
                ((ℓ ^ 2) ^ ((1 : ℝ) / 3) / ℓ ^ ((2 : ℝ) / 3)) *
                A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by ring
        _ = (1 / 2 : ℝ) * A ^ ((1 : ℝ) / 3) * B ^ ((2 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) := by
          rw [hhalf, hℓ_cancel, mul_one]
    rw [optimizedDiscConst_def, mul_assoc, hprod]
    ring
  rw [← hab2]
  have hsum : a ^ 3 + 2 * b ^ 3 = (1 / 2 : ℝ) * A * ℓ ^ 2 + B * (δ / ℓ) := by
    rw [ha3, hb3]
    ring
  linarith

/-- **Corollary 2.4 (Optimized discretization rate, `cor:optimized-disc`, `main.tex:278-285`)**:
choosing $\ell^\star = (C_{\mathcal{K}} \delta(c_{\mathrm{ctx}}) / (D M))^{1/3}$ in Theorem 2.3
yields
$$\epsilon_{\mathrm{disc}}(N) \le C \, \delta(c_{\mathrm{ctx}})^{2/3},$$
with $C = \mathrm{optimizedDiscConst}(D, L, M) > 0$ independent of $N$ and $c_{\mathrm{ctx}}$. -/
theorem cor_optimized_discretization_rate {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hD : 0 < D) (hN : 0 < N) {M : ℝ} (hM : 0 < M)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V) :
    discretizationError hN (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ))
        c K ≤
      optimizedDiscConst D L M *
        (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) := by
  have hδ : 0 < Metric.fillDistance (Set.range c) Set.univ :=
    fillDistance_pos_of_pos_dim hD hN c
  have hℓ : 0 < optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ) :=
    optimalBandwidth_pos hD L hM hδ
  have hthm := thm_explicit_discretization_error hN hM.le hℓ K hK hV
  rwa [optimalBandwidth_eval hD L hM hδ] at hthm

/-! ### Corollary 2.5: Discretization invariance -/

/-- **Corollary 2.5 (Discretization invariance, pointwise form, `cor:disc-invariance`,
`main.tex:287-295`)**: assuming quasi-uniform context refinement
$\delta(c_{\mathrm{ctx}}^{(N)}) \le C_\delta N^{-1/D}$ and the Latent Twin approximation bound
(5) (`eq:base-bound`), choosing $\ell = \ell^\star$ yields the explicit
$\mathcal{O}(N^{-2/(3D)})$ discretization-error rate. -/
theorem cor_discretization_invariance {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {Z : Type*} (hD : 0 < D) (hN : 0 < N) {M C_δ C_base L_K T ε_ae L_d ε_map : ℝ}
    (hM : 0 < M) (hC_δ : 0 ≤ C_δ) (hC_base : 0 ≤ C_base)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V)
    (hδ_rate : Metric.fillDistance (Set.range c) Set.univ ≤
      C_δ * (N : ℝ) ^ (-(1 : ℝ) / (D : ℝ)))
    (enc : (Fin N → EuclideanSpace ℝ (Fin p)) → (Fin N → PeriodicTorus D L) → Z)
    (evol : ℝ → ℝ → Z → Z)
    (dec : Z → (Fin N → PeriodicTorus D L) → (Fin N → EuclideanSpace ℝ (Fin p)))
    (Φ : ℝ → ℝ → (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) →
      (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hbase : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u_s ∈ K,
      ‖liftedLatentTwinOperator hN
          (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ))
          enc evol dec c t s u_s - Φ t s u_s‖ ≤
        C_base * (discretizationError hN
            (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K +
          (1 + Real.exp (L_K * T)) * ε_ae + L_d * ε_map))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {u_s : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)} (hu_s : u_s ∈ K) :
    ‖liftedLatentTwinOperator hN
        (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ))
        enc evol dec c t s u_s - Φ t s u_s‖ ≤
      (C_base * optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
          (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) +
        C_base * (1 + Real.exp (L_K * T)) * ε_ae +
        C_base * L_d * ε_map := by
  have hcor := cor_optimized_discretization_rate hD hN hM K hK hV
  have hδ_nn : 0 ≤ Metric.fillDistance (Set.range c) Set.univ := Metric.fillDistance_nonneg _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpow : (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) ≤
      C_δ ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) := by
    calc
      (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3)
          ≤ (C_δ * (N : ℝ) ^ (-(1 : ℝ) / (D : ℝ))) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hδ_nn hδ_rate (by norm_num)
      _ = C_δ ^ ((2 : ℝ) / 3) * ((N : ℝ) ^ (-(1 : ℝ) / (D : ℝ))) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow hC_δ (Real.rpow_nonneg hN_pos.le _)
      _ = C_δ ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) := by
        rw [← Real.rpow_mul hN_pos.le]
        congr 2
        field_simp [hD_pos.ne']
  have hC_opt : 0 ≤ optimizedDiscConst D L M := (optimizedDiscConst_pos hD L hM).le
  have hdisc : discretizationError hN
      (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K ≤
      optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3) *
        (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) := by
    calc
      discretizationError hN
          (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K
          ≤ optimizedDiscConst D L M *
              (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) := hcor
      _ ≤ optimizedDiscConst D L M *
            (C_δ ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ)))) :=
        mul_le_mul_of_nonneg_left hpow hC_opt
      _ = optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3) *
            (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) := by ring
  have hstep := hbase s hs t ht u_s hu_s
  calc
    ‖liftedLatentTwinOperator hN
        (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ))
        enc evol dec c t s u_s - Φ t s u_s‖
        ≤ C_base * (discretizationError hN
            (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K +
          (1 + Real.exp (L_K * T)) * ε_ae + L_d * ε_map) := hstep
    _ ≤ C_base * (optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3) *
            (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) +
          (1 + Real.exp (L_K * T)) * ε_ae + L_d * ε_map) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_base
    _ = (C_base * optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
          (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) +
        C_base * (1 + Real.exp (L_K * T)) * ε_ae +
        C_base * L_d * ε_map := by ring

/-- **Corollary 2.5 (Discretization invariance, supremum form, `cor:disc-invariance`,
`main.tex:287-295`)**: taking the supremum over $(s, t, u_s) \in [0, T]^2 \times \mathcal{K}$. -/
theorem cor_discretization_invariance_sup {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    {Z : Type*} (hD : 0 < D) (hN : 0 < N) {M C_δ C_base L_K T ε_ae L_d ε_map : ℝ}
    (hM : 0 < M) (hC_δ : 0 ≤ C_δ) (hC_base : 0 ≤ C_base) (hε_ae : 0 ≤ ε_ae)
    (hL_d : 0 ≤ L_d) (hε_map : 0 ≤ ε_map)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V)
    (hδ_rate : Metric.fillDistance (Set.range c) Set.univ ≤
      C_δ * (N : ℝ) ^ (-(1 : ℝ) / (D : ℝ)))
    (enc : (Fin N → EuclideanSpace ℝ (Fin p)) → (Fin N → PeriodicTorus D L) → Z)
    (evol : ℝ → ℝ → Z → Z)
    (dec : Z → (Fin N → PeriodicTorus D L) → (Fin N → EuclideanSpace ℝ (Fin p)))
    (Φ : ℝ → ℝ → (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) →
      (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hbase : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u_s ∈ K,
      ‖liftedLatentTwinOperator hN
          (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ))
          enc evol dec c t s u_s - Φ t s u_s‖ ≤
        C_base * (discretizationError hN
            (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K +
          (1 + Real.exp (L_K * T)) * ε_ae + L_d * ε_map)) :
    sSup ((fun q : ℝ × ℝ × (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) ↦
        ‖liftedLatentTwinOperator hN
            (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ))
            enc evol dec c q.2.1 q.1 q.2.2 - Φ q.2.1 q.1 q.2.2‖) ''
        (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ K)) ≤
      (C_base * optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
          (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) +
        C_base * (1 + Real.exp (L_K * T)) * ε_ae +
        C_base * L_d * ε_map := by
  have hC_opt : 0 ≤ optimizedDiscConst D L M := (optimizedDiscConst_pos hD L hM).le
  have hrhs_nn : 0 ≤ (C_base * optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
        (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) +
      C_base * (1 + Real.exp (L_K * T)) * ε_ae +
      C_base * L_d * ε_map := by
    have h1 : 0 ≤ C_δ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hC_δ _
    have h2 : 0 ≤ (N : ℝ) ^ (-(2 : ℝ) / (3 * (D : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h3 : 0 ≤ 1 + Real.exp (L_K * T) := by linarith [Real.exp_pos (L_K * T)]
    positivity
  refine Real.sSup_le ?_ hrhs_nn
  rintro _ ⟨⟨s, t, u_s⟩, ⟨hs, ht, hu_s⟩, rfl⟩
  exact cor_discretization_invariance hD hN hM hC_δ hC_base K hK hV hδ_rate
    enc evol dec Φ hbase hs ht hu_s

/-! ### Remark on i.i.d. uniformly sampled context points (`main.tex:296-299`) -/

/-- **Remark (`main.tex:296-299`, deterministic rate)**: whenever the fill distance satisfies the
Penrose random-geometric-graph rate $\delta(c_{\mathrm{ctx}}) \le C_\delta (\log N / N)^{1/D}$
under Assumption 2.2, choosing $\ell = \ell^\star$ yields
$\epsilon_{\mathrm{disc}}(N) \le C' (\log N / N)^{2/(3D)}$. -/
theorem cor_iid_uniform_rate {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hD : 0 < D) (hN : 2 ≤ N) {M C_δ : ℝ} (hM : 0 < M) (hC_δ : 0 ≤ C_δ)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u)
    {c : Fin N → PeriodicTorus D L} {V : Fin N → Set (PeriodicTorus D L)}
    (hV : HasEqualVolumePartition D N L c V)
    (hδ_log : Metric.fillDistance (Set.range c) Set.univ ≤
      C_δ * (Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (D : ℝ))) :
    discretizationError (by omega : 0 < N)
        (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K ≤
      (optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
        (Real.log (N : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / (3 * (D : ℝ))) := by
  have hN_pos : 0 < N := by omega
  have hcor := cor_optimized_discretization_rate hD hN_pos hM K hK hV
  have hδ_nn : 0 ≤ Metric.fillDistance (Set.range c) Set.univ := Metric.fillDistance_nonneg _ _
  have hlog_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg N)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpow : (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) ≤
      C_δ ^ ((2 : ℝ) / 3) *
        (Real.log (N : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / (3 * (D : ℝ))) := by
    calc
      (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3)
          ≤ (C_δ * (Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (D : ℝ))) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hδ_nn hδ_log (by norm_num)
      _ = C_δ ^ ((2 : ℝ) / 3) *
            ((Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (D : ℝ))) ^ ((2 : ℝ) / 3) :=
        Real.mul_rpow hC_δ (Real.rpow_nonneg hlog_nn _)
      _ = C_δ ^ ((2 : ℝ) / 3) *
            (Real.log (N : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / (3 * (D : ℝ))) := by
        rw [← Real.rpow_mul hlog_nn]
        congr 2
        field_simp [hD_pos.ne']
  calc
    discretizationError hN_pos
        (optimalBandwidth D L M (Metric.fillDistance (Set.range c) Set.univ)) c K
        ≤ optimizedDiscConst D L M *
            (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) := hcor
    _ ≤ optimizedDiscConst D L M *
          (C_δ ^ ((2 : ℝ) / 3) *
            (Real.log (N : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / (3 * (D : ℝ)))) :=
      mul_le_mul_of_nonneg_left hpow (optimizedDiscConst_pos hD L hM).le
    _ = (optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
          (Real.log (N : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / (3 * (D : ℝ))) := by ring

/-- **Remark (`main.tex:296-299`, high-probability event transfer)**: on any probability space,
whenever the Penrose fill-distance bound and Assumption 2.2(c) hold on an event of probability at
least $1 - \eta$, the $\mathcal{O}((\log N / N)^{2/(3D)})$ discretization-error bound holds with
probability at least $1 - \eta$. -/
theorem cor_iid_uniform_rate_prob {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) {D p N : ℕ} {L : Fin D → ℝ} [∀ i, Fact (0 < L i)]
    (hD : 0 < D) (hN : 2 ≤ N) {M C_δ : ℝ} (hM : 0 < M) (hC_δ : 0 ≤ C_δ)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)))
    (hK : ∀ u ∈ K, IsC2WithHessianBound D p L M u)
    (c : Ω_prob → Fin N → PeriodicTorus D L)
    (E : Set Ω_prob) {η : ENNReal}
    (hE_prob : 1 - η ≤ P E)
    (hE_good : ∀ ω ∈ E,
      (∃ V : Fin N → Set (PeriodicTorus D L), HasEqualVolumePartition D N L (c ω) V) ∧
      Metric.fillDistance (Set.range (c ω)) Set.univ ≤
        C_δ * (Real.log (N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / (D : ℝ))) :
    1 - η ≤ P {ω | discretizationError (by omega : 0 < N)
      (optimalBandwidth D L M (Metric.fillDistance (Set.range (c ω)) Set.univ)) (c ω) K ≤
        (optimizedDiscConst D L M * C_δ ^ ((2 : ℝ) / 3)) *
          (Real.log (N : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / (3 * (D : ℝ)))} := by
  refine hE_prob.trans (measure_mono fun ω hω ↦ ?_)
  rcases hE_good ω hω with ⟨⟨V, hV⟩, hδ⟩
  exact cor_iid_uniform_rate hD hN hM hC_δ K hK hV hδ

/-! ### Joint non-vacuity witness -/

/-- Joint non-vacuity witness for Assumption 2.2, Theorem 2.3, Corollary 2.4, and Corollary 2.5:
on the $1$-dimensional torus $\Omega = \mathbb{R} / 2\pi\mathbb{Z}$, the non-constant $C^2$
periodic cosine field $u(x) = \cos(x)$ together with the $N = 2k$ equal-volume partitions satisfy
all regularity, partition, and quasi-uniform fill-distance hypotheses simultaneously. -/
theorem nonvacuity_assumption_and_main_theorems :
    let _ : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fun _ ↦ ⟨Real.two_pi_pos⟩
    ∃ (K : Set (PeriodicTorus 1 circlePeriod →ᵇ EuclideanSpace ℝ (Fin 1))),
      (∃ u ∈ K, ∃ x y : PeriodicTorus 1 circlePeriod, u x ≠ u y) ∧
      (∀ u ∈ K, IsC2WithHessianBound 1 1 circlePeriod 1 u) ∧
      ∀ (k : ℕ) (hk : 0 < k),
        ∃ (c : Fin (2 * k) → PeriodicTorus 1 circlePeriod)
          (V : Fin (2 * k) → Set (PeriodicTorus 1 circlePeriod)),
          HasEqualVolumePartition 1 (2 * k) circlePeriod c V ∧
          0 < Metric.fillDistance (Set.range c) Set.univ ∧
          Metric.fillDistance (Set.range c) Set.univ ≤
            (2 * Real.pi) * ((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) ∧
          discretizationError (by omega : 0 < 2 * k)
              (optimalBandwidth 1 circlePeriod 1 (Metric.fillDistance (Set.range c) Set.univ))
              c K ≤
            optimizedDiscConst 1 circlePeriod 1 *
              (2 * Real.pi) ^ ((2 : ℝ) / 3) *
              ((2 * k : ℕ) : ℝ) ^ (-(2 : ℝ) / (3 * (1 : ℝ))) := by
  have : ∀ i : Fin 1, Fact (0 < circlePeriod i) := fun _ ↦ ⟨Real.two_pi_pos⟩
  refine ⟨{cosField}, ?_, ?_, ?_⟩
  · refine ⟨cosField, Set.mem_singleton _,
      torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ 0)),
      torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ Real.pi)), ?_⟩
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp at h0
    linarith
  · intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact cosField_isC2WithHessianBound
  · intro k hk
    have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    set h : ℝ := Real.pi / (k : ℝ)
    have hh_pos : 0 < h := div_pos Real.pi_pos (Nat.cast_pos.mpr hk)
    let c : Fin (2 * k) → PeriodicTorus 1 circlePeriod := fun j ↦
      torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ (j.val : ℝ) * h))
    let V : Fin (2 * k) → Set (PeriodicTorus 1 circlePeriod) := fun j ↦
      {y | (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ) ∈
        Set.Ico ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h)}
    have h2kh : (2 * k : ℝ) * h = 2 * Real.pi := by
      dsimp only [h]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      field_simp [hk_ne]
    have hdiam_le : ∀ j : Fin (2 * k), Metric.diam (V j) ≤ h := fun j ↦ by
      refine Metric.diam_le_of_forall_dist_le hh_pos.le fun y₁ hy₁ y₂ hy₂ ↦ ?_
      simp only [V, Set.mem_ofPred_eq] at hy₁ hy₂
      set t₁ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y₁ 0) : ℝ)
      set t₂ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y₂ 0) : ℝ)
      have habs : |t₁ - t₂| ≤ h :=
        abs_le.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
      have hdist_eq : dist y₁ y₂ = ‖y₁ 0 - y₂ 0‖ := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        simp [Real.sqrt_sq (norm_nonneg _)]
      rw [hdist_eq]
      have hsub : y₁ 0 - y₂ 0 = ((t₁ - t₂ : ℝ) : AddCircle (2 * Real.pi)) := by
        have h1 : ((t₁ : ℝ) : AddCircle (2 * Real.pi)) = y₁ 0 := AddCircle.coe_equivIco
        have h2 : ((t₂ : ℝ) : AddCircle (2 * Real.pi)) = y₂ 0 := AddCircle.coe_equivIco
        rw [← h1, ← h2, QuotientAddGroup.mk_sub]
      rw [hsub]
      have hle_pi : |t₁ - t₂| ≤ (2 * Real.pi) / 2 := by
        have : h ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
        linarith
      have hnorm : ‖((t₁ - t₂ : ℝ) : AddCircle (2 * Real.pi))‖ = |t₁ - t₂| := by
        rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
          abs_of_pos Real.two_pi_pos]
        exact hle_pi
      rw [hnorm]
      exact habs
    have hV_cover : (⋃ j : Fin (2 * k), V j) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      set t : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ)
      have ht := (AddCircle.equivIco (2 * Real.pi) 0 (y 0)).2
      have ht0 : 0 ≤ t := ht.1
      have ht2pi : t < 2 * Real.pi := by linarith [ht.2]
      set j_nat : ℕ := Nat.floor (t / h)
      have hj_lt : j_nat < 2 * k := by
        have hdiv_lt : t / h < (2 * k : ℕ) := by
          rw [div_lt_iff₀ hh_pos]
          push_cast
          linarith [h2kh]
        exact (Nat.floor_lt (div_nonneg ht0 hh_pos.le)).mpr hdiv_lt
      refine ⟨⟨j_nat, hj_lt⟩, ?_⟩
      simp only [V, Set.mem_ofPred_eq]
      exact ⟨(le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg ht0 hh_pos.le)),
        (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (t / h))⟩
    have hc_mem : ∀ j : Fin (2 * k), c j ∈ V j := fun j ↦ by
      simp only [V, Set.mem_ofPred_eq]
      have hmem_2pi : (j.val : ℝ) * h ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by
        rw [zero_add]
        have hj : (j.val : ℝ) < (2 * k : ℝ) := by exact_mod_cast j.isLt
        exact ⟨by positivity, (mul_lt_mul_of_pos_right hj hh_pos).trans_eq h2kh⟩
      have hequiv : (AddCircle.equivIco (2 * Real.pi) 0 ((c j) 0) : ℝ) = (j.val : ℝ) * h := by
        dsimp only [c]
        rw [torusQuot_apply, AddCircle.equivIco_coe_of_mem hmem_2pi]
      rw [hequiv]
      exact ⟨le_rfl, by nlinarith⟩
    have hfill_ge : h / 2 ≤ Metric.fillDistance (Set.range c) Set.univ := by
      set p : PeriodicTorus 1 circlePeriod :=
        torusQuot 1 circlePeriod (WithLp.toLp 2 (fun _ ↦ h / 2))
      have hinf_le : Metric.infDist p (Set.range c) ≤
          Metric.fillDistance (Set.range c) Set.univ :=
        Metric.le_fillDistance_of_mem (isCompact_periodicTorus 1 circlePeriod).isBounded
          (Set.mem_univ p)
      refine le_trans ?_ hinf_le
      have hne : (Set.range c).Nonempty := ⟨c ⟨0, by omega⟩, ⟨_, rfl⟩⟩
      rw [Metric.le_infDist hne]
      rintro _ ⟨i, rfl⟩
      have hdist_eq : dist p (c i) =
          ‖(((i.val : ℝ) * h - h / 2 : ℝ) : AddCircle (2 * Real.pi))‖ := by
        rw [dist_eq_norm, PiLp.norm_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Real.sqrt_sq (norm_nonneg _)]
        have hsub : (p - c i) 0 =
            -((((i.val : ℝ) * h - h / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
          dsimp only [p, c]
          simp only [PiLp.sub_apply, torusQuot_apply]
          rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg]
          congr 1
          ring
        rw [hsub, norm_neg]
      rw [hdist_eq]
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.cast_zero, zero_mul, zero_sub]
        have hle_pi : |-(h / 2)| ≤ 2 * Real.pi / 2 := by
          have : h ≤ Real.pi := div_le_self Real.pi_pos.le (by exact_mod_cast hk)
          rw [abs_neg, abs_of_pos (by positivity)]
          linarith
        have hnorm : ‖((-(h / 2) : ℝ) : AddCircle (2 * Real.pi))‖ = |-(h / 2)| := by
          rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
            abs_of_pos Real.two_pi_pos]
          exact hle_pi
        rw [hnorm, abs_neg, abs_of_pos (by positivity)]
      · set d : ℝ := (i.val : ℝ) * h - h / 2
        have h1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
        have hi_le : (i.val : ℝ) + 1 ≤ (2 * k : ℝ) := by exact_mod_cast i.isLt
        have hd_lo : h / 2 ≤ d := by dsimp only [d]; nlinarith
        have hd_hi : d ≤ 2 * Real.pi - h := by dsimp only [d]; nlinarith [h2kh]
        by_cases hd_pi : d ≤ Real.pi
        · have hnorm : ‖((d : ℝ) : AddCircle (2 * Real.pi))‖ = |d| := by
            rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
              abs_of_pos Real.two_pi_pos, abs_of_nonneg (by linarith)]
            linarith
          rw [hnorm, abs_of_nonneg (by linarith)]
          exact hd_lo
        · push Not at hd_pi
          have hshift : ((d : ℝ) : AddCircle (2 * Real.pi)) =
              ((d - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
            have : d = (d - 2 * Real.pi) + 2 * Real.pi := by ring
            conv_lhs => rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
          rw [hshift]
          have hnorm : ‖((d - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ =
              |d - 2 * Real.pi| := by
            rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne',
              abs_of_pos Real.two_pi_pos, abs_of_neg (by linarith)]
            linarith
          rw [hnorm, abs_of_neg (by linarith)]
          linarith
    have hfill_le : Metric.fillDistance (Set.range c) Set.univ ≤ h := by
      rw [Metric.fillDistance_le_iff Set.univ_nonempty
        (isCompact_periodicTorus 1 circlePeriod).isBounded]
      intro y _
      have hy_mem : y ∈ ⋃ j : Fin (2 * k), V j := hV_cover.symm ▸ Set.mem_univ y
      rcases Set.mem_iUnion.mp hy_mem with ⟨j, hj⟩
      refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self j)).trans ?_
      have hbdd : Bornology.IsBounded (V j) :=
        (isCompact_periodicTorus 1 circlePeriod).isBounded.subset (Set.subset_univ _)
      exact (Metric.dist_le_diam_of_mem hbdd hj (hc_mem j)).trans (hdiam_le j)
    have hV_part : HasEqualVolumePartition 1 (2 * k) circlePeriod c V := by
      rw [hasEqualVolumePartition_def]
      refine ⟨?_, ?_, hV_cover, hc_mem, fun j ↦ by linarith [hdiam_le j, hfill_ge], ?_⟩
      · intro j
        have hmeas_map : Measurable (fun y : PeriodicTorus 1 circlePeriod ↦
            (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ)) :=
          (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
            |>.comp
              (PiLp.continuous_apply 2 (fun i : Fin 1 ↦ AddCircle (circlePeriod i)) 0).measurable)
        exact measurableSet_Ico.preimage hmeas_map
      · intro i j hij
        refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
        simp only [V, Set.mem_ofPred_eq] at hyi hyj
        have hne : i.val ≠ j.val := fun hval ↦ hij (Fin.ext hval)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          have : ((i.val : ℝ) + 1) * h ≤ (j.val : ℝ) * h :=
            mul_le_mul_of_nonneg_right hle hh_pos.le
          linarith [hyi.2, hyj.1]
        · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
          have : ((j.val : ℝ) + 1) * h ≤ (i.val : ℝ) * h :=
            mul_le_mul_of_nonneg_right hle hh_pos.le
          linarith [hyj.2, hyi.1]
      · intro j
        rw [Measure.real_def, torusVolume_def, torusTotalVolume_def]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
          circlePeriod_apply]
        have hmeas_cell : MeasurableSet (V j) := by
          have hmeas_map : Measurable (fun y : PeriodicTorus 1 circlePeriod ↦
              (AddCircle.equivIco (2 * Real.pi) 0 (y 0) : ℝ)) :=
            (measurable_subtype_coe.comp
              (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp
                (PiLp.continuous_apply 2
                  (fun i : Fin 1 ↦ AddCircle (circlePeriod i)) 0).measurable
          exact measurableSet_Ico.preimage hmeas_map
        rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hmeas_cell]
        set I : Set ℝ := Set.Ico ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h)
        set A : Set (AddCircle (2 * Real.pi)) :=
          (fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) ⁻¹' I
        have hpre : WithLp.toLp 2 ⁻¹' V j = Set.univ.pi (fun _ : Fin 1 ↦ A) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_one]
          rfl
        rw [hpre, Measure.pi_pi]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
        have hmeas_I : MeasurableSet I := measurableSet_Ico
        have hmap := AddCircle.map_coe_equivIco_volume (T := 2 * Real.pi) 0
        have hmeas_eq : Measurable (fun θ : AddCircle (2 * Real.pi) ↦
            (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)) :=
          measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
        have hA : (volume : Measure (AddCircle (2 * Real.pi))) A =
            ((volume : Measure ℝ).restrict (Set.Ico 0 (0 + 2 * Real.pi))) I := by
          rw [← hmap, Measure.map_apply hmeas_eq hmeas_I]
        rw [hA, Measure.restrict_apply hmeas_I]
        have hsub : I ⊆ Set.Ico 0 (0 + 2 * Real.pi) := by
          intro t ht
          rw [zero_add]
          have hle : (j.val : ℝ) + 1 ≤ (2 * k : ℝ) := by exact_mod_cast j.isLt
          exact ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 (by nlinarith [h2kh])⟩
        rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        dsimp only [h]
        push_cast
        field_simp [hk_ne]
        ring
    have hδ_rate : Metric.fillDistance (Set.range c) Set.univ ≤
        (2 * Real.pi) * ((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) := by
      have hrate_eq : (2 * Real.pi) * ((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)) = h := by
        rw [div_one, Real.rpow_neg_one]
        dsimp only [h]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        push_cast
        field_simp [hk_ne]
      exact hfill_le.trans_eq hrate_eq.symm
    have hdisc_rate : discretizationError (by omega : 0 < 2 * k)
        (optimalBandwidth 1 circlePeriod 1 (Metric.fillDistance (Set.range c) Set.univ))
        c {cosField} ≤
        optimizedDiscConst 1 circlePeriod 1 *
          (2 * Real.pi) ^ ((2 : ℝ) / 3) *
          ((2 * k : ℕ) : ℝ) ^ (-(2 : ℝ) / (3 * (1 : ℝ))) := by
      have hcor := cor_optimized_discretization_rate (D := 1) (p := 1) (N := 2 * k)
        (L := circlePeriod) (M := 1) (by omega) (by omega) (by norm_num) {cosField}
        (fun u hu ↦ by
          rw [Set.mem_singleton_iff] at hu
          subst hu
          exact cosField_isC2WithHessianBound)
        hV_part
      have hδ_nn : 0 ≤ Metric.fillDistance (Set.range c) Set.univ := Metric.fillDistance_nonneg _ _
      have hN_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow : (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) ≤
          (2 * Real.pi) ^ ((2 : ℝ) / 3) *
            ((2 * k : ℕ) : ℝ) ^ (-(2 : ℝ) / (3 * (1 : ℝ))) := by
        calc
          (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3)
              ≤ ((2 * Real.pi) * ((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hδ_nn hδ_rate (by norm_num)
          _ = (2 * Real.pi) ^ ((2 : ℝ) / 3) *
                (((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ^ ((2 : ℝ) / 3) :=
            Real.mul_rpow Real.two_pi_pos.le (Real.rpow_nonneg hN_pos.le _)
          _ = (2 * Real.pi) ^ ((2 : ℝ) / 3) *
                ((2 * k : ℕ) : ℝ) ^ (-(2 : ℝ) / (3 * (1 : ℝ))) := by
            rw [← Real.rpow_mul hN_pos.le]
            congr 2
            norm_num
      calc
        discretizationError (by omega : 0 < 2 * k)
            (optimalBandwidth 1 circlePeriod 1 (Metric.fillDistance (Set.range c) Set.univ))
            c {cosField}
            ≤ optimizedDiscConst 1 circlePeriod 1 *
                (Metric.fillDistance (Set.range c) Set.univ) ^ ((2 : ℝ) / 3) := hcor
        _ ≤ optimizedDiscConst 1 circlePeriod 1 *
              ((2 * Real.pi) ^ ((2 : ℝ) / 3) *
                ((2 * k : ℕ) : ℝ) ^ (-(2 : ℝ) / (3 * (1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow
            (optimizedDiscConst_pos (D := 1) (by omega) circlePeriod (by norm_num)).le
        _ = optimizedDiscConst 1 circlePeriod 1 *
              (2 * Real.pi) ^ ((2 : ℝ) / 3) *
              ((2 * k : ℕ) : ℝ) ^ (-(2 : ℝ) / (3 * (1 : ℝ))) := by ring
    exact ⟨c, V, hV_part, lt_of_lt_of_le (by positivity) hfill_ge, hδ_rate, hdisc_rate⟩

end Papers.arxiv_2609_35531
