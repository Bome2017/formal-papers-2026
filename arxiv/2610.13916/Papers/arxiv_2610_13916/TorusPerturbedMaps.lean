module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916, https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.SobolevKernel
public import Papers.arxiv_2610_13916.TorusExamples

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Torus Perturbed Maps: Noisy Rotations and Noisy Expanding Maps

This module formalizes Examples 3.14–3.15 (`hilbert_scale.tex`) and Appendices B.3–B.4
(`fourier.tex:195-258`) of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`):

1. **Noisy rotation on $\mathbb{T}^d$ (`ex:noisy-irrational-rotation`, Appendix B.3)**:
   Sobolev weights `sobolevRotationWeight s` ($a_m = (1 + |m|^2)^{-s}$ for $m \ne 0$), exact
   summability threshold $2 s \alpha > d$, commutation of the Markov operator with the centered
   kernel integral operator (`Corollary 3.13`), Hilbert-scale contraction with $\rho_\alpha = \rho$,
   and geometric MMD convergence at all admissible scales including $\alpha = 1$.
2. **1D torus–`[0, 1)` isomorphism and wrapped Gaussian torus density**:
   measure-preserving equivalence `unitAddTorusFin1EquivIcoZeroOne`, continuous periodic density
   `wrappedGaussianTorusDensity`, `IsTorusProbDensity`, and exact Fourier transform
   $\widehat{\upsilon}_\eta(m) = e^{-2\pi^2 \eta^2 m^2}$.
3. **Noisy expanding map on $\mathbb{T}$ (`ex:noisy-expanding-map`, Appendix B.4)**:
   Sobolev weights `sobolevExpandingWeight s` ($a_m = |m|^{-2s}$ for $m \ne 0$), summability
   threshold $s \alpha > 1/2$, exact $L^2_0(\pi)$ spectral radius
   $\rho = e^{-2\pi^2 \eta^2}$, exact weighted Hilbert-scale contraction norm
   $R_\alpha = \ell^{s\alpha} e^{-2\pi^2 \eta^2}$, admissibility equivalence
   $\eta^2 > (\log \ell)/(4\pi^2)$, and geometric MMD contraction.

## Source correspondence

- `hilbert_scale.tex`:
  - `\label{ex:noisy-irrational-rotation}` (`hilbert_scale.tex:374-394`):
    `sobolevRotationWeight`, `isSymmetricFourierWeight_sobolevRotationWeight`,
    `comm_centeredMarkovL2Op_centeredIntegralOp_torusFourier`, `fourierScaleContraction_rotation`,
    `isHilbertScaleContracted_sobolevRotation`, `mmd_sobolevRotation_pow_comp_le`,
    `mmd_sobolevRotation_feature_pow_comp_le`.
  - `\label{ex:noisy-expanding-map}`, `\label{eq:noisy-expanding-two-conditions}`,
    `\label{eq:expanding-noise-threshold}` (`hilbert_scale.tex:396-444`):
    `sobolevExpandingWeight`, `markovSpectralRadius_noisyExpanding`,
    `fourierScaleContraction_sobolevExpandingWeight`, `noisyExpanding_conditions_iff`,
    `exists_admissible_alpha_noisyExpanding_iff`, `isHilbertScaleContracted_noisyExpanding`,
    `mmd_sobolevExpanding_pow_comp_le`.
- `fourier.tex`:
  - `\label{app:noisy-rotation-details}` (`fourier.tex:195-223`):
    `summable_sobolevRotationWeight_rpow_iff`, `mmd_sobolevRotation_feature_pow_comp_le`.
  - `\label{app:noisy-expanding-details}` (`fourier.tex:224-258`):
    `mFourierCoeff_wrappedGaussianTorusDensity`, `summable_sobolevExpandingWeight_rpow_iff`,
    `tsum_sobolevExpandingWeight_rpow`.

-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
  Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

/-! ### 1. Example 3.14: Noisy rotation on the torus $\mathbb{T}^d$ -/

section NoisyRotationExample

/-- Periodic Sobolev weights on $\mathbb{Z}^\iota$ for the noisy torus rotation:
$a_0 = 0$ and $a_m = (1 + \sum_i m_i^2)^{-s}$ for $m \ne 0$. -/
def sobolevRotationWeight {ι : Type*} [Fintype ι] (s : ℝ) (m : ι → ℤ) : ℝ :=
  if m = 0 then 0 else (1 + ∑ i : ι, (m i : ℝ) ^ 2) ^ (-s)

theorem sobolevRotationWeight_def {ι : Type*} [Fintype ι] (s : ℝ) (m : ι → ℤ) :
    sobolevRotationWeight s m = if m = 0 then 0 else (1 + ∑ i : ι, (m i : ℝ) ^ 2) ^ (-s) := by
  rfl

@[simp, grind =]
theorem sobolevRotationWeight_zero {ι : Type*} [Fintype ι] (s : ℝ) :
    sobolevRotationWeight s (0 : ι → ℤ) = 0 := by simp [sobolevRotationWeight]

@[simp, grind =]
theorem sobolevRotationWeight_neg {ι : Type*} [Fintype ι] (s : ℝ) (m : ι → ℤ) :
    sobolevRotationWeight s (-m) = sobolevRotationWeight s m := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp [sobolevRotationWeight, hm]

theorem sobolevRotationWeight_eq_of_ne_zero {ι : Type*} [Fintype ι] (s : ℝ) {m : ι → ℤ}
    (hm : m ≠ 0) :
    sobolevRotationWeight s m = (1 + ∑ i : ι, (m i : ℝ) ^ 2) ^ (-s) := by
  simp [sobolevRotationWeight, hm]

theorem sobolevRotationWeight_pos {ι : Type*} [Fintype ι] (s : ℝ) {m : ι → ℤ} (hm : m ≠ 0) :
    0 < sobolevRotationWeight s m := by
  rw [sobolevRotationWeight_eq_of_ne_zero s hm]
  exact Real.rpow_pos_of_pos (by positivity) (-s)

theorem sobolevRotationWeight_nonneg {ι : Type*} [Fintype ι] (s : ℝ) (m : ι → ℤ) :
    0 ≤ sobolevRotationWeight s m := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (sobolevRotationWeight_pos s hm).le

private lemma norm_sq_le_sum_sq {ι : Type*} [Fintype ι] [Nonempty ι] (m : ι → ℤ) :
    ‖m‖ ^ 2 ≤ ∑ i : ι, (m i : ℝ) ^ 2 := by
  rw [Pi.norm_def]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : ι ↦ ‖m i‖₊)
  rw [hi₀, coe_nnNorm, ← Int.norm_cast_real, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (m i : ℝ)) (Finset.mem_univ i₀)

private lemma one_le_norm_of_ne_zero {ι : Type*} [Fintype ι] {m : ι → ℤ} (hm : m ≠ 0) :
    (1 : ℝ) ≤ ‖m‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h2 : |(m i : ℝ)| ≤ ‖m‖ := by
    simpa only [← Int.norm_cast_real, Real.norm_eq_abs] using norm_le_pi_norm m i
  exact h1.trans h2

/-- Summability of `(sobolevRotationWeight s m) ^ α` over `m ≠ 0` whenever `2 * s * α > d`. -/
theorem summable_sobolevRotationWeight_rpow {ι : Type*} [Fintype ι] {s α : ℝ}
    (h : (Fintype.card ι : ℝ) < 2 * s * α) :
    Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ sobolevRotationWeight s m.1 ^ α := by
  by_cases hι : IsEmpty ι
  · have : IsEmpty {m : ι → ℤ // m ≠ 0} :=
      ⟨fun m ↦ m.2 (funext fun i ↦ (IsEmpty.false i).elim)⟩
    exact summable_empty
  · rw [not_isEmpty_iff] at hι
    have hneg_lt : -(2 * s * α) < -(Fintype.card ι : ℝ) := by linarith
    have hlat : Summable fun m : ι → ℤ ↦ ‖m‖ ^ (-(2 * s * α)) :=
      TauCeti.summable_pi_int_norm_rpow (d := ι) (-(2 * s * α)) hneg_lt
    have hpsa : 0 ≤ s * α := by
      have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      linarith
    refine Summable.of_nonneg_of_le
      (fun m ↦ Real.rpow_nonneg (sobolevRotationWeight_nonneg s m.1) α)
      (fun m ↦ ?_) (hlat.comp_injective Subtype.val_injective)
    have hm_pos : (0 : ℝ) < ‖m.1‖ := zero_lt_one.trans_le (one_le_norm_of_ne_zero m.2)
    have hbase : ‖m.1‖ ^ 2 ≤ 1 + ∑ i : ι, (m.1 i : ℝ) ^ 2 :=
      (norm_sq_le_sum_sq m.1).trans (le_add_of_nonneg_left zero_le_one)
    rw [sobolevRotationWeight_eq_of_ne_zero s m.2, ← Real.rpow_mul (by positivity),
      show -s * α = -(s * α) by ring]
    calc (1 + ∑ i : ι, (m.1 i : ℝ) ^ 2) ^ (-(s * α))
        ≤ (‖m.1‖ ^ 2) ^ (-(s * α)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hm_pos 2) hbase (neg_nonpos.mpr hpsa)
      _ = ‖m.1‖ ^ (-(2 * s * α)) := by
          rw [← Real.rpow_natCast ‖m.1‖ 2, ← Real.rpow_mul hm_pos.le, Nat.cast_two]
          congr 1; ring

/-- Exact Hilbert-scale summability characterization (`fourier.tex:205-209`) on `UnitAddTorus ι`
($d = |\iota| \ge 1$): $\sum_{m \ne 0} (1 + |m|^2)^{-s \alpha} < \infty \iff 2 s \alpha > d$. -/
theorem summable_sobolevRotationWeight_rpow_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (s α : ℝ) :
    Summable (fun m : {m : ι → ℤ // m ≠ 0} ↦ sobolevRotationWeight s m.1 ^ α) ↔
      (Fintype.card ι : ℝ) < 2 * s * α := by
  classical
  refine ⟨fun hsum ↦ ?_, fun h ↦ summable_sobolevRotationWeight_rpow h⟩
  have hrew : ∀ m : {m : ι → ℤ // m ≠ 0},
      sobolevRotationWeight s m.1 ^ α = (1 + ∑ i : ι, (m.1 i : ℝ) ^ 2) ^ (-(s * α)) := fun m ↦ by
    rw [sobolevRotationWeight_eq_of_ne_zero s m.2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hpsa_pos : 0 < s * α := by
    by_contra hle; push Not at hle
    let f : ℕ → {m : ι → ℤ // m ≠ 0} := fun k ↦
      ⟨fun _ ↦ ((k + 1 : ℕ) : ℤ), fun h0 ↦ by
        have := congrFun h0 (Classical.arbitrary ι); simp at this; omega⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
      have := congrFun (congrArg Subtype.val hk) (Classical.arbitrary ι)
      exact Nat.succ_injective (Int.ofNat.inj this)
    have hnat := hsum.comp_injective hf_inj
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ sobolevRotationWeight s (f k).1 ^ α := fun k ↦ by
      rw [hrew (f k)]
      refine Real.one_le_rpow ?_ (neg_nonneg.mpr hle)
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ((f k).1 i : ℝ)]
    have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) hge1 hnat
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1.tendsto_atTop_zero)
  by_contra hle; push Not at hle
  let g : (ι → ℤ) → ℝ := fun m ↦ if m = 0 then 0 else sobolevRotationWeight s m ^ α
  have hg_sum : Summable g := by
    refine (Subtype.val_injective.summable_iff fun m hm ↦ ?_).mp (hsum.congr fun m ↦ by
      simp [g, m.2])
    have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
    subst hm0; simp [g]
  have hg_nn : ∀ m : ι → ℤ, 0 ≤ g m := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [g]
    · simp [g, hm, Real.rpow_nonneg (sobolevRotationWeight_nonneg s m) α]
  let B : ℕ → Finset (ι → ℤ) := fun j ↦
    Fintype.piFinset fun _ : ι ↦ Finset.Ico ((2 ^ j : ℕ) : ℤ) ((2 ^ (j + 1) : ℕ) : ℤ)
  have hB_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hne.symm hm₂ hm₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    dsimp only [B] at hm₁ hm₂
    have hmem₁ := (Fintype.mem_piFinset.mp hm₁) (Classical.arbitrary ι)
    have hmem₂ := (Fintype.mem_piFinset.mp hm₂) (Classical.arbitrary ι)
    rw [Finset.mem_Ico] at hmem₁ hmem₂
    have hpow : (2 ^ (j₁ + 1) : ℕ) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
    have hpowZ : ((2 ^ (j₁ + 1) : ℕ) : ℤ) ≤ ((2 ^ j₂ : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  have hB_card (j : ℕ) : (B j).card = (2 ^ j) ^ Fintype.card ι := by
    dsimp only [B]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Ico]
    congr 1
    have heq : ((2 ^ (j + 1) : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']; ring
    rw [heq, Int.toNat_natCast]
  have hc_pos : (0 : ℝ) < (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) := by positivity
  have hB_sum_ge (j : ℕ) :
      (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) ≤ ∑ m ∈ B j, g m := by
    have hterm (m : ι → ℤ) (hm : m ∈ B j) :
        (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) *
            ((2 : ℝ) ^ j) ^ (-(2 * s * α)) ≤ g m := by
      dsimp only [B] at hm
      have hm_ne : m ≠ 0 := fun h0 ↦ by
        have hmem := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hm) (Classical.arbitrary ι))
        rw [h0, Pi.zero_apply] at hmem
        have : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by exact_mod_cast Nat.pow_pos (by norm_num : 0 < 2)
        omega
      rw [show g m = sobolevRotationWeight s m ^ α by simp [g, hm_ne], hrew ⟨m, hm_ne⟩]
      have hsq_le (i : ι) : (m i : ℝ) ^ 2 ≤ 4 * ((2 : ℝ) ^ j) ^ 2 := by
        have hmem := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hm) i)
        have hm0 : (0 : ℝ) ≤ (m i : ℝ) := by
          have : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
          exact_mod_cast this.trans hmem.1
        have hmlt : (m i : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
          have h2 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by push_cast; ring
          exact_mod_cast hmem.2.le.trans_eq (by exact_mod_cast h2)
        exact (pow_le_pow_left₀ hm0 hmlt 2).trans_eq (by ring)
      have h2j_sq : (1 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2 :=
        one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hbase_le :
          1 + ∑ i : ι, (m i : ℝ) ^ 2 ≤ (4 * (Fintype.card ι : ℝ) + 1) * ((2 : ℝ) ^ j) ^ 2 := by
        have hsum_le : ∑ i : ι, (m i : ℝ) ^ 2 ≤
            ∑ _ : ι, (4 * ((2 : ℝ) ^ j) ^ 2) := Finset.sum_le_sum fun i _ ↦ hsq_le i
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
        linarith
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (neg_nonpos.mpr hpsa_pos.le)
      refine le_trans (le_of_eq ?_) hr
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ j) 2,
        ← Real.rpow_mul (by positivity), Nat.cast_two]
      congr 2; ring
    calc (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α))
        = (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) * 1 := (mul_one _).symm
      _ ≤ (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) *
            ((2 : ℝ) ^ j) ^ ((Fintype.card ι : ℝ) - 2 * s * α) := by
          refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
          exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (sub_nonneg.mpr hle)
      _ = ((2 : ℝ) ^ j) ^ (Fintype.card ι) *
            ((4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) *
              ((2 : ℝ) ^ j) ^ (-(2 * s * α))) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ j) (Fintype.card ι),
            mul_left_comm, ← Real.rpow_add (by positivity), sub_eq_add_neg]
      _ = ∑ _ ∈ B j, ((4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) *
            ((2 : ℝ) ^ j) ^ (-(2 * s * α))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hB_card j]; push_cast; rfl
      _ ≤ ∑ m ∈ B j, g m := Finset.sum_le_sum hterm
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' m, g m) / (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)))
  have hcontra :
      (N : ℝ) * (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) ≤ ∑' m : ι → ℤ, g m := by
    calc (N : ℝ) * (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α))
        = ∑ _ ∈ Finset.range N, (4 * (Fintype.card ι : ℝ) + 1) ^ (-(s * α)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, ∑ m ∈ B j, g m := Finset.sum_le_sum fun j _ ↦ hB_sum_ge j
      _ = ∑ m ∈ (Finset.range N).biUnion B, g m := by
          rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hB_disj hne]
      _ ≤ ∑' m : ι → ℤ, g m := hg_sum.sum_le_tsum _ fun m _ ↦ hg_nn m
  exact not_le.mpr ((div_lt_iff₀ hc_pos).mp hN) hcontra

/-- `sobolevRotationWeight s` is a symmetric summable Fourier weight whenever $s > d / 2$. -/
theorem isSymmetricFourierWeight_sobolevRotationWeight {ι : Type*} [Fintype ι] {s : ℝ}
    (hs : (Fintype.card ι : ℝ) / 2 < s) :
    IsSymmetricFourierWeight (sobolevRotationWeight (ι := ι) s) := by
  rw [isSymmetricFourierWeight_iff]
  refine ⟨sobolevRotationWeight_nonneg s (0 : ι → ℤ), fun m hm ↦ sobolevRotationWeight_pos s hm,
    fun m ↦ sobolevRotationWeight_neg s m, ?_⟩
  have hsub : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ sobolevRotationWeight s m.1 := by
    simpa only [Real.rpow_one] using
      summable_sobolevRotationWeight_rpow (ι := ι) (s := s) (α := 1) (by linarith)
  exact (Subtype.val_injective.summable_iff fun m hm ↦ by
    have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
    subst hm0; exact sobolevRotationWeight_zero s).mp hsub

/-- **Commutation for noisy translations (`fourier.tex:216`, Corollary 3.13)**:
when $\ell = 1$, `centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)` commutes with
`centeredIntegralOp (memLp_torusFourierFeature ha)` on $L_0^2(\pi)$. -/
theorem comm_centeredMarkovL2Op_centeredIntegralOp_torusFourier {ι : Type*} [Fintype ι]
    {a : (ι → ℤ) → ℝ} (ha : IsSymmetricFourierWeight a) (ω : UnitAddTorus ι)
    {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ) :
    (centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
        (invariant_torusLinearNoiseKernel le_rfl ω hυ)).comp
        (centeredIntegralOp (memLp_torusFourierFeature ha)) =
      (centeredIntegralOp (memLp_torusFourierFeature ha)).comp
        (centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
          (invariant_torusLinearNoiseKernel le_rfl ω hυ)) := by
  ext1 f; apply Subtype.ext; apply Lp.ext
  have hdiff_zero :
      ((centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
          (invariant_torusLinearNoiseKernel le_rfl ω hυ)
          (centeredIntegralOp (memLp_torusFourierFeature ha) f)).1) =
        ((centeredIntegralOp (memLp_torusFourierFeature ha)
          (centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
            (invariant_torusLinearNoiseKernel le_rfl ω hυ) f)).1) := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    set u : Lp ℝ 2 (volume : Measure (UnitAddTorus ι)) :=
      (centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
        (invariant_torusLinearNoiseKernel le_rfl ω hυ)
        (centeredIntegralOp (memLp_torusFourierFeature ha) f)).1
    set v : Lp ℝ 2 (volume : Measure (UnitAddTorus ι)) :=
      (centeredIntegralOp (memLp_torusFourierFeature ha)
        (centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
          (invariant_torusLinearNoiseKernel le_rfl ω hυ) f)).1
    have hcoeff_u (n : ι → ℤ) :
        UnitAddTorus.mFourierCoeff (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) n =
          UnitAddTorus.mFourierCoeff (fun x ↦ ((v : UnitAddTorus ι → ℝ) x : ℂ)) n := by
      have hu := mFourierCoeff_centeredMarkovL2Op_torusLinearNoiseKernel
        le_rfl ω hυ (centeredIntegralOp (memLp_torusFourierFeature ha) f) n
      have hsing (m : ι → ℤ) : (1 : ℕ) • m = n ↔ m = n := by rw [one_smul]
      simp_rw [hsing] at hu
      have hv := mFourierCoeff_centeredIntegralOp ha
        (centeredMarkovL2Op (torusLinearNoiseKernel 1 ω hυ)
          (invariant_torusLinearNoiseKernel le_rfl ω hυ) f) n
      have hm := mFourierCoeff_centeredMarkovL2Op_torusLinearNoiseKernel le_rfl ω hυ f n
      simp_rw [hsing] at hm
      rw [tsum_ite_eq] at hu hm
      have hi := mFourierCoeff_centeredIntegralOp ha f n
      change UnitAddTorus.mFourierCoeff (fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ)) n = _ at hu
      change UnitAddTorus.mFourierCoeff (fun x ↦ ((v : UnitAddTorus ι → ℝ) x : ℂ)) n = _ at hv
      rw [hu, hv, hm, hi]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]; ring
    let hpi := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := ι)
    let w : Lp ℂ 2 (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle) :=
      hpi ▸ Complex.ofRealCLM.compLp (u - v)
    have hcast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂) (z : Lp ℂ 2 μ₁),
        ((heq ▸ z : Lp ℂ 2 μ₂) : UnitAddTorus ι → ℂ) =ᵐ[μ₁] (z : UnitAddTorus ι → ℂ) := by
      intro μ₁ μ₂ heq z; subst heq; rfl
    have hw_ae : (w : UnitAddTorus ι → ℂ) =ᵐ[volume]
        fun x ↦ ((u : UnitAddTorus ι → ℝ) x : ℂ) - ((v : UnitAddTorus ι → ℝ) x : ℂ) := by
      refine (hcast hpi (Complex.ofRealCLM.compLp (u - v))).trans ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (u - v), Lp.coeFn_sub u v] with x hx1 hx2
      have hx1' : (Complex.ofRealCLM.compLp (u - v) : UnitAddTorus ι → ℂ) x =
          (((u - v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) x : ℂ) := hx1
      rw [hx1', hx2, Pi.sub_apply, Complex.ofReal_sub]
    have hw_zero : ∀ n : ι → ℤ, UnitAddTorus.mFourierCoeff (w : UnitAddTorus ι → ℂ) n = 0 :=
      fun n ↦ by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          integral_congr_ae (ae_eq_rfl.smul hw_ae)]
        have hiu : Integrable
            (fun x ↦ UnitAddTorus.mFourier (-n) x • ((u : UnitAddTorus ι → ℝ) x : ℂ)) volume :=
          (Complex.ofRealCLM.integrable_comp ((Lp.memLp u).integrable one_le_two)).bdd_mul
            (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
            (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
        have hiv : Integrable
            (fun x ↦ UnitAddTorus.mFourier (-n) x • ((v : UnitAddTorus ι → ℝ) x : ℂ)) volume :=
          (Complex.ofRealCLM.integrable_comp ((Lp.memLp v).integrable one_le_two)).bdd_mul
            (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
            (.of_forall fun z ↦ by rw [UnitAddTorus.norm_mFourier_apply])
        simp_rw [smul_sub]
        rw [integral_sub hiu hiv, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hcoeff_u n, sub_self]
    have hw_parseval : (∫ t : UnitAddTorus ι, ‖(w : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
        (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = 0 :=
      ((UnitAddTorus.hasSum_sq_mFourierCoeff w).congr_fun fun n ↦ by
        rw [hw_zero n, norm_zero, zero_pow two_ne_zero]).unique hasSum_zero
    have hpi_norm : (∫ t : UnitAddTorus ι, ‖(w : UnitAddTorus ι → ℂ) t‖ ^ 2 ∂
        (Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle)) = ‖u - v‖ ^ 2 := by
      have haeCast : ∀ {μ₁ μ₂ : Measure (UnitAddTorus ι)} (heq : μ₁ = μ₂)
          {g₁ g₂ : UnitAddTorus ι → ℝ}, g₁ =ᵐ[μ₁] g₂ → g₁ =ᵐ[μ₂] g₂ := by
        intro μ₁ μ₂ heq g₁ g₂ h; subst heq; exact h
      have hsq_ae : (fun t : UnitAddTorus ι ↦ ‖(w : UnitAddTorus ι → ℂ) t‖ ^ 2) =ᵐ[volume]
          fun t ↦ ⟪((u - v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) t,
            ((u - v : Lp ℝ 2 volume) : UnitAddTorus ι → ℝ) t⟫_ℝ := by
        filter_upwards [hcast hpi (Complex.ofRealCLM.compLp (u - v)),
          Complex.ofRealCLM.coeFn_compLp (u - v)] with x hx1 hx2
        rw [hx1, hx2]; simp [sq]
      rw [integral_congr_ae (haeCast hpi hsq_ae), ← hpi, ← L2.inner_def,
        real_inner_self_eq_norm_sq]
    exact hpi_norm ▸ hw_parseval
  exact hdiff_zero ▸ Filter.EventuallyEq.rfl

/-- At $\ell = 1$, the Fourier contraction factor `fourierScaleContraction a α 1 υ` agrees with
the $L^2_0(\pi)$ spectral radius `markovSpectralRadius` for every weight `a` nonvanishing on
nonzero modes and every $\alpha \in \mathbb{R}$. -/
theorem fourierScaleContraction_rotation {ι : Type*} [Fintype ι] {a : (ι → ℤ) → ℝ}
    (ha : ∀ m, m ≠ 0 → a m ≠ 0) (α : ℝ) (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ}
    (hυ : IsTorusProbDensity υ) :
    fourierScaleContraction a α 1 υ =
      markovSpectralRadius (torusLinearNoiseKernel 1 ω hυ)
        (invariant_torusLinearNoiseKernel le_rfl ω hυ) := by
  rw [fourierScaleContraction_def, markovSpectralRadius_torusLinearNoiseKernel le_rfl ω hυ]
  refine congrArg iSup (funext fun m ↦ ?_)
  rw [one_nsmul, div_self (ha m.1 m.2), Real.one_rpow, mul_one]

/-- **Example 3.14 (`ex:noisy-irrational-rotation`)**: on `UnitAddTorus ι`, for any $s > d / 2$
and any $\alpha > 0$ with $s \alpha > d / 2$, the noisy rotation kernel
`torusLinearNoiseKernel 1 ω hυ` satisfies `IsHilbertScaleContracted` with
$\rho_\alpha = \rho = \sup_{m \ne 0} |\widehat{\upsilon}(m)| < 1$ and
$\kappa_\alpha = (\sum_{m \ne 0} (1 + |m|^2)^{-s \alpha})^{1/2}$. -/
theorem isHilbertScaleContracted_sobolevRotation {ι : Type*} [Fintype ι]
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    {s α : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s) (hα0 : 0 ≤ α)
    (hsα : (Fintype.card ι : ℝ) / 2 < s * α) :
    let ha := isSymmetricFourierWeight_sobolevRotationWeight hs
    let hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ sobolevRotationWeight s m.1 ^ α :=
      summable_sobolevRotationWeight_rpow (by linarith)
    IsHilbertScaleContracted (torusLinearNoiseKernel 1 ω hυ) volume
      (memLp_torusFourierFeature ha) α (fourierScalePowerRealization ha hα0 hκ)
      (markovSpectralRadius (torusLinearNoiseKernel 1 ω hυ)
        (invariant_torusLinearNoiseKernel le_rfl ω hυ))
      (fourierScaleConst (sobolevRotationWeight (ι := ι) s) α) := by
  intro ha hκ
  have hbdd : BddAbove (Set.range fun m : {m : ι → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (υ u : ℂ)) m.1‖ *
        (sobolevRotationWeight s m.1 / sobolevRotationWeight s (1 • m.1)) ^ (α / 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [one_nsmul, div_self (sobolevRotationWeight_pos s m.2).ne', Real.one_rpow, mul_one]
    exact (norm_mFourierCoeff_lt_one_of_isTorusProbDensity hυ m.2).le
  have hgap : fourierScaleContraction (sobolevRotationWeight s) α 1 υ < 1 := by
    rw [fourierScaleContraction_rotation (fun _ hm ↦ (ha.pos hm).ne') α ω hυ]
    exact markovSpectralRadius_torusLinearNoiseKernel_lt_one le_rfl ω hυ
  have hcon := isHilbertScaleContracted_torusLinearNoiseKernel ha hα0 hκ le_rfl ω hυ hbdd hgap
  rwa [fourierScaleContraction_rotation (fun _ hm ↦ (ha.pos hm).ne') α ω hυ] at hcon

/-- Geometric $\mathrm{MMD}_\alpha$ relaxation bound for `ex:noisy-irrational-rotation`. -/
theorem mmd_sobolevRotation_pow_comp_le {ι : Type*} [Fintype ι]
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    {s α : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s) (hα0 : 0 ≤ α)
    (hsα : (Fintype.card ι : ℝ) / 2 < s * α)
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    let ha := isSymmetricFourierWeight_sobolevRotationWeight hs
    let hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ sobolevRotationWeight s m.1 ^ α :=
      summable_sobolevRotationWeight_rpow (by linarith)
    mmd (fourierScalePowerRealization ha hα0 hκ).representer
        (((torusLinearNoiseKernel 1 ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      fourierScaleConst (sobolevRotationWeight (ι := ι) s) α *
        markovSpectralRadius (torusLinearNoiseKernel 1 ω hυ)
          (invariant_torusLinearNoiseKernel le_rfl ω hυ) ^ n :=
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  (isHilbertScaleContracted_sobolevRotation ω hυ hs hα0 hsα).mmd_pow_comp_le
    (invariant_torusLinearNoiseKernel le_rfl ω hυ) μ n

/-- Level-$1$ canonical feature MMD convergence (`fourier.tex:217-222`) for
`ex:noisy-irrational-rotation`: whenever $s > d / 2$,
$\mathrm{MMD}_{\phi_s}(\mu P^n, \pi) \le \kappa_1 \rho^n$ for all probability measures $\mu$
and $n \in \mathbb{N}$. -/
theorem mmd_sobolevRotation_feature_pow_comp_le {ι : Type*} [Fintype ι]
    (ω : UnitAddTorus ι) {υ : UnitAddTorus ι → ℝ} (hυ : IsTorusProbDensity υ)
    {s : ℝ} (hs : (Fintype.card ι : ℝ) / 2 < s)
    (μ : Measure (UnitAddTorus ι)) [IsProbabilityMeasure μ] (n : ℕ) :
    let ha := isSymmetricFourierWeight_sobolevRotationWeight hs
    mmd (torusFourierFeature ha)
        (((torusLinearNoiseKernel 1 ω hυ) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      fourierScaleConst (sobolevRotationWeight (ι := ι) s) 1 *
        markovSpectralRadius (torusLinearNoiseKernel 1 ω hυ)
          (invariant_torusLinearNoiseKernel le_rfl ω hυ) ^ n := by
  intro ha
  have hκ : Summable fun m : {m : ι → ℤ // m ≠ 0} ↦ sobolevRotationWeight s m.1 ^ (1 : ℝ) :=
    summable_sobolevRotationWeight_rpow (by linarith)
  have hcon := isHilbertScaleContracted_sobolevRotation ω hυ hs zero_le_one (by linarith)
  have hcomp := isCompatiblePowerRealization_fourierScalePowerRealization ha zero_lt_one le_rfl hκ
  have hbdd : ∀ x : UnitAddTorus ι,
      ‖torusFourierFeature ha x‖ ≤ fourierScaleConst (sobolevRotationWeight s) 1 := fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (fourierScaleConst_nonneg _ _)).mp ?_
    have htsum : ∑' m : {m : ι → ℤ // m ≠ 0}, sobolevRotationWeight s m.1 =
        ∑' m : ι → ℤ, sobolevRotationWeight s m :=
      (Subtype.val_injective (p := fun m : ι → ℤ ↦ m ≠ 0)).tsum_eq
        (f := sobolevRotationWeight (ι := ι) s) fun m hm ↦
        ⟨⟨m, fun h0 ↦ hm (by rw [h0, sobolevRotationWeight_zero])⟩, rfl⟩
    rw [norm_torusFourierFeature_sq, fourierScaleConst_sq
      (a := sobolevRotationWeight (ι := ι) s) (fun m _ ↦ sobolevRotationWeight_nonneg s m) 1,
      ← htsum]
    exact le_of_eq (tsum_congr fun m ↦ (Real.rpow_one _).symm)
  have : IsProbabilityMeasure (torusNoiseMeasure υ) := isProbabilityMeasure_torusNoiseMeasure hυ
  have hm := hcon.mmd_feature_pow_comp_le (invariant_torusLinearNoiseKernel le_rfl ω hυ)
    zero_lt_one le_rfl hcomp (fourierScaleConst_nonneg _ _)
    (stronglyMeasurable_torusFourierFeature ha) hbdd μ n
  simpa only [sub_self, Real.rpow_zero, one_mul] using hm

end NoisyRotationExample

/-! ### 2. 1D torus–`[0, 1)` bridge and wrapped Gaussian torus density -/

section TorusIcoBridge

/-- Measurable equivalence between `UnitAddTorus (Fin 1)` and `Set.Ico (0 : ℝ) 1`. -/
def unitAddTorusFin1EquivIcoZeroOne : UnitAddTorus (Fin 1) ≃ᵐ Set.Ico (0 : ℝ) 1 :=
  (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).trans unitAddCircleEquivIcoZeroOne

@[simp, grind =]
theorem unitAddTorusFin1EquivIcoZeroOne_apply (u : UnitAddTorus (Fin 1)) :
    unitAddTorusFin1EquivIcoZeroOne u = unitAddCircleEquivIcoZeroOne (u 0) := by rfl

@[simp, grind =]
theorem unitAddTorusFin1EquivIcoZeroOne_symm_apply (x : Set.Ico (0 : ℝ) 1) (i : Fin 1) :
    unitAddTorusFin1EquivIcoZeroOne.symm x i = ((x : ℝ) : UnitAddCircle) := by rfl

/-- `unitAddTorusFin1EquivIcoZeroOne` preserves normalized Lebesgue measure `volume`. -/
theorem measurePreserving_unitAddTorusFin1EquivIcoZeroOne :
    MeasurePreserving unitAddTorusFin1EquivIcoZeroOne
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure (Set.Ico (0 : ℝ) 1)) := by
  have hpi : (volume : Measure (UnitAddTorus (Fin 1))) =
      Measure.pi fun _ : Fin 1 ↦ (volume : Measure UnitAddCircle) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
      show (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume by
        rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]]
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) := by
    rw [hpi]; exact volume_preserving_funUnique (Fin 1) UnitAddCircle
  exact measurePreserving_unitAddCircleEquivIcoZeroOne.comp h1

/-- Wrapped Gaussian density on the 1D torus `UnitAddTorus (Fin 1)` induced by periodizing
`wrappedGaussianDensity η`. -/
def wrappedGaussianTorusDensity (η : ℝ) (u : UnitAddTorus (Fin 1)) : ℝ :=
  (wrappedGaussianDensity_periodic η).lift (u 0)

theorem wrappedGaussianTorusDensity_def (η : ℝ) (u : UnitAddTorus (Fin 1)) :
    wrappedGaussianTorusDensity η u = (wrappedGaussianDensity_periodic η).lift (u 0) := by rfl

theorem wrappedGaussianTorusDensity_coe (η x : ℝ) :
    wrappedGaussianTorusDensity η (fun _ : Fin 1 ↦ (x : UnitAddCircle)) =
      wrappedGaussianDensity η x :=
  (wrappedGaussianDensity_periodic η).lift_coe x

theorem wrappedGaussianTorusDensity_eq_ico (η : ℝ) (u : UnitAddTorus (Fin 1)) :
    wrappedGaussianTorusDensity η u =
      wrappedGaussianDensity η (unitAddTorusFin1EquivIcoZeroOne u : ℝ) := by
  have hu : (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) =
      u 0 := by
    rw [unitAddTorusFin1EquivIcoZeroOne_apply, ← unitAddCircleEquivIcoZeroOne_symm_apply]
    exact unitAddCircleEquivIcoZeroOne.symm_apply_apply (u 0)
  rw [wrappedGaussianTorusDensity_def, ← hu]
  exact (wrappedGaussianDensity_periodic η).lift_coe _

@[fun_prop]
theorem continuous_wrappedGaussianTorusDensity (η : ℝ) :
    Continuous (wrappedGaussianTorusDensity η) := by
  have hlift : Continuous (wrappedGaussianDensity_periodic η).lift :=
    (continuous_wrappedGaussianDensity η).quotient_lift _
  exact hlift.comp (continuous_apply 0)

theorem wrappedGaussianTorusDensity_pos {η : ℝ} (hη : 0 < η) (u : UnitAddTorus (Fin 1)) :
    0 < wrappedGaussianTorusDensity η u := by
  rw [wrappedGaussianTorusDensity_eq_ico]
  exact wrappedGaussianDensity_pos hη _

theorem wrappedGaussianTorusDensity_nonneg {η : ℝ} (hη : 0 < η) (u : UnitAddTorus (Fin 1)) :
    0 ≤ wrappedGaussianTorusDensity η u := (wrappedGaussianTorusDensity_pos hη u).le

/-- For every $\eta > 0$, `wrappedGaussianTorusDensity η` is an $L^1$ probability density on
`UnitAddTorus (Fin 1)`. -/
theorem isTorusProbDensity_wrappedGaussianTorusDensity {η : ℝ} (hη : 0 < η) :
    IsTorusProbDensity (wrappedGaussianTorusDensity η) := by
  rw [isTorusProbDensity_iff]
  refine ⟨wrappedGaussianTorusDensity_nonneg hη,
    (continuous_wrappedGaussianTorusDensity η).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ?_⟩
  simp_rw [wrappedGaussianTorusDensity_eq_ico]
  rw [measurePreserving_unitAddTorusFin1EquivIcoZeroOne.integral_comp'
    (g := fun x : Set.Ico (0 : ℝ) 1 ↦ wrappedGaussianDensity η (x : ℝ))]
  exact integral_wrappedGaussianDensity_volume hη

/-- Exact Fourier transform of `wrappedGaussianTorusDensity η` for $\eta > 0$:
$\widehat{\upsilon}_\eta(m) = \exp(-2\pi^2 \eta^2 m_0^2)$. -/
theorem mFourierCoeff_wrappedGaussianTorusDensity {η : ℝ} (hη : 0 < η) (m : Fin 1 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m =
      (Real.exp (-2 * Real.pi ^ 2 * η ^ 2 * (m 0 : ℝ) ^ 2) : ℂ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hint_eq : (fun u : UnitAddTorus (Fin 1) ↦
      UnitAddTorus.mFourier (-m) u • (wrappedGaussianTorusDensity η u : ℂ)) =
      fun u ↦
        (fun x : Set.Ico (0 : ℝ) 1 ↦
          Complex.exp (-2 * Real.pi * Complex.I * (m 0 : ℂ) * ((x : ℝ) : ℂ)) *
            (wrappedGaussianDensity η (x : ℝ) : ℂ)) (unitAddTorusFin1EquivIcoZeroOne u) := by
    ext u
    have hu : (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) =
        u 0 := by
      rw [unitAddTorusFin1EquivIcoZeroOne_apply, ← unitAddCircleEquivIcoZeroOne_symm_apply]
      exact unitAddCircleEquivIcoZeroOne.symm_apply_apply (u 0)
    have hmf : UnitAddTorus.mFourier (-m) u =
        Complex.exp (-2 * Real.pi * Complex.I * (m 0 : ℂ) *
          (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) : ℂ)) := by
      change (∏ i : Fin 1, fourier ((-m) i) (u i)) = _
      rw [Fin.prod_univ_one, ← hu, fourier_coe_apply]
      congr 1; push_cast; simp only [Pi.neg_apply, Int.cast_neg]; ring
    rw [smul_eq_mul, hmf, wrappedGaussianTorusDensity_eq_ico]
  rw [hint_eq, measurePreserving_unitAddTorusFin1EquivIcoZeroOne.integral_comp'
    (g := fun x : Set.Ico (0 : ℝ) 1 ↦
      Complex.exp (-2 * Real.pi * Complex.I * (m 0 : ℂ) * ((x : ℝ) : ℂ)) *
        (wrappedGaussianDensity η (x : ℝ) : ℂ)),
    integral_icoZeroOne_eq_setIntegral (fun y : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (m 0 : ℂ) * (y : ℂ)) *
        (wrappedGaussianDensity η y : ℂ)),
    integral_cexp_mul_wrappedGaussianDensity hη (m 0), Complex.ofReal_exp]
  congr 1; push_cast; ring

end TorusIcoBridge

/-! ### 3. Example 3.15: Noisy expanding map on the 1D torus $\mathbb{T}$ -/

section NoisyExpandingMapExample

/-- Sobolev Fourier weights on $\mathbb{Z}^{\mathrm{Fin}\ 1}$ for the noisy expanding map:
$\widetilde{a}_0 = 0$ and $\widetilde{a}_m = |m_0|^{-2s} = (m_0^2)^{-s}$ for $m \ne 0$. -/
def sobolevExpandingWeight (s : ℝ) (m : Fin 1 → ℤ) : ℝ :=
  if m = 0 then 0 else ((m 0 : ℝ) ^ 2) ^ (-s)

theorem sobolevExpandingWeight_def (s : ℝ) (m : Fin 1 → ℤ) :
    sobolevExpandingWeight s m = if m = 0 then 0 else ((m 0 : ℝ) ^ 2) ^ (-s) := by rfl

@[simp, grind =]
theorem sobolevExpandingWeight_zero (s : ℝ) : sobolevExpandingWeight s 0 = 0 := by
  simp [sobolevExpandingWeight]

@[simp, grind =]
theorem sobolevExpandingWeight_neg (s : ℝ) (m : Fin 1 → ℤ) :
    sobolevExpandingWeight s (-m) = sobolevExpandingWeight s m := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp [sobolevExpandingWeight, hm]

private lemma fin1_ne_zero_iff (m : Fin 1 → ℤ) : m ≠ 0 ↔ m 0 ≠ 0 :=
  not_congr ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h⟩

theorem sobolevExpandingWeight_eq_abs_rpow (s : ℝ) {m : Fin 1 → ℤ} (hm : m ≠ 0) :
    sobolevExpandingWeight s m = |(m 0 : ℝ)| ^ (-2 * s) := by
  have hm0 : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ((fin1_ne_zero_iff m).mp hm)
  rw [sobolevExpandingWeight_def, ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ← sq_abs (m 0 : ℝ),
    ← Real.rpow_natCast |(m 0 : ℝ)| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_two]
  congr 1; ring

theorem sobolevExpandingWeight_pos (s : ℝ) {m : Fin 1 → ℤ} (hm : m ≠ 0) :
    0 < sobolevExpandingWeight s m := by
  have hm0 : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ((fin1_ne_zero_iff m).mp hm)
  rw [sobolevExpandingWeight_eq_abs_rpow s hm]
  exact Real.rpow_pos_of_pos (abs_pos.mpr hm0) (-2 * s)

theorem sobolevExpandingWeight_nonneg (s : ℝ) (m : Fin 1 → ℤ) :
    0 ≤ sobolevExpandingWeight s m := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (sobolevExpandingWeight_pos s hm).le

private lemma sobolevExpandingWeight_rpow_eq_pnat (s α : ℝ) (k : ℕ+) :
    sobolevExpandingWeight s (fun _ ↦ (k : ℤ)) ^ α = (k : ℝ) ^ (-(2 * s * α)) ∧
      sobolevExpandingWeight s (fun _ ↦ -(k : ℤ)) ^ α = (k : ℝ) ^ (-(2 * s * α)) := by
  have hk_ne : (fun _ : Fin 1 ↦ (k : ℤ)) ≠ 0 := fun h ↦ k.ne_zero (by simpa using congrFun h 0)
  have hkn_ne : (fun _ : Fin 1 ↦ -(k : ℤ)) ≠ 0 := fun h ↦ k.ne_zero (by simpa using congrFun h 0)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
  rw [sobolevExpandingWeight_eq_abs_rpow s hk_ne, sobolevExpandingWeight_eq_abs_rpow s hkn_ne,
    Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hk_pos,
    ← Real.rpow_mul hk_pos.le]
  exact ⟨by ring_nf, by ring_nf⟩

private lemma hasSum_sum_elim_self {ι' : Type*} {f : ι' → ℝ} {sf : ℝ} (hf : HasSum f sf) :
    HasSum (Sum.elim f f) (sf + sf) := by
  let f₁ : ι' ⊕ ι' → ℝ := fun | Sum.inl m => f m | Sum.inr _ => 0
  let f₂ : ι' ⊕ ι' → ℝ := fun | Sum.inl _ => 0 | Sum.inr m => f m
  have hf₁ : HasSum f₁ sf := (Sum.inl_injective.hasSum_iff fun s hs ↦ by
    cases s with | inl m => exact (hs ⟨m, rfl⟩).elim | inr _ => rfl).1 hf
  have hf₂ : HasSum f₂ sf := (Sum.inr_injective.hasSum_iff fun s hs ↦ by
    cases s with | inl _ => rfl | inr m => exact (hs ⟨m, rfl⟩).elim).1 hf
  have heq : f₁ + f₂ = Sum.elim f f := funext fun s ↦ by cases s <;> simp [f₁, f₂]
  exact heq ▸ hf₁.add hf₂

/-- Exact closed-form series (`fourier.tex:251-255`):
$\sum_{m \ne 0} \widetilde{a}_m^\alpha = 2 \sum_{k \ge 1} k^{-2 s \alpha}$. -/
theorem tsum_sobolevExpandingWeight_rpow (s α : ℝ) :
    (∑' m : {m : Fin 1 → ℤ // m ≠ 0}, sobolevExpandingWeight s m.1 ^ α) =
      2 * ∑' k : ℕ+, (k : ℝ) ^ (-(2 * s * α)) := by
  let e : {m : Fin 1 → ℤ // m ≠ 0} ≃ ℕ+ ⊕ ℕ+ :=
    { toFun m :=
        if h : 0 < m.1 0 then Sum.inl ⟨(m.1 0).toNat, Int.lt_toNat.mpr h⟩
        else Sum.inr ⟨(-m.1 0).toNat, Int.lt_toNat.mpr (by
          have hne := (fin1_ne_zero_iff m.1).mp m.2
          omega)⟩
      invFun
        | Sum.inl k => ⟨fun _ ↦ (k : ℤ), fun h ↦ k.ne_zero (by simpa using congrFun h 0)⟩
        | Sum.inr k => ⟨fun _ ↦ -(k : ℤ), fun h ↦ k.ne_zero (by simpa using congrFun h 0)⟩
      left_inv m := Subtype.ext <| funext fun i ↦ by
        rw [Fin.fin_one_eq_zero i]
        by_cases h : 0 < m.1 0
        · simp [h, Int.toNat_of_nonneg h.le]
        · have hne := (fin1_ne_zero_iff m.1).mp m.2
          have hneg : 0 ≤ -m.1 0 := by omega
          simp [h, Int.toNat_of_nonneg hneg]
      right_inv
        | Sum.inl k => by
          have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
          simp only [hk, ↓reduceDIte, Int.toNat_natCast]; rfl
        | Sum.inr k => by
          have hk : ¬(0 : ℤ) < -(k : ℤ) := by have := k.pos; omega
          simp only [hk, ↓reduceDIte, neg_neg, Int.toNat_natCast]; rfl }
  let kpow : ℕ+ ⊕ ℕ+ → ℝ := fun
    | Sum.inl k => sobolevExpandingWeight s (fun _ ↦ (k : ℤ)) ^ α
    | Sum.inr k => sobolevExpandingWeight s (fun _ ↦ -(k : ℤ)) ^ α
  have hts : (∑' m : {m : Fin 1 → ℤ // m ≠ 0}, sobolevExpandingWeight s m.1 ^ α) =
      ∑' x : ℕ+ ⊕ ℕ+, kpow x :=
    (e.symm.tsum_eq fun m ↦ sobolevExpandingWeight s m.1 ^ α).symm.trans <|
      tsum_congr fun x ↦ by cases x <;> rfl
  rw [hts]
  have hk_eq : kpow = Sum.elim (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α)))
      (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α))) := by
    ext (k | k) <;> dsimp [kpow]
    · exact (sobolevExpandingWeight_rpow_eq_pnat s α k).1
    · exact (sobolevExpandingWeight_rpow_eq_pnat s α k).2
  rw [hk_eq]
  by_cases hs : Summable fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α))
  · rw [Summable.tsum_sum hs hs]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← two_mul]
  · have hsum_not : ¬Summable (Sum.elim (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α)))
        (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α)))) :=
      fun h ↦ hs (h.comp_injective Sum.inl_injective)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hsum_not, mul_zero]

/-- Exact Hilbert-scale summability threshold (`fourier.tex:251-257`):
$\sum_{m \ne 0} \widetilde{a}_m^\alpha < \infty \iff s \alpha > 1/2$. -/
theorem summable_sobolevExpandingWeight_rpow_iff (s α : ℝ) :
    Summable (fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ sobolevExpandingWeight s m.1 ^ α) ↔
      1 / 2 < s * α := by
  let e : ℕ+ ⊕ ℕ+ ≃ {m : Fin 1 → ℤ // m ≠ 0} :=
    { toFun
        | Sum.inl k => ⟨fun _ ↦ (k : ℤ), fun h ↦ k.ne_zero (by simpa using congrFun h 0)⟩
        | Sum.inr k => ⟨fun _ ↦ -(k : ℤ), fun h ↦ k.ne_zero (by simpa using congrFun h 0)⟩
      invFun m :=
        if h : 0 < m.1 0 then Sum.inl ⟨(m.1 0).toNat, Int.lt_toNat.mpr h⟩
        else Sum.inr ⟨(-m.1 0).toNat, Int.lt_toNat.mpr (by
          have hne := (fin1_ne_zero_iff m.1).mp m.2; omega)⟩
      left_inv
        | Sum.inl k => by
          have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
          simp only [hk, ↓reduceDIte, Int.toNat_natCast]; rfl
        | Sum.inr k => by
          have hk : ¬(0 : ℤ) < -(k : ℤ) := by have := k.pos; omega
          simp only [hk, ↓reduceDIte, neg_neg, Int.toNat_natCast]; rfl
      right_inv m := Subtype.ext <| funext fun i ↦ by
        rw [Fin.fin_one_eq_zero i]
        by_cases h : 0 < m.1 0
        · simp [h, Int.toNat_of_nonneg h.le]
        · have hne := (fin1_ne_zero_iff m.1).mp m.2
          have hneg : 0 ≤ -m.1 0 := by omega
          simp [h, Int.toNat_of_nonneg hneg] }
  rw [← e.summable_iff]
  change Summable (fun x : ℕ+ ⊕ ℕ+ ↦ sobolevExpandingWeight s (e x).1 ^ α) ↔ _
  have hcomp : (fun x : ℕ+ ⊕ ℕ+ ↦ sobolevExpandingWeight s (e x).1 ^ α) =
      Sum.elim (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α)))
        (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α))) := by
    ext (k | k)
    · exact (sobolevExpandingWeight_rpow_eq_pnat s α k).1
    · exact (sobolevExpandingWeight_rpow_eq_pnat s α k).2
  have hsum_elim :
      Summable (Sum.elim (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α)))
          (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α)))) ↔
        Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-(2 * s * α))) :=
    ⟨fun h ↦ h.comp_injective Sum.inl_injective, fun h ↦ (hasSum_sum_elim_self h.hasSum).summable⟩
  rw [hcomp, hsum_elim, ← Equiv.pnatEquivNat.symm.summable_iff]
  change Summable (fun n : ℕ ↦ ((Equiv.pnatEquivNat.symm n : ℕ+) : ℝ) ^ (-(2 * s * α))) ↔ _
  have hnat_eq : (fun n : ℕ ↦ ((Equiv.pnatEquivNat.symm n : ℕ+) : ℝ) ^ (-(2 * s * α))) =
      fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 * s * α) := funext fun n ↦ by
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show ((Equiv.pnatEquivNat.symm n : ℕ+) : ℝ) = ((n + 1 : ℕ) : ℝ) by
        simp [Equiv.pnatEquivNat_symm_apply],
      Real.rpow_neg hp.le, one_div]
  rw [hnat_eq, summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * s * α)),
    Real.summable_one_div_nat_rpow]
  constructor <;> intro h <;> linarith

/-- `sobolevExpandingWeight s` is a symmetric summable Fourier weight whenever $s > 1 / 2$. -/
theorem isSymmetricFourierWeight_sobolevExpandingWeight {s : ℝ} (hs : 1 / 2 < s) :
    IsSymmetricFourierWeight (sobolevExpandingWeight s) := by
  rw [isSymmetricFourierWeight_iff]
  refine ⟨sobolevExpandingWeight_nonneg s 0, fun m hm ↦ sobolevExpandingWeight_pos s hm,
    fun m ↦ sobolevExpandingWeight_neg s m, ?_⟩
  have hsub : Summable fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ sobolevExpandingWeight s m.1 := by
    simpa only [Real.rpow_one] using
      (summable_sobolevExpandingWeight_rpow_iff s 1).mpr (by linarith)
  exact (Subtype.val_injective.summable_iff fun m hm ↦ by
    have hm0 : m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
    subst hm0; exact sobolevExpandingWeight_zero s).mp hsub

private lemma one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  nlinarith [sq_abs (z : ℝ)]

/-- Exact $L^2_0(\pi)$ spectral radius for `ex:noisy-expanding-map`:
$\rho = e^{-2\pi^2 \eta^2}$. -/
theorem markovSpectralRadius_noisyExpanding {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus (Fin 1))
    {η : ℝ} (hη : 0 < η) :
    markovSpectralRadius
        (torusLinearNoiseKernel ℓ ω (isTorusProbDensity_wrappedGaussianTorusDensity hη))
        (invariant_torusLinearNoiseKernel hℓ ω
          (isTorusProbDensity_wrappedGaussianTorusDensity hη)) =
      Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
  rw [markovSpectralRadius_torusLinearNoiseKernel hℓ ω
    (isTorusProbDensity_wrappedGaussianTorusDensity hη)]
  let m₁ : {m : Fin 1 → ℤ // m ≠ 0} := ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
  have : Nonempty {m : Fin 1 → ℤ // m ≠ 0} := ⟨m₁⟩
  have hle (m : {m : Fin 1 → ℤ // m ≠ 0}) :
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m.1‖ ≤
        Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
    rw [mFourierCoeff_wrappedGaussianTorusDensity hη, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hm1 := one_le_sq_of_ne_zero ((fin1_ne_zero_iff m.1).mp m.2)
    have hπn : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 := by positivity
    nlinarith
  have hm₁_eq :
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m₁.1‖ =
        Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
    rw [mFourierCoeff_wrappedGaussianTorusDensity hη, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [m₁]
  have hbdd : BddAbove (Set.range fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m.1‖) :=
    ⟨Real.exp (-2 * Real.pi ^ 2 * η ^ 2), by rintro _ ⟨m, rfl⟩; exact hle m⟩
  exact le_antisymm (ciSup_le hle) (hm₁_eq ▸ le_ciSup hbdd m₁)

private lemma sobolevExpandingWeight_ratio (s : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {m : Fin 1 → ℤ}
    (hm : m ≠ 0) (α : ℝ) :
    (sobolevExpandingWeight s m / sobolevExpandingWeight s (ℓ • m)) ^ (α / 2) =
      (ℓ : ℝ) ^ (s * α) := by
  have hm0 : m 0 ≠ 0 := (fin1_ne_zero_iff m).mp hm
  have hlm : ℓ • m ≠ 0 := fun h0 ↦ hm <| funext fun i ↦ by
    have hi := congrFun h0 i
    change (ℓ : ℤ) * m i = 0 at hi
    exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (by omega))
  have hmR : (m 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  rw [sobolevExpandingWeight_def, sobolevExpandingWeight_def,
    ite_eq_right_iff.mpr fun h ↦ (hm h).elim, ite_eq_right_iff.mpr fun h ↦ (hlm h).elim]
  have hsq : (((ℓ • m) 0 : ℝ) ^ 2) = (ℓ : ℝ) ^ 2 * (m 0 : ℝ) ^ 2 := by
    change (((ℓ : ℤ) * m 0 : ℤ) : ℝ) ^ 2 = _
    push_cast; ring
  rw [hsq, Real.mul_rpow (sq_nonneg _) (sq_nonneg _), div_mul_eq_div_div,
    div_eq_mul_inv (((m 0 : ℝ) ^ 2) ^ (-s)) (((ℓ : ℝ) ^ 2) ^ (-s)),
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hmR) (-s)).ne',
    ← Real.rpow_neg (sq_nonneg (ℓ : ℝ)), neg_neg, ← Real.rpow_natCast (ℓ : ℝ) 2,
    ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_mul hℓ_pos.le, Nat.cast_two]
  congr 1; ring

theorem bddAbove_sobolevExpanding_contraction (s α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ} (hη : 0 < η) :
    BddAbove (Set.range fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m.1‖ *
        (sobolevExpandingWeight s m.1 / sobolevExpandingWeight s (ℓ • m.1)) ^ (α / 2)) := by
  refine ⟨(ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2), ?_⟩
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [sobolevExpandingWeight_ratio s hℓ m.2 α, mFourierCoeff_wrappedGaussianTorusDensity hη,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hm1 := one_le_sq_of_ne_zero ((fin1_ne_zero_iff m.1).mp m.2)
  have hπn : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 := by positivity
  nlinarith

/-- Exact Hilbert-scale contraction norm (`fourier.tex:244-250`, `hilbert_scale.tex:412-413`)
for `ex:noisy-expanding-map`:
$R_\alpha = \ell^{s \alpha} e^{-2\pi^2 \eta^2}$. -/
theorem fourierScaleContraction_sobolevExpandingWeight (s α : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {η : ℝ}
    (hη : 0 < η) :
    fourierScaleContraction (sobolevExpandingWeight s) α ℓ (wrappedGaussianTorusDensity η) =
      (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
  rw [fourierScaleContraction_def]
  let m₁ : {m : Fin 1 → ℤ // m ≠ 0} := ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
  have : Nonempty {m : Fin 1 → ℤ // m ≠ 0} := ⟨m₁⟩
  have hle (m : {m : Fin 1 → ℤ // m ≠ 0}) :
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m.1‖ *
          (sobolevExpandingWeight s m.1 / sobolevExpandingWeight s (ℓ • m.1)) ^ (α / 2) ≤
        (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
    rw [sobolevExpandingWeight_ratio s hℓ m.2 α, mFourierCoeff_wrappedGaussianTorusDensity hη,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hm1 := one_le_sq_of_ne_zero ((fin1_ne_zero_iff m.1).mp m.2)
    have hπn : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 := by positivity
    nlinarith
  have hm₁_eq :
      ‖UnitAddTorus.mFourierCoeff (fun u ↦ (wrappedGaussianTorusDensity η u : ℂ)) m₁.1‖ *
          (sobolevExpandingWeight s m₁.1 / sobolevExpandingWeight s (ℓ • m₁.1)) ^ (α / 2) =
        (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
    rw [sobolevExpandingWeight_ratio s hℓ m₁.2 α, mFourierCoeff_wrappedGaussianTorusDensity hη,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp [m₁, mul_comm]
  exact le_antisymm (ciSup_le hle)
    (hm₁_eq ▸ le_ciSup (bddAbove_sobolevExpanding_contraction s α hℓ hη) m₁)

/-- Equivalence of the two conditions `s * α > 1 / 2` and `ℓ ^ (s * α) * exp(-2π²η²) < 1`
with the explicit window `(2s)⁻¹ < α < 2π²η² / (s log ℓ)` (`hilbert_scale.tex:432-437`). -/
theorem noisyExpanding_conditions_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs : 0 < s)
    {η : ℝ} (_hη : 0 < η) (α : ℝ) :
    (1 / 2 < s * α ∧ (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) < 1) ↔
      (1 / (2 * s) < α ∧ α < 2 * Real.pi ^ 2 * η ^ 2 / (s * Real.log (ℓ : ℝ))) := by
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlog_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ1
  have hcond1 : 1 / 2 < s * α ↔ 1 / (2 * s) < α := by
    rw [div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * s)]
    constructor <;> intro h <;> linarith
  have hcond2 : (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) < 1 ↔
      α < 2 * Real.pi ^ 2 * η ^ 2 / (s * Real.log (ℓ : ℝ)) := by
    have heq : (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) =
        Real.exp (s * α * Real.log (ℓ : ℝ) - 2 * Real.pi ^ 2 * η ^ 2) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hℓ1), ← Real.exp_add]
      congr 1; ring
    rw [heq, Real.exp_lt_one_iff, sub_lt_zero, lt_div_iff₀ (mul_pos hs hlog_pos)]
    constructor <;> intro h <;> linarith
  exact and_congr hcond1 hcond2

/-- Existence of an admissible Hilbert-scale exponent $\alpha > 0$ for `ex:noisy-expanding-map`
iff $\eta^2 > \frac{\log \ell}{4 \pi^2}$ (`eq:expanding-noise-threshold`,
`hilbert_scale.tex:438-442`). -/
theorem exists_admissible_alpha_noisyExpanding_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {s : ℝ} (hs : 0 < s)
    {η : ℝ} (hη : 0 < η) :
    (∃ α > 0, 1 / 2 < s * α ∧ (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) < 1) ↔
      Real.log (ℓ : ℝ) / (4 * Real.pi ^ 2) < η ^ 2 := by
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlog_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ1
  have hwin : 1 / (2 * s) < 2 * Real.pi ^ 2 * η ^ 2 / (s * Real.log (ℓ : ℝ)) ↔
      Real.log (ℓ : ℝ) / (4 * Real.pi ^ 2) < η ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
    have hmul : (4 * Real.pi ^ 2) * s * (2 : ℝ) = 8 * Real.pi ^ 2 * s := by ring
    constructor <;> intro h
    · nlinarith [Real.pi_pos, hs, hlog_pos]
    · nlinarith [Real.pi_pos, hs, hlog_pos]
  constructor
  · rintro ⟨α, _, h1, h2⟩
    have h12 := (noisyExpanding_conditions_iff hℓ hs hη α).mp ⟨h1, h2⟩
    exact hwin.mp (h12.1.trans h12.2)
  · intro hη_gt
    have hgap := hwin.mpr hη_gt
    let α := (1 / (2 * s) + 2 * Real.pi ^ 2 * η ^ 2 / (s * Real.log (ℓ : ℝ))) / 2
    have hα_pos : 0 < α := by
      dsimp only [α]
      have ha : 0 < 1 / (2 * s) := by positivity
      linarith
    refine ⟨α, hα_pos, (noisyExpanding_conditions_iff hℓ hs hη α).mpr ⟨?_, ?_⟩⟩ <;>
      dsimp only [α] <;> linarith

/-- **Example 3.15 (`ex:noisy-expanding-map`)**: for `1 ≤ ℓ`, `s > 1 / 2`, `η > 0`, and any
`α` satisfying `s * α > 1 / 2` and `ℓ ^ (s * α) * exp(-2π²η²) < 1`, the noisy expanding map kernel
satisfies `IsHilbertScaleContracted` with $\rho_\alpha = \ell^{s\alpha} e^{-2\pi^2 \eta^2}$
and $\kappa_\alpha = (\sum_{m \ne 0} |m|^{-2 s \alpha})^{1/2}$. -/
theorem isHilbertScaleContracted_noisyExpanding {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus (Fin 1))
    {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hsα : 1 / 2 < s * α)
    (hR : (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) < 1) :
    let ha := isSymmetricFourierWeight_sobolevExpandingWeight hs
    let hκ : Summable fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ sobolevExpandingWeight s m.1 ^ α :=
      (summable_sobolevExpandingWeight_rpow_iff s α).mpr hsα
    let hα0 : 0 ≤ α := by nlinarith
    IsHilbertScaleContracted
      (torusLinearNoiseKernel ℓ ω (isTorusProbDensity_wrappedGaussianTorusDensity hη))
      volume (memLp_torusFourierFeature ha) α (fourierScalePowerRealization ha hα0 hκ)
      ((ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2))
      (fourierScaleConst (sobolevExpandingWeight s) α) := by
  intro ha hκ hα0
  have hR' : fourierScaleContraction (sobolevExpandingWeight s) α ℓ
      (wrappedGaussianTorusDensity η) < 1 := by
    rwa [fourierScaleContraction_sobolevExpandingWeight s α hℓ hη]
  have hcon := isHilbertScaleContracted_torusLinearNoiseKernel ha hα0 hκ hℓ ω
    (isTorusProbDensity_wrappedGaussianTorusDensity hη)
    (bddAbove_sobolevExpanding_contraction s α hℓ hη) hR'
  rwa [fourierScaleContraction_sobolevExpandingWeight s α hℓ hη] at hcon

/-- Uniform geometric $\mathrm{MMD}_\alpha$ bound for `ex:noisy-expanding-map`. -/
theorem mmd_sobolevExpanding_pow_comp_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ω : UnitAddTorus (Fin 1))
    {η s α : ℝ} (hη : 0 < η) (hs : 1 / 2 < s) (hsα : 1 / 2 < s * α)
    (hR : (ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2) < 1)
    (μ : Measure (UnitAddTorus (Fin 1))) [IsProbabilityMeasure μ] (n : ℕ) :
    let ha := isSymmetricFourierWeight_sobolevExpandingWeight hs
    let hκ : Summable fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ sobolevExpandingWeight s m.1 ^ α :=
      (summable_sobolevExpandingWeight_rpow_iff s α).mpr hsα
    let hα0 : 0 ≤ α := by nlinarith
    mmd (fourierScalePowerRealization ha hα0 hκ).representer
        (((torusLinearNoiseKernel ℓ ω
          (isTorusProbDensity_wrappedGaussianTorusDensity hη)) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      fourierScaleConst (sobolevExpandingWeight s) α *
        ((ℓ : ℝ) ^ (s * α) * Real.exp (-2 * Real.pi ^ 2 * η ^ 2)) ^ n :=
  have : IsProbabilityMeasure
      (torusNoiseMeasure (wrappedGaussianTorusDensity η)) :=
    isProbabilityMeasure_torusNoiseMeasure (isTorusProbDensity_wrappedGaussianTorusDensity hη)
  (isHilbertScaleContracted_noisyExpanding hℓ ω hη hs hsα hR).mmd_pow_comp_le
    (invariant_torusLinearNoiseKernel hℓ ω (isTorusProbDensity_wrappedGaussianTorusDensity hη))
    μ n

end NoisyExpandingMapExample

end Papers.arxiv_2610_13916
