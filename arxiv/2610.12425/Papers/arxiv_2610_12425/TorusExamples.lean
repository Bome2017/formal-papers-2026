module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12425.MainTheorem
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Irrational Shear on `𝕋²` (Example 1)

Formalizes Example 1 (`(2.1)`) of Section 2 of Alain-Sol Sznitman and Klaus Widmayer,
*On Large Drift Enhancement for the Relaxation Time of Averages* (`arXiv:2610.12425`, 2026):

On the two-dimensional torus `𝕋² = (ℝ / 2πℤ)²` with irrational shear `B = ∂_x + α ∂_y`
(`α > 0`, `Irrational α`) and `D = Δ` acting on zero-average functions `L²_0(𝕋²)`, the
relaxation time of averages vanishes as `a → ∞` (`lim_{a → ∞} \overline{τ}_{rel}(a) = 0`),
whereas the `L²`-relaxation time remains uniformly bounded away from zero
(`inf_{a ≥ 0} τ_{rel}(a) > 0`).

## Main declarations

- `Papers.arxiv_2610_12425.Torus1`, `Torus2`, `Torus3`: canonical tori `(ℝ / 2πℤ)^d`.
- `Papers.arxiv_2610_12425.FourierL2`, `fourierL2Basis`: canonical `ℓ²(ℕ; ℝ)` Fourier space.
- `Papers.arxiv_2610_12425.torus2ShearSetup`: `AbstractSetup` for `Δ + a (∂_x + α ∂_y)` on
  `L²_0(𝕋²)`.
- `Papers.arxiv_2610_12425.torus2Shear_tendsto_relaxationTimeAvg`,
  `Papers.arxiv_2610_12425.torus2Shear_inf_relaxationTime_pos`: equation `(2.1)`.

## Source correspondence

- Equation `(2.1)`: `torus2Shear_tendsto_relaxationTimeAvg`, `torus2Shear_inf_relaxationTime_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2610_12425

/-! ### Canonical Tori `𝕋¹`, `𝕋²`, `𝕋³` -/

/-- The one-dimensional torus `𝕋¹ = ℝ / 2πℤ`. -/
abbrev Torus1 : Type := AddCircle (2 * Real.pi)

/-- The two-dimensional torus `𝕋² = (ℝ / 2πℤ)²`. -/
abbrev Torus2 : Type := Torus1 × Torus1

/-- The three-dimensional torus `𝕋³ = 𝕋¹ × 𝕋²`. -/
abbrev Torus3 : Type := Torus1 × Torus2

/-- Canonical Hilbert space `ℓ²(ℕ; ℝ)` carrying real Fourier series coefficients. -/
abbrev FourierL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Standard orthonormal basis of `FourierL2 = ℓ²(ℕ; ℝ)`. -/
def fourierL2Basis : HilbertBasis ℕ ℝ FourierL2 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ FourierL2)

@[simp]
lemma fourierL2Basis_repr_apply (u : FourierL2) (k : ℕ) :
    fourierL2Basis.repr u k = u k :=
  rfl

/-! ### Example 1: Irrational Shear `∂_x + α ∂_y` on `𝕋²` `(2.1)` -/

/-- Nonzero integer frequency pairs `k = (k₁, k₂) ∈ ℤ² \ {(0, 0)}` with `k₁² + k₂² = R + 1`,
represented inside the finite box `[-R - 1, R + 1]²`. -/
abbrev Shell2 (R : ℕ) : Type :=
  {k : Finset.Icc (-(R + 1 : ℤ)) (R + 1) × Finset.Icc (-(R + 1 : ℤ)) (R + 1) //
    k.1.1.natAbs ^ 2 + k.2.1.natAbs ^ 2 = R + 1}

lemma shell2_nonempty_sq (m : ℕ) : Nonempty (Shell2 ((m + 1) ^ 2 - 1)) := by
  let R := (m + 1) ^ 2 - 1
  have hpos : 1 ≤ (m + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hR1 : R + 1 = (m + 1) ^ 2 := Nat.sub_add_cancel hpos
  have hm_le : (m + 1 : ℤ) ≤ (R + 1 : ℤ) := by
    have : m + 1 ≤ R + 1 := by
      rw [hR1]
      nlinarith
    exact_mod_cast this
  have h0_le : (0 : ℤ) ≤ (R + 1 : ℤ) := Nat.cast_nonneg (R + 1)
  refine ⟨⟨(⟨(m + 1 : ℤ), Finset.mem_Icc.mpr ⟨by linarith, hm_le⟩⟩,
    ⟨0, Finset.mem_Icc.mpr ⟨by linarith, h0_le⟩⟩), ?_⟩⟩
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have habs : ((m + 1 : ℤ)).natAbs = m + 1 := by exact_mod_cast Int.natAbs_natCast (m + 1)
  rw [habs, hR1]

/-- Cumulative count of nonzero frequency pairs in shells `0, ..., R - 1`. -/
def cumShell2 : ℕ → ℕ
  | 0 => 0
  | R + 1 => cumShell2 R + Fintype.card (Shell2 R)

lemma cumShell2_mono : Monotone cumShell2 := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

lemma exists_shell2_gt (n : ℕ) : ∃ R : ℕ, n < cumShell2 (R + 1) := by
  induction n with
  | zero =>
      refine ⟨0, ?_⟩
      have hne : Nonempty (Shell2 0) := by
        simpa using shell2_nonempty_sq 0
      have hcard : 0 < Fintype.card (Shell2 0) := Fintype.card_pos_iff.mpr hne
      simp [cumShell2, hcard]
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      let m := R + 1
      let R' := (m + 1) ^ 2 - 1
      have hR_lt : R < R' := by
        dsimp [R', m]
        have hsq : R + 2 ≤ (R + 1 + 1) ^ 2 := by nlinarith
        omega
      have hcard : 1 ≤ Fintype.card (Shell2 R') :=
        Fintype.card_pos_iff.mpr (shell2_nonempty_sq m)
      refine ⟨R', ?_⟩
      have hmono : cumShell2 (R + 1) ≤ cumShell2 R' :=
        cumShell2_mono (Nat.succ_le_of_lt hR_lt)
      simp only [cumShell2]
      omega

/-- Shell index of the `n`-th nonzero frequency pair in non-decreasing energy order. -/
def shellIndex2 (n : ℕ) : ℕ :=
  Nat.find (exists_shell2_gt n)

lemma lt_cumShell2_succ (n : ℕ) : n < cumShell2 (shellIndex2 n + 1) :=
  Nat.find_spec (exists_shell2_gt n)

lemma cumShell2_le (n : ℕ) : cumShell2 (shellIndex2 n) ≤ n := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < shellIndex2 n := by
    by_contra h0
    simp only [Nat.eq_zero_of_not_pos h0, cumShell2] at hlt
    omega
  obtain ⟨R, hR⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [Nat.succ_eq_add_one] at hR
  rw [hR] at hlt
  exact Nat.find_min (exists_shell2_gt n) (by change R < shellIndex2 n; rw [hR]; omega) hlt

lemma shellIndex2_mono : Monotone shellIndex2 := by
  intro a b hab
  by_contra hlt
  push Not at hlt
  have h1 : cumShell2 (shellIndex2 b + 1) ≤ cumShell2 (shellIndex2 a) :=
    cumShell2_mono (Nat.succ_le_of_lt hlt)
  have h2 := lt_cumShell2_succ b
  have h3 := cumShell2_le a
  omega

lemma shellIndex2_tendsto : Tendsto shellIndex2 atTop atTop := by
  rw [tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨cumShell2 B, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : cumShell2 (shellIndex2 n + 1) ≤ cumShell2 B :=
    cumShell2_mono (Nat.succ_le_of_lt hlt)
  have h2 := lt_cumShell2_succ n
  omega

lemma sub_cumShell2_lt (n : ℕ) :
    n - cumShell2 (shellIndex2 n) < Fintype.card (Shell2 (shellIndex2 n)) := by
  have h1 := lt_cumShell2_succ n
  have h2 := cumShell2_le n
  simp only [cumShell2] at h1
  omega

/-- The `n`-th nonzero integer frequency pair `k_n = (k_{n,1}, k_{n,2}) ∈ ℤ² \ {(0, 0)}`,
ordered with non-decreasing `|k_n|² = shellIndex2 n + 1`. -/
def freq2 (n : ℕ) : ℤ × ℤ :=
  let p := ((Fintype.equivFin (Shell2 (shellIndex2 n))).symm
    ⟨n - cumShell2 (shellIndex2 n), sub_cumShell2_lt n⟩).1
  (p.1.1, p.2.1)

lemma freq2_norm_sq (n : ℕ) :
    (freq2 n).1.natAbs ^ 2 + (freq2 n).2.natAbs ^ 2 = shellIndex2 n + 1 := by
  dsimp [freq2]
  exact ((Fintype.equivFin (Shell2 (shellIndex2 n))).symm _).2

lemma freq2_ne_zero (n : ℕ) : freq2 n ≠ (0, 0) := by
  intro h0
  have h := freq2_norm_sq n
  simp [h0] at h

/-- Laplacian eigenvalue `λ_m = |k_{m/2}|²` for the real Fourier mode `m` on `𝕋²`
(`m = 2n` cosine mode, `m = 2n + 1` sine mode). -/
def torus2Eigenval (m : ℕ) : ℝ :=
  (shellIndex2 (m / 2) + 1 : ℝ)

lemma torus2Eigenval_eq_norm_sq (m : ℕ) :
    torus2Eigenval m = ((freq2 (m / 2)).1 : ℝ) ^ 2 + ((freq2 (m / 2)).2 : ℝ) ^ 2 := by
  have h : (((freq2 (m / 2)).1.natAbs ^ 2 + (freq2 (m / 2)).2.natAbs ^ 2 : ℕ) : ℤ) =
      ((shellIndex2 (m / 2) + 1 : ℕ) : ℤ) := by
    exact_mod_cast freq2_norm_sq (m / 2)
  simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq, Nat.cast_one] at h
  have hR : (((freq2 (m / 2)).1 ^ 2 + (freq2 (m / 2)).2 ^ 2 : ℤ) : ℝ) =
      (((shellIndex2 (m / 2) : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  exact hR.symm

lemma torus2Eigenval_zero_pos : 0 < torus2Eigenval 0 := by
  dsimp [torus2Eigenval]
  exact Nat.cast_add_one_pos _

lemma torus2Eigenval_monotone : Monotone torus2Eigenval := by
  intro a b hab
  dsimp [torus2Eigenval]
  gcongr
  exact shellIndex2_mono (Nat.div_le_div_right hab)

lemma torus2Eigenval_tendsto : Tendsto torus2Eigenval atTop atTop := by
  have hdiv : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨2 * B, fun m hm ↦ ?_⟩
    omega
  have h1 : Tendsto (fun m : ℕ ↦ (shellIndex2 (m / 2) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (shellIndex2_tendsto.comp hdiv)
  exact tendsto_atTop_add_const_right atTop 1 h1

/-- Angular frequency `ω_n = k_{n,1} + α k_{n,2}` of the shear `∂_x + α ∂_y` on mode `n`. -/
def shearFreq2 (α : ℝ) (n : ℕ) : ℝ :=
  ((freq2 n).1 : ℝ) + α * ((freq2 n).2 : ℝ)

lemma shearFreq2_ne_zero {α : ℝ} (hα : Irrational α) (n : ℕ) : shearFreq2 α n ≠ 0 := by
  intro h0
  have hk := freq2_ne_zero n
  by_cases hk2 : (freq2 n).2 = 0
  · simp only [shearFreq2, hk2, Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at h0
    exact hk (Prod.ext h0 hk2)
  · have hq : (α : ℝ) = (-((freq2 n).1 : ℝ)) / ((freq2 n).2 : ℝ) := by
      have hk2_ne : ((freq2 n).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk2
      rw [eq_div_iff hk2_ne]
      linarith [show ((freq2 n).1 : ℝ) + α * ((freq2 n).2 : ℝ) = 0 from h0]
    exact hα ⟨(-(freq2 n).1 : ℚ) / ((freq2 n).2 : ℚ), by push_cast; exact hq.symm⟩

lemma shearFreq2_sq_le (α : ℝ) (n : ℕ) :
    (shearFreq2 α n) ^ 2 ≤ (1 + α ^ 2) * torus2Eigenval (2 * n) := by
  have hev : torus2Eigenval (2 * n) = ((freq2 n).1 : ℝ) ^ 2 + ((freq2 n).2 : ℝ) ^ 2 := by
    simpa [Nat.mul_div_right _ two_pos] using torus2Eigenval_eq_norm_sq (2 * n)
  rw [hev, shearFreq2]
  nlinarith [sq_nonneg (α * ((freq2 n).1 : ℝ) - ((freq2 n).2 : ℝ))]

/-- Skew-symmetric coefficient sequence for `B = ∂_x + α ∂_y` on `FourierL2`:
on each mode `n`, `(u_{2n}, u_{2n+1}) ↦ (-ω_n u_{2n+1}, ω_n u_{2n})`. -/
def torus2ShearSeq (α : ℝ) (u : FourierL2) (m : ℕ) : ℝ :=
  if Even m then -shearFreq2 α (m / 2) * u (m + 1) else shearFreq2 α (m / 2) * u (m - 1)

lemma torus2ShearSeq_mem_lp (α : ℝ) (u : FourierL2)
    (hu : memH1 torus2Eigenval fourierL2Basis u) :
    Memℓp (torus2ShearSeq α u) 2 := by
  rw [memℓp_gen_iff (ENNReal.toReal_pos (by norm_num) (by norm_num))]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hdom : Summable (fun m : ℕ ↦ (1 + α ^ 2) * (torus2Eigenval (m + 1) * (u (m + 1)) ^ 2 +
      torus2Eigenval (m - 1) * (u (m - 1)) ^ 2)) := by
    have hshift1 : Summable (fun m : ℕ ↦ torus2Eigenval (m + 1) * (u (m + 1)) ^ 2) := by
      simpa using (summable_nat_add_iff 1).mpr hu
    have hshift0 : Summable (fun m : ℕ ↦ torus2Eigenval (m - 1) * (u (m - 1)) ^ 2) := by
      rw [← summable_nat_add_iff 1]
      change Summable (fun m : ℕ ↦ torus2Eigenval m * (fourierL2Basis.repr u m) ^ 2)
      exact hu
    exact (hshift1.add hshift0).mul_left (1 + α ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hdom
  have hev_eq : torus2Eigenval (2 * (m / 2)) = torus2Eigenval m := by
    dsimp [torus2Eigenval]
    have hdiv : 2 * (m / 2) / 2 = m / 2 := by omega
    rw [hdiv]
  have hev_nonneg : ∀ j, 0 ≤ torus2Eigenval j := fun j ↦
    (eigenval_pos torus2Eigenval_zero_pos torus2Eigenval_monotone j).le
  by_cases hm : Even m
  · simp only [torus2ShearSeq, hm, ↓reduceIte, mul_pow, neg_sq]
    have hle1 : (shearFreq2 α (m / 2)) ^ 2 ≤ (1 + α ^ 2) * torus2Eigenval (m + 1) := by
      refine (shearFreq2_sq_le α (m / 2)).trans ?_
      rw [hev_eq]
      exact mul_le_mul_of_nonneg_left (torus2Eigenval_monotone (Nat.le_succ m)) (by positivity)
    have h1 : (shearFreq2 α (m / 2)) ^ 2 * (u (m + 1)) ^ 2 ≤
        (1 + α ^ 2) * (torus2Eigenval (m + 1) * (u (m + 1)) ^ 2) := by
      calc (shearFreq2 α (m / 2)) ^ 2 * (u (m + 1)) ^ 2
          ≤ ((1 + α ^ 2) * torus2Eigenval (m + 1)) * (u (m + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
        _ = (1 + α ^ 2) * (torus2Eigenval (m + 1) * (u (m + 1)) ^ 2) := by ring
    nlinarith [mul_nonneg (hev_nonneg (m - 1)) (sq_nonneg (u (m - 1))),
      show (0 : ℝ) ≤ 1 + α ^ 2 by positivity]
  · simp only [torus2ShearSeq, hm, ↓reduceIte, mul_pow]
    have hle1 : (shearFreq2 α (m / 2)) ^ 2 ≤ (1 + α ^ 2) * torus2Eigenval (m - 1) := by
      refine (shearFreq2_sq_le α (m / 2)).trans ?_
      have hev_odd : torus2Eigenval (2 * (m / 2)) = torus2Eigenval (m - 1) := by
        dsimp [torus2Eigenval]
        have hm_mod : m % 2 = 1 := Nat.not_even_iff.mp hm
        have hdiv : 2 * (m / 2) / 2 = (m - 1) / 2 := by omega
        rw [hdiv]
      rw [hev_odd]
    have h1 : (shearFreq2 α (m / 2)) ^ 2 * (u (m - 1)) ^ 2 ≤
        (1 + α ^ 2) * (torus2Eigenval (m - 1) * (u (m - 1)) ^ 2) := by
      calc (shearFreq2 α (m / 2)) ^ 2 * (u (m - 1)) ^ 2
          ≤ ((1 + α ^ 2) * torus2Eigenval (m - 1)) * (u (m - 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
        _ = (1 + α ^ 2) * (torus2Eigenval (m - 1) * (u (m - 1)) ^ 2) := by ring
    nlinarith [mul_nonneg (hev_nonneg (m + 1)) (sq_nonneg (u (m + 1))),
      show (0 : ℝ) ≤ 1 + α ^ 2 by positivity]

/-- The skew-symmetric drift operator `B = ∂_x + α ∂_y : H¹ →ₗ[ℝ] H` on `𝕋²`. -/
def torus2ShearOp (α : ℝ) :
    h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis →ₗ[ℝ] FourierL2 where
  toFun u := ⟨torus2ShearSeq α u.1, torus2ShearSeq_mem_lp α u.1 u.2⟩
  map_add' u v := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, torus2ShearSeq]
    split_ifs <;> ring
  map_smul' r u := by
    refine lp.ext (funext fun m ↦ ?_)
    simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      torus2ShearSeq]
    split_ifs <;> ring

@[simp]
private lemma torus2ShearOp_apply (α : ℝ)
    (u : h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis) (m : ℕ) :
    (torus2ShearOp α u : FourierL2) m = torus2ShearSeq α u.1 m :=
  rfl

private lemma sum_range_pair (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i = ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, add_assoc]

private lemma torus2Shear_tsum_pair {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑' n : ℕ, (f (2 * n) + f (2 * n + 1)) := by
  have heven : Summable (fun n ↦ f (2 * n)) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun n ↦ f (2 * n + 1)) :=
    hf.comp_injective (fun a b h ↦ by omega)
  have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hlim1 : Tendsto (fun N ↦ ∑ i ∈ Finset.range (2 * N), f i) atTop (𝓝 (∑' m, f m)) :=
    hf.hasSum.tendsto_sum_nat.comp hmul2
  have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1))) atTop
      (𝓝 (∑' n, (f (2 * n) + f (2 * n + 1)))) :=
    (heven.add hodd).hasSum.tendsto_sum_nat
  simp_rw [sum_range_pair] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

lemma torus2ShearOp_antisymm (α : ℝ)
    (u v : h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis) :
    ⟪torus2ShearOp α u, (v : FourierL2)⟫_ℝ = -⟪(u : FourierL2), torus2ShearOp α v⟫_ℝ := by
  rw [inner_eq_tsum_repr fourierL2Basis, inner_eq_tsum_repr fourierL2Basis]
  simp only [fourierL2Basis_repr_apply, torus2ShearOp_apply]
  have hs1 : Summable (fun m ↦ torus2ShearSeq α u.1 m * v.1 m) :=
    (lp.summable_inner (f := torus2ShearOp α u) (g := v.1)).congr fun m ↦ by
      simp [torus2ShearOp_apply, mul_comm]
  have hs2 : Summable (fun m ↦ u.1 m * torus2ShearSeq α v.1 m) :=
    (lp.summable_inner (f := u.1) (g := torus2ShearOp α v)).congr fun m ↦ by
      simp [torus2ShearOp_apply, mul_comm]
  rw [torus2Shear_tsum_pair hs1, torus2Shear_tsum_pair hs2, ← tsum_neg]
  congr 1 with n
  have he : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  simp only [torus2ShearSeq, he, ho, ↓reduceIte, Nat.mul_div_right _ two_pos,
    Nat.add_sub_cancel]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]
  ring

lemma torus2ShearOp_bound (α : ℝ)
    (u : h1Submodule torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis) :
    ‖torus2ShearOp α u‖ ≤ Real.sqrt (1 + α ^ 2) *
      normH1 torus2Eigenval fourierL2Basis (u : FourierL2) := by
  have hc_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu2 : Summable (fun m : ℕ ↦ torus2Eigenval m * (u.1 m) ^ 2) := u.2
  have hsq : ‖torus2ShearOp α u‖ ^ 2 ≤
      (Real.sqrt (1 + α ^ 2) * normH1 torus2Eigenval fourierL2Basis (u : FourierL2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      normH1_sq torus2Eigenval_zero_pos torus2Eigenval_monotone,
      norm_sq_eq_tsum_repr fourierL2Basis]
    simp only [fourierL2Basis_repr_apply, torus2ShearOp_apply, normSqH1_def]
    have hs1 : Summable (fun m ↦ (torus2ShearSeq α u.1 m) ^ 2) :=
      (lp.summable_inner (f := torus2ShearOp α u) (g := torus2ShearOp α u)).congr fun m ↦ by
        simp [torus2ShearOp_apply, sq]
    rw [torus2Shear_tsum_pair hs1, torus2Shear_tsum_pair hu2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · have he : Even (2 * n) := even_two_mul n
      have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
      have hdiv : (2 * n + 1) / 2 = n := by omega
      have hev_pair : torus2Eigenval (2 * n + 1) = torus2Eigenval (2 * n) := by
        dsimp [torus2Eigenval]
        have hdiv2 : (2 * n + 1) / 2 = 2 * n / 2 := by omega
        rw [hdiv2]
      simp only [torus2ShearSeq, he, ho, ↓reduceIte, Nat.mul_div_right _ two_pos,
        Nat.add_sub_cancel, hdiv, hev_pair, mul_pow, neg_sq]
      have hω := shearFreq2_sq_le α n
      have hu_nonneg : 0 ≤ (u.1 (2 * n + 1)) ^ 2 + (u.1 (2 * n)) ^ 2 := by positivity
      calc (shearFreq2 α n) ^ 2 * (u.1 (2 * n + 1)) ^ 2 + (shearFreq2 α n) ^ 2 * (u.1 (2 * n)) ^ 2
          = (shearFreq2 α n) ^ 2 * ((u.1 (2 * n + 1)) ^ 2 + (u.1 (2 * n)) ^ 2) := by ring
        _ ≤ ((1 + α ^ 2) * torus2Eigenval (2 * n)) *
              ((u.1 (2 * n + 1)) ^ 2 + (u.1 (2 * n)) ^ 2) :=
            mul_le_mul_of_nonneg_right hω hu_nonneg
        _ = (1 + α ^ 2) * (torus2Eigenval (2 * n) * (u.1 (2 * n)) ^ 2 +
              torus2Eigenval (2 * n) * (u.1 (2 * n + 1)) ^ 2) := by ring
    · have heven : Summable (fun n ↦ (torus2ShearSeq α u.1 (2 * n)) ^ 2) :=
        hs1.comp_injective (mul_right_injective₀ two_ne_zero)
      have hodd : Summable (fun n ↦ (torus2ShearSeq α u.1 (2 * n + 1)) ^ 2) :=
        hs1.comp_injective (fun a b h ↦ by omega)
      exact heven.add hodd
    · have heven : Summable (fun n ↦ torus2Eigenval (2 * n) * (u.1 (2 * n)) ^ 2) :=
        hu2.comp_injective (mul_right_injective₀ two_ne_zero)
      have hodd : Summable (fun n ↦ torus2Eigenval (2 * n + 1) * (u.1 (2 * n + 1)) ^ 2) :=
        hu2.comp_injective (fun a b h ↦ by omega)
      exact (heven.add hodd).mul_left (1 + α ^ 2)
  nlinarith [norm_nonneg (torus2ShearOp α u),
    mul_nonneg hc_pos.le (normH1_nonneg torus2Eigenval fourierL2Basis (u : FourierL2))]

private lemma torus2ShearOp_DB_zero (α : ℝ)
    (u : h2Submodule torus2Eigenval fourierL2Basis) :
    ⟪diffusionOp torus2Eigenval fourierL2Basis u,
      torus2ShearOp α (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis u)⟫_ℝ =
      0 := by
  rw [inner_eq_tsum_repr fourierL2Basis]
  simp only [fourierL2Basis_repr_apply, repr_diffusionOp, torus2ShearOp_apply]
  have hs : Summable (fun m ↦
      diffusionSeq torus2Eigenval fourierL2Basis u m * torus2ShearSeq α u.1 m) :=
    (lp.summable_inner (f := diffusionOp torus2Eigenval fourierL2Basis u)
      (g := torus2ShearOp α
        (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis u))).congr
      fun m ↦ by
        simp only [torus2ShearOp_apply, mul_comm]
        rfl
  change ∑' m : ℕ, diffusionSeq torus2Eigenval fourierL2Basis u m * torus2ShearSeq α u.1 m = 0
  rw [torus2Shear_tsum_pair hs]
  convert tsum_zero with n
  have he : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hev_pair : torus2Eigenval (2 * n + 1) = torus2Eigenval (2 * n) := by
    dsimp [torus2Eigenval]
    have hdiv2 : (2 * n + 1) / 2 = 2 * n / 2 := by omega
    rw [hdiv2]
  simp only [diffusionSeq_apply, fourierL2Basis_repr_apply, torus2ShearSeq, he, ho, ↓reduceIte,
    Nat.mul_div_right _ two_pos, Nat.add_sub_cancel, hdiv, hev_pair]
  ring

/-- Complete `AbstractSetup` instance for Example 1 (`Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)`). -/
def torus2ShearSetup (α : ℝ) : AbstractSetup where
  H := FourierL2
  eigenval := torus2Eigenval
  eigenval_zero_pos := torus2Eigenval_zero_pos
  eigenval_monotone := torus2Eigenval_monotone
  eigenval_tendsto := torus2Eigenval_tendsto
  basis := fourierL2Basis
  B := torus2ShearOp α
  B_antisymm := torus2ShearOp_antisymm α
  c₁ := Real.sqrt (1 + α ^ 2)
  c₁_pos := Real.sqrt_pos.mpr (by positivity)
  B_bound_H1 := torus2ShearOp_bound α
  c₂ := 1
  c₂_pos := zero_lt_one
  DB_bound u := by
    rw [torus2ShearOp_DB_zero α u, abs_zero, one_mul]
    exact normSqH1_nonneg torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis u.1

/-- For irrational `α`, the only `f ∈ H¹` solving `(∂_x + α ∂_y) f = 0` is `f = 0`. -/
theorem torus2ShearSetup_ker_trivial {α : ℝ} (hα : Irrational α)
    (f : (torus2ShearSetup α).H1) (hB : (torus2ShearSetup α).B f = 0) : f = 0 := by
  change torus2ShearOp α f = 0 at hB
  refine Subtype.ext ?_
  change f.1 = (0 : FourierL2)
  refine lp.ext (funext fun m ↦ ?_)
  simp only [lp.coeFn_zero, Pi.zero_apply]
  by_cases he : Even m
  · rcases he with ⟨n, rfl⟩
    rw [← two_mul] at *
    have h1 : torus2ShearSeq α f.1 (2 * n + 1) = 0 :=
      congr_arg (fun v : FourierL2 ↦ v (2 * n + 1)) hB
    have ho : ¬ Even (2 * n + 1) := Nat.not_even_two_mul_add_one n
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [torus2ShearSeq, ho, ↓reduceIte, hdiv, Nat.add_sub_cancel] at h1
    exact (mul_eq_zero.mp h1).resolve_left (shearFreq2_ne_zero hα n)
  · have h1 : torus2ShearSeq α f.1 (m - 1) = 0 :=
      congr_arg (fun v : FourierL2 ↦ v (m - 1)) hB
    have he' : Even (m - 1) := by
      rw [Nat.even_iff] at he ⊢; omega
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at he)
    simp only [torus2ShearSeq, he', ↓reduceIte, hm1, neg_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left (shearFreq2_ne_zero hα ((m - 1) / 2))

/-- **Example 1 (`(2.1)`, part 1)**: For irrational `α`, the relaxation time of averages for
`Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)` vanishes as `a → ∞`. -/
theorem torus2Shear_tendsto_relaxationTimeAvg {α : ℝ} (hα : Irrational α) :
    Tendsto (torus2ShearSetup α).relaxationTimeAvg atTop (𝓝 0) :=
  (torus2ShearSetup α).tendsto_relaxationTimeAvg_atTop_iff.mpr (torus2ShearSetup_ker_trivial hα)

/-- Explicit rotated fundamental mode `ψ(t)` solving `(d/dt) ψ = (D + a B) ψ` with `ψ(0) = e_0`. -/
private def torus2Mode0Orbit (α a t : ℝ) : FourierL2 :=
  Real.exp (-torus2Eigenval 0 * t) •
    (Real.cos (a * shearFreq2 α 0 * t) • fourierL2Basis 0 +
      Real.sin (a * shearFreq2 α 0 * t) • fourierL2Basis 1)

private lemma torus2Mode0Orbit_norm (α a t : ℝ) :
    ‖torus2Mode0Orbit α a t‖ = Real.exp (-torus2Eigenval 0 * t) := by
  dsimp [torus2Mode0Orbit]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have horth : ⟪Real.cos (a * shearFreq2 α 0 * t) • fourierL2Basis 0,
      Real.sin (a * shearFreq2 α 0 * t) • fourierL2Basis 1⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right,
      fourierL2Basis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero, mul_zero]
  have hpyth : ‖Real.cos (a * shearFreq2 α 0 * t) • fourierL2Basis 0 +
      Real.sin (a * shearFreq2 α 0 * t) • fourierL2Basis 1‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
      fourierL2Basis.orthonormal.1 0, fourierL2Basis.orthonormal.1 1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have h1 : ‖Real.cos (a * shearFreq2 α 0 * t) • fourierL2Basis 0 +
      Real.sin (a * shearFreq2 α 0 * t) • fourierL2Basis 1‖ = 1 := by
    nlinarith [norm_nonneg (Real.cos (a * shearFreq2 α 0 * t) • fourierL2Basis 0 +
      Real.sin (a * shearFreq2 α 0 * t) • fourierL2Basis 1)]
  rw [h1, mul_one]

private lemma torus2Basis0_memH2 :
    memH2 torus2Eigenval fourierL2Basis (fourierL2Basis 0) := by
  refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
  have hj0 : j ≠ 0 := Finset.notMem_singleton.mp hj
  have hr : fourierL2Basis.repr (fourierL2Basis 0) j = 0 := by
    rw [fourierL2Basis.repr_self, lp.single_apply]
    simp [hj0.symm]
  simp [hr]

private lemma torus2Basis1_memH2 :
    memH2 torus2Eigenval fourierL2Basis (fourierL2Basis 1) := by
  refine summable_of_ne_finset_zero (s := {1}) fun j hj ↦ ?_
  have hj1 : j ≠ 1 := Finset.notMem_singleton.mp hj
  have hr : fourierL2Basis.repr (fourierL2Basis 1) j = 0 := by
    rw [fourierL2Basis.repr_self, lp.single_apply]
    simp [hj1.symm]
  simp [hr]

private lemma torus2Mode0Orbit_memH2 (α a t : ℝ) :
    memH2 torus2Eigenval fourierL2Basis (torus2Mode0Orbit α a t) :=
  (h2Submodule torus2Eigenval fourierL2Basis).smul_mem _
    ((h2Submodule torus2Eigenval fourierL2Basis).add_mem
      ((h2Submodule torus2Eigenval fourierL2Basis).smul_mem _ torus2Basis0_memH2)
      ((h2Submodule torus2Eigenval fourierL2Basis).smul_mem _ torus2Basis1_memH2))

private lemma torus2Mode0Orbit_deriv_eq_L (α a t : ℝ) :
    HasDerivAt (torus2Mode0Orbit α a)
      ((torus2ShearSetup α).L a ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩) t := by
  let lam0 := torus2Eigenval 0
  let omega0 := shearFreq2 α 0
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (-lam0 * s)) (-lam0 * Real.exp (-lam0 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam0)).exp
  have hd_cos : HasDerivAt (fun s ↦ Real.cos (a * omega0 * s))
      (-(a * omega0) * Real.sin (a * omega0 * t)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (a * omega0)).cos
    simpa [mul_one, mul_comm, mul_left_comm, mul_assoc] using h1
  have hd_sin : HasDerivAt (fun s ↦ Real.sin (a * omega0 * s))
      ((a * omega0) * Real.cos (a * omega0 * t)) t := by
    have h1 := ((hasDerivAt_id t).const_mul (a * omega0)).sin
    simpa [mul_one, mul_comm, mul_left_comm, mul_assoc] using h1
  have hd_vec : HasDerivAt
      (fun s ↦ Real.cos (a * omega0 * s) • fourierL2Basis 0 +
        Real.sin (a * omega0 * s) • fourierL2Basis 1)
      ((-(a * omega0) * Real.sin (a * omega0 * t)) • fourierL2Basis 0 +
        ((a * omega0) * Real.cos (a * omega0 * t)) • fourierL2Basis 1) t :=
    (hd_cos.smul_const (fourierL2Basis 0)).add (hd_sin.smul_const (fourierL2Basis 1))
  have hd_full : HasDerivAt (torus2Mode0Orbit α a)
      ((-lam0 * Real.exp (-lam0 * t)) •
          (Real.cos (a * omega0 * t) • fourierL2Basis 0 +
            Real.sin (a * omega0 * t) • fourierL2Basis 1) +
        Real.exp (-lam0 * t) •
          ((-(a * omega0) * Real.sin (a * omega0 * t)) • fourierL2Basis 0 +
            ((a * omega0) * Real.cos (a * omega0 * t)) • fourierL2Basis 1)) t :=
    (hd_exp.smul hd_vec).congr_deriv (add_comm _ _)
  refine hd_full.congr_deriv ?_
  symm
  change ((torus2ShearSetup α).L a ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩ :
    FourierL2) = _
  refine lp.ext (funext fun m ↦ ?_)
  have hL_apply :
      ((show FourierL2 from
        (torus2ShearSetup α).L a ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩) :
        ℕ → ℝ) m =
      -(torus2Eigenval m * torus2Mode0Orbit α a t m) +
        a * torus2ShearSeq α (torus2Mode0Orbit α a t) m := by
    change ((diffusionOp torus2Eigenval fourierL2Basis
          ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩ +
        a • torus2ShearOp α (h2ToH1 torus2Eigenval_zero_pos torus2Eigenval_monotone fourierL2Basis
          ⟨torus2Mode0Orbit α a t, torus2Mode0Orbit_memH2 α a t⟩)) : FourierL2) m = _
    rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← fourierL2Basis_repr_apply, repr_diffusionOp, torus2ShearOp_apply]
    simp only [fourierL2Basis_repr_apply, coe_h2ToH1]
    ring
  rw [hL_apply]
  have hev1 : torus2Eigenval 1 = lam0 := rfl
  have hb0 : ∀ k, (fourierL2Basis 0 : FourierL2) k = if k = 0 then 1 else 0 := by
    intro k
    rw [← fourierL2Basis_repr_apply, fourierL2Basis.repr_self, lp.single_apply,
      Pi.single_apply, eq_comm]
  have hb1 : ∀ k, (fourierL2Basis 1 : FourierL2) k = if k = 1 then 1 else 0 := by
    intro k
    rw [← fourierL2Basis_repr_apply, fourierL2Basis.repr_self, lp.single_apply,
      Pi.single_apply, eq_comm]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    torus2ShearSeq, torus2Mode0Orbit, hb0, hb1]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [lam0, omega0]
    ring
  · rcases eq_or_ne m 1 with rfl | hm1
    · simp [lam0, omega0, hev1]
      ring
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk0 : k ≠ 0 := by omega
        have hk1 : k + k ≠ 1 := by omega
        simp [Even.add_self k, hk0, hk1]
      · have hk0 : k ≠ 0 := by omega
        have hk_not_even : ¬ Even (2 * k + 1) := by simp
        simp [hk_not_even, hk0]

private lemma continuous_range_sum {X : Type*} [TopologicalSpace X]
    (g : ℕ → X → ℝ) (hg : ∀ k, Continuous (g k)) (K : ℕ) :
    Continuous (fun s ↦ ∑ k ∈ Finset.range K, g k s) := by
  induction K with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuous_const
  | succ K ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hg K)

private lemma abstractSetup_generator_apply_eq_L (S : AbstractSetup) (a : ℝ) (u : S.H2)
    (hmem : (u : S.H) ∈ (S.semigroup a).toStronglyContinuousSemigroup.generator.domain) :
    ((S.semigroup a).toStronglyContinuousSemigroup.generator ⟨(u : S.H), hmem⟩ : S.H) =
      S.L a u := by
  have hgen := S.semigroup_generator_eq a
  revert hmem
  rw [hgen]
  intro _
  rfl

private lemma abstractSetup_orbit_eq_of_memH2 (S : AbstractSetup) (a : ℝ) {ψ : ℝ → S.H}
    (hψ_mem : ∀ t : ℝ, memH2 S.eigenval S.basis (ψ t))
    (hψ0 : ψ 0 = S.basis 0)
    (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (S.L a ⟨ψ t, hψ_mem t⟩) t)
    {t : ℝ} (ht : 0 ≤ t) :
    S.orbit a (S.basis 0) t = ψ t := by
  let e₀ : S.H2 := ⟨S.basis 0, by
    rw [← hψ0]
    exact hψ_mem 0⟩
  let diff : ℝ → S.H := fun s ↦ S.orbit a (e₀ : S.H) s - ψ s
  have horb_H2 : ∀ s : ℝ, 0 ≤ s → memH2 S.eigenval S.basis (S.orbit a (e₀ : S.H) s) :=
    fun s hs ↦ S.orbit_memH2_of_memH2 a e₀ hs
  have hdiff_H2 : ∀ s : ℝ, 0 ≤ s → memH2 S.eigenval S.basis (diff s) :=
    fun s hs ↦ S.H2.sub_mem (horb_H2 s hs) (hψ_mem s)
  have hcl := (S.semigroup a).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
    ⟨(e₀ : S.H), by
      rw [← (S.semigroup a).toStronglyContinuousSemigroup.generator_domain,
        S.semigroup_generator_eq, S.generatorOp_domain]
      exact e₀.2⟩
  have hd_diff : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t), HasDerivWithinAt diff
      (S.L a ⟨diff s, hdiff_H2 s (Set.mem_Icc.mp hs).1⟩) (Set.Icc 0 t) s := by
    intro s hs
    have hs0 : 0 ≤ s := (Set.mem_Icc.mp hs).1
    have h1 := (hcl.hasDerivWithinAt hs0).mono
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
    have hgen : ((S.semigroup a).toStronglyContinuousSemigroup.generator
        ⟨S.orbit a (e₀ : S.H) s, hcl.mem_domain hs0⟩ : S.H) =
        S.L a ⟨S.orbit a (e₀ : S.H) s, horb_H2 s hs0⟩ :=
      abstractSetup_generator_apply_eq_L S a
        ⟨S.orbit a (e₀ : S.H) s, horb_H2 s hs0⟩ (hcl.mem_domain hs0)
    have horb_d : HasDerivWithinAt (fun r ↦ S.orbit a (e₀ : S.H) r)
        (S.L a ⟨S.orbit a (e₀ : S.H) s, horb_H2 s hs0⟩) (Set.Icc 0 t) s := by
      have h1' : HasDerivWithinAt (fun r ↦ S.orbit a (e₀ : S.H) r)
          ((S.semigroup a).toStronglyContinuousSemigroup.generator
            ⟨S.orbit a (e₀ : S.H) s, hcl.mem_domain hs0⟩ : S.H) (Set.Icc 0 t) s := h1
      rwa [hgen] at h1'
    have h2 := horb_d.sub (hψ_deriv s).hasDerivWithinAt
    convert h2 using 1
    rw [← map_sub]
    rfl
  have hd_norm : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t), HasDerivWithinAt (fun r ↦ ‖diff r‖ ^ 2)
      (2 * ⟪diff s, S.L a ⟨diff s, hdiff_H2 s (Set.mem_Icc.mp hs).1⟩⟫_ℝ)
      (Set.Icc 0 t) s := by
    intro s hs
    have h1 := (hd_diff s hs).inner ℝ (hd_diff s hs)
    simpa [real_inner_self_eq_norm_sq, two_mul, real_inner_comm] using h1
  have hanti : AntitoneOn (fun s ↦ ‖diff s‖ ^ 2) (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hd_norm s hs).continuousWithinAt)
      (fun s hs ↦ ((hd_norm s (interior_subset hs)).mono interior_subset).differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' : s ∈ Set.Icc 0 t := interior_subset hs
    have hd_int :=
      (hd_norm s hs').mono (interior_subset : interior (Set.Icc (0 : ℝ) t) ⊆ Set.Icc 0 t)
    rw [← derivWithin_of_isOpen isOpen_interior hs,
      hd_int.derivWithin (isOpen_interior.uniqueDiffOn s hs)]
    have hinner := S.inner_L_self a ⟨diff s, hdiff_H2 s (Set.mem_Icc.mp hs').1⟩
    rw [real_inner_comm] at hinner
    have hnonneg : 0 ≤ normSqH1 S.eigenval S.basis (diff s) :=
      tsum_nonneg fun k ↦
        mul_nonneg (eigenval_pos S.eigenval_zero_pos S.eigenval_monotone k).le (sq_nonneg _)
    linarith
  have h0 : ‖diff 0‖ ^ 2 = 0 := by
    have heq : diff 0 = 0 := by
      dsimp [diff, e₀]
      rw [S.orbit_zero, hψ0, sub_self]
    simp [heq]
  have hle : ‖diff t‖ ^ 2 ≤ 0 := by
    simpa [h0] using hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hdiff_zero : diff t = 0 :=
    norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (diff t)]) (norm_nonneg _))
  exact sub_eq_zero.mp hdiff_zero

private theorem abstractSetup_relaxationTime_ge_inv_eigenval_zero (S : AbstractSetup)
    (a : ℝ) {ψ : ℝ → S.H}
    (hψ_mem : ∀ t : ℝ, memH2 S.eigenval S.basis (ψ t))
    (hψ0 : ψ 0 = S.basis 0)
    (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (S.L a ⟨ψ t, hψ_mem t⟩) t)
    (hψ_norm : ∀ t : ℝ, ‖ψ t‖ = Real.exp (-S.eigenval 0 * t)) :
    1 / S.eigenval 0 ≤ S.relaxationTime a := by
  let lam0 := S.eigenval 0
  have hlam0_pos : 0 < lam0 := S.eigenval_zero_pos
  have hnonempty :
      ({t : ℝ | 0 ≤ t ∧ ‖(S.semigroup a).realOperator t‖ ≤ (Real.exp 1)⁻¹}).Nonempty := by
    let t₀ : ℝ := Real.exp 2 / lam0
    have ht₀_pos : 0 < t₀ := div_pos (Real.exp_pos 2) hlam0_pos
    refine ⟨t₀, ht₀_pos.le, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      let u : S.H := ‖f‖⁻¹ • f
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hf0
      have hcoord_cont : ∀ k : ℕ, Continuous (fun s ↦ (S.basis.repr (S.orbit a u s) k) ^ 2) :=
        fun k ↦ ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp
          (S.basis.repr.continuous.comp (S.continuous_orbit a u))).pow 2
      have hK_bound : ∀ K : ℕ,
          (∫ s in (0 : ℝ)..t₀,
            S.eigenval 0 * ∑ k ∈ Finset.range K,
              (S.basis.repr (S.orbit a u s) k) ^ 2) ≤ 1 / 2 := by
        intro K
        refine (intervalIntegral.integral_mono_on ht₀_pos.le
          ((continuous_const.mul (continuous_range_sum _ hcoord_cont K)).intervalIntegrable 0 t₀)
          ((continuous_range_sum _ (fun k ↦ continuous_const.mul (hcoord_cont k))
            K).intervalIntegrable 0 t₀)
          fun s _ ↦ ?_).trans (S.integral_normSqH1_orbit_le a hu_norm ht₀_pos.le K)
        simp only [Pi.mul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (S.eigenval_monotone (Nat.zero_le k)) (sq_nonneg _)
      have hpart_lim : ∀ s : ℝ, Tendsto
          (fun K : ℕ ↦ S.eigenval 0 * ∑ k ∈ Finset.range K,
            (S.basis.repr (S.orbit a u s) k) ^ 2)
          atTop (𝓝 (S.eigenval 0 * ‖S.orbit a u s‖ ^ 2)) := by
        intro s
        rw [norm_sq_eq_tsum_repr S.basis]
        exact ((summable_repr_sq S.basis _).hasSum.tendsto_sum_nat).const_mul _
      have hdom : ∀ K : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) t₀,
          ‖S.eigenval 0 * ∑ k ∈ Finset.range K,
            (S.basis.repr (S.orbit a u s) k) ^ 2‖ ≤ S.eigenval 0 := by
        intro K s _
        have hnonneg : 0 ≤ S.eigenval 0 * ∑ k ∈ Finset.range K,
            (S.basis.repr (S.orbit a u s) k) ^ 2 :=
          mul_nonneg hlam0_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        have hsum_le : ∑ k ∈ Finset.range K,
            (S.basis.repr (S.orbit a u s) k) ^ 2 ≤ 1 := by
          calc ∑ k ∈ Finset.range K,
                (S.basis.repr (S.orbit a u s) k) ^ 2
              ≤ ∑' k, (S.basis.repr (S.orbit a u s) k) ^ 2 :=
                Summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ sq_nonneg _)
                  (summable_repr_sq S.basis _)
            _ = ‖S.orbit a u s‖ ^ 2 := (norm_sq_eq_tsum_repr S.basis _).symm
            _ ≤ 1 ^ 2 := by
                have := S.norm_orbit_le a u s
                rw [hu_norm] at this
                nlinarith [norm_nonneg (S.orbit a u s)]
            _ = 1 := one_pow 2
        nlinarith
      have hint_lim : Tendsto
          (fun K : ℕ ↦ ∫ s in (0 : ℝ)..t₀,
            S.eigenval 0 * ∑ k ∈ Finset.range K,
              (S.basis.repr (S.orbit a u s) k) ^ 2)
          atTop (𝓝 (∫ s in (0 : ℝ)..t₀, S.eigenval 0 * ‖S.orbit a u s‖ ^ 2)) := by
        simp_rw [intervalIntegral.integral_of_le ht₀_pos.le]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ ↦ S.eigenval 0)
          (fun K ↦ (continuous_const.mul
            (continuous_range_sum _ hcoord_cont K)).aestronglyMeasurable)
          intervalIntegrable_const.1
          (fun K ↦ MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc (hdom K))
          (Eventually.of_forall hpart_lim)
      have hint_le : (∫ s in (0 : ℝ)..t₀, S.eigenval 0 * ‖S.orbit a u s‖ ^ 2) ≤ 1 / 2 :=
        le_of_tendsto' hint_lim hK_bound
      have hmono : ∀ s ∈ Set.Icc (0 : ℝ) t₀,
          lam0 * ‖S.orbit a u t₀‖ ^ 2 ≤ S.eigenval 0 * ‖S.orbit a u s‖ ^ 2 := by
        intro s hs
        have hs0 : 0 ≤ s := (Set.mem_Icc.mp hs).1
        have hts : 0 ≤ t₀ - s := sub_nonneg.mpr (Set.mem_Icc.mp hs).2
        have hadd : t₀ - s + s = t₀ := sub_add_cancel t₀ s
        have hcomp : S.orbit a u t₀ =
            (S.semigroup a).realOperator (t₀ - s) (S.orbit a u s) := by
          calc S.orbit a u t₀
              = (S.semigroup a).realOperator (t₀ - s + s) u := by
                  rw [S.orbit_def, hadd]
            _ = (S.semigroup a).realOperator (t₀ - s) (S.orbit a u s) :=
                  (S.semigroup a).toStronglyContinuousSemigroup.realOperator_add_apply
                    (t₀ - s) s hts hs0 u
        have hnorm_le : ‖S.orbit a u t₀‖ ≤ ‖S.orbit a u s‖ := by
          rw [hcomp]
          calc ‖(S.semigroup a).realOperator (t₀ - s) (S.orbit a u s)‖
              ≤ ‖(S.semigroup a).realOperator (t₀ - s)‖ * ‖S.orbit a u s‖ :=
                ((S.semigroup a).realOperator (t₀ - s)).le_opNorm _
            _ ≤ 1 * ‖S.orbit a u s‖ :=
                mul_le_mul_of_nonneg_right
                  ((S.semigroup a).contracting_real (t₀ - s)) (norm_nonneg _)
            _ = ‖S.orbit a u s‖ := one_mul _
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) hlam0_pos.le
      have hint_const := intervalIntegral.integral_mono_on ht₀_pos.le
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := lam0 * ‖S.orbit a u t₀‖ ^ 2))
        (((continuous_const.mul
          ((S.continuous_orbit a u).norm.pow 2))).intervalIntegrable 0 t₀)
        hmono
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_const
      have hfinal : t₀ * (lam0 * ‖S.orbit a u t₀‖ ^ 2) ≤ 1 / 2 :=
        hint_const.trans hint_le
      have ht₀_lam : t₀ * lam0 = Real.exp 2 := div_mul_cancel₀ _ hlam0_pos.ne'
      have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
      have hprod : Real.exp 2 * ‖S.orbit a u t₀‖ ^ 2 ≤ 1 / 2 := by
        calc Real.exp 2 * ‖S.orbit a u t₀‖ ^ 2
            = (t₀ * lam0) * ‖S.orbit a u t₀‖ ^ 2 := by rw [ht₀_lam]
          _ = t₀ * (lam0 * ‖S.orbit a u t₀‖ ^ 2) := by ring
          _ ≤ 1 / 2 := hfinal
      have hu_sq : ‖S.orbit a u t₀‖ ^ 2 ≤ ((Real.exp 1)⁻¹) ^ 2 := by
        rw [hexp2] at hprod
        have hle1 : (Real.exp 1) ^ 2 * ‖S.orbit a u t₀‖ ^ 2 ≤ 1 := by linarith
        calc ‖S.orbit a u t₀‖ ^ 2
            = ((Real.exp 1)⁻¹) ^ 2 * ((Real.exp 1) ^ 2 * ‖S.orbit a u t₀‖ ^ 2) := by
                rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Real.exp_pos 1).ne', one_pow, one_mul]
          _ ≤ ((Real.exp 1)⁻¹) ^ 2 * 1 := by gcongr
          _ = ((Real.exp 1)⁻¹) ^ 2 := mul_one _
      have hu_le : ‖S.orbit a u t₀‖ ≤ (Real.exp 1)⁻¹ := by
        have h1 : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.mpr (Real.exp_pos 1).le
        nlinarith [norm_nonneg (S.orbit a u t₀)]
      have horb_scale :
          (S.semigroup a).realOperator t₀ f = ‖f‖ • S.orbit a u t₀ := by
        rw [S.orbit_def]
        dsimp [u]
        rw [map_smul, smul_smul, mul_inv_cancel₀ hfnorm_pos.ne', one_smul]
      rw [horb_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hfnorm_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_le hfnorm_pos.le
  refine le_csInf hnonempty fun t ⟨ht_nonneg, ht_bound⟩ ↦ ?_
  have he_norm : ‖S.basis 0‖ = 1 := S.basis.orthonormal.1 0
  have horb_le : ‖S.orbit a (S.basis 0) t‖ ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    calc ‖S.orbit a (S.basis 0) t‖
        ≤ ‖(S.semigroup a).realOperator t‖ * ‖S.basis 0‖ :=
          ((S.semigroup a).realOperator t).le_opNorm _
      _ ≤ (Real.exp 1)⁻¹ * ‖S.basis 0‖ := by gcongr
      _ = (Real.exp 1)⁻¹ := by rw [he_norm, mul_one]
  rw [abstractSetup_orbit_eq_of_memH2 S a hψ_mem hψ0 hψ_deriv ht_nonneg, hψ_norm] at horb_le
  have hexp : -lam0 * t ≤ -1 := Real.exp_le_exp.mp horb_le
  rw [div_le_iff₀ hlam0_pos]
  linarith

/-- **Example 1 (`(2.1)`, part 2)**: For every `α : ℝ`, the `L²`-relaxation time `τ_{rel}(a)` of
`Δ + a (∂_x + α ∂_y)` on `L²_0(𝕋²)` is uniformly bounded away from zero
(`inf_{a ≥ 0} τ_{rel}(a) > 0`). -/
theorem torus2Shear_inf_relaxationTime_pos (α : ℝ) (a : ℝ) :
    1 / torus2Eigenval 0 ≤ (torus2ShearSetup α).relaxationTime a :=
  abstractSetup_relaxationTime_ge_inv_eigenval_zero (torus2ShearSetup α) a
    (torus2Mode0Orbit_memH2 α a)
    (by simp [torus2Mode0Orbit]; rfl)
    (torus2Mode0Orbit_deriv_eq_L α a)
    (torus2Mode0Orbit_norm α a)

end Papers.arxiv_2610_12425
