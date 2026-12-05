module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14994.Defs
public import Papers.arxiv_2606_14994.EllipticRegularity

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Section 7: A Regularity Theorem for the Heat Equation (`arXiv:2606.14994v1`)

This module formalizes Section 7 of Shihan Kanungo's *Sobolev Spaces and Their Applications to
Partial Differential Equations* (`arXiv:2606.14994v1`, lines 526–575): symbol bounds for the heat
operator $\partial_t - \Delta_x$ on $\mathbb{R}^{n+1}$, global regularity in $H^s(\mathbb{R}^{n+1})$
with full order-$1$ gain for $u$ and half-order gain for spatial derivatives $\partial_{x_i} u$, the
explicit commutator formula $[\partial_t - \Delta_x, \zeta]$, local interior regularity
$H^s_{\mathrm{loc}}(\Omega) \to H^{s+1}_{\mathrm{loc}}(\Omega)$ via $2k + 1$ nested cutoffs,
and $C^\infty$ interior smoothness for smooth right-hand sides.

## Main declarations

* `heatPDO_symbol_eq`, `norm_sq_heatPDO_symbol_two_pi`: exact evaluation of the symbol of
  `heatPDO n` at $(\xi, \tau)$ and $(2\pi \xi, 2\pi \tau)$ (`main.tex:529`).
* `heatSymbol_one_add_norm_sq_rpow_half_le`, `heatSymbol_spatial_gradient_le`,
  `heatPDO_symbol_two_pi_one_add_norm_sq_le`, `heatPDO_symbol_two_pi_spatial_le`: repaired global
  heat-symbol estimates (`main.tex:531-533`).
* `heat_regularity_global`: Lemma `lem: regularity for heat all of Rd` showing that
  $u, (\partial_t - \Delta_x) u \in H^s(\mathbb{R}^{n+1})$ imply
  $u \in H^{s+1}(\mathbb{R}^{n+1})$ and $\partial_{x_i} u \in H^{s+1/2}(\mathbb{R}^{n+1})$
  (`main.tex:535-553`).
* `heatSchwartzAction`, `heatPDO_commutator_eq`: explicit commutator identity
  $[\partial_t - \Delta_x, \zeta] v = (\partial_t \zeta - \Delta_x \zeta) v - 2 \sum_{i=1}^n
  (\partial_{x_i} \zeta)(\partial_{x_i} v)$ (`main.tex:563-565`).
* `heat_regularity_local`: Theorem (Regularity Theorem for the Heat Equation) proving that
  $(\partial_t - \Delta_x) u \in H^s_{\mathrm{loc}}(\Omega)$ implies
  $u \in H^{s+1}_{\mathrm{loc}}(\Omega)$ (`main.tex:555-573`).
* `heat_regularity_smooth`: $C^\infty$ smoothness corollary for distributional solutions with
  $(\partial_t - \Delta_x) u \in C^\infty(\Omega)$.

## Source correspondence

* `main.tex` (`arXiv:2606.14994v1`), Section 7 (lines 526–575).

## Formalization Notes

* `main.tex:531-533`: the stated large-frequency inequality
  $|\xi| |(\xi, \tau)|^2 \le C |P(\xi, \tau)|$ fails along $\tau = 0$ as $|\xi| \to \infty$
  (see `erratum_heat_symbol_exponent_two_false` in `Errata.lean`); formalized here with the valid
  bounds $(1 + |(\xi, \tau)|^2)^{1/2} \le C (1 + |P(\xi, \tau)|)$ and
  $(1 + |(\xi, \tau)|^2)^{1/4} |\xi| \le C (1 + |P(\xi, \tau)|)$.
* `main.tex:535-537`: `lem: regularity for heat all of Rd` has a typographical $H^2$ in the
  hypothesis instead of $H^s$ (see `erratum_heat_global_h2_false` in `Errata.lean`); formalized here
  with $u, (\partial_t - \Delta_x) u \in H^s(\mathbb{R}^{n+1})$.
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal Real SchwartzMap Topology

namespace Papers.arxiv_2606_14994

/-! ### Section 1: Symbol Evaluation and Repaired Heat-Symbol Bounds (`main.tex:529-533`) -/

private theorem pi_single_injective_heat {n k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun i : Fin n ↦ (Pi.single i k : MultiIndex n)) := by
  intro i j hij; by_contra hne
  have hval := congrFun hij i
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, hk] at hval

private theorem complexSymbolMonomial_single_heat {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (k : ℕ) :
    complexSymbolMonomial ξ (Pi.single i k) = Complex.I ^ k * ((ξ i : ℂ) ^ k) := by
  rw [complexSymbolMonomial_eq_pow_I_mul, multiIndexAbs_single, multiIndexPow_single]
  push_cast; rfl

private theorem heatPDO_symbol_sum_split {n : ℕ} (η : EuclideanSpace ℝ (Fin (n + 1))) :
    (heatPDO n).symbol η =
      Complex.I * (η (Fin.last n) : ℂ) +
        ((∑ i : Fin n, (η i.castSucc) ^ 2 : ℝ) : ℂ) := by
  let S₀ : Finset (MultiIndex (n + 1)) :=
    Finset.univ.image (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1)))
  let αt : MultiIndex (n + 1) := Pi.single (Fin.last n) 1
  have hnotmem : αt ∉ S₀ := by
    intro hmem; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have hdeg := congrArg multiIndexAbs hi
    simp [αt] at hdeg
  rw [ConstCoeffPDO.symbol_def]
  have hsub : insert αt S₀ ⊆ multiIndexFinset (n + 1) 2 := by
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hα'
    · simp [αt]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα'; simp
  rw [← Finset.sum_subset hsub (fun α _ hnot ↦ by
    have hne1 : α ≠ αt := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self αt S₀)
    have hne2 : ¬ ∃ i : Fin n, α = Pi.single i.castSucc 2 := fun ⟨i, hi⟩ ↦
      hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
    simp [heatPDO_coeff, αt, hne1, hne2])]
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1))) :=
    (pi_single_injective_heat two_ne_zero).comp (Fin.castSucc_injective n)
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  have ht : (heatPDO n).coeff αt * complexSymbolMonomial η αt =
      Complex.I * (η (Fin.last n) : ℂ) := by
    simp only [heatPDO_coeff, αt, ↓reduceIte, one_mul, complexSymbolMonomial_single_heat, pow_one]
  have hx (i : Fin n) : (heatPDO n).coeff (Pi.single i.castSucc 2) *
      complexSymbolMonomial η (Pi.single i.castSucc 2) = ((η i.castSucc : ℂ) ^ 2) := by
    have hne : (Pi.single i.castSucc 2 : MultiIndex (n + 1)) ≠ Pi.single (Fin.last n) 1 := by
      intro heq; have hdeg := congrArg multiIndexAbs heq; simp at hdeg
    have hmem : ∃ j : Fin n, (Pi.single i.castSucc 2 : MultiIndex (n + 1)) =
        Pi.single j.castSucc 2 := ⟨i, rfl⟩
    rw [heatPDO_coeff, ite_eq_right hne, ite_eq_left hmem, complexSymbolMonomial_single_heat,
      Complex.I_sq]
    ring
  rw [ht]
  congr 1
  simp_rw [hx]
  push_cast
  rfl

/-- Exact evaluation of the symbol of `heatPDO n` at `(ξ, τ) ∈ ℝⁿ × ℝ`:
$P(\xi, \tau) = i\tau + |\xi|^2$. -/
theorem heatPDO_symbol_eq {n : ℕ} (η : EuclideanSpace ℝ (Fin (n + 1)))
    (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ∀ i : Fin n, ξ i = η i.castSucc) :
    (heatPDO n).symbol η = heatSymbol ξ (η (Fin.last n)) := by
  rw [heatPDO_symbol_sum_split, heatSymbol_def]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hξ i, Real.norm_eq_abs, sq_abs]

/-- Squared modulus of the `2π`-scaled heat symbol:
$|P(2\pi \xi, 2\pi \tau)|^2 = (2\pi)^4 \left(\sum_{i=1}^n \xi_i^2\right)^2 + (2\pi)^2 \tau^2$. -/
theorem norm_sq_heatPDO_symbol_two_pi {n : ℕ} (η : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(heatPDO n).symbol ((2 * π) • η)‖ ^ 2 =
      (2 * π) ^ 4 * (∑ i : Fin n, (η i.castSucc) ^ 2) ^ 2 +
        (2 * π) ^ 2 * (η (Fin.last n)) ^ 2 := by
  rw [heatPDO_symbol_sum_split, Complex.sq_norm, Complex.normSq_apply]
  have hlast : ((2 * π) • η) (Fin.last n) = (2 * π) * η (Fin.last n) := by simp [PiLp.smul_apply]
  have hcast (i : Fin n) : ((2 * π) • η) i.castSucc = (2 * π) * η i.castSucc := by
    simp [PiLp.smul_apply]
  simp only [hlast, hcast, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, one_mul,
    mul_zero, sub_zero, zero_add, add_zero]
  have hsum : ∑ i : Fin n, (2 * π * η i.castSucc) ^ 2 =
      (2 * π) ^ 2 * ∑ i : Fin n, (η i.castSucc) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

private theorem norm_sq_heatSymbol_ge {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    ‖ξ‖ ^ 4 + τ ^ 2 ≤ ‖heatSymbol ξ τ‖ ^ 2 := by
  rw [norm_sq_heatSymbol]

/-- **Repaired heat-symbol estimate, part 1 (`main.tex:531-533`, Lemma 7.1)**:
$(1 + |\xi|^2 + \tau^2)^{1/2} \le \sqrt{2}\,(1 + |P(\xi, \tau)|)$ for all $(\xi, \tau)$. -/
theorem heatSymbol_one_add_norm_sq_rpow_half_le {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    (1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * (1 + ‖heatSymbol ξ τ‖) := by
  set P : ℝ := ‖heatSymbol ξ τ‖
  have hP : 0 ≤ P := norm_nonneg _
  have hPsq : ‖ξ‖ ^ 4 + τ ^ 2 ≤ P ^ 2 := norm_sq_heatSymbol_ge ξ τ
  have hquad : 1 + ‖ξ‖ ^ 2 + τ ^ 2 ≤ 2 * (1 + P) ^ 2 := by
    nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1), sq_nonneg P]
  calc (1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 2)
      ≤ (2 * (1 + P) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hquad (by positivity)
    _ = 2 ^ ((1 : ℝ) / 2) * ((1 + P) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
    _ = Real.sqrt 2 * (1 + P) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]

/-- **Repaired heat-symbol estimate, part 2 (`main.tex:531-533`, Lemma 7.1)**:
$(1 + |\xi|^2 + \tau^2)^{1/4} |\xi| \le \sqrt{2}\,(1 + |P(\xi, \tau)|)$ for all $(\xi, \tau)$. -/
theorem heatSymbol_spatial_gradient_le {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    (1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 4) * ‖ξ‖ ≤ Real.sqrt 2 * (1 + ‖heatSymbol ξ τ‖) := by
  set P : ℝ := ‖heatSymbol ξ τ‖
  have hP : 0 ≤ P := norm_nonneg _
  have hPsq : ‖ξ‖ ^ 4 + τ ^ 2 ≤ P ^ 2 := norm_sq_heatSymbol_ge ξ τ
  have hξsq_le : ‖ξ‖ ^ 2 ≤ 1 + P := by
    nlinarith [sq_nonneg P, sq_nonneg (‖ξ‖ ^ 2), sq_nonneg τ]
  have hhalf := heatSymbol_one_add_norm_sq_rpow_half_le ξ τ
  have hbase : 0 ≤ 1 + ‖ξ‖ ^ 2 + τ ^ 2 := by positivity
  have hsq : ((1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 4) * ‖ξ‖) ^ 2 ≤
      (Real.sqrt 2 * (1 + P)) ^ 2 := by
    calc ((1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 4) * ‖ξ‖) ^ 2
        = ((1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 4)) ^ (2 : ℝ) * ‖ξ‖ ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 4)) 2]; norm_num
      _ = (1 + ‖ξ‖ ^ 2 + τ ^ 2) ^ ((1 : ℝ) / 2) * ‖ξ‖ ^ 2 := by
          rw [← Real.rpow_mul hbase]; norm_num
      _ ≤ (Real.sqrt 2 * (1 + P)) * (1 + P) :=
          mul_le_mul hhalf hξsq_le (sq_nonneg _) (by positivity)
      _ ≤ 2 * (1 + P) ^ 2 := by
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [sq_nonneg (1 + P)]
      _ = (Real.sqrt 2 * (1 + P)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem norm_sq_split_heat {n : ℕ} (η : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖η‖ ^ 2 = (∑ i : Fin n, (η i.castSucc) ^ 2) + (η (Fin.last n)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  · rw [Real.norm_eq_abs, sq_abs]

private theorem two_pi_ge_one : (1 : ℝ) ≤ 2 * π := by
  linarith [Real.one_le_pi_div_two]

private theorem heatPDO_symbol_two_pi_half_le {n : ℕ}
    (η : EuclideanSpace ℝ (Fin (n + 1))) :
    (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt 2 * (1 + ‖(heatPDO n).symbol ((2 * π) • η)‖) := by
  set S : ℝ := ∑ i : Fin n, (η i.castSucc) ^ 2
  set T : ℝ := (η (Fin.last n)) ^ 2
  set P : ℝ := ‖(heatPDO n).symbol ((2 * π) • η)‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT : 0 ≤ T := sq_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have h2pi := two_pi_ge_one
  have h2pi4 : (1 : ℝ) ≤ (2 * π) ^ 4 := one_le_pow₀ h2pi
  have h2pi2 : (1 : ℝ) ≤ (2 * π) ^ 2 := one_le_pow₀ h2pi
  have hPsq : S ^ 2 + T ≤ P ^ 2 := by
    have hsym := norm_sq_heatPDO_symbol_two_pi η
    dsimp only [S, T, P]
    nlinarith [sq_nonneg S]
  have hquad : 1 + ‖η‖ ^ 2 ≤ 2 * (1 + P) ^ 2 := by
    rw [norm_sq_split_heat]
    change 1 + (S + T) ≤ 2 * (1 + P) ^ 2
    nlinarith [sq_nonneg (S - 1), sq_nonneg P]
  calc (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2)
      ≤ (2 * (1 + P) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hquad (by positivity)
    _ = 2 ^ ((1 : ℝ) / 2) * ((1 + P) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
    _ = Real.sqrt 2 * (1 + P) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]

/-- Global `(1 + |η|²)^{1/2}` bound by the `2π`-scaled heat symbol on `ℝ^{n+1}`. -/
theorem heatPDO_symbol_two_pi_one_add_norm_sq_le (n : ℕ) :
    ∃ C > 0, ∀ η : EuclideanSpace ℝ (Fin (n + 1)),
      (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ C * (1 + ‖(heatPDO n).symbol ((2 * π) • η)‖) :=
  ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun η ↦ heatPDO_symbol_two_pi_half_le η⟩

/-- Global spatial multiplier bound `(1 + |η|²)^{1/4} |2π i η_i| ≤ C (1 + |P(2π η)|)` on
`ℝ^{n+1}`. -/
theorem heatPDO_symbol_two_pi_spatial_le (n : ℕ) :
    ∃ C > 0, ∀ (η : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n),
      (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) *
        ‖(((2 * π : ℝ) : ℂ) * Complex.I * (η i.castSucc : ℂ))‖ ≤
          C * (1 + ‖(heatPDO n).symbol ((2 * π) • η)‖) := by
  refine ⟨2 * π * Real.sqrt 2, by positivity, fun η i ↦ ?_⟩
  set S : ℝ := ∑ j : Fin n, (η j.castSucc) ^ 2
  set T : ℝ := (η (Fin.last n)) ^ 2
  set P : ℝ := ‖(heatPDO n).symbol ((2 * π) • η)‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT : 0 ≤ T := sq_nonneg _
  have hP : 0 ≤ P := norm_nonneg _
  have h2pi := two_pi_ge_one
  have h2pi4 : (1 : ℝ) ≤ (2 * π) ^ 4 := one_le_pow₀ h2pi
  have h2pi2 : (1 : ℝ) ≤ (2 * π) ^ 2 := one_le_pow₀ h2pi
  have hPsq : S ^ 2 + T ≤ P ^ 2 := by
    have hsym := norm_sq_heatPDO_symbol_two_pi η
    dsimp only [S, T, P]
    nlinarith [sq_nonneg S]
  have hcoord_sq : (η i.castSucc) ^ 2 ≤ S :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (η j.castSucc)) (Finset.mem_univ i)
  have hcoord_le : (η i.castSucc) ^ 2 ≤ 1 + P := by
    nlinarith [sq_nonneg P, sq_nonneg S]
  have hhalf_η : (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * (1 + P) :=
    heatPDO_symbol_two_pi_half_le η
  have hbase : 0 ≤ 1 + ‖η‖ ^ 2 := by positivity
  have habs_sq : ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) * |η i.castSucc|) ^ 2 ≤
      (Real.sqrt 2 * (1 + P)) ^ 2 := by
    calc ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) * |η i.castSucc|) ^ 2
        = ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4)) ^ (2 : ℝ) * (η i.castSucc) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4)) 2, sq_abs]; norm_num
      _ = (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) * (η i.castSucc) ^ 2 := by
          rw [← Real.rpow_mul hbase]; norm_num
      _ ≤ (Real.sqrt 2 * (1 + P)) * (1 + P) :=
          mul_le_mul hhalf_η hcoord_le (sq_nonneg _) (by positivity)
      _ ≤ 2 * (1 + P) ^ 2 := by
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [sq_nonneg (1 + P)]
      _ = (Real.sqrt 2 * (1 + P)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have habs_le : (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) * |η i.castSucc| ≤ Real.sqrt 2 * (1 + P) :=
    le_of_sq_le_sq habs_sq (by positivity)
  have hnorm_fac : ‖(((2 * π : ℝ) : ℂ) * Complex.I * (η i.castSucc : ℂ))‖ =
      (2 * π) * |η i.castSucc| := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  rw [hnorm_fac]
  calc (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) * ((2 * π) * |η i.castSucc|)
      = (2 * π) * ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) * |η i.castSucc|) := by ring
    _ ≤ (2 * π) * (Real.sqrt 2 * (1 + P)) := mul_le_mul_of_nonneg_left habs_le (by positivity)
    _ = 2 * π * Real.sqrt 2 * (1 + P) := by ring

/-! ### Section 2: Global Regularity for the Heat Equation (`lem: regularity for heat all of Rd`) -/

private theorem locallyIntegrable_mul_heat {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Continuous g)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun ξ ↦ g ξ * f ξ) volume := by
  intro x
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hg.continuousOn
  have hfB := hf.integrableOn_isCompact (isCompact_closedBall x 1)
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    (hfB.norm.const_mul (max 0 M)).mono'
      (hg.aestronglyMeasurable.restrict.mul hfB.aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM ξ hξ).trans (le_max_right _ _)) (norm_nonneg _)

private theorem ae_eq_of_smulLeftCLM_lp_eq_heat {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : g.HasTemperateGrowth)
    {G₁ G₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (h : TemperedDistribution.smulLeftCLM ℂ g (G₁ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (G₂ : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    ∀ᵐ ξ ∂volume, g ξ * G₁ ξ = G₂ ξ := by
  have hloc :=
    locallyIntegrable_mul_heat hg.1.continuous ((Lp.memLp G₁).locallyIntegrable one_le_two)
  exact (Lp.ae_eq_of_toTemperedDistribution_apply_eq G₂ hloc fun φ ↦ by
    rw [← h, Lp.smulLeftCLM_toTemperedDistribution_apply hg G₁ φ]; rfl).symm

/-- **Lemma `lem: regularity for heat all of Rd` (`main.tex:535-553`)**: If
$u \in H^s(\mathbb{R}^{n+1})$ and $(\partial_t - \Delta_x) u \in H^s(\mathbb{R}^{n+1})$, then
$u \in H^{s+1}(\mathbb{R}^{n+1})$ and $\partial_{x_i} u \in H^{s + 1/2}(\mathbb{R}^{n+1})$ for all
spatial indices $i = 0, \dots, n - 1$. -/
theorem heat_regularity_global {n : ℕ} {s : ℝ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)}
    (hu : u.MemSobolev s 2) (hPu : ((heatPDO n).applyTempered u).MemSobolev s 2) :
    u.MemSobolev (s + 1) 2 ∧
      ∀ i : Fin n, (∂_{stdBasis (n + 1) i.castSucc} u).MemSobolev (s + 1 / 2) 2 := by
  obtain ⟨G₁, hG₁⟩ := TemperedDistribution.memSobolev_iff_hasFourierSobolevRep.mp hu
  obtain ⟨G₂, hG₂⟩ := TemperedDistribution.memSobolev_iff_hasFourierSobolevRep.mp hPu
  let p : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun η ↦ (heatPDO n).symbol ((2 * π) • η)
  let ws : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun η ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hp : p.HasTemperateGrowth := (heatPDO n).hasTemperateGrowth_symbol_two_pi
  have hws : ws.HasTemperateGrowth := by dsimp only [ws]; fun_prop
  have hmul : TemperedDistribution.smulLeftCLM ℂ p
      (G₁ : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) =
      (G₂ : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) := by
    rw [← hG₁, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hws hp, mul_comm ws p,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hp hws,
      ← (heatPDO n).fourier_applyTempered u]
    exact hG₂
  have hae : ∀ᵐ η ∂volume, p η * G₁ η = G₂ η := ae_eq_of_smulLeftCLM_lp_eq_heat hp hmul
  refine ⟨?_, fun i ↦ ?_⟩
  · obtain ⟨C₁, _, hsym₁⟩ := heatPDO_symbol_two_pi_one_add_norm_sq_le n
    let w1 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
      fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
    have hw1 : w1.HasTemperateGrowth := by dsimp only [w1]; fun_prop
    let G₃ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun η ↦ w1 η * G₁ η
    have hmaj : MemLp (fun η ↦ C₁ * (‖G₂ η‖ + ‖G₁ η‖)) 2 volume :=
      ((Lp.memLp G₂).norm.add (Lp.memLp G₁).norm).const_mul C₁
    have hG₃_mem : MemLp G₃ 2 volume := by
      refine hmaj.mono' (hw1.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G₁)) ?_
      filter_upwards [hae] with η hη
      have hw1_norm : ‖w1 η‖ = (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖G₃ η‖ = (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) * ‖G₁ η‖ := by rw [norm_mul, hw1_norm]
        _ ≤ (C₁ * (1 + ‖p η‖)) * ‖G₁ η‖ := mul_le_mul_of_nonneg_right (hsym₁ η) (norm_nonneg _)
        _ = C₁ * (‖p η * G₁ η‖ + ‖G₁ η‖) := by rw [norm_mul]; ring
        _ = C₁ * (‖G₂ η‖ + ‖G₁ η‖) := by rw [hη]
    rw [TemperedDistribution.memSobolev_iff_hasFourierSobolevRep]
    refine ⟨hG₃_mem.toLp G₃, ?_⟩
    have hw_eq : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (((1 + ‖η‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)) = ws * w1 := by
      ext η
      simp only [ws, w1, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2)]
      congr 2; ring
    rw [hw_eq, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hws hw1, hG₁]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw1 G₁ φ, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hG₃_mem.coeFn_toLp.mono fun η hη ↦ by simp [G₃, hη])
  · obtain ⟨C₂, _, hsym₂⟩ := heatPDO_symbol_two_pi_spatial_le n
    let m_i : EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
      fun η ↦ (((2 * π : ℝ) : ℂ) * Complex.I * (η i.castSucc : ℂ))
    have hm_i : m_i.HasTemperateGrowth := by
      have hid : (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦ (η i.castSucc : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp
          (EuclideanSpace.proj i.castSucc).hasTemperateGrowth
      exact (Function.HasTemperateGrowth.const (((2 * π : ℝ) : ℂ) * Complex.I)).mul hid
    let wq : EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
      fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)
    have hwq : wq.HasTemperateGrowth := by dsimp only [wq]; fun_prop
    let wsq : EuclideanSpace ℝ (Fin (n + 1)) → ℂ :=
      fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((s + 1 / 2) / 2) : ℝ) : ℂ)
    have hwsq : wsq.HasTemperateGrowth := by dsimp only [wsq]; fun_prop
    let G₄ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ := fun η ↦ (wq η * m_i η) * G₁ η
    have hmaj : MemLp (fun η ↦ C₂ * (‖G₂ η‖ + ‖G₁ η‖)) 2 volume :=
      ((Lp.memLp G₂).norm.add (Lp.memLp G₁).norm).const_mul C₂
    have hG₄_mem : MemLp G₄ 2 volume := by
      refine hmaj.mono'
        ((hwq.mul hm_i).1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G₁)) ?_
      filter_upwards [hae] with η hη
      have hwq_norm : ‖wq η‖ = (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖G₄ η‖ = ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 4) * ‖m_i η‖) * ‖G₁ η‖ := by
            rw [norm_mul, norm_mul, hwq_norm]
        _ ≤ (C₂ * (1 + ‖p η‖)) * ‖G₁ η‖ := mul_le_mul_of_nonneg_right (hsym₂ η i) (norm_nonneg _)
        _ = C₂ * (‖p η * G₁ η‖ + ‖G₁ η‖) := by rw [norm_mul]; ring
        _ = C₂ * (‖G₂ η‖ + ‖G₁ η‖) := by rw [hη]
    rw [TemperedDistribution.memSobolev_iff_hasFourierSobolevRep]
    refine ⟨hG₄_mem.toLp G₄, ?_⟩
    have hFderiv : 𝓕 (∂_{stdBasis (n + 1) i.castSucc} u) =
        TemperedDistribution.smulLeftCLM ℂ m_i (𝓕 u) := by
      rw [← partialDerivTemperedCLM_single_one, fourier_partialDerivTemperedCLM]
      congr 2; ext η
      rw [complexSymbolMonomial_single_heat, pow_one, pow_one]
      have hcoord : ((2 * π) • η) i.castSucc = (2 * π) * η i.castSucc := by
        simp [PiLp.smul_apply]
      rw [hcoord, Complex.ofReal_mul]
      dsimp only [m_i]
      ring
    have hw_eq : wsq = ws * wq := by
      ext η
      simp only [wsq, ws, wq, Pi.mul_apply, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2)]
      congr 2; ring
    have hprod_eq : m_i * (ws * wq) = ws * (wq * m_i) := by
      ext η; simp only [Pi.mul_apply]; ring
    change TemperedDistribution.smulLeftCLM ℂ wsq
      (𝓕 (∂_{stdBasis (n + 1) i.castSucc} u)) = _
    rw [hFderiv, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hm_i hwsq, hw_eq, hprod_eq,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hws (hwq.mul hm_i), hG₁]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply (hwq.mul hm_i) G₁ φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hG₄_mem.coeFn_toLp.mono fun η hη ↦ by simp [G₄, hη])

/-! ### Section 3: Explicit Heat Commutator Identity (`main.tex:563-565`) -/

private theorem heatPDO_applyTempered_eq {n : ℕ}
    (v : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
    (heatPDO n).applyTempered v =
      ∂_{stdBasis (n + 1) (Fin.last n)} v -
        ∑ i : Fin n, ∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} v) := by
  let S₀ : Finset (MultiIndex (n + 1)) :=
    Finset.univ.image (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1)))
  let αt : MultiIndex (n + 1) := Pi.single (Fin.last n) 1
  have hnotmem : αt ∉ S₀ := by
    intro hmem; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have hdeg := congrArg multiIndexAbs hi; simp [αt] at hdeg
  rw [ConstCoeffPDO.applyTempered_apply]
  have hsub : insert αt S₀ ⊆ multiIndexFinset (n + 1) 2 := by
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hα'
    · simp [αt]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hα'; simp
  rw [← Finset.sum_subset hsub (fun α _ hnot ↦ by
    have hne1 : α ≠ αt := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self αt S₀)
    have hne2 : ¬ ∃ i : Fin n, α = Pi.single i.castSucc 2 := fun ⟨i, hi⟩ ↦
      hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
    simp [heatPDO_coeff, αt, hne1, hne2])]
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i.castSucc 2 : MultiIndex (n + 1))) :=
    (pi_single_injective_heat two_ne_zero).comp (Fin.castSucc_injective n)
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  have ht : (heatPDO n).coeff αt • partialDerivTemperedCLM αt v =
      ∂_{stdBasis (n + 1) (Fin.last n)} v := by
    simp only [heatPDO_coeff, αt, ↓reduceIte, one_smul, partialDerivTemperedCLM_single_one]
  have hx (i : Fin n) : (heatPDO n).coeff (Pi.single i.castSucc 2) •
      partialDerivTemperedCLM (Pi.single i.castSucc 2) v =
        -(∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} v)) := by
    have hne : (Pi.single i.castSucc 2 : MultiIndex (n + 1)) ≠ Pi.single (Fin.last n) 1 := by
      intro heq; have hdeg := congrArg multiIndexAbs heq; simp at hdeg
    have hmem : ∃ j : Fin n, (Pi.single i.castSucc 2 : MultiIndex (n + 1)) =
        Pi.single j.castSucc 2 := ⟨i, rfl⟩
    have h2 : (Pi.single i.castSucc 2 : MultiIndex (n + 1)) =
        Pi.single i.castSucc 1 + Pi.single i.castSucc 1 := by
      ext j; by_cases hji : j = i.castSucc
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    rw [heatPDO_coeff, ite_eq_right hne, ite_eq_left hmem, h2, partialDerivTemperedCLM_add,
      partialDerivTemperedCLM_single_one, partialDerivTemperedCLM_single_one, neg_one_smul]
  rw [ht, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ hx i)

/-- Action of the heat operator $\partial_t - \Delta_x$ on a Schwartz function
$\zeta \in \mathcal{S}(\mathbb{R}^{n+1}, \mathbb{C})$. -/
def heatSchwartzAction {n : ℕ} (ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
  ∂_{stdBasis (n + 1) (Fin.last n)} ζ -
    ∑ i : Fin n, ∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ)

/-- Pointwise evaluation of `heatSchwartzAction`. -/
theorem heatSchwartzAction_apply {n : ℕ} (ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    heatSchwartzAction ζ x =
      (∂_{stdBasis (n + 1) (Fin.last n)} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) x -
        ∑ i : Fin n,
          (∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
            𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) x := by
  simp [heatSchwartzAction]

/-- **Explicit heat commutator identity (`main.tex:563-565`)**:
$[\partial_t - \Delta_x, \zeta] v = (\partial_t \zeta - \Delta_x \zeta) v - 2 \sum_{i=1}^n
(\partial_{x_i} \zeta)(\partial_{x_i} v)$. -/
theorem heatPDO_commutator_eq {n : ℕ} (ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ))
    (v : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
    pdoCommutator (heatPDO n) ζ v =
      TemperedDistribution.smulLeftCLM ℂ
          ((heatSchwartzAction ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) v -
        (2 : ℂ) • ∑ i : Fin n,
          TemperedDistribution.smulLeftCLM ℂ
            ((∂_{stdBasis (n + 1) i.castSucc} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
              _ → ℂ)
            (∂_{stdBasis (n + 1) i.castSucc} v) := by
  have hfderiv (w : EuclideanSpace ℝ (Fin (n + 1)))
      (η : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
      (fun x ↦ fderiv ℝ (η : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) x w) =
        ((∂_{w} η : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) :=
    funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv w η x).symm
  have hcomm_first (w : EuclideanSpace ℝ (Fin (n + 1)))
      (η : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ))
      (u : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
      ∂_{w} (TemperedDistribution.smulLeftCLM ℂ (η : _ → ℂ) u) -
        TemperedDistribution.smulLeftCLM ℂ (η : _ → ℂ) (∂_{w} u) =
        TemperedDistribution.smulLeftCLM ℂ
          ((∂_{w} η : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) u := by
    rw [TemperedDistribution.lineDerivOp_smulLeftCLM η.hasTemperateGrowth u w, hfderiv]
    abel
  have hcomm_second (i : Fin n) :
      ∂_{stdBasis (n + 1) i.castSucc}
          (∂_{stdBasis (n + 1) i.castSucc}
            (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v)) -
        TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ)
          (∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} v)) =
        TemperedDistribution.smulLeftCLM ℂ
            ((∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
              𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) v +
          (2 : ℂ) • TemperedDistribution.smulLeftCLM ℂ
            ((∂_{stdBasis (n + 1) i.castSucc} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
              _ → ℂ)
            (∂_{stdBasis (n + 1) i.castSucc} v) := by
    let e := stdBasis (n + 1) i.castSucc
    have h1 := TemperedDistribution.lineDerivOp_smulLeftCLM ζ.hasTemperateGrowth v e
    rw [hfderiv e ζ] at h1
    have h2 : ∂_{e} (∂_{e} (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v)) =
        ∂_{e} (TemperedDistribution.smulLeftCLM ℂ
          ((∂_{e} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) v) +
        ∂_{e} (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) (∂_{e} v)) := by
      rw [h1]; exact map_add (LineDeriv.lineDerivOpCLM ℂ _ e) _ _
    have h3 := TemperedDistribution.lineDerivOp_smulLeftCLM
      (∂_{e} ζ).hasTemperateGrowth v e
    rw [hfderiv e (∂_{e} ζ)] at h3
    have h4 := TemperedDistribution.lineDerivOp_smulLeftCLM ζ.hasTemperateGrowth (∂_{e} v) e
    rw [hfderiv e ζ] at h4
    rw [h2, h3, h4, two_smul]
    abel
  have hsum_tg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ((∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
        𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (n + 1)) → ℂ).HasTemperateGrowth :=
    fun i _ ↦
      (∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ)).hasTemperateGrowth
  have hlap_coe :
      ((∑ i : Fin n, ∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
        𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =
      fun x ↦ ∑ i : Fin n,
        ((∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
          𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) x) := by
    ext x; simp
  have hact_coe :
      ((heatSchwartzAction ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =
      ((∂_{stdBasis (n + 1) (Fin.last n)} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) -
        ((∑ i : Fin n, ∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
          𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) := by
    ext x; simp [heatSchwartzAction]
  have hsmul_sub :
      TemperedDistribution.smulLeftCLM ℂ
          ((heatSchwartzAction ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) v =
        TemperedDistribution.smulLeftCLM ℂ
            ((∂_{stdBasis (n + 1) (Fin.last n)} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
              _ → ℂ) v -
          ∑ i : Fin n, TemperedDistribution.smulLeftCLM ℂ
            ((∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ) :
              𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ) v := by
    rw [hact_coe,
      TemperedDistribution.smulLeftCLM_sub (∂_{stdBasis (n + 1) (Fin.last n)} ζ).hasTemperateGrowth
        (∑ i : Fin n,
          ∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} ζ)).hasTemperateGrowth,
      sub_apply]
    congr 1
    rw [hlap_coe, TemperedDistribution.smulLeftCLM_sum hsum_tg, sum_apply]
  rw [pdoCommutator_def, heatPDO_applyTempered_eq, heatPDO_applyTempered_eq, map_sub, map_sum,
    hsmul_sub, Finset.smul_sum]
  have hdiff :
      (∂_{stdBasis (n + 1) (Fin.last n)}
          (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v) -
        ∑ i : Fin n, ∂_{stdBasis (n + 1) i.castSucc}
          (∂_{stdBasis (n + 1) i.castSucc}
            (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v))) -
      (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ)
          (∂_{stdBasis (n + 1) (Fin.last n)} v) -
        ∑ i : Fin n, TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ)
          (∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} v))) =
      (∂_{stdBasis (n + 1) (Fin.last n)}
          (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v) -
        TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ)
          (∂_{stdBasis (n + 1) (Fin.last n)} v)) -
      ∑ i : Fin n,
        (∂_{stdBasis (n + 1) i.castSucc}
            (∂_{stdBasis (n + 1) i.castSucc}
              (TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v)) -
          TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ)
            (∂_{stdBasis (n + 1) i.castSucc} (∂_{stdBasis (n + 1) i.castSucc} v))) := by
    rw [Finset.sum_sub_distrib]; abel
  rw [hdiff, hcomm_first (stdBasis (n + 1) (Fin.last n)) ζ v]
  simp_rw [hcomm_second, Finset.sum_add_distrib]
  abel

/-! ### Section 4: Local Interior Heat Regularity (`main.tex:555-575`) -/

private theorem exists_nested_cutoff_chain_heat {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (φ ψ : 𝓓(Ω, ℝ))
    (hψ : ∀ᶠ x in 𝓝ˢ (tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)), ψ x = 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ chain : Fin (m + 1) → 𝓓(Ω, ℝ),
      chain 0 = ψ ∧ chain (Fin.last m) = φ ∧
      ∀ j : Fin m,
        ∀ᶠ x in 𝓝ˢ (tsupport (chain j.succ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)),
          chain j.castSucc x = 1 := by
  rcases m with _ | _ | r
  · omega
  · refine ⟨fun j ↦ if j.1 = 0 then ψ else φ, by simp, by simp, fun j ↦ ?_⟩
    simpa [Nat.lt_one_iff.mp j.2] using hψ
  · let E := EuclideanSpace ℝ (Fin (n + 1))
    let W : Opens E := ⟨interior {x : E | ψ x = 1} ∩ (Ω : Set E), isOpen_interior.inter Ω.isOpen⟩
    have hφW : tsupport (φ : E → ℝ) ⊆ (W : Set E) := by
      obtain ⟨U, hUopen, hφU, hU1⟩ := mem_nhdsSet_iff_exists.mp hψ
      exact subset_inter (hφU.trans (interior_maximal hU1 hUopen)) φ.tsupport_subset
    obtain ⟨χ, -, hχ0, hχstep⟩ := TestFunction.exists_cutoff_chain (Ω := W)
      φ.hasCompactSupport hφW r
    let χ' : Fin (r + 1) → 𝓓(Ω, ℝ) := fun i ↦
      ⟨(χ i : E → ℝ), (χ i).contDiff, (χ i).hasCompactSupport,
        (χ i).tsupport_subset.trans inter_subset_right⟩
    have hψ_top : ∀ᶠ x in 𝓝ˢ (tsupport (χ' (Fin.last r) : E → ℝ)), ψ x = 1 :=
      mem_nhdsSet_iff_exists.mpr ⟨interior {x : E | ψ x = 1}, isOpen_interior,
        ((χ (Fin.last r)).tsupport_subset).trans inter_subset_left, interior_subset⟩
    let chain : Fin (r + 3) → 𝓓(Ω, ℝ) := fun j ↦
      if h0 : j.1 = 0 then ψ
      else if hlast : j.1 = r + 2 then φ
      else χ' ⟨r + 1 - j.1, by omega⟩
    refine ⟨chain, by simp [chain], by simp [chain], fun j ↦ ?_⟩
    by_cases hj0 : j.1 = 0
    · have hc : chain j.castSucc = ψ := by
        dsimp only [chain, Fin.val_castSucc]; rw [dite_eq_left hj0]
      have hs : chain j.succ = χ' (Fin.last r) := by
        dsimp only [chain, Fin.val_succ]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; simp [hj0]
      rw [hc, hs]; exact hψ_top
    · by_cases hjlast : j.1 = r + 1
      · have hc : chain j.castSucc = χ' 0 := by
          dsimp only [chain, Fin.val_castSucc]
          rw [dite_eq_right hj0, dite_eq_right (by omega)]; congr 1; ext; simp [hjlast]
        have hs : chain j.succ = φ := by
          dsimp only [chain, Fin.val_succ]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [hc, hs]; exact hχ0
      · have hc : chain j.castSucc = χ' ⟨r + 1 - j.1, by omega⟩ := by
          dsimp only [chain, Fin.val_castSucc]; rw [dite_eq_right hj0, dite_eq_right (by omega)]
        have hs : chain j.succ = χ' ⟨r - j.1, by omega⟩ := by
          dsimp only [chain, Fin.val_succ]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; ext; dsimp; omega
        rw [hc, hs]
        let i : Fin r := ⟨r - j.1, by omega⟩
        have hstep := hχstep i
        have hi_succ : i.succ = ⟨r + 1 - j.1, by omega⟩ := by ext; dsimp [i]; omega
        rw [show i.castSucc = ⟨r - j.1, by omega⟩ from rfl, hi_succ] at hstep
        exact hstep

/-- **Regularity Theorem for the Heat Equation (`main.tex:555-573`)**: Let $\Omega$ be an open
subset of $\mathbb{R}^{n+1}$ and $u \in \mathcal{D}'(\Omega, \mathbb{C})$ a distribution such that
$(\partial_t - \Delta_x) u \in H^s_{\mathrm{loc}}(\Omega)$. Then
$u \in H^{s + 1}_{\mathrm{loc}}(\Omega)$. -/
theorem heat_regularity_local {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {s : ℝ}
    {u : 𝓓'(Ω, ℂ)}
    (hPu : Distribution.MemLocalSobolev Ω s ((heatPDO n).applyDistr Ω u)) :
    Distribution.MemLocalSobolev Ω (s + 1) u := by
  intro φ
  obtain ⟨ψ, hψ1, -⟩ :=
    TestFunction.exists_eventually_eq_one (n := ⊤) φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨σ₀, hσ₀⟩ := Distribution.exists_memSobolev_cutoffToTemperedCLM ψ u
  let k : ℕ := max 1 (Nat.ceil (s + 3 / 2 - σ₀))
  let σ : ℝ := s + 1 - (k : ℝ)
  have hσ_half_le : σ + 1 / 2 ≤ σ₀ := by
    have hceil : s + 3 / 2 - σ₀ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    dsimp only [σ]; linarith
  have hk1 : 1 ≤ k := le_max_left 1 _
  obtain ⟨chain, hchain0, hchain_last, hchain_step⟩ :=
    exists_nested_cutoff_chain_heat φ ψ hψ1 (2 * k) (by omega)
  have hind : ∀ j : ℕ, (hj : j ≤ 2 * k) →
      (Distribution.cutoffToTemperedCLM (chain ⟨j, Nat.lt_succ_of_le hj⟩) u).MemSobolev
          (σ + (j : ℝ) / 2) 2 ∧
        ∀ i : Fin n,
          (∂_{stdBasis (n + 1) i.castSucc}
            (Distribution.cutoffToTemperedCLM (chain ⟨j, Nat.lt_succ_of_le hj⟩) u)).MemSobolev
              (σ + ((j : ℝ) - 1) / 2) 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le (2 * k))⟩ : Fin (2 * k + 1)) = 0 from rfl,
        hchain0, Nat.cast_zero, zero_div, add_zero]
      have hbase_half : (Distribution.cutoffToTemperedCLM ψ u).MemSobolev (σ + 1 / 2) 2 :=
        hσ₀.mono hσ_half_le
      refine ⟨hbase_half.mono (by linarith), fun i ↦ ?_⟩
      have hd := hbase_half.lineDerivOp (m := stdBasis (n + 1) i.castSucc)
      have hord0 : σ + 1 / 2 - 1 = σ + ((0 : ℝ) - 1) / 2 := by ring
      rwa [hord0] at hd
    | succ j ih =>
      intro hj
      let jF : Fin (2 * k) := ⟨j, hj⟩
      obtain ⟨hprev_u, hprev_du⟩ := ih (Nat.le_of_lt hj)
      have hstep := hchain_step jF
      let v : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
        Distribution.cutoffToTemperedCLM (chain jF.castSucc) u
      let vNext : 𝓢'(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
        Distribution.cutoffToTemperedCLM (chain jF.succ) u
      let ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ) :=
        (TestFunction.toSchwartzOnCLM Ω (chain jF.succ)).postcompCLM Complex.ofRealCLM
      have hζ_coe : (ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =
          fun x ↦ (chain jF.succ x : ℂ) :=
        funext fun _ ↦ by simp [ζ]
      have hvNext_eq : vNext = TemperedDistribution.smulLeftCLM ℂ (ζ : _ → ℂ) v := by
        dsimp only [vNext, v]
        rw [cutoffToTemperedCLM_eq_smul_of_eventually_eq_one hstep u, ← hζ_coe]
      let r : ℝ := σ + ((j : ℝ) - 1) / 2
      have hr_le_prev : r ≤ σ + (j : ℝ) / 2 := by dsimp only [r]; linarith
      have hr_le_s : r ≤ s := by
        have hjk : ((j + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast hj
        dsimp only [r, σ]; push_cast at hjk; linarith
      have hvNext_mem : vNext.MemSobolev r 2 := by
        rw [hvNext_eq]
        exact (hprev_u.smulLeftCLM ζ).mono hr_le_prev
      have hPv_eq :
          (heatPDO n).applyTempered vNext =
            Distribution.cutoffToTemperedCLM (chain jF.succ) ((heatPDO n).applyDistr Ω u) +
              pdoCommutator (heatPDO n) ζ v := by
        rw [hvNext_eq,
          cutoffToTemperedCLM_applyDistr_eq_smul (heatPDO n) hstep u,
          pdoCommutator_def, ← hζ_coe]
        abel
      have hcomm_mem : (pdoCommutator (heatPDO n) ζ v).MemSobolev r 2 := by
        rw [heatPDO_commutator_eq]
        have hterm1 :
            (TemperedDistribution.smulLeftCLM ℂ
              ((heatSchwartzAction ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) : _ → ℂ)
              v).MemSobolev r 2 :=
          (hprev_u.smulLeftCLM (heatSchwartzAction ζ)).mono hr_le_prev
        have hterm2 :
            ((2 : ℂ) • ∑ i : Fin n,
              TemperedDistribution.smulLeftCLM ℂ
                ((∂_{stdBasis (n + 1) i.castSucc} ζ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), ℂ)) :
                  _ → ℂ)
                (∂_{stdBasis (n + 1) i.castSucc} v)).MemSobolev r 2 := by
          refine (TemperedDistribution.MemSobolev.sum fun i _ ↦ ?_).smul (2 : ℂ)
          exact (hprev_du i).smulLeftCLM (∂_{stdBasis (n + 1) i.castSucc} ζ)
        exact hterm1.sub hterm2
      have hPv_mem : ((heatPDO n).applyTempered vNext).MemSobolev r 2 := by
        rw [hPv_eq]
        exact ((hPu (chain jF.succ)).mono hr_le_s).add hcomm_mem
      obtain ⟨hgain_u, hgain_du⟩ := heat_regularity_global hvNext_mem hPv_mem
      have hord1 : r + 1 = σ + ((j + 1 : ℕ) : ℝ) / 2 := by dsimp only [r]; push_cast; ring
      have hord2 : r + 1 / 2 = σ + (((j + 1 : ℕ) : ℝ) - 1) / 2 := by
        dsimp only [r]; push_cast; ring
      refine ⟨?_, fun i ↦ ?_⟩
      · change vNext.MemSobolev (σ + ((j + 1 : ℕ) : ℝ) / 2) 2
        rwa [hord1] at hgain_u
      · change (∂_{stdBasis (n + 1) i.castSucc} vNext).MemSobolev
          (σ + (((j + 1 : ℕ) : ℝ) - 1) / 2) 2
        have hgain_i := hgain_du i
        rwa [hord2] at hgain_i
  have hfinal := (hind (2 * k) le_rfl).1
  rw [show (⟨2 * k, Nat.lt_succ_self (2 * k)⟩ : Fin (2 * k + 1)) = Fin.last (2 * k) from rfl,
    hchain_last] at hfinal
  have hord_final : σ + ((2 * k : ℕ) : ℝ) / 2 = s + 1 := by
    dsimp only [σ]; push_cast; ring
  rwa [hord_final] at hfinal

/-- **Smoothness corollary for the heat equation (`main.tex:574`)**: If
$(\partial_t - \Delta_x) u$ is represented by a $C^\infty$ function on an open set
$\Omega \subseteq \mathbb{R}^{n+1}$, then $u$ is represented by a $C^\infty$ function on
$\Omega$. -/
theorem heat_regularity_smooth {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : 𝓓'(Ω, ℂ)}
    (hPu : ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧ (heatPDO n).applyDistr Ω u = Distribution.ofFun Ω f volume ⊤) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) g Ω ∧ u = Distribution.ofFun Ω g volume ⊤ := by
  obtain ⟨f, hf, hEq⟩ := hPu
  refine Distribution.exists_contDiffOn_of_forall_memLocalSobolev fun t ↦ ?_
  have hPmem : Distribution.MemLocalSobolev Ω (t - 1) ((heatPDO n).applyDistr Ω u) := by
    rw [hEq]; exact Distribution.MemLocalSobolev.ofFun_of_contDiffOn hf (t - 1)
  simpa only [sub_add_cancel] using heat_regularity_local hPmem

end Papers.arxiv_2606_14994
