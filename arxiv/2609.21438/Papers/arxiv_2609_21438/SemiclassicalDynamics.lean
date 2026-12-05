module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2609_21438.ContinuousMarkov
public import Papers.arxiv_2609_21438.FockSpace
public import Papers.arxiv_2609_21438.HarmonicAnalysis

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mollified Fourier Analysis and Semi-Classical Fock-Space Dynamics

Formalizes Subsections 2.3 and 3.2 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum
Markov Processes* (`arXiv:2609.21438v1`, `DSM_Erdos_Kac_main_CURRENT_TO_MODIFY.tex`, lines 317–371
and 405–434): `\label{mol_FT}`, modulus bounds, finite-prime-support preservation, the single-prime
example `\label{P_t_example}` (exact entropy, `t + 1` asymptotic, mean $e^t$), and the
semi-classical mixed state `\label{rho_P}` with all five dynamical conclusions.
-/

@[expose] public section

open Filter InformationTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_21438

section MollifiedFourierTransform

private theorem hasSum_pmf_toReal_sc (P : PMF ℕ+) : HasSum (fun n : ℕ+ ↦ (P n).toReal) 1 :=
  (show ∑' n : ℕ+, (P n).toReal = 1 by
    rw [← ENNReal.tsum_toReal_eq (fun n ↦ P.apply_ne_top n), P.tsum_coe, ENNReal.toReal_one]) ▸
    (ENNReal.summable_toReal P.tsum_coe_ne_top).hasSum
private theorem one_sub_exp_neg_nn_sc {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
private theorem norm_pnatChar (n : ℕ+) (z : InfiniteTorus) : ‖(pnatChar n z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (pnatChar n z).2
private theorem rpow_neg_le_one (n : ℕ+) {σ : ℝ} (hσ : 0 ≤ σ) : (n : ℝ) ^ (-σ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast n.pos) (neg_nonpos.mpr hσ)
private theorem norm_ft_term (P : PMF ℕ+) (σ : ℝ) (z : InfiniteTorus) (n : ℕ+) :
    ‖((P n).toReal : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ)‖ =
      (P n).toReal * (n : ℝ) ^ (-σ) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), norm_pnatChar, mul_one]
private theorem summable_ft_norm (P : PMF ℕ+) {σ : ℝ} (hσ : 0 ≤ σ) (z : InfiniteTorus) :
    Summable fun n : ℕ+ ↦
      ‖((P n).toReal : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ)‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [norm_ft_term]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg (rpow_neg_le_one n hσ))
    (hasSum_pmf_toReal_sc P).summable

/-- Mollified Fourier transform:
$\hat{P}_\sigma(z) = \sum_{n \ge 1} P(n)\, n^{-\sigma} \chi_n(z)$ for $z \in \mathbb{T}^\omega$. -/
noncomputable def mollifiedFT (P : PMF ℕ+) (σ : ℝ) (z : InfiniteTorus) : ℂ :=
  ∑' n : ℕ+, ((P n).toReal : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ)

/-- Mollified Fourier transform of a point mass $\delta_n$. -/
theorem mollifiedFT_pure (n : ℕ+) (σ : ℝ) (z : InfiniteTorus) :
    mollifiedFT (PMF.pure n) σ z = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ) := by
  rw [mollifiedFT, tsum_eq_single n fun m hm ↦ by simp [PMF.pure_apply, hm]]; simp

/-- Universal unit-disk bound $|\hat{P}_\sigma(z)| \le 1$ for all $\sigma \ge 0$. -/
theorem norm_mollifiedFT_le_one (P : PMF ℕ+) {σ : ℝ} (hσ : 0 ≤ σ) (z : InfiniteTorus) :
    ‖mollifiedFT P σ z‖ ≤ 1 := by
  refine (norm_tsum_le_tsum_norm (summable_ft_norm P hσ z)).trans ?_
  rw [← (hasSum_pmf_toReal_sc P).tsum_eq]
  exact (summable_ft_norm P hσ z).tsum_le_tsum (fun n ↦ by
    rw [norm_ft_term]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg (rpow_neg_le_one n hσ))
    (hasSum_pmf_toReal_sc P).summable

private def divFiberEquiv (n : ℕ+) :
    {d : ℕ // d ∈ (n : ℕ).divisors} ≃ {p : ℕ+ × ℕ+ // p.1 * p.2 = n} where
  toFun d := ⟨(d.1.toPNat', ((n : ℕ) / d.1).toPNat'), PNat.eq <| by
    have hd := Nat.dvd_of_mem_divisors d.2; have hp := Nat.pos_of_mem_divisors d.2
    change (d.1.toPNat' : ℕ) * (((n : ℕ) / d.1).toPNat' : ℕ) = (n : ℕ)
    rw [PNat.toPNat'_coe hp, PNat.toPNat'_coe (Nat.div_pos (Nat.le_of_dvd n.pos hd) hp),
      Nat.mul_div_cancel' hd]⟩
  invFun p := ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr
    ⟨⟨(p.1.2 : ℕ), (congrArg PNat.val p.2).symm⟩, n.ne_zero⟩⟩
  left_inv d := Subtype.ext (PNat.toPNat'_coe (Nat.pos_of_mem_divisors d.2))
  right_inv p := Subtype.ext <| Prod.ext (PNat.eq (PNat.toPNat'_coe p.1.1.pos)) (PNat.eq <| by
    dsimp only; have hdiv : (n : ℕ) / (p.1.1 : ℕ) = (p.1.2 : ℕ) := by
      rw [← show (p.1.1 : ℕ) * (p.1.2 : ℕ) = (n : ℕ) from congrArg PNat.val p.2,
        Nat.mul_div_cancel_left _ p.1.1.pos]
    rw [PNat.toPNat'_coe (hdiv.symm ▸ p.1.2.pos), hdiv])

/-- Multiplicativity of the mollified Fourier transform under Dirichlet convolution. -/
theorem mollifiedFT_dirichletConv (P Q : PMF ℕ+) {σ : ℝ} (hσ : 0 ≤ σ) (z : InfiniteTorus) :
    mollifiedFT (dirichletConv P Q) σ z = mollifiedFT P σ z * mollifiedFT Q σ z := by
  let fP : ℕ+ → ℂ := fun a ↦ ((P a).toReal : ℂ) * (((a : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar a z : ℂ)
  let fQ : ℕ+ → ℂ := fun b ↦ ((Q b).toReal : ℂ) * (((b : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar b z : ℂ)
  have hsum_sig : Summable fun s : Σ n : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = n} ↦
      fP s.2.1.1 * fQ s.2.1.2 :=
    ((Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2)).summable_iff.mpr
      (summable_mul_of_summable_norm (summable_ft_norm P hσ z) (summable_ft_norm Q hσ z))).congr
      fun _ ↦ rfl
  simp only [mollifiedFT]
  rw [tsum_mul_tsum_of_summable_norm (summable_ft_norm P hσ z) (summable_ft_norm Q hσ z),
    ← (Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ ↦ p.1 * p.2)).tsum_eq
      (fun p : ℕ+ × ℕ+ ↦ fP p.1 * fQ p.2)]
  change _ = ∑' s : Σ n : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = n}, fP s.2.1.1 * fQ s.2.1.2
  rw [hsum_sig.tsum_sigma' fun n ↦ (hsum_sig.comp_injective sigma_mk_injective).congr fun _ ↦ rfl]
  refine tsum_congr fun n ↦ ?_
  rw [← (divFiberEquiv n).tsum_eq, tsum_fintype]
  simp_rw [show ∀ d : {d : ℕ // d ∈ (n : ℕ).divisors},
      fP (divFiberEquiv n d).1.1 * fQ (divFiberEquiv n d).1.2 =
        (((P d.1.toPNat').toReal * (Q ((n : ℕ) / d.1).toPNat').toReal : ℝ) : ℂ) *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ)) from fun d ↦ by
    set a := (divFiberEquiv n d).1.1; set b := (divFiberEquiv n d).1.2
    have hab : a * b = n := (divFiberEquiv n d).2
    have hpow : (a : ℝ) ^ (-σ) * (b : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
        show (a : ℕ) * (b : ℕ) = (n : ℕ) from congrArg PNat.val hab]
    have hchi : (pnatChar a z : ℂ) * (pnatChar b z : ℂ) = (pnatChar n z : ℂ) := by
      rw [← hab, pnatChar_mul]; rfl
    calc fP a * fQ b = (((P a).toReal * (Q b).toReal : ℝ) : ℂ) *
            ((((a : ℝ) ^ (-σ) * (b : ℝ) ^ (-σ) : ℝ) : ℂ) *
              ((pnatChar a z : ℂ) * (pnatChar b z : ℂ))) := by push_cast; ring
      _ = _ := by rw [hpow, hchi]; rfl, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort (n : ℕ).divisors
    (fun d ↦ (((P d.toPNat').toReal * (Q ((n : ℕ) / d).toPNat').toReal : ℝ) : ℂ)),
    dirichletConv_apply_toReal, Complex.ofReal_sum, mul_assoc]

/-- Mollified Fourier transform of the $k$-th discrete Dirichlet iterate:
$\widehat{P_0^{(k)}}_\sigma(z) = \hat{P}_{0,\sigma}(z)^k$. -/
theorem mollifiedFT_discreteIterate (P₀ : PMF ℕ+) (k : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (z : InfiniteTorus) :
    mollifiedFT (discreteIterate P₀ k) σ z = (mollifiedFT P₀ σ z) ^ k := by
  induction k with
  | zero => rw [discreteIterate_zero, mollifiedFT_pure]; simp
  | succ k ih => rw [discreteIterate_succ, mollifiedFT_dirichletConv _ _ hσ, ih, pow_succ']

/-- Power-series representation:
$\hat{P}_\sigma(z, t) = e^{-t} \sum_{k=0}^\infty (1 - e^{-t})^k \hat{P}_\sigma(z, 0)^{k+1}$. -/
theorem mollifiedFT_contProcess_series (P₀ : PMF ℕ+) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (z : InfiniteTorus) :
    mollifiedFT (contProcess P₀ t) σ z = (Real.exp (-t) : ℂ) *
      ∑' k : ℕ, ((1 - Real.exp (-t) : ℝ) : ℂ) ^ k * (mollifiedFT P₀ σ z) ^ (k + 1) := by
  let r : ℝ := 1 - Real.exp (-t)
  have hr_nn : 0 ≤ r := one_sub_exp_neg_nn_sc ht
  have hr_lt : r < 1 := sub_lt_self 1 (Real.exp_pos (-t))
  let g : ℕ → ℕ+ → ℂ := fun k n ↦ ((r ^ k * (discreteIterate P₀ (k + 1) n).toReal : ℝ) : ℂ) *
    (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ)
  have hsum_enn : ∑' p : ℕ × ℕ+,
      ENNReal.ofReal (r ^ p.1) * discreteIterate P₀ (p.1 + 1) p.2 ≠ ⊤ := by
    rw [tsum_prod', show (fun k : ℕ ↦ ∑' n : ℕ+, ENNReal.ofReal (r ^ k) *
        discreteIterate P₀ (k + 1) n) = fun k : ℕ ↦ ENNReal.ofReal (r ^ k) from funext fun k ↦ by
      rw [ENNReal.tsum_mul_left, (discreteIterate P₀ (k + 1)).tsum_coe, mul_one],
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr_nn k)
        (summable_geometric_of_lt_one hr_nn hr_lt)]
    exact ENNReal.ofReal_ne_top
  have hsum_g : Summable (Function.uncurry g) := Summable.of_norm <|
    ((ENNReal.summable_toReal hsum_enn).congr fun p ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_nn p.1)]).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ by
        have hnn : 0 ≤ r ^ p.1 * (discreteIterate P₀ (p.1 + 1) p.2).toReal :=
          mul_nonneg (pow_nonneg hr_nn p.1) ENNReal.toReal_nonneg
        change ‖g p.1 p.2‖ ≤ _; dsimp only [g]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hnn,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), norm_pnatChar, mul_one]
        exact mul_le_of_le_one_right hnn (rpow_neg_le_one p.2 hσ)
  rw [mollifiedFT]; simp_rw [show ∀ n : ℕ+, ((contProcess P₀ t n).toReal : ℂ) *
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ) = (Real.exp (-t) : ℂ) * ∑' k : ℕ, g k n
    from fun n ↦ by
      rw [contProcess_apply_toReal P₀ ht n, Complex.ofReal_mul, Complex.ofReal_tsum, mul_assoc,
        mul_assoc, ← tsum_mul_right]
      congr 1; exact tsum_congr fun k ↦ by dsimp only [g, r]; ring]
  rw [tsum_mul_left, hsum_g.tsum_comm'
    (fun k ↦ (hsum_g.comp_injective (show Function.Injective fun n : ℕ+ ↦ (k, n) from
      fun _ _ h ↦ (Prod.mk.inj h).2)).congr fun _ ↦ rfl)
    (fun n ↦ (hsum_g.comp_injective (show Function.Injective fun k : ℕ ↦ (k, n) from
      fun _ _ h ↦ (Prod.mk.inj h).1)).congr fun _ ↦ rfl)]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [← mollifiedFT_discreteIterate P₀ (k + 1) hσ z, mollifiedFT, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by dsimp only [g, r]; rw [Complex.ofReal_mul, Complex.ofReal_pow]; ring

/-- Unconditional rational form of $\hat{P}_\sigma(z, t)$ valid for all $\sigma \ge 0$, $t \ge 0$,
and $z \in \mathbb{T}^\omega$ (including loci where $\hat{P}_\sigma(z, 0) = 0$). -/
theorem mollifiedFT_contProcess_rational (P₀ : PMF ℕ+) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (z : InfiniteTorus) :
    mollifiedFT (contProcess P₀ t) σ z = (Real.exp (-t) : ℂ) * mollifiedFT P₀ σ z /
      (1 - ((1 - Real.exp (-t) : ℝ) : ℂ) * mollifiedFT P₀ σ z) := by
  set w := mollifiedFT P₀ σ z; set r := 1 - Real.exp (-t)
  have hrw : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_sub_exp_neg_nn_sc ht)]
    exact (mul_le_of_le_one_right (one_sub_exp_neg_nn_sc ht)
      (norm_mollifiedFT_le_one P₀ hσ z)).trans_lt (sub_lt_self 1 (Real.exp_pos (-t)))
  rw [mollifiedFT_contProcess_series P₀ hσ ht z,
    show (fun k : ℕ ↦ (r : ℂ) ^ k * w ^ (k + 1)) = fun k : ℕ ↦ w * ((r : ℂ) * w) ^ k from
      funext fun k ↦ by rw [pow_succ', mul_pow]; ring,
    tsum_mul_left, tsum_geometric_of_norm_lt_one hrw, div_eq_mul_inv]; ring

/-- Closed-form solution: whenever $\hat{P}_\sigma(z, 0) \ne 0$,
$\hat{P}_\sigma(z, t) = \bigl(1 + (\hat{P}_\sigma(z, 0)^{-1} - 1) e^t\bigr)^{-1}$. -/
theorem mollifiedFT_contProcess_closed_form (P₀ : PMF ℕ+) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (z : InfiniteTorus) (hw : mollifiedFT P₀ σ z ≠ 0) :
    mollifiedFT (contProcess P₀ t) σ z =
      1 / (1 + ((mollifiedFT P₀ σ z)⁻¹ - 1) * Complex.exp (t : ℂ)) := by
  set w := mollifiedFT P₀ σ z; set r := 1 - Real.exp (-t)
  have hexp : ((Real.exp (-t) : ℝ) : ℂ) * Complex.exp (t : ℂ) = 1 := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hden : (1 - (r : ℂ) * w) =
      ((Real.exp (-t) : ℝ) : ℂ) * w * (1 + (w⁻¹ - 1) * Complex.exp (t : ℂ)) := by
    have h1 : ((Real.exp (-t) : ℝ) : ℂ) * w * ((w⁻¹ - 1) * Complex.exp (t : ℂ)) = 1 - w := by
      rw [show ((Real.exp (-t) : ℝ) : ℂ) * w * ((w⁻¹ - 1) * Complex.exp (t : ℂ)) =
        (((Real.exp (-t) : ℝ) : ℂ) * Complex.exp (t : ℂ)) * (w * w⁻¹ - w) by ring,
        hexp, mul_inv_cancel₀ hw, one_mul]
    rw [mul_add, mul_one, h1]; dsimp only [r]; push_cast; ring
  rw [mollifiedFT_contProcess_rational P₀ hσ ht z, hden, ← div_div]
  change ((Real.exp (-t) : ℝ) : ℂ) * w / (((Real.exp (-t) : ℝ) : ℂ) * w) / _ = _
  rw [div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-t)).ne') hw)]

/-- Scalar logistic ODE:
$\frac{d}{dt} \hat{P}_\sigma(z, t) = \hat{P}_\sigma(z, t)^2 - \hat{P}_\sigma(z, t)$ for $t > 0$. -/
theorem hasDerivAt_mollifiedFT_contProcess (P₀ : PMF ℕ+) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t)
    (z : InfiniteTorus) :
    HasDerivAt (fun s : ℝ ↦ mollifiedFT (contProcess P₀ s) σ z)
      (mollifiedFT (contProcess P₀ t) σ z ^ 2 - mollifiedFT (contProcess P₀ t) σ z) t := by
  set w := mollifiedFT P₀ σ z
  have hne : 1 - ((1 - Real.exp (-t) : ℝ) : ℂ) * w ≠ 0 := fun h ↦ by
    have hlt : ‖((1 - Real.exp (-t) : ℝ) : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_sub_exp_neg_nn_sc ht.le)]
      exact (mul_le_of_le_one_right (one_sub_exp_neg_nn_sc ht.le)
        (norm_mollifiedFT_le_one P₀ hσ z)).trans_lt (sub_lt_self 1 (Real.exp_pos (-t)))
    rw [← sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - ((1 - Real.exp (-s) : ℝ) : ℂ) * w)
      (-((Real.exp (-t) : ℝ) : ℂ) * w) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
    simpa [neg_mul] using (hasDerivAt_const t (1 : ℂ)).fun_sub (h1.ofReal_comp.mul_const w)
  have hrat := ((hexp.ofReal_comp.mul_const w).div hden hne).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact mollifiedFT_contProcess_rational P₀ hσ hs.le z
  convert hrat using 1
  rw [mollifiedFT_contProcess_rational P₀ hσ ht.le z]; push_cast; field_simp [hne]; ring

/-- Uniform positive lower bound on $|\hat{P}_{0,\sigma}(z)|$ for large $\sigma$ when $P_0(1) > 0$
(Sec. 2.3, line 329). -/
theorem exists_mollifiedFT_norm_ge {P₀ : PMF ℕ+} (h0 : 0 < (P₀ 1).toReal) :
    ∃ σ₀ > 0, ∃ ε > 0, ∀ σ ≥ σ₀, ∀ z : InfiniteTorus, ε ≤ ‖mollifiedFT P₀ σ z‖ := by
  set p₁ := (P₀ 1).toReal; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max 1 (2 / (p₁ * Real.log 2)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    p₁ / 2, half_pos h0, fun σ hσ z ↦ ?_⟩
  have hσ_nn : 0 ≤ σ := (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hσ)).le
  let f : ℕ+ → ℂ := fun n ↦ ((P₀ n).toReal : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (pnatChar n z : ℂ)
  have hsn : Summable fun n : ℕ+ ↦ ‖if n = 1 then (0 : ℂ) else f n‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      by_cases hn : n = 1
      · simp [hn]
      · simp only [hn, ↓reduceIte]; exact le_rfl) (summable_ft_norm P₀ hσ_nn z)
  have hsplit : mollifiedFT P₀ σ z = (p₁ : ℂ) + ∑' n : ℕ+, if n = 1 then (0 : ℂ) else f n := by
    have h1s : Summable fun n : ℕ+ ↦ if n = 1 then f n else 0 :=
      summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp [show n ≠ 1 from by simpa using hn]
    rw [← show (∑' n : ℕ+, if n = 1 then f n else 0) = (p₁ : ℂ) by
      rw [tsum_eq_single 1 fun n hn ↦ by simp [hn]]; simp [f, p₁],
      ← h1s.tsum_add hsn.of_norm, mollifiedFT]
    exact tsum_congr fun n ↦ by by_cases hn : n = 1 <;> simp [hn, f]
  have htail : ‖∑' n : ℕ+, if n = 1 then (0 : ℂ) else f n‖ ≤ (2 : ℝ) ^ (-σ) := by
    refine (norm_tsum_le_tsum_norm hsn).trans <| (hsn.tsum_le_tsum (fun n ↦ ?_)
      ((hasSum_pmf_toReal_sc P₀).summable.mul_right ((2 : ℝ) ^ (-σ)))).trans_eq <| by
        rw [tsum_mul_right, (hasSum_pmf_toReal_sc P₀).tsum_eq, one_mul]
    by_cases hn : n = 1
    · simp only [hn, ↓reduceIte, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg zero_le_two _)
    · simp only [hn, ↓reduceIte]; dsimp only [f]; rw [norm_ft_term]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have hne1 : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
        exact_mod_cast (show 2 ≤ (n : ℕ) by have := n.pos; omega)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos zero_lt_two hn2 (neg_nonpos.mpr hσ_nn)) ENNReal.toReal_nonneg
  have h2pow : (2 : ℝ) ^ (-σ) ≤ p₁ / 2 := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_neg, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (half_pos h0)]
    have hmul : 2 / p₁ ≤ Real.log 2 * σ := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hσ) hlog2.le
      rwa [show Real.log 2 * (2 / (p₁ * Real.log 2)) = 2 / p₁ by
        field_simp [h0.ne', hlog2.ne']] at this
    have hinv : (p₁ / 2)⁻¹ = 2 / p₁ := by field_simp [h0.ne']
    linarith [Real.add_one_le_exp (Real.log 2 * σ)]
  have hrev := norm_sub_norm_le (p₁ : ℂ) (-(∑' n : ℕ+, if n = 1 then (0 : ℂ) else f n))
  rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg h0.le] at hrev
  rw [hsplit]; linarith

/-- Strict unit-disk bound $|\hat{P}_{0,\sigma}(z)| < 1$ for all $\sigma > 0$ when $P_0(1) < 1$
(Sec. 2.3, line 333). -/
theorem norm_mollifiedFT_lt_one {P₀ : PMF ℕ+} (h1 : (P₀ 1).toReal < 1) {σ : ℝ} (hσ : 0 < σ)
    (z : InfiniteTorus) : ‖mollifiedFT P₀ σ z‖ < 1 := by
  obtain ⟨m, hm1, hm_pos⟩ : ∃ m : ℕ+, m ≠ 1 ∧ 0 < (P₀ m).toReal := by
    by_contra hall; push Not at hall
    linarith [show (P₀ 1).toReal = 1 by rw [← (hasSum_pmf_toReal_sc P₀).tsum_eq,
      tsum_eq_single 1 fun n hn ↦ le_antisymm (hall n hn) ENNReal.toReal_nonneg]]
  have hm_lt : (m : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow
      (by exact_mod_cast lt_of_le_of_ne m.pos (fun h ↦ hm1 (PNat.eq h.symm))) hσ)
  refine (norm_tsum_le_tsum_norm (summable_ft_norm P₀ hσ.le z)).trans_lt ?_
  rw [← (hasSum_pmf_toReal_sc P₀).tsum_eq]
  exact (summable_ft_norm P₀ hσ.le z).tsum_lt_tsum (i := m) (fun n ↦ by
    rw [norm_ft_term]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg (rpow_neg_le_one n hσ.le))
    (by rw [norm_ft_term]; exact mul_lt_of_lt_one_right hm_pos hm_lt)
    (hasSum_pmf_toReal_sc P₀).summable

private theorem dirichletConv_primeFactors_subset {P Q : PMF ℕ+} {T : Finset ℕ}
    (hP : ∀ n : ℕ+, P n ≠ 0 → (n : ℕ).primeFactors ⊆ T)
    (hQ : ∀ n : ℕ+, Q n ≠ 0 → (n : ℕ).primeFactors ⊆ T) :
    ∀ n : ℕ+, dirichletConv P Q n ≠ 0 → (n : ℕ).primeFactors ⊆ T := fun n hne ↦ by
  rw [dirichletConv_apply] at hne
  obtain ⟨d, hd_mem, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hdvd := Nat.dvd_of_mem_divisors hd_mem; have hdp := Nat.pos_of_mem_divisors hd_mem
  have hqp : 0 < (n : ℕ) / d := Nat.div_pos (Nat.le_of_dvd n.pos hdvd) hdp
  have hP' := hP d.toPNat' (left_ne_zero_of_mul hd_ne); rw [PNat.toPNat'_coe hdp] at hP'
  have hQ' := hQ ((n : ℕ) / d).toPNat' (right_ne_zero_of_mul hd_ne)
  rw [PNat.toPNat'_coe hqp] at hQ'
  rw [← Nat.mul_div_cancel' hdvd, Nat.primeFactors_mul hdp.ne' hqp.ne']
  exact Finset.union_subset hP' hQ'

/-- **Finite-prime-support preservation** (Sec. 2.3, line 339): if $P_0$ is supported on integers
whose prime factors lie in a finite set $S$, then so is `contProcess P₀ t` for every $t \ge 0$. -/
theorem contProcess_primeFactors_subset {P₀ : PMF ℕ+} {S : Finset Nat.Primes}
    (hS : ∀ n : ℕ+, P₀ n ≠ 0 → (n : ℕ).primeFactors ⊆ S.image Subtype.val)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ n : ℕ+, contProcess P₀ t n ≠ 0 → (n : ℕ).primeFactors ⊆ S.image Subtype.val := by
  have hiter : ∀ k : ℕ, ∀ n : ℕ+, discreteIterate P₀ k n ≠ 0 →
      (n : ℕ).primeFactors ⊆ S.image Subtype.val := fun k ↦ by
    induction k with
    | zero => intro n hn; rw [discreteIterate_zero, PMF.pure_apply] at hn
              have : n = 1 := by by_contra h; exact hn (by simp [h])
              subst this; simp
    | succ k ih => exact dirichletConv_primeFactors_subset hS ih
  intro n hne; rw [contProcess_of_nonneg P₀ ht, PMF.bind_apply] at hne
  by_contra hnot; apply hne; rw [tsum_eq_zero_iff]; intro k
  exact mul_eq_zero_of_right _ (by by_contra hk; exact hnot (hiter (k + 1) n hk))

/-- Fourier corollary of finite-prime-support preservation (Sec. 2.3, line 339): if $P_0$ is
supported on primes in $S$, then $\hat{P}_\sigma(z, t)$ depends only on $(z_p)_{p \in S}$. -/
theorem mollifiedFT_contProcess_eq_of_eq_on_primes {P₀ : PMF ℕ+} {S : Finset Nat.Primes}
    (hS : ∀ n : ℕ+, P₀ n ≠ 0 → (n : ℕ).primeFactors ⊆ S.image Subtype.val)
    {t : ℝ} (ht : 0 ≤ t) (σ : ℝ) {z₁ z₂ : InfiniteTorus} (hz : ∀ p ∈ S, z₁ p = z₂ p) :
    mollifiedFT (contProcess P₀ t) σ z₁ = mollifiedFT (contProcess P₀ t) σ z₂ := by
  refine tsum_congr fun n ↦ ?_
  by_cases hn : contProcess P₀ t n = 0
  · simp [hn]
  · congr 1
    rw [pnatChar_apply, pnatChar_apply, Finsupp.prod, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨q, hqS, hqp⟩ := Finset.mem_image.mp (contProcess_primeFactors_subset hS ht n hn hp)
    have hprime : p.Prime := hqp ▸ q.prop; simp only [hprime, ↓reduceDIte]
    rw [show (⟨p, hprime⟩ : Nat.Primes) = q from Subtype.ext hqp.symm, hz q hqS]

private theorem discreteIterate_pure (m : ℕ+) (k : ℕ) :
    discreteIterate (PMF.pure m) k = PMF.pure (m ^ k) := by
  induction k with
  | zero => simp [discreteIterate_zero]
  | succ k ih =>
    rw [discreteIterate_succ, ih, dirichletConv_pure_left, PMF.map, PMF.pure_bind,
      Function.comp_apply, pow_succ']
private theorem prime_pow_succ_injective (q : Nat.Primes) :
    Function.Injective (fun k : ℕ ↦ (q : ℕ+) ^ (k + 1)) := fun i j hij ↦
  Nat.succ.inj <| Nat.pow_right_injective q.prop.one_lt <| by
    simpa [PNat.pow_coe, show ((q : ℕ+) : ℕ) = (q : ℕ) from rfl] using congrArg PNat.val hij

/-- **Single-prime example** (`\label{P_t_example}`, Sec. 2.3): for $P_0 = \delta_q$ ($q$ prime),
$p_{q^{k+1}}(t) = e^{-t} (1 - e^{-t})^k$ for all $t \ge 0$ and $k \in \mathbb{N}$. -/
theorem contProcess_pure_prime_pow (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (contProcess (PMF.pure (q : ℕ+)) t ((q : ℕ+) ^ (k + 1))).toReal =
      Real.exp (-t) * (1 - Real.exp (-t)) ^ k := by
  rw [contProcess_apply_toReal (PMF.pure (q : ℕ+)) ht ((q : ℕ+) ^ (k + 1))]
  simp_rw [discreteIterate_pure]
  rw [tsum_eq_single k fun j hj ↦ by
    simp [PMF.pure_apply, show (q : ℕ+) ^ (k + 1) ≠ (q : ℕ+) ^ (j + 1) from
      fun h ↦ hj (prime_pow_succ_injective q h).symm]]; simp

/-- Outside powers $q^{k+1}$ ($k \in \mathbb{N}$), `contProcess (PMF.pure q) t` vanishes. -/
theorem contProcess_pure_prime_eq_zero (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) {n : ℕ+}
    (hn : ∀ k : ℕ, n ≠ (q : ℕ+) ^ (k + 1)) :
    contProcess (PMF.pure (q : ℕ+)) t n = 0 := by
  rw [contProcess_of_nonneg _ ht, PMF.bind_apply, tsum_eq_zero_iff]
  intro k; simp [discreteIterate_pure, PMF.pure_apply, hn k]

/-- Explicit mollified Fourier series for the single-prime example (Sec. 2.3, line 352). -/
theorem mollifiedFT_contProcess_pure_prime (q : Nat.Primes) {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (z : InfiniteTorus) :
    mollifiedFT (contProcess (PMF.pure (q : ℕ+)) t) σ z =
      (Real.exp (-t) : ℂ) * ∑' k : ℕ,
        ((1 - Real.exp (-t) : ℝ) : ℂ) ^ k *
          (((q : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * σ) : ℝ) : ℂ) * (z q : ℂ) ^ (k + 1) := by
  rw [mollifiedFT_contProcess_series _ hσ ht z]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hchi : (pnatChar (q : ℕ+) z : ℂ) = (z q : ℂ) := by
    rw [pnatChar_apply, show ((q : ℕ+) : ℕ) = (q : ℕ) from rfl, q.prop.factorization,
      Finsupp.prod_single_index (by simp)]; simp only [q.prop, ↓reduceDIte, pow_one]; rfl
  have hpow : ((((q : ℕ+) : ℕ) : ℝ) ^ (-σ)) ^ (k + 1) = (q : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * σ) := by
    rw [show (((q : ℕ+) : ℕ) : ℝ) = (q : ℝ) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  rw [mollifiedFT_pure, hchi, mul_pow,
    ← Complex.ofReal_pow ((((q : ℕ+) : ℕ) : ℝ) ^ (-σ)), hpow]; ring

private theorem support_pure_prime_subset (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) {f : ℕ+ → ℝ}
    (hf : ∀ n : ℕ+, contProcess (PMF.pure (q : ℕ+)) t n = 0 → f n = 0) :
    Function.support f ⊆ Set.range (fun k : ℕ ↦ (q : ℕ+) ^ (k + 1)) := fun n hn ↦ by
  by_contra hnot
  exact hn (hf n (contProcess_pure_prime_eq_zero q ht fun k hk ↦ hnot ⟨k, hk.symm⟩))

/-- Exact Shannon entropy of the single-prime example (Sec. 2.3, line 360–362):
$E(P(t)) = t - (e^t - 1) \log(1 - e^{-t})$ for $t > 0$. -/
theorem shannonEntropyReal_contProcess_pure_prime (q : Nat.Primes) {t : ℝ} (ht : 0 < t) :
    shannonEntropyReal (contProcess (PMF.pure (q : ℕ+)) t) =
      t - (Real.exp t - 1) * Real.log (1 - Real.exp (-t)) := by
  rw [shannonEntropy_eq_tsum_negMulLog (pmfShannonEntropy_contProcess_ne_top (by simp) ht.le),
    ← (prime_pow_succ_injective q).tsum_eq
      (support_pure_prime_subset q ht.le fun n h0 ↦ by simp [h0, Real.negMulLog])]
  set r := 1 - Real.exp (-t)
  have hr_pos : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hr_lt : r < 1 := sub_lt_self 1 (Real.exp_pos (-t))
  have hgeom := hasSum_geometric_of_lt_one hr_pos.le hr_lt
  have hcoe := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_of_nonneg hr_pos.le]; exact hr_lt)
  simp_rw [show ∀ k : ℕ, Real.negMulLog (contProcess (PMF.pure (q : ℕ+)) t
      ((q : ℕ+) ^ (k + 1))).toReal =
      t * (Real.exp (-t) * r ^ k) + (-Real.log r) * (Real.exp (-t) * ((k : ℝ) * r ^ k)) from
    fun k ↦ by
      rw [Real.negMulLog, contProcess_pure_prime_pow q ht.le k,
        Real.log_mul (Real.exp_pos (-t)).ne' (pow_pos hr_pos k).ne', Real.log_exp, Real.log_pow]
      ring]
  rw [((hgeom.summable.mul_left _).mul_left _).tsum_add ((hcoe.summable.mul_left _).mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, hgeom.tsum_eq, hcoe.tsum_eq,
    show 1 - r = Real.exp (-t) from sub_sub_cancel 1 (Real.exp (-t)),
    show r = 1 - Real.exp (-t) from rfl, Real.exp_neg]
  field_simp [(Real.exp_pos t).ne']; ring

/-- Large-time entropy asymptotic $E(P(t)) - (t + 1) \to 0$ as $t \to \infty$ (Sec. 2.3,
line 363). -/
theorem tendsto_shannonEntropyReal_contProcess_pure_prime_sub (q : Nat.Primes) :
    Tendsto (fun t : ℝ ↦ shannonEntropyReal (contProcess (PMF.pure (q : ℕ+)) t) - (t + 1))
      atTop (𝓝 0) := by
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log (1 - u)) (𝓝[≠] 0) (𝓝 (-1)) :=
    (show HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1) 0 by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))).log
        (by norm_num : (1 : ℝ) - 0 ≠ 0)).tendsto_slope.congr fun u ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  have hu : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_neg_atTop_nhds_zero
      (Eventually.of_forall fun t ↦ (Real.exp_pos (-t)).ne')
  refine (show Tendsto (fun t : ℝ ↦
      -(1 - Real.exp (-t)) * ((Real.exp (-t))⁻¹ * Real.log (1 - Real.exp (-t))) - 1)
      atTop (𝓝 0) by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      Real.tendsto_exp_neg_atTop_nhds_zero).neg.mul (hslope.comp hu)).sub_const (1 : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [shannonEntropyReal_contProcess_pure_prime q ht, Real.exp_neg]
  field_simp [(Real.exp_pos t).ne']; ring

/-- Exponential growth of the mean particle number in the single-prime example (Sec. 2.3, line 366;
Sec. 3.2, line 427): $\sum_{k=0}^\infty (k + 1) p_{q^{k+1}}(t) = e^t$. -/
theorem tsum_particleNumber_contProcess_pure_prime (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (contProcess (PMF.pure (q : ℕ+)) t ((q : ℕ+) ^ (k + 1))).toReal =
      Real.exp t := by
  set r := 1 - Real.exp (-t)
  have hr_nn : 0 ≤ r := one_sub_exp_neg_nn_sc ht
  have hr_lt : r < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hgeom := hasSum_geometric_of_lt_one hr_nn hr_lt
  have hcoe := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr_nn])
  simp_rw [show ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) *
      (contProcess (PMF.pure (q : ℕ+)) t ((q : ℕ+) ^ (k + 1))).toReal =
      Real.exp (-t) * ((k : ℝ) * r ^ k) + Real.exp (-t) * r ^ k from fun k ↦ by
    rw [contProcess_pure_prime_pow q ht k]; push_cast; ring]
  rw [(hcoe.summable.mul_left _).tsum_add (hgeom.summable.mul_left _), tsum_mul_left,
    tsum_mul_left, hcoe.tsum_eq, hgeom.tsum_eq,
    show 1 - r = Real.exp (-t) from sub_sub_cancel 1 (Real.exp (-t)),
    show r = 1 - Real.exp (-t) from rfl, Real.exp_neg]
  field_simp [(Real.exp_pos t).ne']; ring

end MollifiedFourierTransform

section SemiclassicalDensityOperator

/-- Semi-classical diagonal mixed state (`\label{rho_P}`, Sec. 3.2):
$\rho_P = \sum_{n \ge 1} P(n) |n\rangle\langle n|$ as a bounded linear operator on `FockSpace`. -/
noncomputable def semiclassicalDensityOp (P : PMF ℕ+) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ ((P n).toReal : ℂ) * ψ n, by
        change Memℓp (fun n : ℕ+ ↦ ((P n).toReal : ℂ) * ψ n) 2
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        rw [memℓp_gen_iff hp]
        refine .of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun n ↦
          Real.rpow_le_rpow (norm_nonneg _) (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one n))) hp.le)
          ((lp.memℓp ψ).summable hp)⟩
      map_add' := fun ψ φ ↦ by
        ext n; exact mul_add ((P n).toReal : ℂ) (ψ n) (φ n)
      map_smul' := fun c ψ ↦ by
        ext n
        change ((P n).toReal : ℂ) * (c * ψ n) = c * (((P n).toReal : ℂ) * ψ n)
        exact mul_left_comm ((P n).toReal : ℂ) c (ψ n) }
    1 (fun ψ ↦ by
      rw [one_mul]; exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ by
        change ‖((P n).toReal : ℂ) * ψ n‖ ≤ ‖ψ n‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one n)))

@[simp] theorem semiclassicalDensityOp_apply (P : PMF ℕ+) (ψ : FockSpace) (n : ℕ+) :
    semiclassicalDensityOp P ψ n = ((P n).toReal : ℂ) * ψ n := rfl

/-- Action of $\rho_P$ on a Fock basis ket: $\rho_P |n\rangle = P(n) |n\rangle$. -/
theorem semiclassicalDensityOp_ket (P : PMF ℕ+) (n : ℕ+) :
    semiclassicalDensityOp P (ket n) = ((P n).toReal : ℂ) • ket n := by
  ext m; simp only [semiclassicalDensityOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]; split_ifs with h <;> simp [h]

/-- Matrix elements of $\rho_P$ in the Fock basis are diagonal. -/
theorem inner_ket_semiclassicalDensityOp_ket (P : PMF ℕ+) (m n : ℕ+) :
    ⟪ket m, semiclassicalDensityOp P (ket n)⟫_ℂ = if m = n then ((P n).toReal : ℂ) else 0 := by
  rw [semiclassicalDensityOp_ket, inner_smul_right, inner_ket]; split_ifs <;> simp

/-- For any $\psi \in \mathbb{H}^\odot$,
$\langle n | \rho_P | \psi \rangle = P(n) \langle n | \psi \rangle$. -/
theorem inner_ket_semiclassicalDensityOp_apply (P : PMF ℕ+) (n : ℕ+) (ψ : FockSpace) :
    ⟪ket n, semiclassicalDensityOp P ψ⟫_ℂ = ((P n).toReal : ℂ) * ⟪ket n, ψ⟫_ℂ := by
  simp [inner_ket_left]

/-- $\rho_P$ is Hermitian (self-adjoint). -/
theorem semiclassicalDensityOp_isSelfAdjoint (P : PMF ℕ+) :
    (semiclassicalDensityOp P).adjoint = semiclassicalDensityOp P := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n ↦ by
    simp only [semiclassicalDensityOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

/-- $\rho_P$ is positive semi-definite:
$\mathrm{Re} \langle \psi | \rho_P | \psi \rangle \ge 0$. -/
theorem semiclassicalDensityOp_pos (P : PMF ℕ+) (ψ : FockSpace) :
    0 ≤ (⟪ψ, semiclassicalDensityOp P ψ⟫_ℂ).re := by
  have hsum := Complex.reCLM.hasSum (lp.hasSum_inner ψ (semiclassicalDensityOp P ψ))
  change HasSum (fun n : ℕ+ ↦ (⟪ψ n, semiclassicalDensityOp P ψ n⟫_ℂ).re)
    (⟪ψ, semiclassicalDensityOp P ψ⟫_ℂ).re at hsum
  rw [← hsum.tsum_eq]; refine tsum_nonneg fun n ↦ ?_
  rw [show (⟪ψ n, semiclassicalDensityOp P ψ n⟫_ℂ).re = (P n).toReal * Complex.normSq (ψ n) by
    simp only [semiclassicalDensityOp_apply, RCLike.inner_apply]
    rw [show ((P n).toReal : ℂ) * ψ n * conj (ψ n) =
      ((P n).toReal : ℂ) * (ψ n * conj (ψ n)) by ring, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]]
  exact mul_nonneg ENNReal.toReal_nonneg (Complex.normSq_nonneg _)

/-- $\rho_P$ has unit trace: $\sum_{n \ge 1} \langle n | \rho_P | n \rangle = 1$. -/
theorem semiclassicalDensityOp_trace_one (P : PMF ℕ+) :
    ∑' n : ℕ+, ⟪ket n, semiclassicalDensityOp P (ket n)⟫_ℂ = 1 := by
  simp only [inner_ket_semiclassicalDensityOp_ket, ↓reduceIte]
  rw [← Complex.ofReal_tsum, (hasSum_pmf_toReal_sc P).tsum_eq, Complex.ofReal_one]

/-- Stationarity of $\rho_{P(t)}$ (Sec. 3.2, line 411): $\rho_{P(t)}$ is constant for all
$t \ge 0$ if and only if $P_0 = \delta_1$ (the vacuum state). -/
theorem semiclassicalDensityOp_contProcess_stationary_iff (P₀ : PMF ℕ+) :
    (∀ t ≥ 0, semiclassicalDensityOp (contProcess P₀ t) = semiclassicalDensityOp P₀) ↔
      P₀ = PMF.pure 1 := by
  constructor
  · intro hstat
    have hp_eq : ∀ t ≥ 0, ∀ n : ℕ+, (contProcess P₀ t n).toReal = (P₀ n).toReal := fun t ht n ↦ by
      have h := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ ⟪ket n, T (ket n)⟫_ℂ) (hstat t ht)
      simp only [inner_ket_semiclassicalDensityOp_ket, ↓reduceIte] at h
      exact Complex.ofReal_injective h
    have hP1 : contProcess P₀ 1 = P₀ := PMF.ext fun n ↦ (ENNReal.toReal_eq_toReal_iff'
      ((contProcess P₀ 1).apply_ne_top n) (P₀.apply_ne_top n)).mp (hp_eq 1 zero_le_one n)
    refine (dirichletConv_self_eq_iff P₀).mp <| PMF.ext fun n ↦ ?_
    have hconst : HasDerivAt (fun s : ℝ ↦ (contProcess P₀ s n).toReal) 0 1 :=
      (hasDerivAt_const (1 : ℝ) (P₀ n).toReal).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs; exact hp_eq s hs.le n
    have h0 := (hasDerivAt_contProcess P₀ zero_lt_one n).unique hconst; rw [hP1] at h0
    exact (ENNReal.toReal_eq_toReal_iff' ((dirichletConv P₀ P₀).apply_ne_top n)
      (P₀.apply_ne_top n)).mp (sub_eq_zero.mp h0)
  · rintro rfl t _; rw [contProcess_one_eq_one (by simp)]

/-- **Sec. 3.2, Conclusion 1**: finite-prime-support preservation of $\rho_{P(t)}$. -/
theorem semiclassicalDensityOp_finite_prime_support {P₀ : PMF ℕ+} {S : Finset Nat.Primes}
    (hS : ∀ n : ℕ+, P₀ n ≠ 0 → (n : ℕ).primeFactors ⊆ S.image Subtype.val)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ+) (hn : ¬ ((n : ℕ).primeFactors ⊆ S.image Subtype.val)) :
    semiclassicalDensityOp (contProcess P₀ t) (ket n) = 0 := by
  have h0 : contProcess P₀ t n = 0 := by
    by_contra hne; exact hn (contProcess_primeFactors_subset hS ht n hne)
  rw [semiclassicalDensityOp_ket, h0]; simp

/-- Total probability mass of $P$ residing in the $\le K$-particle subspaces
$\bigoplus_{k=0}^K \mathbb{H}_{\mathrm{SP}}^{\odot k}$. -/
noncomputable def massLeParticles (P : PMF ℕ+) (K : ℕ) : ℝ :=
  ∑' n : ℕ+, if omegaTotal n ≤ K then (P n).toReal else 0

private noncomputable def massLeParticlesENN (P : PMF ℕ+) (K : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ+, if omegaTotal n ≤ K then P n else 0
private theorem massLeParticlesENN_le_one (P : PMF ℕ+) (K : ℕ) : massLeParticlesENN P K ≤ 1 :=
  P.tsum_coe ▸ tsum_le_tsum fun n ↦ by split_ifs <;> simp
private theorem massLeParticlesENN_toReal (P : PMF ℕ+) (K : ℕ) :
    (massLeParticlesENN P K).toReal = massLeParticles P K := by
  rw [massLeParticlesENN, ENNReal.tsum_toReal_eq fun n ↦ by
    split_ifs; exacts [P.apply_ne_top n, ENNReal.zero_ne_top]]
  exact tsum_congr fun n ↦ by split_ifs <;> simp
private theorem massLeParticles_nonneg (P : PMF ℕ+) (K : ℕ) : 0 ≤ massLeParticles P K :=
  tsum_nonneg fun n ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
private theorem massLeParticles_le_one (P : PMF ℕ+) (K : ℕ) : massLeParticles P K ≤ 1 :=
  massLeParticlesENN_toReal P K ▸ ENNReal.toReal_mono ENNReal.one_ne_top
    (massLeParticlesENN_le_one P K)
private theorem massLeParticles_zero (P : PMF ℕ+) : massLeParticles P 0 = (P 1).toReal := by
  rw [massLeParticles, tsum_eq_single 1 fun n hn ↦ ite_eq_right_iff.mpr fun h ↦
    absurd ((omegaTotal_eq_zero_iff n).mp (Nat.eq_zero_of_le_zero h)) hn]; simp

private theorem massLeParticles_dirichletConv_succ_le (P₀ Q : PMF ℕ+) (K : ℕ) :
    massLeParticles (dirichletConv P₀ Q) (K + 1) ≤
      (P₀ 1).toReal * massLeParticles Q (K + 1) +
        (1 - (P₀ 1).toReal) * massLeParticles Q K := by
  let rest : ℝ≥0∞ := ∑' a : ℕ+, if a ≠ 1 then P₀ a else 0
  have hrest_add : P₀ 1 + rest = 1 := by
    rw [← P₀.tsum_coe, show P₀ 1 = ∑' a : ℕ+, if a = 1 then P₀ a else 0 from by
      rw [tsum_eq_single 1 fun a ha ↦ by simp [ha]]; simp, ← tsum_add]
    exact tsum_congr fun a ↦ by by_cases ha : a = 1 <;> simp [ha]
  have hrest_ne : rest ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hrest_add ▸ le_add_self)
  have henn : massLeParticlesENN (dirichletConv P₀ Q) (K + 1) ≤
      P₀ 1 * massLeParticlesENN Q (K + 1) + rest * massLeParticlesENN Q K := by
    rw [massLeParticlesENN]; simp_rw [dirichletConv_apply_eq_tsum, show ∀ n : ℕ+,
        (if omegaTotal n ≤ K + 1 then
          ∑' z : ℕ+ × ℕ+, if z.1 * z.2 = n then P₀ z.1 * Q z.2 else 0 else 0) =
        ∑' z : ℕ+ × ℕ+, if z.1 * z.2 = n then
          (if omegaTotal (z.1 * z.2) ≤ K + 1 then P₀ z.1 * Q z.2 else 0) else 0 from fun n ↦ by
      by_cases hn : omegaTotal n ≤ K + 1
      · simp only [hn, ↓reduceIte]
        exact tsum_congr fun z ↦ by by_cases hz : z.1 * z.2 = n <;> simp [hz, hn]
      · simp only [hn, ↓reduceIte]; symm; rw [tsum_eq_zero_iff]
        exact fun z ↦ by by_cases hz : z.1 * z.2 = n <;> simp [hz, hn]]
    rw [tsum_comm, show (∑' z : ℕ+ × ℕ+, ∑' n : ℕ+, if z.1 * z.2 = n then
        if omegaTotal (z.1 * z.2) ≤ K + 1 then P₀ z.1 * Q z.2 else 0 else 0) =
      ∑' z : ℕ+ × ℕ+, if omegaTotal (z.1 * z.2) ≤ K + 1 then P₀ z.1 * Q z.2 else 0 from
        tsum_congr fun z ↦ by rw [tsum_eq_single (z.1 * z.2) fun n hn ↦ by simp [hn.symm]]; simp]
    refine (tsum_le_tsum (g := fun z : ℕ+ × ℕ+ ↦
      (if z.1 = 1 then P₀ 1 * (if omegaTotal z.2 ≤ K + 1 then Q z.2 else 0) else 0) +
      (if z.1 ≠ 1 then P₀ z.1 * (if omegaTotal z.2 ≤ K then Q z.2 else 0) else 0))
      fun ⟨a, b⟩ ↦ ?_).trans_eq ?_
    · dsimp only; by_cases h1 : a = 1
      · subst h1; simp
      · have hpos : 1 ≤ omegaTotal a :=
          Nat.pos_of_ne_zero (fun h ↦ h1 ((omegaTotal_eq_zero_iff a).mp h))
        simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true, zero_add, omegaTotal_mul]
        split_ifs with hle1 hle2 <;> first | exact le_rfl | omega | simp
    · rw [tsum_add, tsum_prod', tsum_prod']; congr 1
      · rw [tsum_eq_single 1 fun a ha ↦ by simp [ha]]
        simp only [↓reduceIte, ENNReal.tsum_mul_left, massLeParticlesENN]
      · refine (tsum_congr fun a ↦ ?_).trans (by rw [ENNReal.tsum_mul_right])
        by_cases ha : a = 1
        · simp [ha]
        · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, ENNReal.tsum_mul_left,
            massLeParticlesENN]
  have h1ne := ENNReal.mul_ne_top (P₀.apply_ne_top 1)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (massLeParticlesENN_le_one Q (K + 1)))
  have h2ne := ENNReal.mul_ne_top hrest_ne
    (ne_top_of_le_ne_top ENNReal.one_ne_top (massLeParticlesENN_le_one Q K))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1ne, h2ne⟩) henn
  have htr : rest.toReal = 1 - (P₀ 1).toReal := by
    have h := congrArg ENNReal.toReal hrest_add
    rw [ENNReal.toReal_add (P₀.apply_ne_top 1) hrest_ne, ENNReal.toReal_one] at h; linarith
  rwa [massLeParticlesENN_toReal, ENNReal.toReal_add h1ne h2ne, ENNReal.toReal_mul,
    ENNReal.toReal_mul, massLeParticlesENN_toReal, massLeParticlesENN_toReal, htr] at hreal

/-- **Sec. 3.2, Conclusion 2 (quantitative exponential decay)**: whenever $P_0(1) < 1$, the total
probability mass in $\bigoplus_{k=0}^K \mathbb{H}_{\mathrm{SP}}^{\odot k}$ decays at least as
fast as $\frac{K + 1}{1 - P_0(1)} e^{-t}$. -/
theorem massLeParticles_contProcess_le {P₀ : PMF ℕ+} (h1 : (P₀ 1).toReal < 1) (K : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    massLeParticles (contProcess P₀ t) K ≤ ((K + 1 : ℝ) / (1 - (P₀ 1).toReal)) * Real.exp (-t) := by
  set p := (P₀ 1).toReal; set r := 1 - Real.exp (-t)
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg; have hp_sub : 0 < 1 - p := sub_pos.mpr h1
  have hr_nn : 0 ≤ r := one_sub_exp_neg_nn_sc ht
  have hr_lt : r < 1 := sub_lt_self 1 (Real.exp_pos _)
  have h1rp : 0 < 1 - r * p := by nlinarith
  have hsum_m : ∀ M : ℕ,
      Summable fun k : ℕ ↦ r ^ k * massLeParticles (discreteIterate P₀ (k + 1)) M := fun M ↦
    .of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hr_nn k) (massLeParticles_nonneg _ M))
      (fun k ↦ mul_le_of_le_one_right (pow_nonneg hr_nn k) (massLeParticles_le_one _ M))
      (summable_geometric_of_lt_one hr_nn hr_lt)
  have hG_le : ∀ M : ℕ, (∑' k : ℕ, r ^ k * massLeParticles (discreteIterate P₀ (k + 1)) M) ≤
      ((M + 1 : ℝ) / (1 - p)) := fun M ↦ by
    induction M with
    | zero =>
      have hiter1 : ∀ k : ℕ, massLeParticles (discreteIterate P₀ (k + 1)) 0 = p ^ (k + 1) := by
        intro k; rw [massLeParticles_zero]; induction k with
        | zero => simp [p]
        | succ k ih => rw [discreteIterate_succ, dirichletConv_apply_one, ENNReal.toReal_mul, ih,
            show (P₀ 1).toReal = p from rfl]; ring
      simp_rw [hiter1, show ∀ k : ℕ, r ^ k * p ^ (k + 1) = p * (r * p) ^ k from fun k ↦ by
        rw [pow_succ', mul_pow]; ring]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hr_nn hp_nn) (by linarith),
        Nat.cast_zero, zero_add, div_eq_mul_inv, one_mul]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr h1rp.le) h1.le).trans
        (inv_anti₀ hp_sub (by nlinarith))
    | succ M ih =>
      set G₁ := ∑' k : ℕ, r ^ k * massLeParticles (discreteIterate P₀ (k + 1)) (M + 1)
      set G₀ := ∑' k : ℕ, r ^ k * massLeParticles (discreteIterate P₀ (k + 1)) M
      have hsplit : G₁ = massLeParticles P₀ (M + 1) +
          ∑' k : ℕ, r ^ (k + 1) * massLeParticles (discreteIterate P₀ (k + 2)) (M + 1) := by
        simpa [G₁, discreteIterate_one] using (hsum_m (M + 1)).tsum_eq_zero_add
      have hrec : (∑' k : ℕ, r ^ (k + 1) * massLeParticles (discreteIterate P₀ (k + 2)) (M + 1)) ≤
          r * p * G₁ + r * (1 - p) * G₀ := by
        have hstep := ((hsum_m (M + 1)).comp_injective Nat.succ_injective).tsum_le_tsum (fun k ↦ by
            dsimp only [Function.comp_apply, Nat.succ_eq_add_one]
            rw [pow_succ', mul_assoc, discreteIterate_succ]
            have := mul_le_mul_of_nonneg_left
              (massLeParticles_dirichletConv_succ_le P₀ (discreteIterate P₀ (k + 1)) M)
              (mul_nonneg hr_nn (pow_nonneg hr_nn k)); linarith)
          (((hsum_m (M + 1)).mul_left (r * p)).add ((hsum_m M).mul_left (r * (1 - p))))
        rw [((hsum_m (M + 1)).mul_left _).tsum_add ((hsum_m M).mul_left _),
          tsum_mul_left, tsum_mul_left] at hstep
        simpa only [Function.comp_apply, Nat.succ_eq_add_one, G₁, G₀] using hstep
      have hbound : (1 - r * p) * G₁ ≤ ((M + 1 : ℕ) + 1 : ℝ) := by
        have h0 := massLeParticles_le_one P₀ (M + 1)
        have hG0_nn : 0 ≤ G₀ := tsum_nonneg fun k ↦
          mul_nonneg (pow_nonneg hr_nn k) (massLeParticles_nonneg _ M)
        have h1' : (1 - p) * G₀ ≤ (M + 1 : ℝ) := by
          have := mul_le_mul_of_nonneg_left ih hp_sub.le; rwa [mul_div_cancel₀ _ hp_sub.ne'] at this
        push_cast; nlinarith
      exact ((le_div_iff₀ h1rp).mpr (by linarith)).trans <|
        div_le_div_of_nonneg_left (by positivity) hp_sub (by nlinarith)
  rw [show massLeParticles (contProcess P₀ t) K =
      (∑' k : ℕ, r ^ k * massLeParticles (discreteIterate P₀ (k + 1)) K) * Real.exp (-t) by
    rw [← massLeParticlesENN_toReal, massLeParticlesENN, contProcess_of_nonneg P₀ ht]
    simp_rw [PMF.bind_apply, show ∀ n : ℕ+, (if omegaTotal n ≤ K then
          ∑' k : ℕ, geomPMF t ht k * discreteIterate P₀ (k + 1) n else 0) =
        ∑' k : ℕ, geomPMF t ht k *
          (if omegaTotal n ≤ K then discreteIterate P₀ (k + 1) n else 0) from
      fun n ↦ by split_ifs <;> simp]
    rw [tsum_comm, show (∑' k : ℕ, ∑' n : ℕ+, geomPMF t ht k *
        if omegaTotal n ≤ K then discreteIterate P₀ (k + 1) n else 0) =
      ∑' k : ℕ, geomPMF t ht k * massLeParticlesENN (discreteIterate P₀ (k + 1)) K from
        tsum_congr fun k ↦ by rw [ENNReal.tsum_mul_left, massLeParticlesENN],
      ENNReal.tsum_toReal_eq fun k ↦ ENNReal.mul_ne_top ((geomPMF t ht).apply_ne_top k)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (massLeParticlesENN_le_one _ K)),
      mul_comm, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      rw [ENNReal.toReal_mul, geomPMF_apply_toReal ht k, massLeParticlesENN_toReal, mul_assoc]]
  exact mul_le_mul_of_nonneg_right (hG_le K) (Real.exp_pos (-t)).le

/-- **Sec. 3.2, Conclusion 2**: whenever $P_0(1) < 1$, the probability mass in any fixed
$\le K$-particle subspace tends to $0$ as $t \to \infty$. -/
theorem massLeParticles_tendsto_zero {P₀ : PMF ℕ+} (h1 : (P₀ 1).toReal < 1) (K : ℕ) :
    Tendsto (fun t : ℝ ↦ massLeParticles (contProcess P₀ t) K) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun t ↦ massLeParticles_nonneg _ K)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact massLeParticles_contProcess_le h1 K ht)
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
          ((K + 1 : ℝ) / (1 - (P₀ 1).toReal)))

/-- **Sec. 3.2, Conclusion 3**: for any generic strictly positive finite-entropy initial
distribution $P_0$, the entropy of $\rho_{P(t)}$ is strictly increasing on $[0, \infty)$. -/
theorem semiclassical_entropy_strictMono {P₀ : PMF ℕ+}
    (hpos : ∀ n : ℕ+, 0 < (P₀ n).toReal) (hfin : pmfShannonEntropy P₀ ≠ ⊤) :
    StrictMonoOn (fun t : ℝ ↦ shannonEntropyReal (contProcess P₀ t)) (Set.Ici 0) :=
  (theorem_entropy_strictly_increasing hpos hfin).2.2

/-- **Sec. 3.2, Conclusion 4**: for any bounded observable $A$ supported on
$\bigoplus_{k=0}^K \mathbb{H}_{\mathrm{SP}}^{\odot k}$ and any $P_0$ with $P_0(1) < 1$, the
expectation $\mathrm{Tr}(\rho_{P(t)} A) = \sum_{n \ge 1} p_n(t) \langle n | A | n \rangle$
tends to $0$ as $t \to \infty$. -/
theorem semiclassical_expectation_leParticles_tendsto_zero {P₀ : PMF ℕ+} (h1 : (P₀ 1).toReal < 1)
    (K : ℕ) (A : FockSpace →L[ℂ] FockSpace)
    (hA : ∀ n : ℕ+, K < omegaTotal n → ⟪ket n, A (ket n)⟫_ℂ = 0) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℕ+, ((contProcess P₀ t n).toReal : ℂ) * ⟪ket n, A (ket n)⟫_ℂ)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (by simpa using (massLeParticles_tendsto_zero h1 K).const_mul ‖A‖)
  have hinner : ∀ n : ℕ+, ‖⟪ket n, A (ket n)⟫_ℂ‖ ≤ ‖A‖ := fun n ↦ (norm_inner_le_norm _ _).trans <|
    by rw [norm_ket, one_mul]; exact (A.le_opNorm _).trans (by rw [norm_ket, mul_one])
  have hsn : Summable fun n : ℕ+ ↦ ‖((contProcess P₀ t n).toReal : ℂ) * ⟪ket n, A (ket n)⟫_ℂ‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hinner n) ENNReal.toReal_nonneg)
      ((hasSum_pmf_toReal_sc _).summable.mul_right ‖A‖)
  have hsle : Summable fun n : ℕ+ ↦ if omegaTotal n ≤ K then (contProcess P₀ t n).toReal else 0 :=
    .of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (hasSum_pmf_toReal_sc _).summable
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  rw [massLeParticles, ← tsum_mul_left]; refine hsn.tsum_le_tsum (fun n ↦ ?_) (hsle.mul_left ‖A‖)
  by_cases hn : omegaTotal n ≤ K
  · simp only [hn, ↓reduceIte]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm ‖A‖]
    exact mul_le_mul_of_nonneg_left (hinner n) ENNReal.toReal_nonneg
  · simp only [hn, ↓reduceIte, mul_zero, hA n (Nat.lt_of_not_ge hn), norm_zero, le_rfl]

/-- **Sec. 3.2, Conclusion 5 (real sum)**: for $P_0 = \delta_q$ ($q$ prime), the expectation of the
site-$q$ particle number $a_q(n)$ equals $e^t$ for all $t \ge 0$. -/
theorem siteNumber_expectation_pure_prime (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    ∑' n : ℕ+, ((n : ℕ).factorization q : ℝ) * (contProcess (PMF.pure (q : ℕ+)) t n).toReal =
      Real.exp t := by
  rw [← (prime_pow_succ_injective q).tsum_eq
    (support_pure_prime_subset q ht fun n h0 ↦ by simp [h0])]
  refine (tsum_congr fun k ↦ ?_).trans (tsum_particleNumber_contProcess_pure_prime q ht)
  rw [PNat.pow_coe, show ((q : ℕ+) : ℕ) = (q : ℕ) from rfl, Nat.factorization_pow_self q.prop]

/-- **Sec. 3.2, Conclusion 5 (Fock-space trace)**:
$\mathrm{Tr}(\rho_{P(t)} \hat{N}_q) = e^t$ for $P_0 = \delta_q$. -/
theorem semiclassical_siteNumber_expectation_pure_prime (q : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    ∑' n : ℕ+, ⟪ket n, semiclassicalDensityOp (contProcess (PMF.pure (q : ℕ+)) t)
        (finsuppToFock (siteNumberOp q (Finsupp.single n 1)))⟫_ℂ = (Real.exp t : ℂ) := by
  simp_rw [show ∀ n : ℕ+, ⟪ket n, semiclassicalDensityOp (contProcess (PMF.pure (q : ℕ+)) t)
      (finsuppToFock (siteNumberOp q (Finsupp.single n 1)))⟫_ℂ =
      ((((n : ℕ).factorization q : ℝ) *
        (contProcess (PMF.pure (q : ℕ+)) t n).toReal : ℝ) : ℂ) from fun n ↦ by
    rw [siteNumberOp_single, map_smul, finsuppToFock_single, one_smul, map_smul, inner_smul_right,
      inner_ket_semiclassicalDensityOp_ket]; simp only [↓reduceIte]; push_cast; ring]
  rw [← Complex.ofReal_tsum, siteNumber_expectation_pure_prime q ht]

end SemiclassicalDensityOperator

end Papers.arxiv_2609_21438
