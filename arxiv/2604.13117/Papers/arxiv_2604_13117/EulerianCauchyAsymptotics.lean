module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.EulerianIdentities
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Slit Domain `Ω`, Cayley–Möbius Map, and Eulerian EGF Cauchy Asymptotics

This module establishes the complex-analytic infrastructure on the slit domain
$\Omega = \mathbb{C} \setminus (-\infty, 1]$ and proves locally uniform quotient and logarithmic
derivative asymptotics for the Type A and Type B Eulerian polynomials $A_m(w)$ and $B_m(w)$ on the
punctured slit disk $D^* \setminus \{0\}$ (`article4.tex`, lines 1738–1868) for
Luc Ramsès Talla Waffo's preprint *Structure and Zero Asymptotics of Differential Operators
Associated with $\Xi_n$ and $\Lambda_n$* (`arXiv:2604.13117v1`).

## Main declarations

* **Slit domain $\Omega$, square-root branch, and Cayley–Möbius map**:
  - `slitOmega`, `isOpen_slitOmega`, `isPreconnected_slitOmega`, `mem_slitPlane_of_mem_slitOmega`.
  - `re_sqrt_pos_of_mem_slitOmega`, `sqrt_ne_zero_of_mem_slitOmega`,
    `sqrt_add_one_ne_zero_of_mem_slitOmega`, `differentiableOn_sqrt_slitOmega`,
    `deriv_sqrt_slitOmega`.
  - `uParam`, `norm_uParam_lt_one`, `uParam_ne_zero`, `uParam_mem_slitPlane`, `log_uParam_ne_zero`,
    `differentiableOn_uParam`, `deriv_uParam`, `eulerianAPoly_eval_uParam_ne_zero`,
    `eulerianBPoly_eval_uParam_ne_zero`, `eval_map_ne_zero_of_allRootsInIoo`.
* **Eulerian EGF Cauchy remainder estimates on $D^* \setminus \{0\}$**:
  - `puncturedSlitDisk`, `tendstoLocallyUniformlyOn_eulerianAPoly_ratio`,
    `tendstoLocallyUniformlyOn_eulerianBPoly_ratio`,
    `tendstoLocallyUniformlyOn_eulerianAPoly_logDeriv`,
    `tendstoLocallyUniformlyOn_eulerianBPoly_logDeriv`.

## Source correspondence

* Section 9 (`article4.tex`, lines 1738–1868): `slitOmega`, `uParam`, `puncturedSlitDisk`,
  `tendstoLocallyUniformlyOn_eulerianAPoly_ratio`,
  `tendstoLocallyUniformlyOn_eulerianBPoly_ratio`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset Metric Polynomial Set
open scoped Real Topology

namespace Papers.arxiv_2604_13117

/-! ### Slit domain $\Omega = \mathbb{C} \setminus (-\infty, 1]$, square root, and Cayley map -/

section SlitDomain

/-- The slit domain $\Omega = \mathbb{C} \setminus (-\infty, 1]$ (`article4.tex`, line 1741). -/
def slitOmega : Set ℂ := {z : ℂ | ∀ x : ℝ, x ≤ 1 → z ≠ (x : ℂ)}

theorem mem_slitOmega_iff {z : ℂ} : z ∈ slitOmega ↔ ∀ x : ℝ, x ≤ 1 → z ≠ (x : ℂ) := Iff.rfl

theorem mem_slitPlane_of_mem_slitOmega {z : ℂ} (hz : z ∈ slitOmega) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  exact hz z.re (h.1.trans zero_le_one) (Complex.ext rfl h.2)

theorem isOpen_slitOmega : IsOpen slitOmega := by
  have hcompl : slitOmegaᶜ = {z : ℂ | z.im = 0 ∧ z.re ≤ 1} := by
    ext z
    simp only [slitOmega, mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Complex.ofReal_im x, hx⟩
    · rintro ⟨him, hre⟩
      refine ⟨z.re, hre, Complex.ext rfl him⟩
  rw [← isClosed_compl_iff, hcompl]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)

theorem two_mem_slitOmega : (2 : ℂ) ∈ slitOmega := by
  intro x hx h2x
  have hre := congrArg Complex.re h2x
  simp at hre
  linarith

theorem starConvex_slitOmega : StarConvex ℝ (2 : ℂ) slitOmega := by
  intro z hz a b ha hb hab x hx hcomb
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_smul, add_zero, real_smul] at hcomb
    have hre := congrArg Complex.re hcomb
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    change a * 2 = x at hre
    linarith
  · have hzeq : z = (((x - 2 * a) / b : ℝ) : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul] at hcomb
      apply Complex.ext
      · have hre := congrArg Complex.re hcomb
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre
        change a * 2 + b * z.re = x at hre
        simp only [Complex.ofReal_re]
        field_simp [hb_pos.ne']; linarith
      · have him := congrArg Complex.im hcomb
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero] at him
        change a * 0 + b * z.im = 0 at him
        simp only [Complex.ofReal_im]
        nlinarith
    have hle1 : (x - 2 * a) / b ≤ 1 := by
      rw [div_le_one hb_pos]
      linarith
    exact hz ((x - 2 * a) / b) hle1 hzeq

theorem isPreconnected_slitOmega : IsPreconnected slitOmega :=
  (StarConvex.isPathConnected starConvex_slitOmega two_mem_slitOmega).isConnected.isPreconnected

/-- Principal branch $\sqrt{z}$ on $\Omega$ has strictly positive real part
(`article4.tex`, line 1745). -/
theorem re_sqrt_pos_of_mem_slitOmega {z : ℂ} (hz : z ∈ slitOmega) : 0 < (Complex.sqrt z).re :=
  (Complex.sqrt_re_pos_iff z).mpr (mem_slitPlane_of_mem_slitOmega hz)

theorem sqrt_ne_zero_of_mem_slitOmega {z : ℂ} (hz : z ∈ slitOmega) : Complex.sqrt z ≠ 0 := by
  intro h0
  have hpos := re_sqrt_pos_of_mem_slitOmega hz
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

theorem sqrt_add_one_ne_zero_of_mem_slitOmega {z : ℂ} (hz : z ∈ slitOmega) :
    Complex.sqrt z + 1 ≠ 0 := by
  intro h0
  have hpos := re_sqrt_pos_of_mem_slitOmega hz
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith

theorem differentiableOn_sqrt_slitOmega : DifferentiableOn ℂ Complex.sqrt slitOmega :=
  Complex.differentiableOn_sqrt.mono fun _ hz ↦ mem_slitPlane_of_mem_slitOmega hz

theorem deriv_sqrt_slitOmega {z : ℂ} (hz : z ∈ slitOmega) :
    deriv Complex.sqrt z = 1 / (2 * Complex.sqrt z) := by
  have hs0 : Complex.sqrt z ≠ 0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hd : HasDerivAt Complex.sqrt (deriv Complex.sqrt z) z :=
    (DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega
      (isOpen_slitOmega.mem_nhds hz)).hasDerivAt
  have hsq : HasDerivAt (fun w : ℂ ↦ (Complex.sqrt w) ^ 2)
      (2 * Complex.sqrt z * deriv Complex.sqrt z) z :=
    (hd.fun_pow 2).congr_deriv (by simp [mul_comm])
  have hid : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have heq : (fun w : ℂ ↦ (Complex.sqrt w) ^ 2) = fun w : ℂ ↦ w :=
    funext Complex.sq_sqrt
  rw [heq] at hsq
  have huniq := hsq.unique hid
  rw [eq_div_iff (mul_ne_zero two_ne_zero hs0), mul_comm]
  exact huniq

/-- Cayley–Möbius parameter $u(z) = \frac{\sqrt{z} - 1}{\sqrt{z} + 1}$ on $\Omega$
(`article4.tex`, line 1749). -/
noncomputable def uParam (z : ℂ) : ℂ := uMobius (Complex.sqrt z)

theorem uParam_def (z : ℂ) : uParam z = (Complex.sqrt z - 1) / (Complex.sqrt z + 1) := rfl

theorem one_sub_uParam {z : ℂ} (hz : z ∈ slitOmega) :
    1 - uParam z = 2 / (1 + Complex.sqrt z) := by
  rw [uParam_def]
  have hs1 : Complex.sqrt z + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have h1s : 1 + Complex.sqrt z ≠ 0 := by rw [add_comm]; exact hs1
  field_simp [hs1, h1s]
  ring

theorem norm_uParam_lt_one {z : ℂ} (hz : z ∈ slitOmega) : ‖uParam z‖ < 1 := by
  rw [uParam_def, norm_div]
  have hs1 : Complex.sqrt z + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have hpos : 0 < ‖Complex.sqrt z + 1‖ := norm_pos_iff.mpr hs1
  rw [div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith [re_sqrt_pos_of_mem_slitOmega hz]

theorem uParam_ne_zero {z : ℂ} (hz : z ∈ slitOmega) : uParam z ≠ 0 := by
  rw [uParam_def, div_ne_zero_iff]
  refine ⟨sub_ne_zero.mpr fun h1 ↦ ?_, sqrt_add_one_ne_zero_of_mem_slitOmega hz⟩
  have hsq : z = 1 := by rw [← Complex.sq_sqrt z, h1, one_pow]
  exact hz 1 le_rfl hsq

theorem uParam_notMem_Ioc {z : ℂ} (hz : z ∈ slitOmega) :
    ∀ r : ℝ, r ∈ Set.Ioc (-1 : ℝ) 0 → uParam z ≠ (r : ℂ) := by
  rintro r ⟨hr1, hr0⟩ hur
  rw [uParam_def] at hur
  have hs1 : Complex.sqrt z + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have h1r : (1 - r : ℝ) ≠ 0 := by linarith
  have hs_eq : Complex.sqrt z = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
    have hmul : Complex.sqrt z - 1 = (r : ℂ) * (Complex.sqrt z + 1) := (div_eq_iff hs1).mp hur
    apply Complex.ext
    · have hre := congrArg Complex.re hmul
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.add_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      simp only [Complex.ofReal_re]
      field_simp [h1r]; linarith
    · have him := congrArg Complex.im hmul
      simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.add_im, add_zero, Complex.ofReal_im, zero_mul] at him
      simp only [Complex.ofReal_im]
      nlinarith
  have hz_eq : z = ((((1 + r) / (1 - r)) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.sq_sqrt z, hs_eq]
    push_cast; ring
  have hnonneg : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by linarith) (by linarith)
  have hle1 : (1 + r) / (1 - r) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsq_le1 : ((1 + r) / (1 - r)) ^ 2 ≤ 1 := by nlinarith
  exact hz (((1 + r) / (1 - r)) ^ 2) hsq_le1 hz_eq

theorem uParam_mem_slitPlane {z : ℂ} (hz : z ∈ slitOmega) : uParam z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hnorm := norm_uParam_lt_one hz
  have hu_eq : uParam z = ((uParam z).re : ℂ) := Complex.ext rfl h.2
  rw [hu_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h.1] at hnorm
  exact uParam_notMem_Ioc hz (uParam z).re ⟨by linarith, h.1⟩ hu_eq

theorem log_uParam_ne_zero {z : ℂ} (hz : z ∈ slitOmega) : Complex.log (uParam z) ≠ 0 := by
  intro hlog
  have hexp : Complex.exp (Complex.log (uParam z)) = 1 := by rw [hlog, Complex.exp_zero]
  rw [Complex.exp_log (uParam_ne_zero hz)] at hexp
  have hnorm := norm_uParam_lt_one hz
  rw [hexp, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

theorem differentiableOn_uParam : DifferentiableOn ℂ uParam slitOmega := by
  intro z hz
  have hs : DifferentiableWithinAt ℂ Complex.sqrt slitOmega z :=
    differentiableOn_sqrt_slitOmega z hz
  have hsub : DifferentiableWithinAt ℂ (fun w ↦ Complex.sqrt w - 1) slitOmega z :=
    hs.sub_const 1
  have hadd : DifferentiableWithinAt ℂ (fun w ↦ Complex.sqrt w + 1) slitOmega z :=
    hs.add_const 1
  exact hsub.div hadd (sqrt_add_one_ne_zero_of_mem_slitOmega hz)

theorem deriv_uParam {z : ℂ} (hz : z ∈ slitOmega) :
    deriv uParam z = 1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2) := by
  have hs0 : Complex.sqrt z ≠ 0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hs1 : Complex.sqrt z + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have h1s : 1 + Complex.sqrt z ≠ 0 := by rw [add_comm]; exact hs1
  have hds : HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
    rw [← deriv_sqrt_slitOmega hz]
    exact (DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega
      (isOpen_slitOmega.mem_nhds hz)).hasDerivAt
  have hdiv : HasDerivAt (fun w ↦ (Complex.sqrt w - 1) / (Complex.sqrt w + 1))
      (((1 / (2 * Complex.sqrt z)) * (Complex.sqrt z + 1) -
        (Complex.sqrt z - 1) * (1 / (2 * Complex.sqrt z))) / (Complex.sqrt z + 1) ^ 2) z :=
    (hds.sub_const 1).div (hds.add_const 1) hs1
  have heq : (fun w ↦ (Complex.sqrt w - 1) / (Complex.sqrt w + 1)) = uParam := rfl
  rw [heq] at hdiv
  rw [hdiv.deriv]
  field_simp [hs0, hs1, h1s]
  ring

theorem eulerianAPoly_eval_uParam_ne_zero (m : ℕ) {z : ℂ} (hz : z ∈ slitOmega) :
    (eulerianAPoly ℂ m).eval (uParam z) ≠ 0 :=
  eulerianAPoly_ne_zero_of_norm_lt_one m (norm_uParam_lt_one hz) (uParam_notMem_Ioc hz)

theorem eulerianBPoly_eval_uParam_ne_zero (m : ℕ) {z : ℂ} (hz : z ∈ slitOmega) :
    (eulerianBPoly ℂ m).eval (uParam z) ≠ 0 :=
  eulerianBPoly_ne_zero_of_norm_lt_one m (norm_uParam_lt_one hz) (uParam_notMem_Ioc hz)

theorem eval_map_ne_zero_of_allRootsInIoo {p : ℝ[X]} (hp : AllRootsInIoo p 0 1) {z : ℂ}
    (hz : z ∈ slitOmega) : (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  conv_lhs => rw [hp.splits.eq_prod_roots]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
    eval_mul, eval_C, eval_multiset_prod, eval_sub, eval_X]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.ne_zero))
    (Multiset.prod_ne_zero fun h0 ↦ ?_)
  obtain ⟨r, hr, hsub0⟩ := Multiset.mem_map.mp h0
  exact hz r (hp.mem_Ioo hr).2.le (sub_eq_zero.mp hsub0)

end SlitDomain

/-! ### Eulerian EGF Cauchy remainder estimates on $D^* \setminus \{0\}$ -/

section EulerianCauchyAsymptotics

/-- The punctured slit disk
$D^* \setminus \{0\} = \{w \in \mathbb{C} : 0 < |w| < 1\} \setminus (-1, 0]$. -/
def puncturedSlitDisk : Set ℂ :=
  {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < 1 ∧ w ∈ Complex.slitPlane}

theorem isOpen_puncturedSlitDisk : IsOpen puncturedSlitDisk :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter Complex.isOpen_slitPlane)

theorem uParam_mem_puncturedSlitDisk {z : ℂ} (hz : z ∈ slitOmega) :
    uParam z ∈ puncturedSlitDisk :=
  ⟨norm_pos_iff.mpr (uParam_ne_zero hz), norm_uParam_lt_one hz, uParam_mem_slitPlane hz⟩

private noncomputable def expSlope1 : ℂ → ℂ := dslope Complex.exp 0

private noncomputable def expSlope2 : ℂ → ℂ := dslope expSlope1 0

private lemma differentiable_expSlope1 : Differentiable ℂ expSlope1 :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn)

private lemma differentiable_expSlope2 : Differentiable ℂ expSlope2 :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      differentiable_expSlope1.differentiableOn)

private lemma expSlope1_zero : expSlope1 0 = 1 := by
  rw [expSlope1, dslope_same, Complex.deriv_exp, Complex.exp_zero]

private lemma mul_expSlope1 (z : ℂ) : z * expSlope1 z = Complex.exp z - 1 := by
  simpa [expSlope1, smul_eq_mul] using sub_smul_dslope Complex.exp 0 z

private lemma mul_expSlope2 (z : ℂ) : z * expSlope2 z = expSlope1 z - 1 := by
  simpa [expSlope2, smul_eq_mul, expSlope1_zero] using sub_smul_dslope expSlope1 0 z

private lemma expSlope1_ne_zero_iff (z : ℂ) :
    expSlope1 z ≠ 0 ↔ z = 0 ∨ Complex.exp z ≠ 1 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [expSlope1_zero]
  · simp only [hz0, false_or, ne_eq]
    have hmul : z * expSlope1 z = Complex.exp z - 1 := mul_expSlope1 z
    constructor
    · intro hne hexp
      rw [hexp, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).elim (fun h ↦ absurd h hz0) hne
    · intro hne h0
      rw [h0, mul_zero, eq_comm, sub_eq_zero] at hmul
      exact hne hmul

private lemma iteratedDeriv_inv_sub (c : ℂ) (m : ℕ) {t : ℂ} (ht : t ≠ c) :
    iteratedDeriv m (fun s : ℂ ↦ (s - c)⁻¹) t =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * (t - c) ^ (-(m + 1 : ℤ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun s : ℂ ↦ (s - c)⁻¹) =ᶠ[𝓝 t]
        fun s : ℂ ↦ (-1 : ℂ) ^ m * (m.factorial : ℂ) * (s - c) ^ (-(m + 1 : ℤ)) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact ih hs
    have hne : t - c ≠ 0 := sub_ne_zero.mpr ht
    have hd_sub : HasDerivAt (fun s : ℂ ↦ s - c) 1 t := by
      simpa using (hasDerivAt_id t).sub_const c
    have hd : HasDerivAt (fun s : ℂ ↦ (s - c) ^ (-(m + 1 : ℤ)))
        ((-(m + 1 : ℤ) : ℂ) * (t - c) ^ (-(m + 1 : ℤ) - 1)) t := by
      have hz := (hasDerivAt_zpow (-(m + 1 : ℤ)) (t - c) (Or.inl hne)).comp t hd_sub
      convert hz using 1
      · ext s; simp
      · push_cast; ring
    rw [hev.deriv_eq, deriv_const_mul _ hd.differentiableAt, hd.deriv, Nat.factorial_succ,
      pow_succ]
    push_cast
    have hexp : (-(m + 1 : ℤ) - 1) = -((m + 1 : ℤ) + 1) := by omega
    rw [hexp]; ring

private noncomputable def poleRoot (k : ℕ) (w : ℂ) : ℂ := -Complex.log w / (k : ℂ)

private noncomputable def poleRes (k : ℕ) (w : ℂ) : ℂ :=
  ((1 - w) / (k : ℂ)) * Complex.exp (poleRoot k w)

private noncomputable def regPart (k : ℕ) (w t : ℂ) : ℂ :=
  (((1 - w) * Complex.exp (poleRoot k w)) /
    ((k : ℂ) * expSlope1 ((k : ℂ) * (t - poleRoot k w)))) *
    ((k : ℂ) * expSlope2 ((k : ℂ) * (t - poleRoot k w)) - expSlope1 (t - poleRoot k w))

private lemma poleRoot_ne_zero {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : w ∈ puncturedSlitDisk) :
    poleRoot k w ≠ 0 := by
  rw [poleRoot, div_ne_zero_iff]
  refine ⟨neg_ne_zero.mpr fun hlog ↦ ?_, Nat.cast_ne_zero.mpr (by omega)⟩
  have hexp : Complex.exp (Complex.log w) = 1 := by rw [hlog, Complex.exp_zero]
  rw [Complex.exp_log (norm_pos_iff.mp hw.1)] at hexp
  have hlt := hw.2.1
  rw [hexp, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma regPart_eq_egf_add_pole {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw0 : w ≠ 0) {t : ℂ}
    (ht : 1 - w * Complex.exp ((k : ℂ) * t) ≠ 0) :
    regPart k w t =
      (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t)) +
        poleRes k w * (t - poleRoot k w)⁻¹ := by
  set ζ : ℂ := t - poleRoot k w
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_exp : w = Complex.exp (-((k : ℂ) * poleRoot k w)) := by
    rw [poleRoot, neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hkC, Complex.exp_log hw0]
  have h1w : 1 - w * Complex.exp ((k : ℂ) * t) = -(Complex.exp ((k : ℂ) * ζ) - 1) := by
    rw [hw_exp, ← Complex.exp_add]
    simp only [ζ]; ring_nf
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Complex.exp_zero, sub_self, neg_zero] at h1w
    exact ht h1w
  have hslope_ne : expSlope1 ((k : ℂ) * ζ) ≠ 0 := by
    intro h0
    have hm := mul_expSlope1 ((k : ℂ) * ζ)
    rw [h0, mul_zero] at hm
    rw [← hm, neg_zero] at h1w
    exact ht h1w
  have h1w_eq : 1 - w * Complex.exp ((k : ℂ) * t) =
      -((k : ℂ) * ζ * expSlope1 ((k : ℂ) * ζ)) := by
    rw [h1w, mul_expSlope1]
  have hexp_t : Complex.exp t = Complex.exp (poleRoot k w) * Complex.exp ζ := by
    rw [← Complex.exp_add]
    simp only [ζ]
    ring_nf
  rw [regPart, poleRes]
  change (((1 - w) * Complex.exp (poleRoot k w)) / ((k : ℂ) * expSlope1 ((k : ℂ) * ζ))) *
      ((k : ℂ) * expSlope2 ((k : ℂ) * ζ) - expSlope1 ζ) =
    (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t)) +
      ((1 - w) / (k : ℂ)) * Complex.exp (poleRoot k w) * ζ⁻¹
  rw [hexp_t, h1w_eq]
  have h2 : ((k : ℂ) * ζ) * expSlope2 ((k : ℂ) * ζ) = expSlope1 ((k : ℂ) * ζ) - 1 :=
    mul_expSlope2 ((k : ℂ) * ζ)
  have h1 : ζ * expSlope1 ζ = Complex.exp ζ - 1 := mul_expSlope1 ζ
  have hkey : ((k : ℂ) * expSlope2 ((k : ℂ) * ζ) - expSlope1 ζ) * ζ =
      expSlope1 ((k : ℂ) * ζ) - Complex.exp ζ := by
    calc ((k : ℂ) * expSlope2 ((k : ℂ) * ζ) - expSlope1 ζ) * ζ
        = ((k : ℂ) * ζ) * expSlope2 ((k : ℂ) * ζ) - (ζ * expSlope1 ζ) := by ring
      _ = (expSlope1 ((k : ℂ) * ζ) - 1) - (Complex.exp ζ - 1) := by rw [h2, h1]
      _ = expSlope1 ((k : ℂ) * ζ) - Complex.exp ζ := by ring
  field_simp [hkC, hζ0, hslope_ne]
  linear_combination (1 - w) * hkey

private lemma norm_poleRoot_lt_radius {k : ℕ} (hk : 1 ≤ k) {w₀ : ℂ}
    (hw₀ : w₀ ∈ puncturedSlitDisk) :
    let R : ℝ := Real.sqrt ((Real.log ‖w₀‖) ^ 2 + π ^ 2) / (k : ℝ)
    0 < R ∧ ‖poleRoot k w₀‖ < R ∧
      ∀ t : ℂ, ‖t‖ ≤ R → expSlope1 ((k : ℂ) * (t - poleRoot k w₀)) ≠ 0 := by
  intro R
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr (by positivity)) hk_pos
  have harg : |w₀.arg| < π :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg w₀, Complex.arg_lt_pi_iff.mpr (hw₀.2.2.imp le_of_lt id)⟩
  have hroot_lt : ‖poleRoot k w₀‖ < R := by
    rw [poleRoot, norm_div, norm_neg, Complex.norm_natCast]
    refine div_lt_div_of_pos_right ?_ hk_pos
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.log_re, Complex.log_im]
    have hsq : w₀.arg ^ 2 < π ^ 2 := sq_lt_sq' (abs_lt.mp harg).1 (abs_lt.mp harg).2
    linarith
  refine ⟨hR_pos, hroot_lt, fun t ht hslope ↦ ?_⟩
  by_cases hzero : (k : ℂ) * (t - poleRoot k w₀) = 0
  · rw [hzero, expSlope1_zero] at hslope
    exact one_ne_zero hslope
  · have hexp : Complex.exp ((k : ℂ) * (t - poleRoot k w₀)) = 1 := by
      by_contra hne
      exact absurd hslope ((expSlope1_ne_zero_iff _).mpr (Or.inr hne))
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨j, hj⟩ := hexp
    have hj0 : j ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, mul_eq_zero, Nat.cast_eq_zero] at hj
      rcases hj with hk0 | hsub0
      · omega
      · exact hzero (by simp [hsub0])
    have hkt : (k : ℂ) * t = -Complex.log w₀ + (j : ℂ) * (2 * π * I) := by
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp : (k : ℂ) * poleRoot k w₀ = -Complex.log w₀ := by
        rw [poleRoot, mul_div_cancel₀ _ hkC]
      linear_combination hj + hp
    have hre : ((k : ℂ) * t).re = -Real.log ‖w₀‖ := by
      rw [hkt, Complex.add_re, Complex.neg_re, Complex.log_re]
      simp
    have him : ((k : ℂ) * t).im = -w₀.arg + 2 * π * (j : ℝ) := by
      rw [hkt, Complex.add_im, Complex.neg_im, Complex.log_im]
      simp; ring
    have him_gt : π < |((k : ℂ) * t).im| := by
      rw [him]
      have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast (Int.one_le_abs hj0)
      have h2pi : 2 * π ≤ |2 * π * (j : ℝ)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have htri : |2 * π * (j : ℝ)| - |w₀.arg| ≤ |-w₀.arg + 2 * π * (j : ℝ)| := by
        have h := abs_sub_abs_le_abs_sub (2 * π * (j : ℝ)) w₀.arg
        simpa [sub_eq_add_neg, add_comm] using h
      linarith
    have hnorm_gt : R < ‖t‖ := by
      suffices hmul : R * (k : ℝ) < ‖t‖ * (k : ℝ) from lt_of_mul_lt_mul_right hmul hk_pos.le
      have hkR : R * (k : ℝ) = Real.sqrt ((Real.log ‖w₀‖) ^ 2 + π ^ 2) := by
        simp only [R, div_mul_cancel₀ _ hk_pos.ne']
      rw [hkR, ← Real.sqrt_sq (mul_nonneg (norm_nonneg t) hk_pos.le)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hmul_norm : (‖t‖ * (k : ℝ)) ^ 2 = ‖(k : ℂ) * t‖ ^ 2 := by
        rw [norm_mul, Complex.norm_natCast, mul_comm]
      rw [hmul_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, neg_mul_neg]
      have hpi_sq : π ^ 2 < ((k : ℂ) * t).im ^ 2 := by
        rw [← sq_abs ((k : ℂ) * t).im]
        exact sq_lt_sq' (by linarith [Real.pi_pos]) him_gt
      nlinarith [sq_nonneg (Real.log ‖w₀‖), sq_nonneg ((k : ℂ) * t).im]
    linarith

private lemma continuousOn_regPart {k : ℕ} (hk : 1 ≤ k) {U : Set ℂ} (hU : U ⊆ puncturedSlitDisk)
    {R : ℝ} (hslope : ∀ w ∈ U, ∀ t ∈ closedBall (0 : ℂ) R,
      expSlope1 ((k : ℂ) * (t - poleRoot k w)) ≠ 0) :
    ContinuousOn (fun p : ℂ × ℂ ↦ regPart k p.1 p.2) (U ×ˢ closedBall (0 : ℂ) R) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : ContinuousOn (fun p : ℂ × ℂ ↦ poleRoot k p.1) (U ×ˢ closedBall (0 : ℂ) R) := by
    refine ContinuousOn.div_const (ContinuousOn.neg ?_) (k : ℂ)
    exact ContinuousOn.clog continuous_fst.continuousOn fun p hp ↦ (hU hp.1).2.2
  have hdiff : ContinuousOn (fun p : ℂ × ℂ ↦ p.2 - poleRoot k p.1)
      (U ×ˢ closedBall (0 : ℂ) R) :=
    continuous_snd.continuousOn.sub hlog
  have hnum : ContinuousOn (fun p : ℂ × ℂ ↦
      ((1 - p.1) * Complex.exp (poleRoot k p.1)) *
        ((k : ℂ) * expSlope2 ((k : ℂ) * (p.2 - poleRoot k p.1)) -
          expSlope1 (p.2 - poleRoot k p.1))) (U ×ˢ closedBall (0 : ℂ) R) := by
    refine ((continuousOn_const.sub continuous_fst.continuousOn).mul
      (Complex.continuous_exp.comp_continuousOn hlog)).mul ?_
    exact (continuousOn_const.mul (differentiable_expSlope2.continuous.comp_continuousOn
      (continuousOn_const.mul hdiff))).sub
      (differentiable_expSlope1.continuous.comp_continuousOn hdiff)
  have hden : ContinuousOn (fun p : ℂ × ℂ ↦
      (k : ℂ) * expSlope1 ((k : ℂ) * (p.2 - poleRoot k p.1))) (U ×ˢ closedBall (0 : ℂ) R) :=
    continuousOn_const.mul
      (differentiable_expSlope1.continuous.comp_continuousOn (continuousOn_const.mul hdiff))
  refine (hnum.div hden fun p hp ↦ mul_ne_zero hkC (hslope p.1 hp.1 p.2 hp.2)).congr ?_
  rintro ⟨w, t⟩ _
  simp only [regPart, Pi.div_apply]
  ring

private lemma differentiableOn_regPart_snd {k : ℕ} (hk : 1 ≤ k) {w : ℂ}
    {R : ℝ} (hslope : ∀ t ∈ closedBall (0 : ℂ) R, expSlope1 ((k : ℂ) * (t - poleRoot k w)) ≠ 0) :
    DifferentiableOn ℂ (regPart k w) (closedBall (0 : ℂ) R) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro t ht
  have hdiff : DifferentiableAt ℂ (fun s : ℂ ↦ s - poleRoot k w) t :=
    (differentiableAt_id).sub_const _
  have hnum : DifferentiableAt ℂ (fun s : ℂ ↦
      ((1 - w) * Complex.exp (poleRoot k w)) *
        ((k : ℂ) * expSlope2 ((k : ℂ) * (s - poleRoot k w)) -
          expSlope1 (s - poleRoot k w))) t := by
    refine DifferentiableAt.const_mul ?_ _
    exact ((differentiable_expSlope2.differentiableAt.comp t
      (hdiff.const_mul (k : ℂ))).const_mul (k : ℂ)).sub
      (differentiable_expSlope1.differentiableAt.comp t hdiff)
  have hden : DifferentiableAt ℂ (fun s : ℂ ↦
      (k : ℂ) * expSlope1 ((k : ℂ) * (s - poleRoot k w))) t :=
    (differentiable_expSlope1.differentiableAt.comp t (hdiff.const_mul (k : ℂ))).const_mul (k : ℂ)
  have hdiv : DifferentiableWithinAt ℂ
      (fun s : ℂ ↦
        (((1 - w) * Complex.exp (poleRoot k w)) *
          ((k : ℂ) * expSlope2 ((k : ℂ) * (s - poleRoot k w)) -
            expSlope1 (s - poleRoot k w))) /
        ((k : ℂ) * expSlope1 ((k : ℂ) * (s - poleRoot k w)))) (closedBall (0 : ℂ) R) t :=
    (hnum.div hden (mul_ne_zero hkC (hslope t ht))).differentiableWithinAt
  refine hdiv.congr (fun s _ ↦ ?_) ?_
  · simp only [regPart]; ring
  · simp only [regPart]; ring

private lemma eulerian_cauchy_remainder_on_ball {k : ℕ} (hk : 1 ≤ k) (P : ℕ → ℂ[X])
    (hP_egf : ∀ {w : ℂ}, w ≠ 1 → ∀ m : ℕ,
      iteratedDeriv m (fun t : ℂ ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t)))
        0 = (P m).eval w / (1 - w) ^ m)
    {w₀ : ℂ} (hw₀ : w₀ ∈ puncturedSlitDisk) :
    ∃ δ r₀ R M : ℝ, 0 < δ ∧ 0 < r₀ ∧ r₀ < R ∧ 0 ≤ M ∧
      closedBall w₀ δ ⊆ puncturedSlitDisk ∧
      (∀ w ∈ closedBall w₀ δ, ‖poleRoot k w‖ ≤ r₀) ∧
      ∀ w ∈ closedBall w₀ δ, ∀ m : ℕ,
        ‖(P m).eval w / ((1 - w) ^ m * (m.factorial : ℂ)) -
          poleRes k w / (poleRoot k w) ^ (m + 1)‖ ≤ M / R ^ m := by
  rcases norm_poleRoot_lt_radius hk hw₀ with ⟨hR_pos, hroot_lt, hslope₀⟩
  set R : ℝ := Real.sqrt ((Real.log ‖w₀‖) ^ 2 + π ^ 2) / (k : ℝ)
  let S : Set (ℂ × ℂ) :=
    {p : ℂ × ℂ | p.1 ∈ puncturedSlitDisk ∧ expSlope1 ((k : ℂ) * (p.2 - poleRoot k p.1)) ≠ 0}
  have hS_open : IsOpen S := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ expSlope1 ((k : ℂ) * (p.2 - poleRoot k p.1)))
        (puncturedSlitDisk ×ˢ (univ : Set ℂ)) := by
      refine differentiable_expSlope1.continuous.comp_continuousOn
        (continuousOn_const.mul (continuous_snd.continuousOn.sub ?_))
      refine ContinuousOn.div_const (ContinuousOn.neg ?_) (k : ℂ)
      exact ContinuousOn.clog continuous_fst.continuousOn fun (p : ℂ × ℂ) hp ↦ hp.1.2.2
    have hopen_prod : IsOpen (puncturedSlitDisk ×ˢ (univ : Set ℂ)) :=
      isOpen_puncturedSlitDisk.prod isOpen_univ
    have hpre := hcont.isOpen_inter_preimage hopen_prod (isOpen_ne (x := (0 : ℂ)))
    have hEq : S = (puncturedSlitDisk ×ˢ (univ : Set ℂ)) ∩
        (fun p : ℂ × ℂ ↦ expSlope1 ((k : ℂ) * (p.2 - poleRoot k p.1))) ⁻¹' {y | y ≠ 0} := by
      ext ⟨w, t⟩
      simp [S]
    rwa [hEq]
  have hprod_sub : ({w₀} : Set ℂ) ×ˢ closedBall (0 : ℂ) R ⊆ S := by
    rintro ⟨w, t⟩ ⟨hw_sing, ht⟩
    rw [mem_singleton_iff] at hw_sing
    subst hw_sing
    exact ⟨hw₀, hslope₀ t (mem_closedBall_zero_iff.mp ht)⟩
  obtain ⟨U, V, hU_open, _, hw₀U, hballV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) R) hS_open hprod_sub
  have hw₀_mem_U : w₀ ∈ U := hw₀U (mem_singleton w₀)
  have hroot_cont : ContinuousAt (poleRoot k) w₀ :=
    (Complex.hasDerivAt_log hw₀.2.2).continuousAt.neg.div_const (k : ℂ)
  have hmid : ‖poleRoot k w₀‖ < (‖poleRoot k w₀‖ + R) / 2 := by linarith
  have hlt_nhds : {w : ℂ | ‖poleRoot k w‖ < (‖poleRoot k w₀‖ + R) / 2} ∈ 𝓝 w₀ :=
    (continuous_norm.continuousAt.comp hroot_cont).eventually_lt continuousAt_const hmid
  have hnhds : U ∩ {w : ℂ | ‖poleRoot k w‖ < (‖poleRoot k w₀‖ + R) / 2} ∈ 𝓝 w₀ :=
    Filter.inter_mem (hU_open.mem_nhds hw₀_mem_U) hlt_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hcb_sub : closedBall w₀ δ' ⊆ U ∩ {w : ℂ | ‖poleRoot k w‖ < (‖poleRoot k w₀‖ + R) / 2} :=
    (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  have hcb_disk : closedBall w₀ δ' ⊆ puncturedSlitDisk := fun w hw ↦
    (hUV (mk_mem_prod (hcb_sub hw).1 (hballV (mem_closedBall_self hR_pos.le)))).1
  have hcont_reg : ContinuousOn (fun p : ℂ × ℂ ↦ regPart k p.1 p.2)
      (closedBall w₀ δ' ×ˢ closedBall (0 : ℂ) R) :=
    continuousOn_regPart hk hcb_disk fun w hw t ht ↦
      (hUV (mk_mem_prod (hcb_sub hw).1 (hballV ht))).2
  obtain ⟨M, hM_bound⟩ := (isCompact_closedBall w₀ δ').prod (isCompact_closedBall (0 : ℂ) R)
    |>.exists_bound_of_continuousOn hcont_reg
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  refine ⟨δ', (‖poleRoot k w₀‖ + R) / 2, R, M', hδ'_pos,
    by linarith [norm_nonneg (poleRoot k w₀)], by linarith, hM'_nonneg, hcb_disk,
    fun w hw ↦ (hcb_sub hw).2.le, fun w hw m ↦ ?_⟩
  have hw_disk : w ∈ puncturedSlitDisk := hcb_disk hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_disk.1
  have hw1 : w ≠ 1 := fun h1 ↦ by
    have hlt := hw_disk.2.1; rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hslope_w : ∀ t ∈ closedBall (0 : ℂ) R, expSlope1 ((k : ℂ) * (t - poleRoot k w)) ≠ 0 :=
    fun t ht ↦ (hUV (mk_mem_prod (hcb_sub hw).1 (hballV ht))).2
  have hdiff_reg : DifferentiableOn ℂ (regPart k w) (closedBall (0 : ℂ) R) :=
    differentiableOn_regPart_snd hk hslope_w
  have hci : (∮ t in C(0, R), (1 / (t - 0) ^ (m + 1)) • regPart k w t) =
      (2 * π * I / (m.factorial : ℂ)) • iteratedDeriv m (regPart k w) 0 :=
    Complex.circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
      hR_pos m countable_empty hdiff_reg.continuousOn
      (fun z hz ↦ hdiff_reg.differentiableAt (closedBall_mem_nhds_of_mem hz.1))
  have hderiv_eq : iteratedDeriv m (regPart k w) 0 =
      (m.factorial : ℂ) * ((P m).eval w / ((1 - w) ^ m * (m.factorial : ℂ)) -
        poleRes k w / (poleRoot k w) ^ (m + 1)) := by
    let U₀ : Set ℂ := {t : ℂ | 1 - w * Complex.exp ((k : ℂ) * t) ≠ 0 ∧ t ≠ poleRoot k w}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_id))))).inter isOpen_ne
    have h0U₀ : (0 : ℂ) ∈ U₀ := by
      refine ⟨?_, (poleRoot_ne_zero hk hw_disk).symm⟩
      simp [sub_ne_zero, hw1.symm]
    let g₁ : ℂ → ℂ := fun t ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t))
    let g₂ : ℂ → ℂ := fun t ↦ poleRes k w * (t - poleRoot k w)⁻¹
    have hev : regPart k w =ᶠ[𝓝 0] (g₁ + g₂) := by
      filter_upwards [hU₀_open.mem_nhds h0U₀] with t ht
      exact regPart_eq_egf_add_pole hk hw0 ht.1
    have hg₁_cd : ContDiffAt ℂ m g₁ 0 := by
      have hd₁ : DifferentiableOn ℂ g₁ U₀ := fun t ht ↦ by
        have hnum : DifferentiableAt ℂ (fun s : ℂ ↦ (1 - w) * Complex.exp s) t :=
          Complex.differentiable_exp.differentiableAt.const_mul (1 - w)
        have hden : DifferentiableAt ℂ (fun s : ℂ ↦ 1 - w * Complex.exp ((k : ℂ) * s)) t :=
          ((Complex.differentiable_exp.differentiableAt.comp t
            ((differentiableAt_id).const_mul (k : ℂ))).const_mul w).const_sub 1
        exact (hnum.div hden ht.1).differentiableWithinAt
      exact (hd₁.analyticAt (hU₀_open.mem_nhds h0U₀)).contDiffAt
    have hg₂_cd : ContDiffAt ℂ m g₂ 0 := by
      have hd₂ : DifferentiableOn ℂ g₂ {t : ℂ | t ≠ poleRoot k w} := fun t ht ↦
        (((differentiableAt_id).sub_const (poleRoot k w)).inv (sub_ne_zero.mpr ht)).const_mul
          (poleRes k w) |>.differentiableWithinAt
      exact (hd₂.analyticAt (isOpen_ne.mem_nhds h0U₀.2)).contDiffAt
    rw [hev.iteratedDeriv_eq, iteratedDeriv_add hg₁_cd hg₂_cd, hP_egf hw1 m]
    have hg₂_d : iteratedDeriv m g₂ 0 =
        poleRes k w * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (-poleRoot k w) ^ (-(m + 1 : ℤ))) := by
      rw [show g₂ = fun t ↦ poleRes k w * (t - poleRoot k w)⁻¹ from rfl,
        iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub (poleRoot k w) m h0U₀.2, zero_sub]
    rw [hg₂_d]
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have h1w_ne : (1 - w) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hw1.symm)
    have hpr_ne : poleRoot k w ≠ 0 := poleRoot_ne_zero hk hw_disk
    have hneg_pow : (-1 : ℂ) ^ m * (-poleRoot k w) ^ (-(m + 1 : ℤ)) =
        -(poleRoot k w) ^ (-(m + 1 : ℤ)) := by
      rw [neg_eq_neg_one_mul (poleRoot k w), mul_zpow]
      have hneg1 : (-1 : ℂ) ^ (-(m + 1 : ℤ)) = (-1 : ℂ) ^ (m + 1) := by
        rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, inv_neg, inv_one]
      rw [← mul_assoc, hneg1, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_add,
        pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
    have hpow_inv : poleRoot k w ^ (-(m + 1 : ℤ)) = (poleRoot k w ^ (m + 1))⁻¹ := by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    have hneg_comb : ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (-poleRoot k w) ^ (-(m + 1 : ℤ))) =
        -((m.factorial : ℂ) * (poleRoot k w ^ (m + 1))⁻¹) := by
      calc (-1 : ℂ) ^ m * (m.factorial : ℂ) * (-poleRoot k w) ^ (-(m + 1 : ℤ))
          = (m.factorial : ℂ) * ((-1 : ℂ) ^ m * (-poleRoot k w) ^ (-(m + 1 : ℤ))) := by ring
        _ = (m.factorial : ℂ) * -(poleRoot k w ^ (-(m + 1 : ℤ))) := by rw [hneg_pow]
        _ = -((m.factorial : ℂ) * (poleRoot k w ^ (m + 1))⁻¹) := by rw [hpow_inv, mul_neg]
    calc eval w (P m) / (1 - w) ^ m +
          poleRes k w * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (-poleRoot k w) ^ (-(m + 1 : ℤ)))
        = eval w (P m) / (1 - w) ^ m +
            poleRes k w * (-((m.factorial : ℂ) * (poleRoot k w ^ (m + 1))⁻¹)) := by
          rw [hneg_comb]
      _ = (m.factorial : ℂ) *
            (eval w (P m) / ((1 - w) ^ m * (m.factorial : ℂ)) -
              poleRes k w / poleRoot k w ^ (m + 1)) := by
          field_simp [hfac_ne, h1w_ne, hpr_ne]; ring
  have hpi_ne : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  have h_id_eq : iteratedDeriv m (regPart k w) 0 / (m.factorial : ℂ) =
      (2 * π * I : ℂ)⁻¹ * ∮ t in C(0, R), (t ^ (m + 1))⁻¹ * regPart k w t := by
    simp only [smul_eq_mul, sub_zero, one_div] at hci
    rw [hci]
    field_simp [hpi_ne, hfac_ne]
  have hnorm_lhs : ‖eval w (P m) / ((1 - w) ^ m * ↑m.factorial) -
      poleRes k w / poleRoot k w ^ (m + 1)‖ =
      ‖iteratedDeriv m (regPart k w) 0 / (m.factorial : ℂ)‖ := by
    rw [hderiv_eq, mul_div_cancel_left₀ _ hfac_ne]
  rw [hnorm_lhs, h_id_eq, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]
  have hcirc_le : ‖∮ t in C(0, R), (t ^ (m + 1))⁻¹ * regPart k w t‖ ≤
      2 * π * R * (M' / R ^ (m + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le fun t ht ↦ ?_
    rw [mem_sphere_zero_iff_norm] at ht
    rw [norm_mul, norm_inv, norm_pow, ht]
    have hreg_le : ‖regPart k w t‖ ≤ M' :=
      (hM_bound (w, t) (mk_mem_prod hw (mem_closedBall_zero_iff.mpr ht.le))).trans (le_max_left M 0)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hreg_le (inv_nonneg.mpr (pow_nonneg hR_pos.le _))
  calc (2 * π)⁻¹ * ‖∮ t in C(0, R), (t ^ (m + 1))⁻¹ * regPart k w t‖
      ≤ (2 * π)⁻¹ * (2 * π * R * (M' / R ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hcirc_le (inv_nonneg.mpr (by positivity))
    _ = M' / R ^ m := by
        rw [pow_succ R m]
        field_simp [Real.pi_ne_zero, hR_pos.ne']

private lemma eulerian_ratio_and_logDeriv_local {k : ℕ} (hk : 1 ≤ k) (P : ℕ → ℂ[X])
    (hP_egf : ∀ {w : ℂ}, w ≠ 1 → ∀ m : ℕ,
      iteratedDeriv m (fun t : ℂ ↦ (1 - w) * Complex.exp t / (1 - w * Complex.exp ((k : ℂ) * t)))
        0 = (P m).eval w / (1 - w) ^ m)
    {w₀ : ℂ} (hw₀ : w₀ ∈ puncturedSlitDisk) :
    ∃ r > 0, ball w₀ r ⊆ puncturedSlitDisk ∧
      TendstoUniformlyOn
        (fun (m : ℕ) (w : ℂ) ↦ (1 / (m : ℂ)) * ((P (m + 1)).eval w / (P m).eval w))
        (fun w : ℂ ↦ (k : ℂ) * (1 - w) / (-Complex.log w)) atTop (ball w₀ r) ∧
      TendstoUniformlyOn
        (fun (m : ℕ) (w : ℂ) ↦ (1 / (m : ℂ)) * logDeriv (fun z : ℂ ↦ (P m).eval z) w)
        (fun w : ℂ ↦ -(1 / (1 - w)) - 1 / (w * Complex.log w)) atTop (ball w₀ r) := by
  obtain ⟨δ, r₀, R, M, hδ_pos, hr₀_pos, hr₀_R, hM_nonneg, hcb_disk, hroot_le, hrem⟩ :=
    eulerian_cauchy_remainder_on_ball hk P hP_egf hw₀
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hres_cont : ContinuousOn (poleRes k) (closedBall w₀ δ) := by
    refine ((continuousOn_const.sub continuousOn_id).div_const (k : ℂ)).mul
      (Complex.continuous_exp.comp_continuousOn ?_)
    exact (ContinuousOn.clog continuousOn_id fun w hw ↦ (hcb_disk hw).2.2).neg.div_const (k : ℂ)
  have hres_ne : ∀ w ∈ closedBall w₀ δ, poleRes k w ≠ 0 := fun w hw ↦
    mul_ne_zero (div_ne_zero (sub_ne_zero.mpr fun h1 ↦ by
      have hlt := (hcb_disk hw).2.1; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt) hkC)
      (Complex.exp_ne_zero _)
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_closedBall w₀ δ).exists_isMinOn (nonempty_closedBall.mpr hδ_pos.le)
      (continuous_norm.comp_continuousOn hres_cont)
  set c₀ : ℝ := ‖poleRes k w_min‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hres_ne w_min hw_min_mem)
  have hc₀_le : ∀ w ∈ closedBall w₀ δ, c₀ ≤ ‖poleRes k w‖ := fun w hw ↦ hw_min hw
  obtain ⟨w_max, _, hw_max⟩ :=
    (isCompact_closedBall w₀ δ).exists_isMaxOn (nonempty_closedBall.mpr hδ_pos.le)
      (continuous_norm.comp_continuousOn hres_cont)
  set C₀ : ℝ := ‖poleRes k w_max‖
  have hC₀_le : ∀ w ∈ closedBall w₀ δ, ‖poleRes k w‖ ≤ C₀ := fun w hw ↦ hw_max hw
  let Q : ℕ → ℂ → ℂ := fun m w ↦
    poleRes k w + (poleRoot k w) ^ (m + 1) *
      ((P m).eval w / ((1 - w) ^ m * (m.factorial : ℂ)) - poleRes k w / (poleRoot k w) ^ (m + 1))
  have hQ_eq : ∀ (m : ℕ) (w : ℂ), w ∈ closedBall w₀ δ →
      (P m).eval w = (m.factorial : ℂ) * (1 - w) ^ m * (poleRoot k w) ^ (-(m + 1 : ℤ)) * Q m w := by
    intro m w hw
    have hw_disk := hcb_disk hw
    have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
      have hlt := hw_disk.2.1; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hpr : poleRoot k w ≠ 0 := poleRoot_ne_zero hk hw_disk
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    dsimp only [Q]
    rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have hprp : poleRoot k w ^ (m + 1) ≠ 0 := pow_ne_zero _ hpr
    field_simp [hw1, hprp, hfac]
    ring
  have hQ_rem : ∀ (m : ℕ) (w : ℂ), w ∈ closedBall w₀ δ →
      ‖Q m w - poleRes k w‖ ≤ r₀ * M * (r₀ / R) ^ m := by
    intro m w hw
    have hsub : Q m w - poleRes k w = (poleRoot k w) ^ (m + 1) *
        ((P m).eval w / ((1 - w) ^ m * (m.factorial : ℂ)) -
          poleRes k w / (poleRoot k w) ^ (m + 1)) := by
      simp [Q]
    rw [hsub, norm_mul, norm_pow]
    have h1 : ‖poleRoot k w‖ ^ (m + 1) ≤ r₀ ^ (m + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (hroot_le w hw) (m + 1)
    have h2 := hrem w hw m
    calc ‖poleRoot k w‖ ^ (m + 1) *
          ‖(P m).eval w / ((1 - w) ^ m * (m.factorial : ℂ)) -
            poleRes k w / (poleRoot k w) ^ (m + 1)‖
        ≤ r₀ ^ (m + 1) * (M / R ^ m) :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hr₀_pos.le _)
      _ = r₀ * M * (r₀ / R) ^ m := by
          rw [pow_succ' r₀ m, div_pow]; ring
  have hq_lt1 : r₀ / R < 1 := (div_lt_one (hr₀_pos.trans hr₀_R)).mpr hr₀_R
  have hq_nonneg : 0 ≤ r₀ / R := div_nonneg hr₀_pos.le (hr₀_pos.trans hr₀_R).le
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ r₀ * M * (r₀ / R) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).const_mul (r₀ * M)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow_tendsto.eventually (eventually_lt_nhds
    (half_pos hc₀_pos)))
  have hQ_lb : ∀ m ≥ N₀, ∀ w ∈ closedBall w₀ δ, c₀ / 2 ≤ ‖Q m w‖ := by
    intro m hm w hw
    have h1 := norm_sub_norm_le (poleRes k w) (Q m w)
    rw [norm_sub_rev] at h1
    have h2 := (hQ_rem m w hw).trans (hN₀ m hm).le
    linarith [hc₀_le w hw]
  have hQ_ub : ∀ (m : ℕ) (w : ℂ), w ∈ closedBall w₀ δ → ‖Q m w‖ ≤ C₀ + r₀ * M := by
    intro m w hw
    have hpow1 : (r₀ / R) ^ m ≤ 1 := pow_le_one₀ hq_nonneg hq_lt1.le
    have h1 := norm_add_le (poleRes k w) (Q m w - poleRes k w)
    have h2 : poleRes k w + (Q m w - poleRes k w) = Q m w := by ring
    rw [h2] at h1
    have h3 := (hQ_rem m w hw).trans
      (mul_le_of_le_one_right (mul_nonneg hr₀_pos.le hM_nonneg) hpow1)
    linarith [hC₀_le w hw]
  refine ⟨δ / 2, half_pos hδ_pos,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hδ_pos.le))).trans
      hcb_disk, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim_ratio : ∀ w ∈ ball w₀ (δ / 2),
        (k : ℂ) * (1 - w) / (-Complex.log w) = (1 - w) / poleRoot k w := fun w _ ↦ by
      rw [poleRoot]; field_simp [hkC]
    have hpr_cont : ContinuousOn (fun w : ℂ ↦ (1 - w) / poleRoot k w) (closedBall w₀ δ) := by
      refine (continuousOn_const.sub continuousOn_id).div ?_
        (fun w hw ↦ poleRoot_ne_zero hk (hcb_disk hw))
      exact (ContinuousOn.clog continuousOn_id fun w hw ↦ (hcb_disk hw).2.2).neg.div_const (k : ℂ)
    obtain ⟨w_b, _, hw_b⟩ := (isCompact_closedBall w₀ δ).exists_isMaxOn
      (nonempty_closedBall.mpr hδ_pos.le) (continuous_norm.comp_continuousOn hpr_cont)
    set B₀ : ℝ := ‖(1 - w_b) / poleRoot k w_b‖
    have h_quot_diff : ∀ m ≥ max N₀ 1, ∀ w ∈ ball w₀ (δ / 2),
        ‖(1 / (m : ℂ)) * ((P (m + 1)).eval w / (P m).eval w) -
          (1 - w) / poleRoot k w‖ ≤
          (B₀ / (m : ℝ)) + ((m + 1 : ℝ) / (m : ℝ)) * B₀ *
            ((2 / c₀) * (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m)) := by
      intro m hm_max w hw
      have hm : m ≥ N₀ := le_trans (le_max_left _ _) hm_max
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hw_cb : w ∈ closedBall w₀ δ :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hδ_pos.le)) hw
      have hw_disk := hcb_disk hw_cb
      have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        have hlt := hw_disk.2.1; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hpr : poleRoot k w ≠ 0 := poleRoot_ne_zero hk hw_disk
      have hQm0 : Q m w ≠ 0 := norm_pos_iff.mp ((half_pos hc₀_pos).trans_le (hQ_lb m hm w hw_cb))
      have hQm1 : Q (m + 1) w ≠ 0 :=
        norm_pos_iff.mp ((half_pos hc₀_pos).trans_le (hQ_lb (m + 1) (by omega) w hw_cb))
      have hfac0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hratio_eq : (1 / (m : ℂ)) * ((P (m + 1)).eval w / (P m).eval w) =
          (((m + 1 : ℕ) : ℂ) / (m : ℂ)) * ((1 - w) / poleRoot k w) * (Q (m + 1) w / Q m w) := by
        rw [hQ_eq (m + 1) w hw_cb, hQ_eq m w hw_cb, Nat.factorial_succ]
        rw [zpow_neg, zpow_neg,
          show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by omega,
          show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega,
          zpow_natCast, zpow_natCast, show m + 2 = (m + 1) + 1 by omega,
          pow_succ (poleRoot k w) (m + 1), pow_succ (1 - w) m]
        push_cast
        have hpow_m : (1 - w) ^ m ≠ 0 := pow_ne_zero m hw1
        have hprp : poleRoot k w ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hpr
        field_simp [hmC, hfac0, hpow_m, hw1, hpr, hprp, hQm0, hQm1]
      rw [hratio_eq]
      have hsplit : (((m + 1 : ℕ) : ℂ) / (m : ℂ)) * ((1 - w) / poleRoot k w) *
            (Q (m + 1) w / Q m w) - (1 - w) / poleRoot k w =
          (1 / (m : ℂ)) * ((1 - w) / poleRoot k w) +
            (((m + 1 : ℕ) : ℂ) / (m : ℂ)) * ((1 - w) / poleRoot k w) *
              ((Q (m + 1) w - poleRes k w - (Q m w - poleRes k w)) / Q m w) := by
        field_simp [hmC, hQm0, hpr]
        push_cast; ring
      rw [hsplit]
      have hB_le : ‖(1 - w) / poleRoot k w‖ ≤ B₀ := hw_b hw_cb
      have hQ_diff : ‖(Q (m + 1) w - poleRes k w - (Q m w - poleRes k w)) / Q m w‖ ≤
          (2 / c₀) * (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m) := by
        rw [norm_div]
        have hnum_le : ‖Q (m + 1) w - poleRes k w - (Q m w - poleRes k w)‖ ≤
            r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m :=
          (norm_sub_le _ _).trans (add_le_add (hQ_rem (m + 1) w hw_cb) (hQ_rem m w hw_cb))
        have hden_lb := hQ_lb m hm w hw_cb
        calc ‖Q (m + 1) w - poleRes k w - (Q m w - poleRes k w)‖ / ‖Q m w‖
            ≤ (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m) / (c₀ / 2) :=
              div_le_div₀ (by positivity) hnum_le (half_pos hc₀_pos) hden_lb
          _ = (2 / c₀) * (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m) := by ring
      have hterm1 : ‖(1 / (m : ℂ)) * ((1 - w) / poleRoot k w)‖ ≤ B₀ / (m : ℝ) := by
        rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hB_le hm_pos.le
      have hterm2 : ‖(((m + 1 : ℕ) : ℂ) / (m : ℂ)) * ((1 - w) / poleRoot k w) *
            ((Q (m + 1) w - poleRes k w - (Q m w - poleRes k w)) / Q m w)‖ ≤
          ((m + 1 : ℝ) / (m : ℝ)) * B₀ *
            ((2 / c₀) * (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m)) := by
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        push_cast
        refine mul_le_mul (mul_le_mul_of_nonneg_left hB_le (by positivity)) hQ_diff
          (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have h_ub_tendsto : Tendsto (fun m : ℕ ↦ (B₀ / (m : ℝ)) +
        ((m + 1 : ℝ) / (m : ℝ)) * B₀ *
          ((2 / c₀) * (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ B₀ / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
        have heq : (fun m : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ))) =ᶠ[atTop]
            fun m : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (m : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0]
        refine Tendsto.congr' heq.symm ?_
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        simpa only [add_zero] using hadd
      have h3 : Tendsto (fun m : ℕ ↦
          (2 / c₀) * (r₀ * M * (r₀ / R) ^ (m + 1) + r₀ * M * (r₀ / R) ^ m)) atTop (𝓝 0) := by
        have h4 := (hpow_tendsto.comp (tendsto_add_atTop_nat 1)).add hpow_tendsto
        simpa using h4.const_mul (2 / c₀)
      simpa using h1.add ((h2.mul_const B₀).mul h3)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_ub_tendsto.eventually (eventually_lt_nhds hε))
    rw [eventually_atTop]
    refine ⟨max (max N₀ 1) N₁, fun m hm w hw ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, hlim_ratio w hw]
    exact (h_quot_diff m (le_trans (le_max_left _ _) hm) w hw).trans_lt
      (hN₁ m (le_trans (le_max_right _ _) hm))
  · have hQ_diff : ∀ m : ℕ, DifferentiableOn ℂ (Q m) (ball w₀ δ) := fun m w hw ↦ by
      have hw_disk := hcb_disk (ball_subset_closedBall hw)
      have hw1 : (1 - w) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr fun h1 ↦ by
        have hlt := hw_disk.2.1; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt)
      have hpr : poleRoot k w ≠ 0 := poleRoot_ne_zero hk hw_disk
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
      have h_num : DifferentiableAt ℂ (fun z : ℂ ↦
          (P m).eval z * (poleRoot k z) ^ (m + 1)) w := by
        refine (P m).differentiableAt.mul ?_
        exact ((Complex.hasDerivAt_log hw_disk.2.2).differentiableAt.neg.div_const (k : ℂ)).pow
          (m + 1)
      have h_den : DifferentiableAt ℂ (fun z : ℂ ↦ (m.factorial : ℂ) * (1 - z) ^ m) w :=
        (((differentiableAt_id).const_sub 1).pow m).const_mul _
      have hdiv : DifferentiableWithinAt ℂ
          (fun z : ℂ ↦
            ((P m).eval z * (poleRoot k z) ^ (m + 1)) /
              ((m.factorial : ℂ) * (1 - z) ^ m)) (ball w₀ δ) w :=
        (h_num.div h_den (mul_ne_zero hfac hw1)).differentiableWithinAt
      have hev_Q : (fun z : ℂ ↦
            ((P m).eval z * (poleRoot k z) ^ (m + 1)) /
              ((m.factorial : ℂ) * (1 - z) ^ m)) =ᶠ[𝓝[ball w₀ δ] w] Q m := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz_cb := ball_subset_closedBall hz
        have hP_z := hQ_eq m z hz_cb
        have hpr_z := poleRoot_ne_zero hk (hcb_disk hz_cb)
        have h1z : (1 - z) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr fun h1 ↦ by
          have hlt := (hcb_disk hz_cb).2.1; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt)
        rw [hP_z]
        have hzpow : (poleRoot k z) ^ (-(m + 1 : ℤ)) * (poleRoot k z) ^ (m + 1) = 1 := by
          rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast,
            inv_mul_cancel₀ (pow_ne_zero _ hpr_z)]
        calc (m.factorial : ℂ) * (1 - z) ^ m * (poleRoot k z) ^ (-(m + 1 : ℤ)) * Q m z *
              (poleRoot k z) ^ (m + 1) / ((m.factorial : ℂ) * (1 - z) ^ m)
            = ((m.factorial : ℂ) * (1 - z) ^ m) *
                ((poleRoot k z) ^ (-(m + 1 : ℤ)) * (poleRoot k z) ^ (m + 1)) * Q m z /
                ((m.factorial : ℂ) * (1 - z) ^ m) := by ring
          _ = Q m z := by rw [hzpow, mul_one, mul_div_cancel_left₀ _ (mul_ne_zero hfac h1z)]
      exact hdiv.congr_of_eventuallyEq hev_Q.symm (hev_Q.self_of_nhdsWithin hw).symm
    have hQ_deriv_bound : ∀ (m : ℕ) (w : ℂ), w ∈ ball w₀ (δ / 2) →
        ‖deriv (Q m) w‖ ≤ (C₀ + r₀ * M) / (δ / 2) := by
      intro m w hw
      have hsub : closedBall w (δ / 2) ⊆ ball w₀ δ := by
        intro z hz
        rw [mem_ball] at hw ⊢
        rw [mem_closedBall] at hz
        linarith [dist_triangle z w w₀]
      rw [← Complex.cderiv_eq_deriv isOpen_ball (hQ_diff m) (half_pos hδ_pos) hsub]
      exact Complex.norm_cderiv_le (half_pos hδ_pos) fun z hz ↦
        hQ_ub m z (ball_subset_closedBall (hsub (sphere_subset_closedBall hz)))
    have h_logDeriv_eq : ∀ m ≥ max N₀ 1, ∀ w ∈ ball w₀ (δ / 2),
        (1 / (m : ℂ)) * logDeriv (fun z : ℂ ↦ (P m).eval z) w =
          -(1 / (1 - w)) - (((m + 1 : ℕ) : ℂ) / (m : ℂ)) * (1 / (w * Complex.log w)) +
            (1 / (m : ℂ)) * (deriv (Q m) w / Q m w) := by
      intro m hm_max w hw
      have hm : m ≥ N₀ := le_trans (le_max_left _ _) hm_max
      have hw_cb : w ∈ closedBall w₀ δ :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hδ_pos.le)) hw
      have hw_disk := hcb_disk hw_cb
      have hw0' : w ≠ 0 := norm_pos_iff.mp hw_disk.1
      have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        have hlt := hw_disk.2.1; rw [← h1, norm_one] at hlt; exact lt_irrefl 1 hlt
      have hpr : poleRoot k w ≠ 0 := poleRoot_ne_zero hk hw_disk
      have hlog0 : Complex.log w ≠ 0 := fun h0 ↦ hpr (by simp [poleRoot, h0])
      have hQm0 : Q m w ≠ 0 := norm_pos_iff.mp ((half_pos hc₀_pos).trans_le (hQ_lb m hm w hw_cb))
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
      have hev_eq : (fun z : ℂ ↦ (P m).eval z) =ᶠ[𝓝 w]
          fun z : ℂ ↦ (m.factorial : ℂ) * ((1 - z) ^ m *
            ((poleRoot k z) ^ (-(m + 1 : ℤ)) * Q m z)) := by
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (half_le_self hδ_pos.le) hw)] with
          z hz
        rw [hQ_eq m z (ball_subset_closedBall hz)]; ring
      have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z) ^ m) w :=
        ((differentiableAt_id).const_sub 1).pow m
      have hd_pr : DifferentiableAt ℂ (poleRoot k) w :=
        (Complex.hasDerivAt_log hw_disk.2.2).differentiableAt.neg.div_const (k : ℂ)
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (poleRoot k z) ^ (-(m + 1 : ℤ))) w :=
        (differentiableAt_zpow.2 (Or.inl hpr)).comp w hd_pr
      have hd3 : DifferentiableAt ℂ (Q m) w :=
        (hQ_diff m).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (half_le_self hδ_pos.le) hw))
      have hmul1 : logDeriv (fun z : ℂ ↦ (1 - z) ^ m *
            ((poleRoot k z) ^ (-(m + 1 : ℤ)) * Q m z)) w =
          logDeriv (fun z : ℂ ↦ (1 - z) ^ m) w +
            logDeriv (fun z : ℂ ↦ (poleRoot k z) ^ (-(m + 1 : ℤ)) * Q m z) w :=
        logDeriv_fun_mul w (pow_ne_zero m hw1) (mul_ne_zero (zpow_ne_zero _ hpr) hQm0)
          hd1 (hd2.mul hd3)
      have hmul2 : logDeriv (fun z : ℂ ↦ (poleRoot k z) ^ (-(m + 1 : ℤ)) * Q m z) w =
          logDeriv (fun z : ℂ ↦ (poleRoot k z) ^ (-(m + 1 : ℤ))) w + logDeriv (Q m) w :=
        logDeriv_fun_mul w (zpow_ne_zero _ hpr) hQm0 hd2 hd3
      rw [(logDeriv_congr_nhds hev_eq).eq_of_nhds, logDeriv_const_mul _ _ hfac, hmul1, hmul2,
        logDeriv_fun_pow ((differentiableAt_id).const_sub 1) m,
        logDeriv_fun_zpow hd_pr (-(m + 1 : ℤ))]
      have hld_1w : logDeriv (fun z : ℂ ↦ 1 - z) w = -(1 / (1 - w)) := by
        rw [logDeriv_apply]
        have hderiv : deriv (fun z : ℂ ↦ 1 - z) w = -1 :=
          ((hasDerivAt_id w).const_sub (1 : ℂ)).deriv
        rw [hderiv]; ring
      have hld_pr : logDeriv (poleRoot k) w = 1 / (w * Complex.log w) := by
        rw [logDeriv_apply]
        have hderiv : deriv (poleRoot k) w = -w⁻¹ / (k : ℂ) := by
          have hd := ((Complex.hasDerivAt_log hw_disk.2.2).neg.div_const (k : ℂ)).deriv
          exact hd
        rw [hderiv, poleRoot]
        field_simp [hkC, hw0', hlog0]
      have hld_Q : logDeriv (Q m) w = deriv (Q m) w / Q m w := rfl
      rw [hld_1w, hld_pr, hld_Q]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hmC, hw1, hw0', hlog0, hQm0]
      ring
    have hwl_cont : ContinuousOn (fun w : ℂ ↦ 1 / (w * Complex.log w)) (closedBall w₀ δ) := by
      refine continuousOn_const.div (continuousOn_id.mul
        (ContinuousOn.clog continuousOn_id fun w hw ↦ (hcb_disk hw).2.2)) fun w hw ↦ ?_
      have hw_disk := hcb_disk hw
      exact mul_ne_zero (norm_pos_iff.mp hw_disk.1) fun h0 ↦
        poleRoot_ne_zero hk hw_disk (by simp [poleRoot, h0])
    obtain ⟨w_l, _, hw_l⟩ := (isCompact_closedBall w₀ δ).exists_isMaxOn
      (nonempty_closedBall.mpr hδ_pos.le) (continuous_norm.comp_continuousOn hwl_cont)
    set L₀ : ℝ := ‖1 / (w_l * Complex.log w_l)‖
    have h_ub_tendsto : Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * L₀ + (1 / (m : ℝ)) * (((C₀ + r₀ * M) / (δ / 2)) / (c₀ / 2)))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun m : ℕ ↦ (1 / (m : ℝ)) * L₀) atTop (𝓝 0) := by
        simpa using hdiv.mul_const L₀
      have h2 : Tendsto (fun m : ℕ ↦
          (1 / (m : ℝ)) * (((C₀ + r₀ * M) / (δ / 2)) / (c₀ / 2))) atTop (𝓝 0) := by
        simpa using hdiv.mul_const (((C₀ + r₀ * M) / (δ / 2)) / (c₀ / 2))
      simpa using h1.add h2
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_ub_tendsto.eventually (eventually_lt_nhds hε))
    rw [eventually_atTop]
    refine ⟨max (max N₀ 1) N₁, fun m hm w hw ↦ ?_⟩
    have hm_max : m ≥ max N₀ 1 := le_trans (le_max_left _ _) hm
    have hm0 : m ≥ N₀ := le_trans (le_max_left _ _) hm_max
    have hm1 : m ≥ N₁ := le_trans (le_max_right _ _) hm
    have hw_cb : w ∈ closedBall w₀ δ :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hδ_pos.le)) hw
    rw [dist_eq_norm, norm_sub_rev, h_logDeriv_eq m hm_max w hw]
    have hdiff_eq : (-(1 / (1 - w)) - (((m + 1 : ℕ) : ℂ) / (m : ℂ)) * (1 / (w * Complex.log w)) +
          (1 / (m : ℂ)) * (deriv (Q m) w / Q m w)) -
        (-(1 / (1 - w)) - 1 / (w * Complex.log w)) =
        -(1 / (m : ℂ)) * (1 / (w * Complex.log w)) + (1 / (m : ℂ)) * (deriv (Q m) w / Q m w) := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hmC]; ring
    rw [hdiff_eq]
    have hterm1 : ‖-(1 / (m : ℂ)) * (1 / (w * Complex.log w))‖ ≤ (1 / (m : ℝ)) * L₀ := by
      rw [norm_mul, norm_neg, one_div, norm_inv, Complex.norm_natCast, ← one_div]
      exact mul_le_mul_of_nonneg_left (hw_l hw_cb) (by positivity)
    have hterm2 : ‖(1 / (m : ℂ)) * (deriv (Q m) w / Q m w)‖ ≤
        (1 / (m : ℝ)) * (((C₀ + r₀ * M) / (δ / 2)) / (c₀ / 2)) := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← one_div, norm_div]
      refine mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) (hQ_deriv_bound m w hw) (half_pos hc₀_pos)
          (hQ_lb m hm0 w hw_cb))
        (by positivity)
    exact (norm_add_le _ _).trans_lt ((add_le_add hterm1 hterm2).trans_lt (hN₁ m hm1))

/-- Locally uniform quotient asymptotic
$\frac{1}{m}\frac{A_{m+1}(w)}{A_m(w)} \to \frac{1-w}{-\log w}$
on $D^* \setminus \{0\}$ (`article4.tex`, line 1858). -/
theorem tendstoLocallyUniformlyOn_eulerianAPoly_ratio :
    TendstoLocallyUniformlyOn
      (fun (m : ℕ) (w : ℂ) ↦
        (1 / (m : ℂ)) * ((eulerianAPoly ℂ (m + 1)).eval w / (eulerianAPoly ℂ m).eval w))
      (fun w : ℂ ↦ (1 - w) / (-Complex.log w)) atTop puncturedSlitDisk := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun w₀ hw₀ ↦ ?_
  obtain ⟨r, hr, _, hratio, _⟩ := eulerian_ratio_and_logDeriv_local le_rfl (eulerianAPoly ℂ)
    (fun hw1 m ↦ by simpa only [Nat.cast_one, one_mul] using iteratedDeriv_eulerianAPoly_egf hw1 m)
    hw₀
  exact ⟨ball w₀ r, nhdsWithin_le_nhds (ball_mem_nhds w₀ hr), by simpa using hratio⟩

/-- Locally uniform quotient asymptotic
$\frac{1}{m}\frac{B_{m+1}(w)}{B_m(w)} \to \frac{2(1-w)}{-\log w}$
on $D^* \setminus \{0\}$ (`article4.tex`, line 1864). -/
theorem tendstoLocallyUniformlyOn_eulerianBPoly_ratio :
    TendstoLocallyUniformlyOn
      (fun (m : ℕ) (w : ℂ) ↦
        (1 / (m : ℂ)) * ((eulerianBPoly ℂ (m + 1)).eval w / (eulerianBPoly ℂ m).eval w))
      (fun w : ℂ ↦ 2 * (1 - w) / (-Complex.log w)) atTop puncturedSlitDisk := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun w₀ hw₀ ↦ ?_
  obtain ⟨r, hr, _, hratio, _⟩ := eulerian_ratio_and_logDeriv_local (by norm_num) (eulerianBPoly ℂ)
    (fun hw1 m ↦ iteratedDeriv_eulerianBPoly_egf hw1 m) hw₀
  exact ⟨ball w₀ r, nhdsWithin_le_nhds (ball_mem_nhds w₀ hr), by simpa using hratio⟩

/-- Locally uniform logarithmic-derivative asymptotic
$\frac{1}{m}\frac{A_m'(w)}{A_m(w)} \to -\frac{1}{1 - w} - \frac{1}{w \log w}$
on $D^* \setminus \{0\}$. -/
theorem tendstoLocallyUniformlyOn_eulerianAPoly_logDeriv :
    TendstoLocallyUniformlyOn
      (fun (m : ℕ) (w : ℂ) ↦ (1 / (m : ℂ)) * logDeriv (fun z : ℂ ↦ (eulerianAPoly ℂ m).eval z) w)
      (fun w : ℂ ↦ -(1 / (1 - w)) - 1 / (w * Complex.log w)) atTop puncturedSlitDisk := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun w₀ hw₀ ↦ ?_
  obtain ⟨r, hr, _, _, hld⟩ := eulerian_ratio_and_logDeriv_local le_rfl (eulerianAPoly ℂ)
    (fun hw1 m ↦ by simpa only [Nat.cast_one, one_mul] using iteratedDeriv_eulerianAPoly_egf hw1 m)
    hw₀
  exact ⟨ball w₀ r, nhdsWithin_le_nhds (ball_mem_nhds w₀ hr), hld⟩

/-- Locally uniform logarithmic-derivative asymptotic
$\frac{1}{m}\frac{B_m'(w)}{B_m(w)} \to -\frac{1}{1 - w} - \frac{1}{w \log w}$
on $D^* \setminus \{0\}$. -/
theorem tendstoLocallyUniformlyOn_eulerianBPoly_logDeriv :
    TendstoLocallyUniformlyOn
      (fun (m : ℕ) (w : ℂ) ↦ (1 / (m : ℂ)) * logDeriv (fun z : ℂ ↦ (eulerianBPoly ℂ m).eval z) w)
      (fun w : ℂ ↦ -(1 / (1 - w)) - 1 / (w * Complex.log w)) atTop puncturedSlitDisk := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun w₀ hw₀ ↦ ?_
  obtain ⟨r, hr, _, _, hld⟩ := eulerian_ratio_and_logDeriv_local (by norm_num) (eulerianBPoly ℂ)
    (fun hw1 m ↦ iteratedDeriv_eulerianBPoly_egf hw1 m) hw₀
  exact ⟨ball w₀ r, nhdsWithin_le_nhds (ball_mem_nhds w₀ hr), hld⟩

end EulerianCauchyAsymptotics

end Papers.arxiv_2604_13117
