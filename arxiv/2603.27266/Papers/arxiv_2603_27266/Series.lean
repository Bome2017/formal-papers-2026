module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Domain of Convergence and Multivariate Series Definitions

This module formalizes the foundational Section 1 definitions of Pawan Singh Mehta,
*A note on the multiple zeta functions and their variants at identical arguments*
(`arXiv:2603.27266`):
* the open domain of convergence $U_r \subset \mathbb{C}^r$ (`Papers.arxiv_2603_27266.mzfDomain`);
* the depth-$1$ multiple $t$-function $t(s) = (1 - 2^{-s}) \zeta(s)$ (`mtfFun`) and its Dirichlet
  series representation for $\Re(s) > 1$;
* the multivariate series `mzfSeries`, `mzsfSeries`, `mtfSeries`, and `mtsfSeries` for $\zeta_r$,
  $\zeta_r^\star$, $t_r$, and $t_r^\star$, together with their depth-$0$ and depth-$1$ evaluations.

## Main declarations

- `Papers.arxiv_2603_27266.mzfDomain`, `Papers.arxiv_2603_27266.mzfDomain_def`,
  `Papers.arxiv_2603_27266.mem_mzfDomain_iff`, `Papers.arxiv_2603_27266.isOpen_mzfDomain`,
  `Papers.arxiv_2603_27266.mem_mzfDomain_of_one_lt_re`,
  `Papers.arxiv_2603_27266.mem_mzfDomain_const_iff`: open domain $U_r \subset \mathbb{C}^r$.
- `Papers.arxiv_2603_27266.mtfFun`, `Papers.arxiv_2603_27266.mtfFun_def`,
  `Papers.arxiv_2603_27266.mtfFun_zero`,
  `Papers.arxiv_2603_27266.mtfFun_neg_two_mul_nat_add_one`,
  `Papers.arxiv_2603_27266.differentiableAt_mtfFun`,
  `Papers.arxiv_2603_27266.mtfFun_eq_tsum_of_one_lt_re`,
  `Papers.arxiv_2603_27266.hasSum_mtfFun_of_one_lt_re`: depth-$1$ multiple $t$-function $t(s)$.
- `Papers.arxiv_2603_27266.mzfSeries`, `Papers.arxiv_2603_27266.mzsfSeries`,
  `Papers.arxiv_2603_27266.mtfSeries`, `Papers.arxiv_2603_27266.mtsfSeries` (with `_def`,
  `*_zero`, `*_one` lemmas) and `Papers.arxiv_2603_27266.summable_norm_riemannZeta_terms`.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`
(Section 1, lines 80–110):
- Domain $U_r$ (lines 85–88): `mzfDomain` and API.
- Depth-$r$ series and depth-$0$/depth-$1$ conventions (lines 81–107): `mzfSeries`, `mzsfSeries`,
  `mtfSeries`, `mtsfSeries`, `mtfFun`.

## Formalization Notes

None for these Section 1 definitions.
-/

@[expose] public section

open Filter Finset

namespace Papers.arxiv_2603_27266

section Definitions

/-- Open domain of convergence
$U_r = \{(s_1, \dots, s_r) \in \mathbb{C}^r : \Re(s_1 + \cdots + s_i) > i \text{ for all }
1 \le i \le r\}$ for the depth-$r$ multiple zeta and multiple $t$-series. -/
def mzfDomain (r : ℕ) : Set (Fin r → ℂ) :=
  { s | ∀ i : Fin r, (i.1 + 1 : ℝ) < ∑ j : Fin r with j ≤ i, (s j).re }

/-- Definitional unfolding of `mzfDomain`. -/
theorem mzfDomain_def (r : ℕ) :
    mzfDomain r = { s | ∀ i : Fin r, (i.1 + 1 : ℝ) < ∑ j : Fin r with j ≤ i, (s j).re } :=
  rfl

/-- Membership characterization for `mzfDomain`. -/
@[simp, grind =]
theorem mem_mzfDomain_iff {r : ℕ} {s : Fin r → ℂ} :
    s ∈ mzfDomain r ↔ ∀ i : Fin r, (i.1 + 1 : ℝ) < ∑ j : Fin r with j ≤ i, (s j).re :=
  Iff.rfl

/-- For every $r \in \mathbb{N}$, the domain $U_r \subset \mathbb{C}^r$ is open. -/
theorem isOpen_mzfDomain (r : ℕ) : IsOpen (mzfDomain r) := by
  rw [mzfDomain_def, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  refine continuous_finsetSum _ fun j _ ↦ Complex.continuous_re.comp (continuous_apply j)

/-- Any tuple $s : \mathrm{Fin}\,r \to \mathbb{C}$ satisfying $\Re(s_i) > 1$ for every $i$ belongs
to `mzfDomain`. -/
theorem mem_mzfDomain_of_one_lt_re {r : ℕ} {s : Fin r → ℂ} (hs : ∀ i : Fin r, 1 < (s i).re) :
    s ∈ mzfDomain r := by
  rw [mem_mzfDomain_iff]
  intro i
  have hlt : ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ i), (1 : ℝ) <
      ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j ≤ i), (s j).re :=
    Finset.sum_lt_sum (fun j _ ↦ (hs j).le) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩,
      hs i⟩
  have hcard : (Finset.univ.filter (fun j : Fin r ↦ j ≤ i)).card = i.1 + 1 := by
    have himg : Finset.univ.filter (fun j : Fin r ↦ j ≤ i) =
        Finset.image (fun k : Fin (i.1 + 1) ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 i.2⟩) Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.le_def,
        Fin.ext_iff]
      refine ⟨fun hj ↦ ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩, ?_⟩
      rintro ⟨k, hkj⟩
      exact Nat.le_of_lt_succ (hkj ▸ k.2)
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add, Nat.cast_one] using hlt

/-- For a positive depth $1 \le r$, a constant tuple $(s, \dots, s)$ lies in
`mzfDomain` if and only if $1 < \Re(s)$. -/
theorem mem_mzfDomain_const_iff {r : ℕ} (hr : 1 ≤ r) (s : ℂ) :
    (fun _ : Fin r ↦ s) ∈ mzfDomain r ↔ 1 < s.re := by
  refine ⟨fun h ↦ ?_, fun hs ↦ mem_mzfDomain_of_one_lt_re fun _ ↦ hs⟩
  have h0 := (mem_mzfDomain_iff.mp h) ⟨0, hr⟩
  have hfilt : (Finset.univ.filter fun j : Fin r ↦ j ≤ ⟨0, hr⟩) = {⟨0, hr⟩} := by
    ext j
    simp [Fin.ext_iff, Fin.le_def]
  simpa [hfilt] using h0

/-- The depth-$1$ multiple $t$-function $t(s) = (1 - 2^{-s})\,\zeta(s)$, analytically continued to
all of $\mathbb{C}$ via `riemannZeta`. -/
noncomputable def mtfFun (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-s)) * riemannZeta s

/-- Definitional formula for `mtfFun`. -/
theorem mtfFun_def (s : ℂ) : mtfFun s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s :=
  rfl

/-- At $s = 0$, `mtfFun` vanishes: $t(0) = 0$. -/
@[simp, grind =]
theorem mtfFun_zero : mtfFun 0 = 0 := by
  simp [mtfFun]

/-- The trivial zeros of `mtfFun` at negative even integers $-2(n + 1)$. -/
@[simp, grind =]
theorem mtfFun_neg_two_mul_nat_add_one (n : ℕ) : mtfFun (-(2 * (n + 1))) = 0 := by
  rw [mtfFun_def, ← neg_mul, riemannZeta_neg_two_mul_nat_add_one n, mul_zero]

/-- `mtfFun` is complex differentiable away from $s = 1$. -/
theorem differentiableAt_mtfFun {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ mtfFun s := by
  have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z)) s := by
    refine DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl two_ne_zero)
  exact (differentiableAt_const 1 |>.sub hpow).mul (differentiableAt_riemannZeta hs)

/-- Convergent multivariate series defining the depth-$r$ multiple zeta function
$\zeta_r(s_1, \dots, s_r) = \sum_{n_1 > \dots > n_r \ge 1} n_1^{-s_1} \cdots n_r^{-s_r}$,
indexed by strictly antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via $n_i = n(i) + 1$. -/
noncomputable def mzfSeries {r : ℕ} (s : Fin r → ℂ) : ℂ :=
  ∑' n : {n : Fin r → ℕ // StrictAnti n}, ∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹

/-- Definitional series expansion of `mzfSeries`. -/
theorem mzfSeries_def {r : ℕ} (s : Fin r → ℂ) :
    mzfSeries s =
      ∑' n : {n : Fin r → ℕ // StrictAnti n}, ∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹ :=
  rfl

/-- Convergent multivariate series defining the depth-$r$ multiple zeta-star function
$\zeta_r^\star(s_1, \dots, s_r) = \sum_{n_1 \ge \dots \ge n_r \ge 1} n_1^{-s_1} \cdots n_r^{-s_r}$,
indexed by antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via $n_i = n(i) + 1$. -/
noncomputable def mzsfSeries {r : ℕ} (s : Fin r → ℂ) : ℂ :=
  ∑' n : {n : Fin r → ℕ // Antitone n}, ∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹

/-- Definitional series expansion of `mzsfSeries`. -/
theorem mzsfSeries_def {r : ℕ} (s : Fin r → ℂ) :
    mzsfSeries s =
      ∑' n : {n : Fin r → ℕ // Antitone n}, ∏ i : Fin r, ((n.1 i + 1 : ℂ) ^ s i)⁻¹ :=
  rfl

/-- Convergent multivariate series defining the depth-$r$ multiple $t$-function
$t_r(s_1, \dots, s_r) = \sum_{n_1 > \dots > n_r \ge 1} (2n_1 - 1)^{-s_1} \cdots
(2n_r - 1)^{-s_r}$, indexed by strictly antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$
via $2n_i - 1 = 2n(i) + 1$. -/
noncomputable def mtfSeries {r : ℕ} (s : Fin r → ℂ) : ℂ :=
  ∑' n : {n : Fin r → ℕ // StrictAnti n}, ∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹

/-- Definitional series expansion of `mtfSeries`. -/
theorem mtfSeries_def {r : ℕ} (s : Fin r → ℂ) :
    mtfSeries s =
      ∑' n : {n : Fin r → ℕ // StrictAnti n}, ∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹ :=
  rfl

/-- Convergent multivariate series defining the depth-$r$ multiple $t$-star function
$t_r^\star(s_1, \dots, s_r) = \sum_{n_1 \ge \dots \ge n_r \ge 1} (2n_1 - 1)^{-s_1} \cdots
(2n_r - 1)^{-s_r}$, indexed by antitone tuples $n : \mathrm{Fin}\,r \to \mathbb{N}$ via
$2n_i - 1 = 2n(i) + 1$. -/
noncomputable def mtsfSeries {r : ℕ} (s : Fin r → ℂ) : ℂ :=
  ∑' n : {n : Fin r → ℕ // Antitone n}, ∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹

/-- Definitional series expansion of `mtsfSeries`. -/
theorem mtsfSeries_def {r : ℕ} (s : Fin r → ℂ) :
    mtsfSeries s =
      ∑' n : {n : Fin r → ℕ // Antitone n}, ∏ i : Fin r, (((2 * n.1 i + 1 : ℕ) : ℂ) ^ s i)⁻¹ :=
  rfl

/-- In depth $0$, `mzfSeries` evaluates to $\zeta_0(\varnothing) = 1$. -/
@[simp, grind =]
theorem mzfSeries_zero (s : Fin 0 → ℂ) : mzfSeries s = 1 := by
  rw [mzfSeries_def, ← MultipleZeta.strictAntiFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp

/-- In depth $0$, `mzsfSeries` evaluates to $\zeta_0^\star(\varnothing) = 1$. -/
@[simp, grind =]
theorem mzsfSeries_zero (s : Fin 0 → ℂ) : mzsfSeries s = 1 := by
  rw [mzsfSeries_def, ← MultipleZeta.antitoneFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp

/-- In depth $0$, `mtfSeries` evaluates to $t_0(\varnothing) = 1$. -/
@[simp, grind =]
theorem mtfSeries_zero (s : Fin 0 → ℂ) : mtfSeries s = 1 := by
  rw [mtfSeries_def, ← MultipleZeta.strictAntiFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp

/-- In depth $0$, `mtsfSeries` evaluates to $t_0^\star(\varnothing) = 1$. -/
@[simp, grind =]
theorem mtsfSeries_zero (s : Fin 0 → ℂ) : mtsfSeries s = 1 := by
  rw [mtsfSeries_def, ← MultipleZeta.antitoneFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp

private lemma norm_natCast_succ_cpow_inv (m : ℕ) (s : ℂ) :
    ‖((m + 1 : ℂ) ^ s)⁻¹‖ = ((m : ℝ) + 1) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcast : (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_inv, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le]

/-- Absolute summability of the Riemann zeta Dirichlet series $\sum_{n=0}^\infty (n + 1)^{-s}$
for $1 < \Re(s)$. -/
theorem summable_norm_riemannZeta_terms {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ s)⁻¹‖) := by
  have h := (Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)
  refine (h.comp_injective (add_left_injective 1)).congr fun n ↦ ?_
  rw [Function.comp_apply, norm_natCast_succ_cpow_inv, Nat.cast_add, Nat.cast_one]

/-- The odd reciprocal Dirichlet series $\sum_{k=0}^\infty (2k + 1)^{-s}$ has sum `mtfFun s` for
$1 < \Re(s)$. -/
theorem hasSum_mtfFun_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹) (mtfFun s) := by
  let f : ℕ → ℂ := fun n ↦ ((n + 1 : ℂ) ^ s)⁻¹
  have hf_sum : Summable f := (summable_norm_riemannZeta_terms hs).of_norm
  have hsum_nat : HasSum f (riemannZeta s) := by
    have hts : riemannZeta s = ∑' n : ℕ, f n := by
      simpa only [f, one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
    exact hts ▸ hf_sum.hasSum
  have hev : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf_sum.comp_injective (fun _ _ h ↦ by omega)
  have hod : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf_sum.comp_injective (fun _ _ h ↦ by omega)
  have hsum_eq : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = riemannZeta s := by
    rw [← hsum_nat.tsum_eq]
    exact tsum_even_add_odd hev hod
  have hod_eq : (∑' k : ℕ, f (2 * k + 1)) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [← hsum_nat.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hmul : (↑(2 * k + 1) + 1 : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    dsimp only [f]
    rw [hmul, Complex.natCast_mul_natCast_cpow, mul_inv, Complex.cpow_neg, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one, mul_comm]
  have hev_eq : (∑' k : ℕ, f (2 * k)) = mtfFun s := by
    rw [mtfFun_def]
    linear_combination hsum_eq - hod_eq
  have hev_fn : (fun k : ℕ ↦ f (2 * k)) = fun k : ℕ ↦ (((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹ := by
    funext k
    dsimp only [f]
    push_cast; rfl
  rw [hev_fn] at hev hev_eq
  exact hev_eq ▸ hev.hasSum

/-- For $1 < \Re(s)$, `mtfFun` equals the odd reciprocal Dirichlet series
$\sum_{k=0}^\infty (2k + 1)^{-s}$. -/
theorem mtfFun_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    mtfFun s = ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℂ) ^ s)⁻¹ :=
  (hasSum_mtfFun_of_one_lt_re hs).tsum_eq.symm

/-- In depth $1$, `mzfSeries` agrees with `riemannZeta` for $1 < \Re(s_0)$. -/
theorem mzfSeries_one (s : Fin 1 → ℂ) (hs : 1 < (s 0).re) :
    mzfSeries s = riemannZeta (s 0) := by
  rw [mzfSeries_def, ← MultipleZeta.strictAntiFinOneEquiv.symm.tsum_eq,
    zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  simp [one_div]

/-- In depth $1$, `mzsfSeries` agrees with `riemannZeta` for $1 < \Re(s_0)$. -/
theorem mzsfSeries_one (s : Fin 1 → ℂ) (hs : 1 < (s 0).re) :
    mzsfSeries s = riemannZeta (s 0) := by
  rw [mzsfSeries_def, ← MultipleZeta.antitoneFinOneEquiv.symm.tsum_eq,
    zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  simp [one_div]

/-- In depth $1$, `mtfSeries` agrees with `mtfFun` for $1 < \Re(s_0)$. -/
theorem mtfSeries_one (s : Fin 1 → ℂ) (hs : 1 < (s 0).re) :
    mtfSeries s = mtfFun (s 0) := by
  rw [mtfSeries_def, ← MultipleZeta.strictAntiFinOneEquiv.symm.tsum_eq,
    mtfFun_eq_tsum_of_one_lt_re hs]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- In depth $1$, `mtsfSeries` agrees with `mtfFun` for $1 < \Re(s_0)$. -/
theorem mtsfSeries_one (s : Fin 1 → ℂ) (hs : 1 < (s 0).re) :
    mtsfSeries s = mtfFun (s 0) := by
  rw [mtsfSeries_def, ← MultipleZeta.antitoneFinOneEquiv.symm.tsum_eq,
    mtfFun_eq_tsum_of_one_lt_re hs]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

end Definitions

end Papers.arxiv_2603_27266
