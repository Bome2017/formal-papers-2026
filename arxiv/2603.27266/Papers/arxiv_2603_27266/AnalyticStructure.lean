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

public import PaperLib.Analysis.Complex.IsolatedSingularity
public import Mathlib.Analysis.Meromorphic.Basic
public import Papers.arxiv_2603_27266.BellIdentities

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Papers.arxiv_2603_27266.BellProperties
import TauCeti.Geometry.Manifold.Connected
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Analytic Regularity, Global Meromorphicity, Uniqueness, and Nonvanishing of $\zeta_m(1/k)$

This module establishes the global complex-analytic properties of `mzfDiag`, `mzsfDiag`, `mtfDiag`,
and `mtsfDiag`, together with the nonvanishing of $\zeta_m(1/k)$ needed for the singularity analysis
of Remark `\label{rmk-MMT}` in Pawan Singh Mehta, *A note on the multiple zeta functions and their
variants at identical arguments* (`arXiv:2603.27266`):
* **Regular locus `mzfDiagRegularSet r`**: open and connected complement
  $\mathbb{C} \setminus \{1/k : 1 \le k \le r\}$, containing $\{s : 1 < \Re(s)\}$ and all
  non-positive integers;
* **Analyticity and global meromorphicity**: complex analyticity of all four continuations on
  `mzfDiagRegularSet r`, global `MeromorphicOn` across all of $\mathbb{C}$, and uniqueness of
  analytic continuation from $\Re(s) > 1$;
* **Removability away from $\{1/k : 1 \le k \le r\}$**: absence of poles outside
  $\{1/k : 1 \le k \le r\}$;
* **Conjugation symmetry, reality, and nonvanishing of $\zeta_m(1/k)$ ($0 \le m < k$)**:
  $\zeta_r(\overline{s}) = \overline{\zeta_r(s)}$, reality on $\mathbb{R}$ and at $1/k$, strict
  sign $(-1)^m \Re\,\zeta_m(1/k) > 0$, and $\zeta_m(1/k) \neq 0$.

## Main declarations

- `Papers.arxiv_2603_27266.mzfDiagRegularSet`, `mzfDiagRegularSet_def`,
  `mem_mzfDiagRegularSet_iff`, `mem_mzfDiagRegularSet_iff_forall_ne`,
  `isOpen_mzfDiagRegularSet`, `isConnected_mzfDiagRegularSet`,
  `mem_mzfDiagRegularSet_of_one_lt_re`, `neg_natCast_mem_mzfDiagRegularSet`: the regular locus
  $\mathbb{C} \setminus \{1/k : 1 \le k \le r\}$.
- `Papers.arxiv_2603_27266.differentiableOn_mzfDiag`, `analyticOnNhd_mzfDiag`,
  `differentiableOn_mzsfDiag`, `analyticOnNhd_mzsfDiag`, `differentiableOn_mtfDiag`,
  `analyticOnNhd_mtfDiag`, `differentiableOn_mtsfDiag`, `analyticOnNhd_mtsfDiag`,
  `meromorphicOn_mzfDiag`, `meromorphicOn_mzsfDiag`, `meromorphicOn_mtfDiag`,
  `meromorphicOn_mtsfDiag`, `eqOn_mzfDiag_of_analyticOnNhd`, `eqOn_mzsfDiag_of_analyticOnNhd`,
  `eqOn_mtfDiag_of_analyticOnNhd`, `eqOn_mtsfDiag_of_analyticOnNhd`: analyticity, global
  meromorphicity, and uniqueness of analytic continuation.
- `Papers.arxiv_2603_27266.isRemovableSingularityAt_mzfDiag_of_mem_regularSet`,
  `Papers.arxiv_2603_27266.not_isPoleAt_mzfDiag_of_mem_regularSet`,
  `Papers.arxiv_2603_27266.not_isPoleAt_mzfDiag_of_forall_ne`: absence of poles outside
  $\{1/k : 1 \le k \le r\}$.
- `Papers.arxiv_2603_27266.mzfDiag_conj`, `mzfDiag_ofReal_im_eq_zero`,
  `mzfDiag_inv_natCast_im_eq_zero`, `zero_lt_neg_one_pow_mul_mzfDiag_inv_natCast_re`,
  `mzfDiag_inv_natCast_ne_zero`: conjugation symmetry, reality, strict sign, and nonvanishing of
  $\zeta_m(1/k)$.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Remark on meromorphic extensions (lines 223–225): `mzfDiagRegularSet`, `analyticOnNhd_*`,
  `meromorphicOn_*`, `eqOn_*_of_analyticOnNhd`, `neg_natCast_mem_mzfDiagRegularSet`.
- Proof of Remark `\label{rmk-MMT}` (lines 443–444 and 456–460):
  `isRemovableSingularityAt_mzfDiag_of_mem_regularSet`, `not_isPoleAt_mzfDiag_of_forall_ne`,
  `mzfDiag_inv_natCast_im_eq_zero`, `zero_lt_neg_one_pow_mul_mzfDiag_inv_natCast_re`,
  `mzfDiag_inv_natCast_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset PaperLib
open scoped Topology

namespace Papers.arxiv_2603_27266

/-! ### Regularity, Global Meromorphicity, and Uniqueness of Continuation -/

section MeromorphicityAndUniqueness

/-- Regular locus $\mathbb{C} \setminus \{1/k : 1 \le k \le r\}$ where the depth-$r$ diagonal
continuations have no poles. -/
def mzfDiagRegularSet (r : ℕ) : Set ℂ :=
  { s : ℂ | ∀ k ∈ Finset.Icc 1 r, (k : ℂ) * s ≠ 1 }

/-- Definitional unfolding of `mzfDiagRegularSet`. -/
theorem mzfDiagRegularSet_def (r : ℕ) :
    mzfDiagRegularSet r = { s : ℂ | ∀ k ∈ Finset.Icc 1 r, (k : ℂ) * s ≠ 1 } :=
  rfl

/-- Membership characterization for `mzfDiagRegularSet`. -/
@[simp, grind =]
theorem mem_mzfDiagRegularSet_iff {r : ℕ} {s : ℂ} :
    s ∈ mzfDiagRegularSet r ↔ ∀ k ∈ Finset.Icc 1 r, (k : ℂ) * s ≠ 1 :=
  Iff.rfl

/-- Membership characterization for `mzfDiagRegularSet r` in terms of $s \neq 1/k$ for all
$1 \le k \le r$. -/
theorem mem_mzfDiagRegularSet_iff_forall_ne {r : ℕ} {s : ℂ} :
    s ∈ mzfDiagRegularSet r ↔ ∀ k ∈ Finset.Icc 1 r, s ≠ 1 / (k : ℂ) := by
  rw [mem_mzfDiagRegularSet_iff]
  refine forall₂_congr fun k hk ↦ ?_
  have hk0 : (k : ℂ) ≠ 0 := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hmul heq
    apply hmul
    rw [heq, mul_one_div_cancel hk0]
  · intro hne hmul
    apply hne
    exact eq_one_div_of_mul_eq_one_right hmul

private lemma mzfDiagRegularSet_eq_compl_image (r : ℕ) :
    mzfDiagRegularSet r =
      (((Finset.Icc 1 r).image (fun k : ℕ ↦ (k : ℂ)⁻¹) : Finset ℂ) : Set ℂ)ᶜ := by
  ext s
  simp only [mem_mzfDiagRegularSet_iff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_Icc, not_exists, not_and]
  constructor
  · intro hs k hk hks
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hs k hk (by rw [← hks, mul_inv_cancel₀ hk0])
  · intro hs k hk hks
    exact hs k hk (eq_inv_of_mul_eq_one_right hks).symm

/-- For every $r \in \mathbb{N}$, `mzfDiagRegularSet r` is open in $\mathbb{C}$. -/
theorem isOpen_mzfDiagRegularSet (r : ℕ) : IsOpen (mzfDiagRegularSet r) := by
  rw [mzfDiagRegularSet_eq_compl_image]
  exact Finset.finite_toSet _ |>.isClosed.isOpen_compl

/-- For every $r \in \mathbb{N}$, `mzfDiagRegularSet r` is connected in $\mathbb{C}$. -/
theorem isConnected_mzfDiagRegularSet (r : ℕ) : IsConnected (mzfDiagRegularSet r) := by
  rw [mzfDiagRegularSet_eq_compl_image]
  exact TauCeti.isConnected_compl_of_finite_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
    (Finset.finite_toSet _)

/-- Any $s \in \mathbb{C}$ with $1 < \Re(s)$ lies in `mzfDiagRegularSet r`. -/
theorem mem_mzfDiagRegularSet_of_one_lt_re (r : ℕ) {s : ℂ} (hs : 1 < s.re) :
    s ∈ mzfDiagRegularSet r := by
  rw [mem_mzfDiagRegularSet_iff]
  intro k hk hmul
  rw [Finset.mem_Icc] at hk
  have hre := congrArg Complex.re hmul
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hlt : (1 : ℝ) < (k : ℝ) * s.re :=
    lt_of_lt_of_le hs (le_mul_of_one_le_left (by linarith) hk_ge)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.one_re] at hre
  linarith

/-- Every non-positive integer $-n \le 0$ lies in `mzfDiagRegularSet r`. -/
theorem neg_natCast_mem_mzfDiagRegularSet (r n : ℕ) :
    (-(n : ℂ)) ∈ mzfDiagRegularSet r := by
  rw [mem_mzfDiagRegularSet_iff]
  intro k hk hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.neg_re,
    Complex.neg_im, zero_mul, neg_zero, sub_zero, Complex.one_re] at hre
  have hnonpos : (k : ℝ) * -(n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (neg_nonpos.mpr (Nat.cast_nonneg n))
  linarith

private lemma differentiableOn_expCompleteBellPoly {r : ℕ} {U : Set ℂ} {x : ℕ → ℂ → ℂ}
    (hx : ∀ m ∈ Finset.Icc 1 r, ∀ s ∈ U, DifferentiableAt ℂ (x m) s) :
    DifferentiableOn ℂ (fun s ↦ expCompleteBellPoly r (fun m ↦ x m s)) U := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  simp_rw [expCompleteBellPoly_eq_sum_weightPartitions]
  refine DifferentiableAt.fun_sum fun c _ ↦ ?_
  refine (differentiableAt_const _).mul ?_
  exact (HasFDerivAt.finsetProd (𝕜 := ℂ) (g := fun i z ↦ x (i.1 + 1) z ^ c i) fun i _ ↦
    ((hx (i.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩) s hs).pow
      (c i)).hasFDerivAt).differentiableAt

private lemma differentiableAt_riemannZeta_mul {m : ℕ} {r : ℕ} {s : ℂ}
    (hm : m ∈ Finset.Icc 1 r) (hs : s ∈ mzfDiagRegularSet r) :
    DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta ((m : ℂ) * z)) s := by
  have hne : (m : ℂ) * s ≠ 1 := mem_mzfDiagRegularSet_iff.mp hs m hm
  exact (differentiableAt_riemannZeta hne).comp s
    ((differentiableAt_const _).mul differentiableAt_id)

private lemma differentiableAt_mtfFun_mul {m : ℕ} {r : ℕ} {s : ℂ}
    (hm : m ∈ Finset.Icc 1 r) (hs : s ∈ mzfDiagRegularSet r) :
    DifferentiableAt ℂ (fun z : ℂ ↦ mtfFun ((m : ℂ) * z)) s := by
  have hne : (m : ℂ) * s ≠ 1 := mem_mzfDiagRegularSet_iff.mp hs m hm
  exact (differentiableAt_mtfFun hne).comp s ((differentiableAt_const _).mul differentiableAt_id)

/-- `mzfDiag r` is complex differentiable on `mzfDiagRegularSet r`. -/
theorem differentiableOn_mzfDiag (r : ℕ) :
    DifferentiableOn ℂ (mzfDiag r) (mzfDiagRegularSet r) := by
  rw [show mzfDiag r = fun s ↦ ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)))
    from funext (mzfDiag_def r)]
  refine (differentiableOn_const _).mul (differentiableOn_expCompleteBellPoly fun m hm s hs ↦ ?_)
  exact ((differentiableAt_const _).mul (differentiableAt_riemannZeta_mul hm hs)).neg

/-- `mzsfDiag r` is complex differentiable on `mzfDiagRegularSet r`. -/
theorem differentiableOn_mzsfDiag (r : ℕ) :
    DifferentiableOn ℂ (mzsfDiag r) (mzfDiagRegularSet r) := by
  rw [show mzsfDiag r = fun s ↦ ((1 : ℂ) / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))
    from funext (mzsfDiag_def r)]
  refine (differentiableOn_const _).mul (differentiableOn_expCompleteBellPoly fun m hm s hs ↦ ?_)
  exact (differentiableAt_const _).mul (differentiableAt_riemannZeta_mul hm hs)

/-- `mtfDiag r` is complex differentiable on `mzfDiagRegularSet r`. -/
theorem differentiableOn_mtfDiag (r : ℕ) :
    DifferentiableOn ℂ (mtfDiag r) (mzfDiagRegularSet r) := by
  rw [show mtfDiag r = fun s ↦ ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s)))
    from funext (mtfDiag_def r)]
  refine (differentiableOn_const _).mul (differentiableOn_expCompleteBellPoly fun m hm s hs ↦ ?_)
  exact ((differentiableAt_const _).mul (differentiableAt_mtfFun_mul hm hs)).neg

/-- `mtsfDiag r` is complex differentiable on `mzfDiagRegularSet r`. -/
theorem differentiableOn_mtsfDiag (r : ℕ) :
    DifferentiableOn ℂ (mtsfDiag r) (mzfDiagRegularSet r) := by
  rw [show mtsfDiag r = fun s ↦ ((1 : ℂ) / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s))
    from funext (mtsfDiag_def r)]
  refine (differentiableOn_const _).mul (differentiableOn_expCompleteBellPoly fun m hm s hs ↦ ?_)
  exact (differentiableAt_const _).mul (differentiableAt_mtfFun_mul hm hs)

/-- `mzfDiag r` is complex analytic on `mzfDiagRegularSet r`. -/
theorem analyticOnNhd_mzfDiag (r : ℕ) :
    AnalyticOnNhd ℂ (mzfDiag r) (mzfDiagRegularSet r) :=
  (differentiableOn_mzfDiag r).analyticOnNhd (isOpen_mzfDiagRegularSet r)

/-- `mzsfDiag r` is complex analytic on `mzfDiagRegularSet r`. -/
theorem analyticOnNhd_mzsfDiag (r : ℕ) :
    AnalyticOnNhd ℂ (mzsfDiag r) (mzfDiagRegularSet r) :=
  (differentiableOn_mzsfDiag r).analyticOnNhd (isOpen_mzfDiagRegularSet r)

/-- `mtfDiag r` is complex analytic on `mzfDiagRegularSet r`. -/
theorem analyticOnNhd_mtfDiag (r : ℕ) :
    AnalyticOnNhd ℂ (mtfDiag r) (mzfDiagRegularSet r) :=
  (differentiableOn_mtfDiag r).analyticOnNhd (isOpen_mzfDiagRegularSet r)

/-- `mtsfDiag r` is complex analytic on `mzfDiagRegularSet r`. -/
theorem analyticOnNhd_mtsfDiag (r : ℕ) :
    AnalyticOnNhd ℂ (mtsfDiag r) (mzfDiagRegularSet r) :=
  (differentiableOn_mtsfDiag r).analyticOnNhd (isOpen_mzfDiagRegularSet r)

private lemma meromorphicAt_riemannZeta (z : ℂ) : MeromorphicAt riemannZeta z := by
  by_cases hz : z = 1
  · subst hz
    have h1 : MeromorphicAt (fun w : ℂ ↦ (w - 1)⁻¹ * riemannZeta₁ w) 1 :=
      ((MeromorphicAt.id 1).sub (.const 1 1)).inv.mul
        (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
    refine h1.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (riemannZeta_eq_inv_sub_mul hw).symm
  · exact (analyticOn_riemannZeta z hz).meromorphicAt

private lemma meromorphicAt_mtfFun (z : ℂ) : MeromorphicAt mtfFun z := by
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ 1 - (2 : ℂ) ^ (-w)) z :=
    ((differentiable_const (1 : ℂ)).sub
      (Differentiable.const_cpow differentiable_id.neg (Or.inl two_ne_zero))).analyticAt z
  have hm : MeromorphicAt (fun w : ℂ ↦ (1 - (2 : ℂ) ^ (-w)) * riemannZeta w) z :=
    hpow.meromorphicAt.mul (meromorphicAt_riemannZeta z)
  have hmtf : mtfFun = fun w : ℂ ↦ (1 - (2 : ℂ) ^ (-w)) * riemannZeta w := funext mtfFun_def
  rw [hmtf]
  exact hm

private lemma meromorphicOn_expCompleteBellPoly {r : ℕ} {x : ℕ → ℂ → ℂ}
    (hx : ∀ m ∈ Finset.Icc 1 r, ∀ z : ℂ, MeromorphicAt (x m) z) :
    MeromorphicOn (fun s ↦ expCompleteBellPoly r (fun m ↦ x m s)) Set.univ := by
  intro s _
  simp_rw [expCompleteBellPoly_eq_sum_weightPartitions]
  refine MeromorphicAt.fun_sum fun c _ ↦ ?_
  refine (MeromorphicAt.const _ s).mul ?_
  refine MeromorphicAt.fun_prod fun i _ ↦ ?_
  exact (hx (i.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩) s).pow (c i)

/-- `mzfDiag r` is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_mzfDiag (r : ℕ) : MeromorphicOn (mzfDiag r) Set.univ := by
  rw [show mzfDiag r = fun s ↦ ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s)))
    from funext (mzfDiag_def r)]
  refine (MeromorphicOn.const _).mul (meromorphicOn_expCompleteBellPoly fun m _ z ↦ ?_)
  have hcomp : MeromorphicAt (fun s : ℂ ↦ riemannZeta ((m : ℂ) * s)) z :=
    (meromorphicAt_riemannZeta ((m : ℂ) * z)).comp_analyticAt
      ((differentiable_const (m : ℂ)).mul differentiable_id |>.analyticAt z)
  exact ((MeromorphicAt.const _ z).mul hcomp).neg

/-- `mzsfDiag r` is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_mzsfDiag (r : ℕ) : MeromorphicOn (mzsfDiag r) Set.univ := by
  rw [show mzsfDiag r = fun s ↦ ((1 : ℂ) / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * riemannZeta ((m : ℂ) * s))
    from funext (mzsfDiag_def r)]
  refine (MeromorphicOn.const _).mul (meromorphicOn_expCompleteBellPoly fun m _ z ↦ ?_)
  have hcomp : MeromorphicAt (fun s : ℂ ↦ riemannZeta ((m : ℂ) * s)) z :=
    (meromorphicAt_riemannZeta ((m : ℂ) * z)).comp_analyticAt
      ((differentiable_const (m : ℂ)).mul differentiable_id |>.analyticAt z)
  exact (MeromorphicAt.const _ z).mul hcomp

/-- `mtfDiag r` is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_mtfDiag (r : ℕ) : MeromorphicOn (mtfDiag r) Set.univ := by
  rw [show mtfDiag r = fun s ↦ ((-1 : ℂ) ^ r / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ -(((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s)))
    from funext (mtfDiag_def r)]
  refine (MeromorphicOn.const _).mul (meromorphicOn_expCompleteBellPoly fun m _ z ↦ ?_)
  have hcomp : MeromorphicAt (fun s : ℂ ↦ mtfFun ((m : ℂ) * s)) z :=
    (meromorphicAt_mtfFun ((m : ℂ) * z)).comp_analyticAt
      ((differentiable_const (m : ℂ)).mul differentiable_id |>.analyticAt z)
  exact ((MeromorphicAt.const _ z).mul hcomp).neg

/-- `mtsfDiag r` is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_mtsfDiag (r : ℕ) : MeromorphicOn (mtsfDiag r) Set.univ := by
  rw [show mtsfDiag r = fun s ↦ ((1 : ℂ) / (r.factorial : ℂ)) *
      expCompleteBellPoly r (fun m ↦ ((m - 1).factorial : ℂ) * mtfFun ((m : ℂ) * s))
    from funext (mtsfDiag_def r)]
  refine (MeromorphicOn.const _).mul (meromorphicOn_expCompleteBellPoly fun m _ z ↦ ?_)
  have hcomp : MeromorphicAt (fun s : ℂ ↦ mtfFun ((m : ℂ) * s)) z :=
    (meromorphicAt_mtfFun ((m : ℂ) * z)).comp_analyticAt
      ((differentiable_const (m : ℂ)).mul differentiable_id |>.analyticAt z)
  exact (MeromorphicAt.const _ z).mul hcomp

private lemma eqOn_diag_of_analyticOnNhd {r : ℕ} {F G S : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (mzfDiagRegularSet r))
    (hSG : ∀ s : ℂ, 1 < s.re → S s = G s)
    (hF : AnalyticOnNhd ℂ F (mzfDiagRegularSet r))
    (hagree : ∀ s : ℂ, 1 < s.re → F s = S s) :
    Set.EqOn F G (mzfDiagRegularSet r) := by
  have hz2 : (2 : ℂ) ∈ mzfDiagRegularSet r :=
    mem_mzfDiagRegularSet_of_one_lt_re r (by norm_num)
  have hnhds : { s : ℂ | 1 < s.re } ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [hnhds] with s hs
    exact (hagree s hs).trans (hSG s hs)
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG
    (isConnected_mzfDiagRegularSet r).isPreconnected hz2 hev

/-- Uniqueness of analytic continuation for `mzfDiag`: any function analytic on
`mzfDiagRegularSet r` that agrees with `fun s ↦ mzfSeries (fun _ : Fin r ↦ s)` on
$\{s \in \mathbb{C} : 1 < \Re(s)\}$ equals `mzfDiag r` everywhere on `mzfDiagRegularSet r`. -/
theorem eqOn_mzfDiag_of_analyticOnNhd {F : ℂ → ℂ} {r : ℕ}
    (hF : AnalyticOnNhd ℂ F (mzfDiagRegularSet r))
    (hagree : ∀ s : ℂ, 1 < s.re → F s = mzfSeries (fun _ : Fin r ↦ s)) :
    Set.EqOn F (mzfDiag r) (mzfDiagRegularSet r) :=
  eqOn_diag_of_analyticOnNhd (analyticOnNhd_mzfDiag r) (fun _ hs ↦ mzfSeries_const_eq_mzfDiag r hs)
    hF hagree

/-- Uniqueness of analytic continuation for `mzsfDiag`. -/
theorem eqOn_mzsfDiag_of_analyticOnNhd {F : ℂ → ℂ} {r : ℕ}
    (hF : AnalyticOnNhd ℂ F (mzfDiagRegularSet r))
    (hagree : ∀ s : ℂ, 1 < s.re → F s = mzsfSeries (fun _ : Fin r ↦ s)) :
    Set.EqOn F (mzsfDiag r) (mzfDiagRegularSet r) :=
  eqOn_diag_of_analyticOnNhd (analyticOnNhd_mzsfDiag r)
    (fun _ hs ↦ mzsfSeries_const_eq_mzsfDiag r hs) hF hagree

/-- Uniqueness of analytic continuation for `mtfDiag`. -/
theorem eqOn_mtfDiag_of_analyticOnNhd {F : ℂ → ℂ} {r : ℕ}
    (hF : AnalyticOnNhd ℂ F (mzfDiagRegularSet r))
    (hagree : ∀ s : ℂ, 1 < s.re → F s = mtfSeries (fun _ : Fin r ↦ s)) :
    Set.EqOn F (mtfDiag r) (mzfDiagRegularSet r) :=
  eqOn_diag_of_analyticOnNhd (analyticOnNhd_mtfDiag r) (fun _ hs ↦ mtfSeries_const_eq_mtfDiag r hs)
    hF hagree

/-- Uniqueness of analytic continuation for `mtsfDiag`. -/
theorem eqOn_mtsfDiag_of_analyticOnNhd {F : ℂ → ℂ} {r : ℕ}
    (hF : AnalyticOnNhd ℂ F (mzfDiagRegularSet r))
    (hagree : ∀ s : ℂ, 1 < s.re → F s = mtsfSeries (fun _ : Fin r ↦ s)) :
    Set.EqOn F (mtsfDiag r) (mzfDiagRegularSet r) :=
  eqOn_diag_of_analyticOnNhd (analyticOnNhd_mtsfDiag r)
    (fun _ hs ↦ mtsfSeries_const_eq_mtsfDiag r hs) hF hagree

end MeromorphicityAndUniqueness

/-! ### Absence of Poles Away from $\{1/k : 1 \le k \le r\}$ -/

section RegularityAndNoPoles

/-- Every point in `mzfDiagRegularSet r` is a removable singularity of `mzfDiag r`. -/
theorem isRemovableSingularityAt_mzfDiag_of_mem_regularSet {r : ℕ} {s₀ : ℂ}
    (hs₀ : s₀ ∈ mzfDiagRegularSet r) :
    Complex.IsRemovableSingularityAt (mzfDiag r) s₀ :=
  Complex.isRemovableSingularityAt_of_analyticAt (analyticOnNhd_mzfDiag r s₀ hs₀)

/-- `mzfDiag r` has no pole at any point of `mzfDiagRegularSet r`. -/
theorem not_isPoleAt_mzfDiag_of_mem_regularSet {r : ℕ} {s₀ : ℂ}
    (hs₀ : s₀ ∈ mzfDiagRegularSet r) :
    ¬ Complex.IsPoleAt (mzfDiag r) s₀ := fun hpole ↦
  hpole.not_isRemovableSingularityAt (isRemovableSingularityAt_mzfDiag_of_mem_regularSet hs₀)

/-- `mzfDiag r` has no pole at any $s_0 \in \mathbb{C}$ with $s_0 \neq 1/k$ for all
$1 \le k \le r$. -/
theorem not_isPoleAt_mzfDiag_of_forall_ne {r : ℕ} {s₀ : ℂ}
    (hs₀ : ∀ k ∈ Finset.Icc 1 r, s₀ ≠ 1 / (k : ℂ)) :
    ¬ Complex.IsPoleAt (mzfDiag r) s₀ :=
  not_isPoleAt_mzfDiag_of_mem_regularSet (mem_mzfDiagRegularSet_iff_forall_ne.mpr hs₀)

end RegularityAndNoPoles

/-! ### Conjugation Symmetry, Reality, Strict Sign, and Nonvanishing of $\zeta_m(1/k)$ -/

section RealityAndNonvanishing

section ComplexOrderHelper

open scoped ComplexOrder

private lemma riemannZeta_ofReal_re_lt_zero_and_im_eq_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ (riemannZeta (σ : ℂ)).im = 0 :=
  Complex.neg_iff.mp (TauCeti.riemannZeta_lt_zero h0 h1)

end ComplexOrderHelper

/-- Conjugation symmetry of `mzfDiag`: $\zeta_r(\overline{s}) = \overline{\zeta_r(s)}$ for all
$r \in \mathbb{N}$ and $s \in \mathbb{C}$. -/
theorem mzfDiag_conj (r : ℕ) (s : ℂ) :
    mzfDiag r (starRingEnd ℂ s) = starRingEnd ℂ (mzfDiag r s) := by
  rw [mzfDiag_def, mzfDiag_def, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast,
    map_expCompleteBellPoly]
  congr 1
  refine expCompleteBellPoly_congr fun m _ _ ↦ ?_
  rw [map_neg, map_mul, map_natCast, ← riemannZeta_conj, map_mul, Complex.conj_natCast]

/-- `mzfDiag m` takes real values at all real points $x \in \mathbb{R}$. -/
theorem mzfDiag_ofReal_im_eq_zero (m : ℕ) (x : ℝ) : (mzfDiag m (x : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← mzfDiag_conj, Complex.conj_ofReal]

/-- For every $m, k \in \mathbb{N}$, $\zeta_m(1/k)$ has imaginary part $0$. -/
theorem mzfDiag_inv_natCast_im_eq_zero (m k : ℕ) :
    (mzfDiag m (1 / (k : ℂ))).im = 0 := by
  have hcast : (1 / (k : ℂ)) = ((1 / (k : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  exact mzfDiag_ofReal_im_eq_zero m (1 / (k : ℝ))

/-- Strict sign of $\zeta_m(1/k)$ for $0 \le m < k$: $(-1)^m \Re\,\zeta_m(1/k) > 0$. -/
theorem zero_lt_neg_one_pow_mul_mzfDiag_inv_natCast_re {m k : ℕ} (hmk : m < k) :
    0 < (-1 : ℝ) ^ m * (mzfDiag m (1 / (k : ℂ))).re := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hσ : ∀ i : Fin m, 0 < (i.1 + 1 : ℝ) / (k : ℝ) ∧ (i.1 + 1 : ℝ) / (k : ℝ) < 1 := fun i ↦ by
    have hi_pos : (0 : ℝ) < (i.1 + 1 : ℝ) := by positivity
    have hi_lt : (i.1 + 1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : i.1 + 1 < k)
    exact ⟨div_pos hi_pos hk0, (div_lt_one hk0).mpr hi_lt⟩
  let a : Fin m → ℝ := fun i ↦ -(riemannZeta (((i.1 + 1 : ℝ) / (k : ℝ) : ℝ) : ℂ)).re
  have ha_pos : ∀ i : Fin m, 0 < a i := fun i ↦ by
    have hlt := (riemannZeta_ofReal_re_lt_zero_and_im_eq_zero (hσ i).1 (hσ i).2).1
    dsimp only [a]
    linarith
  have hzeta_eq : ∀ i : Fin m,
      riemannZeta (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) = (-1 : ℂ) * (a i : ℂ) := fun i ↦ by
    have him := (riemannZeta_ofReal_re_lt_zero_and_im_eq_zero (hσ i).1 (hσ i).2).2
    have harg : (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) =
        (((i.1 + 1 : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg]
    exact Complex.ext (by simp [a]) (by simpa using him)
  have hmul_eq :
      ((-1 : ℂ) ^ m * mzfDiag m (1 / (k : ℂ))) =
        ∑ c ∈ Combinatorics.weightPartitions m,
          (((∏ i : Fin m, a i ^ c i) /
            ∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) : ℝ) : ℂ) := by
    rw [mzfDiag_eq_sum_weightPartitions, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hprod_zeta :
        ∏ i : Fin m, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ^ c i =
          (-1 : ℂ) ^ (∑ i : Fin m, c i) * ((∏ i : Fin m, a i ^ c i : ℝ) : ℂ) := by
      calc
        ∏ i : Fin m, riemannZeta (((i.1 + 1 : ℕ) : ℂ) * (1 / (k : ℂ))) ^ c i
            = ∏ i : Fin m, ((-1 : ℂ) * (a i : ℂ)) ^ c i :=
              Finset.prod_congr rfl fun i _ ↦ by rw [hzeta_eq i]
        _ = (∏ i : Fin m, (-1 : ℂ) ^ c i) * ∏ i : Fin m, (a i : ℂ) ^ c i := by
              simp_rw [mul_pow, Finset.prod_mul_distrib]
        _ = (-1 : ℂ) ^ (∑ i : Fin m, c i) * ((∏ i : Fin m, a i ^ c i : ℝ) : ℂ) := by
              rw [Finset.prod_pow_eq_pow_sum]
              push_cast
              rfl
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + ∑ i : Fin m, c i) *
        (-1 : ℂ) ^ (∑ i : Fin m, c i) = 1 := by
      rw [← pow_add, ← pow_add, show m + (m + ∑ i : Fin m, c i) + ∑ i : Fin m, c i =
        2 * (m + ∑ i : Fin m, c i) by ring, pow_mul, neg_one_sq, one_pow]
    have hden_cast :
        ∏ i : Fin m, (((i.1 + 1 : ℕ) : ℂ) ^ c i * ((c i).factorial : ℂ)) =
          ((∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hprod_zeta, hden_cast]
    calc
      (-1 : ℂ) ^ m *
          (((-1 : ℂ) ^ (m + ∑ i : Fin m, c i) /
              ((∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) : ℝ) : ℂ)) *
            ((-1 : ℂ) ^ (∑ i : Fin m, c i) * ((∏ i : Fin m, a i ^ c i : ℝ) : ℂ)))
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + ∑ i : Fin m, c i) *
                (-1 : ℂ) ^ (∑ i : Fin m, c i)) *
              (((∏ i : Fin m, a i ^ c i : ℝ) : ℂ) /
                ((∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) : ℝ) : ℂ)) := by
            ring
      _ = (((∏ i : Fin m, a i ^ c i) /
            ∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) : ℝ) : ℂ) := by
            rw [hsign, one_mul]
            push_cast
            rfl
  have hre :
      (-1 : ℝ) ^ m * (mzfDiag m (1 / (k : ℂ))).re =
        ∑ c ∈ Combinatorics.weightPartitions m,
          (∏ i : Fin m, a i ^ c i) /
            ∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) := by
    have h1 : (-1 : ℝ) ^ m * (mzfDiag m (1 / (k : ℂ))).re =
        ((-1 : ℂ) ^ m * mzfDiag m (1 / (k : ℂ))).re := by
      have hcast : ((-1 : ℂ) ^ m) = ((((-1 : ℝ) ^ m : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [h1, hmul_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Complex.ofReal_re _
  rw [hre]
  have hne : (Combinatorics.weightPartitions m).Nonempty := by
    let c₀ : Fin m → ℕ := fun i ↦ if i.1 = 0 then m else 0
    refine ⟨c₀, Combinatorics.mem_weightPartitions_iff.mpr ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
      · simp [c₀]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [c₀, hi0]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine Finset.sum_pos (fun c _ ↦ ?_) hne
  have hnum : 0 < ∏ i : Fin m, a i ^ c i :=
    Finset.prod_pos fun i _ ↦ pow_pos (ha_pos i) (c i)
  have hden : 0 < ∏ i : Fin m, ((i.1 + 1 : ℝ) ^ c i * ((c i).factorial : ℝ)) :=
    Finset.prod_pos fun i _ ↦ by positivity
  exact div_pos hnum hden

/-- Nonvanishing of $\zeta_m(1/k)$ for $0 \le m < k$. -/
theorem mzfDiag_inv_natCast_ne_zero {m k : ℕ} (hmk : m < k) :
    mzfDiag m (1 / (k : ℂ)) ≠ 0 := by
  intro hzero
  have hpos := zero_lt_neg_one_pow_mul_mzfDiag_inv_natCast_re hmk
  rw [hzero, Complex.zero_re, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end RealityAndNonvanishing

end Papers.arxiv_2603_27266
