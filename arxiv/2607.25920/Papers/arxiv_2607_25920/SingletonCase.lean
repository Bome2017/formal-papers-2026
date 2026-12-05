module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2607_25920.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The Singleton Case ($s = 1$) for Affine Subspace Statistics in $\mathbb{F}_2^n$

This module formalizes Section 4 and Theorem 1.3 (`thm:singleton`) of Chao–Xu–Zakharov:
for every integer $d \ge 1$, the asymptotic maximum fraction of affine $d$-flats in
$\mathbb{F}_2^n$ intersecting a subset $A \subseteq \mathbb{F}_2^n$ in a single point is
$$\lambda^*(d, 1) = (1 - 2^{-d})^{2^d - 1},$$
and consequently $\lim_{d \to \infty} \lambda^*(d, 1) = e^{-1}$.

## Main declarations

- `Papers.arxiv_2607_25920.lambdaD`: the degree-$d$ real box operator
  $\Lambda_d((f_\omega)_\omega)$ on $\mathbb{F}_2^n$.
- `Papers.arxiv_2607_25920.boolEquivZMod2`: canonical coordinate bijection
  $(\mathrm{Fin}\ d \to \mathrm{Bool}) \simeq (\mathrm{Fin}\ d \to \mathrm{ZMod}\ 2)$.
- `Papers.arxiv_2607_25920.gowersBoxInner_re_eq_lambdaD`,
  `Papers.arxiv_2607_25920.gowersNorm_ofReal_eq_lambdaD_rpow`,
  `Papers.arxiv_2607_25920.lambdaD_one_le_diag`: bridge from `AddCommGroup.gowersBoxInner` and
  the Gowers–Cauchy–Schwarz specialization (`lem:gcs`).
- `Papers.arxiv_2607_25920.degenerateProb`,
  `Papers.arxiv_2607_25920.ncard_linearIndependent_zmod2`,
  `Papers.arxiv_2607_25920.degenerateProb_eq_one_sub_prod`,
  `Papers.arxiv_2607_25920.degenerateProb_lt_pow`,
  `Papers.arxiv_2607_25920.tendsto_degenerateProb_atTop`: the probability $\delta_{n, d}$ that
  $d$ random vectors in $\mathbb{F}_2^n$ are linearly dependent (`eq:degenerate-probability`).
- `Papers.arxiv_2607_25920.labeledSingletonProb`,
  `Papers.arxiv_2607_25920.mul_lambdaStarA_le_labeledSingletonProb`,
  `Papers.arxiv_2607_25920.labeledSingletonProb_eq_sum_lambdaD`,
  `Papers.arxiv_2607_25920.pow_mul_one_sub_le`,
  `Papers.arxiv_2607_25920.labeledSingletonProb_le`,
  `Papers.arxiv_2607_25920.lambdaStarLimit_singleton_le`: flat-vs-labeled comparison
  (`eq:flat-vs-labeled`) and labeled singleton upper bound (`eq:labeled-upper`).
- `Papers.arxiv_2607_25920.le_lambdaStar_singleton`,
  `Papers.arxiv_2607_25920.lambdaStarLimit_singleton_eq`,
  `Papers.arxiv_2607_25920.tendsto_lambdaStarLimit_singleton`: Bernoulli random-set lower bound,
  exact evaluation of $\lambda^*(d, 1)$, and limit $e^{-1}$ as $d \to \infty$ (`thm:singleton`).

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 1 (`L145-L154`): random-set lower bound and Theorem `\label{thm:singleton}`.
  - Section 4 (`L500-L600`): box operator $\Lambda_d$, Lemma `\label{lem:gcs}`,
    `\eqref{eq:degenerate-probability}`, `\eqref{eq:flat-vs-labeled}`, `\eqref{eq:labeled-upper}`,
    and proof of Theorem `\label{thm:singleton}`.

## Formalization Notes

None.
-/

public section

open Finset Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2607_25920

/-! ### Box Operator $\Lambda_d$ and Gowers–Cauchy–Schwarz Specialization -/

section BoxOperator

/-- The degree-$d$ real box operator on $\mathbb{F}_2^n$:
$\Lambda_d((f_\omega)_\omega) := \mathbb{E}_{x, v_1, \dots, v_d \in \mathbb{F}_2^n}
\prod_{\omega \in \mathbb{F}_2^d} f_\omega\bigl(x + \sum_{i=1}^d \omega_i v_i\bigr)$. -/
noncomputable def lambdaD (n d : ℕ)
    (f : (Fin d → ZMod 2) → (Fin n → ZMod 2) → ℝ) : ℝ :=
  𝔼 x : Fin n → ZMod 2, 𝔼 v : Fin d → (Fin n → ZMod 2),
    ∏ ω : Fin d → ZMod 2, f ω (x + ∑ i : Fin d, (ω i) • v i)

/-- Definitional unfolding of `lambdaD`. -/
lemma lambdaD_def (n d : ℕ) (f : (Fin d → ZMod 2) → (Fin n → ZMod 2) → ℝ) :
    lambdaD n d f = 𝔼 x : Fin n → ZMod 2, 𝔼 v : Fin d → (Fin n → ZMod 2),
      ∏ ω : Fin d → ZMod 2, f ω (x + ∑ i : Fin d, (ω i) • v i) := by
  unfold lambdaD
  rfl

/-- Evaluating `lambdaD` at the all-ones tuple yields $1$. -/
@[simp, grind =]
lemma lambdaD_const_one (n d : ℕ) : lambdaD n d (fun _ _ ↦ 1) = 1 := by
  rw [lambdaD_def]
  simp

/-- `lambdaD` is nonnegative when every input function $f_\omega$ is pointwise nonnegative. -/
lemma lambdaD_nonneg {n d : ℕ} {f : (Fin d → ZMod 2) → (Fin n → ZMod 2) → ℝ}
    (hf : ∀ ω x, 0 ≤ f ω x) : 0 ≤ lambdaD n d f := by
  rw [lambdaD_def]
  exact expect_nonneg fun x _ ↦ expect_nonneg fun v _ ↦ prod_nonneg fun ω _ ↦ hf ω _

/-- Multilinearity in a single coordinate $\omega_0$: updating entry $\omega_0$ to $h - k$
splits `lambdaD` as the difference of the two updated evaluations. -/
lemma lambdaD_update_sub (n d : ℕ) (g : (Fin d → ZMod 2) → (Fin n → ZMod 2) → ℝ)
    (ω₀ : Fin d → ZMod 2) (h k : (Fin n → ZMod 2) → ℝ) :
    lambdaD n d (Function.update g ω₀ (h - k)) =
      lambdaD n d (Function.update g ω₀ h) - lambdaD n d (Function.update g ω₀ k) := by
  classical
  rw [lambdaD_def, lambdaD_def, lambdaD_def, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun v _ ↦ ?_
  have hsplit : ∀ u : (Fin n → ZMod 2) → ℝ,
      (∏ ω : Fin d → ZMod 2, Function.update g ω₀ u ω (x + ∑ i : Fin d, (ω i) • v i)) =
        u (x + ∑ i : Fin d, (ω₀ i) • v i) *
          ∏ ω ∈ univ.erase ω₀, g ω (x + ∑ i : Fin d, (ω i) • v i) := by
    intro u
    rw [← mul_prod_erase univ _ (mem_univ ω₀), Function.update_self]
    congr 1
    refine prod_congr rfl fun ω hω ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hω)]
  rw [hsplit (h - k), hsplit h, hsplit k, Pi.sub_apply, sub_mul]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases ZMod.intCast_surjective z with ⟨k, rfl⟩
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · left
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr (Int.dvd_of_emod_eq_zero hk)
  · right
    have hsub : ((k - 1 : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mpr (by omega)
    simpa [sub_eq_zero] using hsub

/-- Canonical coordinatewise bijection between `Fin d → Bool` and `Fin d → ZMod 2`. -/
def boolEquivZMod2 (d : ℕ) : (Fin d → Bool) ≃ (Fin d → ZMod 2) where
  toFun ω i := if ω i then 1 else 0
  invFun ω i := decide (ω i = 1)
  left_inv ω := by
    ext i
    rcases Bool.dichotomy (ω i) with h | h <;> simp [h]
  right_inv ω := by
    ext i
    rcases zmod2_eq_zero_or_one (ω i) with h | h <;> simp [h]

/-- Pointwise evaluation of `boolEquivZMod2`. -/
@[simp, grind =]
lemma boolEquivZMod2_apply (d : ℕ) (ω : Fin d → Bool) (i : Fin d) :
    boolEquivZMod2 d ω i = if ω i then 1 else 0 := by
  unfold boolEquivZMod2
  rfl

private lemma parityConj_ofReal (k : ℕ) (r : ℝ) :
    AddCommGroup.parityConj k (r : ℂ) = (r : ℂ) := by
  rw [AddCommGroup.parityConj_def]
  split_ifs
  · rfl
  · exact Complex.conj_ofReal r

private lemma cubeShift_eq_sum_boolEquivZMod2 {n d : ℕ} (ω : Fin d → Bool)
    (v : Fin d → (Fin n → ZMod 2)) :
    AddCommGroup.cubeShift ω v = ∑ i : Fin d, (boolEquivZMod2 d ω i) • v i := by
  rw [AddCommGroup.cubeShift_def]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [boolEquivZMod2_apply]
  cases ω i <;> simp

/-- Bridge from `AddCommGroup.gowersBoxInner` on $\mathbb{F}_2^n$ to the real box operator
`lambdaD`: for real-valued inputs, parity conjugation vanishes and the real part of the Gowers
box inner product equals `lambdaD n d f`. -/
theorem gowersBoxInner_re_eq_lambdaD (n d : ℕ)
    (f : (Fin d → ZMod 2) → (Fin n → ZMod 2) → ℝ) :
    (AddCommGroup.gowersBoxInner (G := Fin n → ZMod 2)
      (fun ω x ↦ ((f (boolEquivZMod2 d ω) x : ℝ) : ℂ))).re = lambdaD n d f := by
  have heq : AddCommGroup.gowersBoxInner (G := Fin n → ZMod 2)
      (fun ω x ↦ ((f (boolEquivZMod2 d ω) x : ℝ) : ℂ)) = ((lambdaD n d f : ℝ) : ℂ) := by
    rw [AddCommGroup.gowersBoxInner_def, lambdaD_def, Complex.ofReal_expect]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [Complex.ofReal_expect]
    refine expect_congr rfl fun v _ ↦ ?_
    rw [Complex.ofReal_prod]
    refine Fintype.prod_equiv (boolEquivZMod2 d) _ _ fun ω ↦ ?_
    rw [parityConj_ofReal, cubeShift_eq_sum_boolEquivZMod2]
  rw [heq, Complex.ofReal_re]

/-- For any real function $g : \mathbb{F}_2^n \to \mathbb{R}$, its complex Gowers $U^d$ norm
equals $\Lambda_d(g, \dots, g)^{1/2^d}$. -/
theorem gowersNorm_ofReal_eq_lambdaD_rpow {n d : ℕ} (g : (Fin n → ZMod 2) → ℝ) :
    AddCommGroup.gowersNorm d (fun x : Fin n → ZMod 2 ↦ ((g x : ℝ) : ℂ)) =
      (lambdaD n d (fun _ ↦ g)) ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
  rw [AddCommGroup.gowersNorm_def, AddCommGroup.gowersBoxDiag_def]
  congr 1
  exact gowersBoxInner_re_eq_lambdaD n d (fun _ ↦ g)

/-- Specialization of the Gowers–Cauchy–Schwarz inequality: for $d \ge 1$, any pointwise
nonnegative $f : \mathbb{F}_2^n \to \mathbb{R}_{\ge 0}$, and any coordinate
$\omega_0 \in \mathbb{F}_2^d$,
$\Lambda_d(\mathrm{update}(f, \omega_0, 1)) \le \Lambda_d(f, \dots, f)^{(2^d - 1)/2^d}$. -/
theorem lambdaD_one_le_diag {n d : ℕ} (hd : 1 ≤ d) {f : (Fin n → ZMod 2) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ω₀ : Fin d → ZMod 2) :
    lambdaD n d (Function.update (fun _ ↦ f) ω₀ 1) ≤
      (lambdaD n d (fun _ ↦ f)) ^ (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) := by
  classical
  let g : (Fin d → ZMod 2) → (Fin n → ZMod 2) → ℝ := Function.update (fun _ ↦ f) ω₀ 1
  let Gf : (Fin d → Bool) → (Fin n → ZMod 2) → ℂ :=
    fun ω x ↦ ((g (boolEquivZMod2 d ω) x : ℝ) : ℂ)
  let ωb : Fin d → Bool := (boolEquivZMod2 d).symm ω₀
  have hre : lambdaD n d g = (AddCommGroup.gowersBoxInner Gf).re :=
    (gowersBoxInner_re_eq_lambdaD n d g).symm
  have hcs : (AddCommGroup.gowersBoxInner Gf).re ≤
      ∏ ω : Fin d → Bool, AddCommGroup.gowersNorm d (Gf ω) :=
    (Complex.re_le_norm _).trans (AddCommGroup.norm_gowersBoxInner_le hd Gf)
  have hGf_ωb : Gf ωb = (1 : (Fin n → ZMod 2) → ℂ) := by
    ext x
    simp [Gf, g, ωb]
  have hGf_ne : ∀ ω ∈ univ.erase ωb, Gf ω = fun x ↦ ((f x : ℝ) : ℂ) := by
    intro ω hω
    have hne : boolEquivZMod2 d ω ≠ ω₀ := by
      intro heq
      apply ne_of_mem_erase hω
      change ω = (boolEquivZMod2 d).symm ω₀
      rw [← heq]
      simp
    ext x
    simp [Gf, g, Function.update_of_ne hne]
  have hcard_erase : (univ.erase ωb).card = 2 ^ d - 1 := by
    rw [card_erase_of_mem (mem_univ ωb), card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
  have hprod : (∏ ω : Fin d → Bool, AddCommGroup.gowersNorm d (Gf ω)) =
      (AddCommGroup.gowersNorm d (fun x : Fin n → ZMod 2 ↦ ((f x : ℝ) : ℂ))) ^ (2 ^ d - 1) := by
    rw [← mul_prod_erase univ _ (mem_univ ωb), hGf_ωb, AddCommGroup.gowersNorm_one_const, one_mul]
    have hcongr : (∏ ω ∈ univ.erase ωb, AddCommGroup.gowersNorm d (Gf ω)) =
        ∏ _ω ∈ univ.erase ωb,
          AddCommGroup.gowersNorm d (fun x : Fin n → ZMod 2 ↦ ((f x : ℝ) : ℂ)) :=
      prod_congr rfl fun ω hω ↦ by rw [hGf_ne ω hω]
    rw [hcongr, prod_const, hcard_erase]
  have hbase_nonneg : 0 ≤ lambdaD n d (fun _ ↦ f) :=
    lambdaD_nonneg fun _ x ↦ hf x
  have hrpow : (AddCommGroup.gowersNorm d (fun x : Fin n → ZMod 2 ↦ ((f x : ℝ) : ℂ))) ^
        (2 ^ d - 1) =
      (lambdaD n d (fun _ ↦ f)) ^ (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) := by
    rw [gowersNorm_ofReal_eq_lambdaD_rpow f, ← Real.rpow_natCast,
      ← Real.rpow_mul hbase_nonneg]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat]
    ring
  exact hre.trans_le (hcs.trans_eq (hprod.trans hrpow))

end BoxOperator

/-! ### Degenerate Probability $\delta_{n, d}$ -/

section DegenerateProbability

/-- Probability $\delta_{n, d}$ that $d$ uniformly random vectors
$v_1, \dots, v_d \in \mathbb{F}_2^n$ fail to be linearly independent over $\mathbb{F}_2$. -/
noncomputable def degenerateProb (n d : ℕ) : ℝ :=
  ({v : Fin d → (Fin n → ZMod 2) | ¬ LinearIndependent (ZMod 2) v}.ncard : ℝ) /
    ((2 : ℝ) ^ (n * d))

/-- Definitional unfolding of `degenerateProb`. -/
lemma degenerateProb_def (n d : ℕ) :
    degenerateProb n d =
      ({v : Fin d → (Fin n → ZMod 2) | ¬ LinearIndependent (ZMod 2) v}.ncard : ℝ) /
        ((2 : ℝ) ^ (n * d)) := by
  unfold degenerateProb
  rfl

/-- `degenerateProb n d` is nonnegative. -/
lemma degenerateProb_nonneg (n d : ℕ) : 0 ≤ degenerateProb n d := by
  rw [degenerateProb_def]
  positivity

/-- Number of linearly independent $d$-tuples in $\mathbb{F}_2^n$ for $d \le n$:
$\prod_{i=0}^{d-1} (2^n - 2^i)$. -/
theorem ncard_linearIndependent_zmod2 {n d : ℕ} (hdn : d ≤ n) :
    {v : Fin d → (Fin n → ZMod 2) | LinearIndependent (ZMod 2) v}.ncard =
      ∏ i ∈ range d, (2 ^ n - 2 ^ i) := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card {v : Fin d → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) v} = _
  have hdn' : d ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
    rwa [Module.finrank_fin_fun]
  rw [card_linearIndependent hdn', ZMod.card, Module.finrank_fin_fun]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ 2 ^ n - 2 ^ i) d

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [prod_insert hxs, sum_insert hxs]
    have hx0 : 0 ≤ a x := ha0 x (mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (mem_insert_self x s)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi ↦ sub_nonneg.mpr (ha1 i (mem_insert_of_mem hi))
    have hih : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i :=
      ih (fun i hi ↦ ha0 i (mem_insert_of_mem hi)) (fun i hi ↦ ha1 i (mem_insert_of_mem hi))
    have hstep : 1 - (1 - a x) * (∏ i ∈ s, (1 - a i)) =
        a x * (∏ i ∈ s, (1 - a i)) + (1 - ∏ i ∈ s, (1 - a i)) := by ring
    have hprod_le_one : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (ha1 i (mem_insert_of_mem hi)))
        (fun i hi ↦ sub_le_self 1 (ha0 i (mem_insert_of_mem hi)))
    have hmul_le : a x * (∏ i ∈ s, (1 - a i)) ≤ a x := by
      nlinarith
    linarith

/-- Product identity for the degenerate probability: for $d \le n$,
$\delta_{n, d} = 1 - \prod_{i=0}^{d-1} (1 - 2^{i - n})$. -/
theorem degenerateProb_eq_one_sub_prod {n d : ℕ} (hdn : d ≤ n) :
    degenerateProb n d =
      1 - ∏ i ∈ range d, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
  have htot : Nat.card (Fin d → (Fin n → ZMod 2)) = 2 ^ (n * d) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  let S := {v : Fin d → (Fin n → ZMod 2) | LinearIndependent (ZMod 2) v}
  have hcompl : Sᶜ = {v : Fin d → (Fin n → ZMod 2) | ¬ LinearIndependent (ZMod 2) v} := rfl
  have hadd : S.ncard + Sᶜ.ncard = 2 ^ (n * d) := by
    rw [← htot]
    exact Set.ncard_add_ncard_compl S
  have hS : S.ncard = ∏ i ∈ range d, (2 ^ n - 2 ^ i) := ncard_linearIndependent_zmod2 hdn
  have hSc : (Sᶜ.ncard : ℝ) = (2 : ℝ) ^ (n * d) - ((∏ i ∈ range d, (2 ^ n - 2 ^ i) : ℕ) : ℝ) := by
    have hle : S.ncard ≤ 2 ^ (n * d) := by omega
    have hsub : Sᶜ.ncard = 2 ^ (n * d) - S.ncard := by omega
    rw [hsub, Nat.cast_sub hle, hS, Nat.cast_pow, Nat.cast_ofNat]
  rw [degenerateProb_def, ← hcompl, hSc, sub_div, div_self (by positivity)]
  congr 1
  have hpow_split : (2 : ℝ) ^ (n * d) = ∏ _i ∈ range d, (2 : ℝ) ^ n := by
    rw [prod_const, card_range, ← pow_mul, mul_comm]
  rw [Nat.cast_prod, hpow_split, ← prod_div_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hid : i < d := mem_range.mp hi
  have hin : i ≤ n := (Nat.le_of_lt hid).trans hdn
  have h2le : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hin
  rw [Nat.cast_sub h2le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_div,
    div_self (by positivity)]
  congr 1
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]

/-- For $d \le n$, $\delta_{n, d} < 1$ (`1 - degenerateProb n d > 0`). -/
lemma degenerateProb_lt_one {n d : ℕ} (hdn : d ≤ n) : degenerateProb n d < 1 := by
  rw [degenerateProb_eq_one_sub_prod hdn]
  have hpos : 0 < ∏ i ∈ range d, (1 - (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) := by
    refine prod_pos fun i hi ↦ ?_
    have hid : i < d := mem_range.mp hi
    have hneg : (i : ℤ) - (n : ℤ) < 0 := by omega
    have hlt1 : (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) < 1 :=
      zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) hneg
    linarith
  linarith

/-- Union-bound and geometric-sum upper bound on the degenerate probability: for $d \le n$,
$\delta_{n, d} \le \sum_{i=0}^{d-1} 2^{i - n} < 2^{d - n}$. -/
theorem degenerateProb_lt_pow {n d : ℕ} (hdn : d ≤ n) :
    degenerateProb n d ≤ (∑ i ∈ range d, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) ∧
      (∑ i ∈ range d, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) < (2 : ℝ) ^ ((d : ℤ) - (n : ℤ)) ∧
      degenerateProb n d < (2 : ℝ) ^ ((d : ℤ) - (n : ℤ)) := by
  have hle : degenerateProb n d ≤ ∑ i ∈ range d, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) := by
    rw [degenerateProb_eq_one_sub_prod hdn]
    refine one_sub_prod_le_sum (range d) (fun i ↦ (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) ?_ ?_
    · intro i _
      positivity
    · intro i hi
      have hid : i < d := mem_range.mp hi
      exact (zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by omega)).le
  have hsum_eq : (∑ i ∈ range d, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) =
      ((2 : ℝ) ^ d - 1) * (2 : ℝ) ^ (-(n : ℤ)) := by
    have hterm : ∀ i ∈ range d,
        (2 : ℝ) ^ ((i : ℤ) - (n : ℤ)) = (2 : ℝ) ^ i * (2 : ℝ) ^ (-(n : ℤ)) := by
      intro i _
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [sum_congr rfl hterm, ← sum_mul]
    congr 1
    have hgeom := geom_sum_mul (2 : ℝ) d
    linarith
  have hrhs : (2 : ℝ) ^ ((d : ℤ) - (n : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hlt : (∑ i ∈ range d, (2 : ℝ) ^ ((i : ℤ) - (n : ℤ))) <
      (2 : ℝ) ^ ((d : ℤ) - (n : ℤ)) := by
    rw [hsum_eq, hrhs]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    nlinarith
  exact ⟨hle, hlt, hle.trans_lt hlt⟩

/-- As $n \to \infty$, the degenerate probability $\delta_{n, d}$ converges to $0$. -/
theorem tendsto_degenerateProb_atTop (d : ℕ) :
    Tendsto (fun n ↦ degenerateProb n d) atTop (nhds 0) := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hupper : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ d * ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
    simpa [mul_zero] using hhalf.const_mul ((2 : ℝ) ^ d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦ degenerateProb_nonneg n d
  · filter_upwards [eventually_ge_atTop d] with n hdn
    refine (degenerateProb_lt_pow hdn).2.2.le.trans_eq ?_
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_neg,
      zpow_natCast, inv_pow]

end DegenerateProbability

/-! ### Flat vs. Labeled Comparison and Upper Bound for $s = 1$ -/

section FlatVsLabeled

/-- Probability $p = \mathrm{labeledSingletonProb}\ n\ d\ A$ that a uniformly random labeled
$d$-cube $(x + \sum_{i=1}^d \omega_i v_i)_{\omega \in \mathbb{F}_2^d}$ in $\mathbb{F}_2^n$
contains exactly one vertex in $A$. -/
noncomputable def labeledSingletonProb (n d : ℕ) (A : Set (Fin n → ZMod 2)) : ℝ :=
  𝔼 x : Fin n → ZMod 2, 𝔼 v : Fin d → (Fin n → ZMod 2),
    if {ω : Fin d → ZMod 2 | x + ∑ i : Fin d, (ω i) • v i ∈ A}.ncard = 1 then (1 : ℝ) else 0

/-- Definitional unfolding of `labeledSingletonProb`. -/
lemma labeledSingletonProb_def (n d : ℕ) (A : Set (Fin n → ZMod 2)) :
    labeledSingletonProb n d A =
      𝔼 x : Fin n → ZMod 2, 𝔼 v : Fin d → (Fin n → ZMod 2),
        if {ω : Fin d → ZMod 2 | x + ∑ i : Fin d, (ω i) • v i ∈ A}.ncard = 1
        then (1 : ℝ) else 0 := by
  unfold labeledSingletonProb
  rfl

/-- `labeledSingletonProb` is nonnegative. -/
lemma labeledSingletonProb_nonneg (n d : ℕ) (A : Set (Fin n → ZMod 2)) :
    0 ≤ labeledSingletonProb n d A := by
  rw [labeledSingletonProb_def]
  refine expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ ?_
  split_ifs <;> norm_num

private lemma linearIndependent_iff_sub_zero {n d : ℕ} {v : Fin d → (Fin n → ZMod 2)} :
    LinearIndependent (ZMod 2) v ↔
      Function.Injective (fun ω : Fin d → ZMod 2 ↦ ∑ i : Fin d, (ω i) • v i) := by
  constructor
  · intro hv ω₁ ω₂ hsum
    have hdiff : ∑ i : Fin d, (ω₁ i - ω₂ i) • v i = 0 := by
      simp_rw [sub_smul, sum_sub_distrib, hsum, sub_self]
    have h0 := linearIndependent_iff'.mp hv univ (fun i ↦ ω₁ i - ω₂ i) hdiff
    ext i
    exact sub_eq_zero.mp (h0 i (mem_univ i))
  · intro hinj
    rw [linearIndependent_iff']
    intro s g hg i hi
    classical
    let ω : Fin d → ZMod 2 := fun j ↦ if j ∈ s then g j else 0
    have hω : ∑ j : Fin d, (ω j) • v j = ∑ j : Fin d, (0 : ZMod 2) • v j := by
      simp only [zero_smul, sum_const_zero]
      have hsub : (∑ j : Fin d, (ω j) • v j) = ∑ j ∈ s, g j • v j := by
        rw [← sum_subset (subset_univ s)]
        · refine sum_congr rfl fun j hj ↦ ?_
          simp [ω, hj]
        · intro j _ hjs
          simp [ω, hjs]
      rw [hsub, hg]
    have heq := congr_fun (hinj hω) i
    simpa [ω, hi] using heq

private lemma image_cube_eq_flat {n d : ℕ} {x : Fin n → ZMod 2}
    {v : Fin d → (Fin n → ZMod 2)} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : F ∈ affSet n d) (hv : LinearIndependent (ZMod 2) v) (hx : x ∈ F)
    (hspan : Submodule.span (ZMod 2) (Set.range v) = F.direction) :
    Set.range (fun ω : Fin d → ZMod 2 ↦ x + ∑ i : Fin d, (ω i) • v i) =
      (F : Set (Fin n → ZMod 2)) := by
  let φ : (Fin d → ZMod 2) → (Fin n → ZMod 2) := fun ω ↦ x + ∑ i : Fin d, (ω i) • v i
  have hφ_inj : Function.Injective φ := fun ω₁ ω₂ h ↦
    linearIndependent_iff_sub_zero.mp hv (add_left_cancel h)
  have hsub : Set.range φ ⊆ (F : Set (Fin n → ZMod 2)) := by
    rintro y ⟨ω, rfl⟩
    have hdir : (∑ i : Fin d, (ω i) • v i) ∈ F.direction := by
      rw [← hspan]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hvadd : (∑ i : Fin d, (ω i) • v i) +ᵥ x ∈ F :=
      F.vadd_mem_of_mem_direction hdir hx
    simpa [φ, vadd_eq_add, add_comm] using hvadd
  have hcard_range : (Set.range φ).ncard = 2 ^ d := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard_F : (F : Set (Fin n → ZMod 2)).ncard = 2 ^ d :=
    ncard_points_of_mem_affSet hF
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_F, hcard_range]) (Set.toFinite _)

private lemma ncard_cube_inter_eq {n d : ℕ} {x : Fin n → ZMod 2}
    {v : Fin d → (Fin n → ZMod 2)} {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (A : Set (Fin n → ZMod 2)) (hF : F ∈ affSet n d) (hv : LinearIndependent (ZMod 2) v)
    (hx : x ∈ F) (hspan : Submodule.span (ZMod 2) (Set.range v) = F.direction) :
    {ω : Fin d → ZMod 2 | x + ∑ i : Fin d, (ω i) • v i ∈ A}.ncard =
      ((F : Set (Fin n → ZMod 2)) ∩ A).ncard := by
  let φ : (Fin d → ZMod 2) → (Fin n → ZMod 2) := fun ω ↦ x + ∑ i : Fin d, (ω i) • v i
  have hφ_inj : Function.Injective φ := fun ω₁ ω₂ h ↦
    linearIndependent_iff_sub_zero.mp hv (add_left_cancel h)
  have himg : φ '' {ω : Fin d → ZMod 2 | φ ω ∈ A} = (F : Set (Fin n → ZMod 2)) ∩ A := by
    rw [← image_cube_eq_flat hF hv hx hspan]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨ω, hωA, rfl⟩
      exact ⟨⟨ω, rfl⟩, hωA⟩
    · rintro ⟨⟨ω, rfl⟩, hyA⟩
      exact ⟨ω, hyA, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hφ_inj]

private lemma ncard_spanning_bases_direction {n d : ℕ}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (hU : U ∈ grSet n d) :
    {v : Fin d → (Fin n → ZMod 2) |
      LinearIndependent (ZMod 2) v ∧ Submodule.span (ZMod 2) (Set.range v) = U}.ncard =
      ∏ i ∈ range d, (2 ^ d - 2 ^ i) := by
  have hdimU : Module.finrank (ZMod 2) U = d := mem_grSet_iff.mp hU
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] U :=
    LinearEquiv.ofFinrankEq (Fin d → ZMod 2) U (by rw [Module.finrank_fin_fun, hdimU])
  let emb : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := U.subtype.comp e.toLinearMap
  have hemb_inj : Function.Injective emb := Subtype.coe_injective.comp e.injective
  have hemb_ker : emb.ker = ⊥ := LinearMap.ker_eq_bot.mpr hemb_inj
  have hemb_range : LinearMap.range emb = U := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, emb]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  let S₀ := {u : Fin d → (Fin d → ZMod 2) | LinearIndependent (ZMod 2) u}
  let S₁ := {v : Fin d → (Fin n → ZMod 2) |
    LinearIndependent (ZMod 2) v ∧ Submodule.span (ZMod 2) (Set.range v) = U}
  let Φ : (Fin d → (Fin d → ZMod 2)) → (Fin d → (Fin n → ZMod 2)) := fun u i ↦ emb (u i)
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ h ↦ by
    ext i j
    exact congr_fun (hemb_inj (congr_fun h i)) j
  have himg : Φ '' S₀ = S₁ := by
    ext v
    simp only [Set.mem_image, S₀, S₁, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hv_li : LinearIndependent (ZMod 2) (emb ∘ u) :=
        (LinearMap.linearIndependent_iff emb hemb_ker).mpr hu
      have hu_top : Submodule.span (ZMod 2) (Set.range u) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hu, Fintype.card_fin, Module.finrank_fin_fun]
      have hspan : Submodule.span (ZMod 2) (Set.range (Φ u)) = U := by
        have hrng : Set.range (Φ u) = emb '' Set.range u := by
          ext y
          simp [Φ]
        rw [hrng, ← LinearMap.map_span, hu_top, Submodule.map_top, hemb_range]
      exact ⟨hv_li, hspan⟩
    · rintro ⟨hv_li, hspan⟩
      have hmem : ∀ i : Fin d, v i ∈ LinearMap.range emb := by
        intro i
        rw [hemb_range, ← hspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      let u : Fin d → (Fin d → ZMod 2) := fun i ↦ (hmem i).choose
      have hu_eq : Φ u = v := by
        ext i j
        exact congr_fun (hmem i).choose_spec j
      have hu_li : LinearIndependent (ZMod 2) u := by
        have hcomp : (emb ∘ u) = v := hu_eq
        exact (LinearMap.linearIndependent_iff emb hemb_ker).mp (hcomp.symm ▸ hv_li)
      exact ⟨u, hu_li, hu_eq⟩
  change S₁.ncard = _
  rw [← himg, Set.ncard_image_of_injective _ hΦ_inj]
  exact ncard_linearIndependent_zmod2 (le_refl d)

private lemma ncard_fiber_affSet {n d : ℕ}
    {F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hF : F ∈ affSet n d) :
    {p : (Fin n → ZMod 2) × (Fin d → (Fin n → ZMod 2)) |
      LinearIndependent (ZMod 2) p.2 ∧
        AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2)) = F}.ncard =
      2 ^ d * ∏ i ∈ range d, (2 ^ d - 2 ^ i) := by
  let Sx : Set (Fin n → ZMod 2) := (F : Set (Fin n → ZMod 2))
  let Sv : Set (Fin d → (Fin n → ZMod 2)) :=
    {v | LinearIndependent (ZMod 2) v ∧ Submodule.span (ZMod 2) (Set.range v) = F.direction}
  have heq : {p : (Fin n → ZMod 2) × (Fin d → (Fin n → ZMod 2)) |
      LinearIndependent (ZMod 2) p.2 ∧
        AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2)) = F} = Sx ×ˢ Sv := by
    ext ⟨x, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Sx, Sv, SetLike.mem_coe]
    constructor
    · rintro ⟨hv, hmk⟩
      have hxF : x ∈ F := hmk ▸ AffineSubspace.self_mem_mk' x _
      have hdir : Submodule.span (ZMod 2) (Set.range v) = F.direction := by
        rw [← hmk, AffineSubspace.direction_mk']
      exact ⟨hxF, hv, hdir⟩
    · rintro ⟨hxF, hv, hdir⟩
      exact ⟨hv, hdir ▸ AffineSubspace.mk'_eq hxF⟩
  rw [heq, Set.ncard_prod, ncard_points_of_mem_affSet hF,
    ncard_spanning_bases_direction (direction_mem_grSet hF)]

/-- Flat-vs-labeled comparison: conditioning on the non-degeneracy event that
$v_1, \dots, v_d$ are linearly independent yields a uniformly random affine $d$-flat,
so $(1 - \delta_{n, d}) \lambda^*(n, d, 1, A) \le p$. -/
theorem mul_lambdaStarA_le_labeledSingletonProb {n d : ℕ} (hdn : d ≤ n)
    (A : Set (Fin n → ZMod 2)) :
    (1 - degenerateProb n d) * lambdaStarA n d 1 A ≤ labeledSingletonProb n d A := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective _ AffineSubspace.coe_injective
  let Ω := (Fin n → ZMod 2) × (Fin d → (Fin n → ZMod 2))
  let goodFlat : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    {F ∈ affSet n d | ((F : Set (Fin n → ZMod 2)) ∩ A).ncard = 1}
  have hgood_fin : goodFlat.Finite := (finite_affSet n d).subset fun _ h ↦ h.1
  let fiber (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : Finset Ω :=
    univ.filter fun p : Ω ↦
      LinearIndependent (ZMod 2) p.2 ∧
        AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2)) = F
  let allFibers : Finset Ω :=
    (finite_affSet n d).toFinset.biUnion fiber
  let goodFibers : Finset Ω :=
    hgood_fin.toFinset.biUnion fiber
  let labeledGood : Finset Ω :=
    univ.filter fun p : Ω ↦
      {ω : Fin d → ZMod 2 | p.1 + ∑ i : Fin d, (ω i) • p.2 i ∈ A}.ncard = 1
  have hdisj : ∀ s : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
      (s : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2))).PairwiseDisjoint fiber := by
    intro s F₁ _ F₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [fiber, mem_filter, mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  have hfiber_card : ∀ F ∈ affSet n d,
      (fiber F).card = 2 ^ d * ∏ i ∈ range d, (2 ^ d - 2 ^ i) := by
    intro F hF
    rw [← Set.ncard_coe_finset]
    have hcoe : (↑(fiber F) : Set Ω) =
        {p : Ω | LinearIndependent (ZMod 2) p.2 ∧
          AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2)) = F} := by
      ext p
      simp [fiber]
    rw [hcoe, ncard_fiber_affSet hF]
  have hall_eq : allFibers = univ.filter (fun p : Ω ↦ LinearIndependent (ZMod 2) p.2) := by
    ext p
    simp only [allFibers, mem_biUnion, Set.Finite.mem_toFinset, fiber, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨_, _, hp, _⟩
      exact hp
    · intro hp
      refine ⟨AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2)), ?_, hp, rfl⟩
      rw [mem_affSet_iff]
      refine ⟨⟨p.1, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
      rw [AffineSubspace.direction_mk', finrank_span_eq_card hp, Fintype.card_fin]
  have hall_card : allFibers.card = 2 ^ n * ∏ i ∈ range d, (2 ^ n - 2 ^ i) := by
    rw [hall_eq]
    have hprod : (univ.filter (fun p : Ω ↦ LinearIndependent (ZMod 2) p.2)) =
        (univ : Finset (Fin n → ZMod 2)) ×ˢ
          (univ.filter (fun v : Fin d → (Fin n → ZMod 2) ↦ LinearIndependent (ZMod 2) v)) := by
      ext (p : (Fin n → ZMod 2) × (Fin d → (Fin n → ZMod 2)))
      rw [mem_filter, Finset.mem_product, mem_filter]
      simp
    rw [hprod, card_product, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    congr 1
    rw [← Set.ncard_coe_finset]
    have hcoe : (↑(univ.filter (fun v : Fin d → (Fin n → ZMod 2) ↦
        LinearIndependent (ZMod 2) v)) : Set (Fin d → (Fin n → ZMod 2))) =
        {v | LinearIndependent (ZMod 2) v} := by
      ext v
      simp
    rw [hcoe, ncard_linearIndependent_zmod2 hdn]
  let K : ℕ := 2 ^ d * ∏ i ∈ range d, (2 ^ d - 2 ^ i)
  have hall_card' : allFibers.card = (affSet n d).ncard * K := by
    rw [card_biUnion (hdisj _),
      sum_congr rfl fun F hF ↦ hfiber_card F ((Set.Finite.mem_toFinset _).mp hF),
      sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ (finite_affSet n d)]
  have hgood_card : goodFibers.card = goodFlat.ncard * K := by
    rw [card_biUnion (hdisj _),
      sum_congr rfl fun F hF ↦ hfiber_card F (((Set.Finite.mem_toFinset hgood_fin).mp hF).1),
      sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hgood_fin]
  have hsub_labeled : goodFibers ⊆ labeledGood := by
    intro p hp
    simp only [goodFibers, mem_biUnion, Set.Finite.mem_toFinset, fiber, mem_filter, mem_univ,
      true_and] at hp
    obtain ⟨F, ⟨hFd, hFA⟩, hp_li, hp_mk⟩ := hp
    simp only [labeledGood, mem_filter, mem_univ, true_and]
    have hxF : p.1 ∈ F := hp_mk ▸ AffineSubspace.self_mem_mk' p.1 _
    have hdir : Submodule.span (ZMod 2) (Set.range p.2) = F.direction := by
      rw [← hp_mk, AffineSubspace.direction_mk']
    rw [ncard_cube_inter_eq A hFd hp_li hxF hdir, hFA]
  have hcard_le : goodFibers.card ≤ labeledGood.card := card_le_card hsub_labeled
  have hp_eq : labeledSingletonProb n d A =
      (labeledGood.card : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ (n * d)) := by
    rw [labeledSingletonProb_def, ← expect_product', univ_product_univ, expect_eq_sum_div_card]
    have hsum : (∑ p : Ω,
        if {ω : Fin d → ZMod 2 | p.1 + ∑ i : Fin d, (ω i) • p.2 i ∈ A}.ncard = 1
        then (1 : ℝ) else 0) = (labeledGood.card : ℝ) := by
      rw [← sum_filter]
      simp [labeledGood]
    have hΩ : ((univ : Finset Ω).card : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n * d) := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      push_cast
      rfl
    rw [hsum, hΩ]
  let Pnat : ℕ := ∏ i ∈ range d, (2 ^ n - 2 ^ i)
  have h1sub : 1 - degenerateProb n d = (Pnat : ℝ) / ((2 : ℝ) ^ (n * d)) := by
    have htot : Nat.card (Fin d → (Fin n → ZMod 2)) = 2 ^ (n * d) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    let S := {v : Fin d → (Fin n → ZMod 2) | LinearIndependent (ZMod 2) v}
    have hadd : S.ncard + Sᶜ.ncard = 2 ^ (n * d) :=
      htot ▸ Set.ncard_add_ncard_compl S
    have hS : S.ncard = Pnat := ncard_linearIndependent_zmod2 hdn
    have hSc : (Sᶜ.ncard : ℝ) = (2 : ℝ) ^ (n * d) - (Pnat : ℝ) := by
      have hle : S.ncard ≤ 2 ^ (n * d) := by omega
      have hsub : Sᶜ.ncard = 2 ^ (n * d) - S.ncard := by omega
      rw [hsub, Nat.cast_sub hle, hS, Nat.cast_pow, Nat.cast_ofNat]
    rw [degenerateProb_def, show {v : Fin d → (Fin n → ZMod 2) |
      ¬ LinearIndependent (ZMod 2) v} = Sᶜ from rfl, hSc, sub_div, div_self (by positivity)]
    ring
  have haff_pos : (0 : ℝ) < ((affSet n d).ncard : ℝ) := by
    exact_mod_cast ncard_affSet_pos hdn
  have hK_eq : ((affSet n d).ncard : ℝ) * (K : ℝ) = (2 : ℝ) ^ n * (Pnat : ℝ) := by
    have hnat : (affSet n d).ncard * K = 2 ^ n * Pnat := hall_card'.symm.trans hall_card
    exact_mod_cast hnat
  have hlhs : (1 - degenerateProb n d) * lambdaStarA n d 1 A =
      (goodFibers.card : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ (n * d)) := by
    rw [h1sub, lambdaStarA_def, show {F ∈ affSet n d |
        ((F : Set (Fin n → ZMod 2)) ∩ A).ncard = 1} = goodFlat from rfl, hgood_card,
        Nat.cast_mul]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2nd_ne : (2 : ℝ) ^ (n * d) ≠ 0 := by positivity
    field_simp [haff_pos.ne', h2n_ne, h2nd_ne]
    calc (Pnat : ℝ) * (goodFlat.ncard : ℝ) * (2 : ℝ) ^ n
        = (goodFlat.ncard : ℝ) * ((2 : ℝ) ^ n * (Pnat : ℝ)) := by ring
      _ = (goodFlat.ncard : ℝ) * (((affSet n d).ncard : ℝ) * (K : ℝ)) := by rw [← hK_eq]
      _ = (goodFlat.ncard : ℝ) * ((affSet n d).ncard : ℝ) * (K : ℝ) := by ring
  rw [hlhs, hp_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)

/-- Decomposition of the labeled singleton probability $p$ as the sum over the $2^d$ cube
coordinates $\omega_0 \in \mathbb{F}_2^d$ of $\Lambda_d(\mathrm{update}(\mathbf{1}_{A^c},
\omega_0, \mathbf{1}_A))$. -/
theorem labeledSingletonProb_eq_sum_lambdaD (n d : ℕ) (A : Set (Fin n → ZMod 2)) :
    labeledSingletonProb n d A =
      ∑ ω₀ : Fin d → ZMod 2,
        lambdaD n d (Function.update (fun _ ↦ Aᶜ.indicator (fun _ ↦ (1 : ℝ))) ω₀
          (A.indicator (fun _ ↦ (1 : ℝ)))) := by
  classical
  let f : (Fin n → ZMod 2) → ℝ := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  let oneA : (Fin n → ZMod 2) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hpt : ∀ (x : Fin n → ZMod 2) (v : Fin d → (Fin n → ZMod 2)),
      (if {ω : Fin d → ZMod 2 | x + ∑ i : Fin d, (ω i) • v i ∈ A}.ncard = 1
        then (1 : ℝ) else 0) =
      ∑ ω₀ : Fin d → ZMod 2, ∏ ω : Fin d → ZMod 2,
        Function.update (fun _ ↦ f) ω₀ oneA ω (x + ∑ i : Fin d, (ω i) • v i) := by
    intro x v
    let S : Finset (Fin d → ZMod 2) :=
      univ.filter fun ω : Fin d → ZMod 2 ↦ x + ∑ i : Fin d, (ω i) • v i ∈ A
    have hS_ncard : {ω : Fin d → ZMod 2 | x + ∑ i : Fin d, (ω i) • v i ∈ A}.ncard = S.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext ω
      simp [S]
    have hterm : ∀ ω₀ : Fin d → ZMod 2,
        (∏ ω : Fin d → ZMod 2,
          Function.update (fun _ ↦ f) ω₀ oneA ω (x + ∑ i : Fin d, (ω i) • v i)) =
          if S = {ω₀} then 1 else 0 := by
      intro ω₀
      split_ifs with hS_eq
      · refine prod_eq_one fun ω _ ↦ ?_
        by_cases hω : ω = ω₀
        · subst hω
          rw [Function.update_self]
          have hmem : ω ∈ S := by rw [hS_eq]; exact mem_singleton_self ω
          have hxA : x + ∑ i : Fin d, (ω i) • v i ∈ A := (mem_filter.mp hmem).2
          simp [oneA, Set.indicator_of_mem hxA]
        · rw [Function.update_of_ne hω]
          have hnot : ω ∉ S := by rw [hS_eq]; simp [hω]
          have hxAc : x + ∑ i : Fin d, (ω i) • v i ∈ Aᶜ := by
            simp only [Set.mem_compl_iff]
            intro hxA
            exact hnot (mem_filter.mpr ⟨mem_univ ω, hxA⟩)
          simp [f, Set.indicator_of_mem hxAc]
      · have hex : ∃ ω : Fin d → ZMod 2,
            Function.update (fun _ ↦ f) ω₀ oneA ω (x + ∑ i : Fin d, (ω i) • v i) = 0 := by
          by_cases hω₀ : ω₀ ∈ S
          · have hne : ∃ ω₁ ∈ S, ω₁ ≠ ω₀ := by
              by_contra! hall
              apply hS_eq
              ext ω
              simp only [mem_singleton]
              exact ⟨fun h ↦ hall ω h, fun h ↦ h ▸ hω₀⟩
            obtain ⟨ω₁, hω₁S, hω₁ne⟩ := hne
            refine ⟨ω₁, ?_⟩
            rw [Function.update_of_ne hω₁ne]
            have hxA : x + ∑ i : Fin d, (ω₁ i) • v i ∈ A := (mem_filter.mp hω₁S).2
            have hxnot : x + ∑ i : Fin d, (ω₁ i) • v i ∉ Aᶜ := by simp [hxA]
            simp [f, Set.indicator_of_notMem hxnot]
          · refine ⟨ω₀, ?_⟩
            rw [Function.update_self]
            have hxnot : x + ∑ i : Fin d, (ω₀ i) • v i ∉ A := fun hxA ↦
              hω₀ (mem_filter.mpr ⟨mem_univ ω₀, hxA⟩)
            simp [oneA, Set.indicator_of_notMem hxnot]
        obtain ⟨ω, hω0⟩ := hex
        exact prod_eq_zero (mem_univ ω) hω0
    rw [hS_ncard, sum_congr rfl fun ω₀ _ ↦ hterm ω₀]
    split_ifs with hcard
    · obtain ⟨ω₁, hω₁⟩ := card_eq_one.mp hcard
      rw [hω₁]
      simp [singleton_inj]
    · refine (sum_eq_zero fun ω₀ _ ↦ ?_).symm
      exact ite_eq_right_iff.mpr fun hseq ↦ False.elim (hcard (by rw [hseq, card_singleton]))
  rw [labeledSingletonProb_def]
  simp_rw [hpt, expect_sum_comm, lambdaD_def]
  rfl

/-- Elementary AM–GM optimization bound: for $m \ge 1$ and $u \in [0, 1]$,
$u^m (1 - u) \le \frac{(m / (m + 1))^m}{m + 1}$. -/
theorem pow_mul_one_sub_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ m * (1 - u) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let w : Fin 2 → ℝ := ![((m : ℝ) / ((m : ℝ) + 1)), (1 : ℝ) / ((m : ℝ) + 1)]
  let z : Fin 2 → ℝ := ![u / ((m : ℝ) / ((m : ℝ) + 1)), (1 - u) / ((1 : ℝ) / ((m : ℝ) + 1))]
  have hw0 : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · change 0 ≤ (m : ℝ) / ((m : ℝ) + 1)
      positivity
    · change 0 ≤ (1 : ℝ) / ((m : ℝ) + 1)
      positivity
  have hw_sum : ∑ i ∈ (univ : Finset (Fin 2)), w i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hm1_pos.ne']
  have hz0 : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ z i := by
    intro i _
    fin_cases i
    · change 0 ≤ u / ((m : ℝ) / ((m : ℝ) + 1))
      positivity
    · change 0 ≤ (1 - u) / ((1 : ℝ) / ((m : ℝ) + 1))
      exact div_nonneg (sub_nonneg.mpr hu1) (by positivity)
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ w z hw0 hw_sum hz0
  have hrhs_one : ∑ i ∈ (univ : Finset (Fin 2)), w i * z i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [w, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiv1 : ((m : ℝ) / ((m : ℝ) + 1)) ≠ 0 := div_ne_zero hm_pos.ne' hm1_pos.ne'
    have hdiv2 : ((1 : ℝ) / ((m : ℝ) + 1)) ≠ 0 := div_ne_zero one_ne_zero hm1_pos.ne'
    rw [mul_div_cancel₀ _ hdiv1, mul_div_cancel₀ _ hdiv2]
    ring
  rw [hrhs_one, Fin.prod_univ_two] at hamgm
  simp only [w, z, Matrix.cons_val_zero, Matrix.cons_val_one] at hamgm
  have hp := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hu1) (by positivity)) _))
    hamgm hm1_pos.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hu1) (by positivity)) _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hu1)
      (by positivity)),
    div_mul_cancel₀ _ hm1_pos.ne', div_mul_cancel₀ _ hm1_pos.ne',
    Real.rpow_natCast, Real.rpow_one] at hp
  have hden1_pos : 0 < ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by positivity
  have hden2_pos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  rw [div_pow, show (u ^ m / ((m : ℝ) / ((m : ℝ) + 1)) ^ m) *
      ((1 - u) / ((1 : ℝ) / ((m : ℝ) + 1))) =
      (u ^ m * (1 - u)) / (((m : ℝ) / ((m : ℝ) + 1)) ^ m / ((m : ℝ) + 1)) by
        field_simp [hm_pos.ne', hm1_pos.ne']] at hp
  have hcomb_pos : 0 < ((m : ℝ) / ((m : ℝ) + 1)) ^ m / ((m : ℝ) + 1) := by positivity
  rwa [div_le_one hcomb_pos] at hp

/-- Upper bound on the labeled singleton probability: for every $d \ge 1$ and
$A \subseteq \mathbb{F}_2^n$, $p \le (1 - 2^{-d})^{2^d - 1}$. -/
theorem labeledSingletonProb_le {n d : ℕ} (hd : 1 ≤ d) (A : Set (Fin n → ZMod 2)) :
    labeledSingletonProb n d A ≤ (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) := by
  classical
  let f : (Fin n → ZMod 2) → ℝ := Aᶜ.indicator (fun _ ↦ (1 : ℝ))
  let oneA : (Fin n → ZMod 2) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Aᶜ <;> simp [f, hx]
  have honeA_eq : oneA = (1 : (Fin n → ZMod 2) → ℝ) - f := by
    ext x
    by_cases hx : x ∈ A
    · have hxc : x ∉ Aᶜ := by simp [hx]
      simp [oneA, f, Set.indicator_of_mem hx, Set.indicator_of_notMem hxc]
    · have hxc : x ∈ Aᶜ := hx
      simp [oneA, f, Set.indicator_of_notMem hx, Set.indicator_of_mem hxc]
  let D : ℝ := lambdaD n d (fun _ ↦ f)
  have hD0 : 0 ≤ D := lambdaD_nonneg fun _ x ↦ hf0 x
  have hD1 : D ≤ 1 := by
    rw [show D = lambdaD n d (fun _ ↦ f) from rfl, lambdaD_def]
    refine expect_le univ_nonempty fun x _ ↦ expect_le univ_nonempty fun v _ ↦ ?_
    exact prod_le_one₀ (fun ω _ ↦ hf0 _) (fun ω _ ↦ hf1 _)
  let u : ℝ := D ^ ((1 : ℝ) / ((2 ^ d : ℕ) : ℝ))
  have hu0 : 0 ≤ u := Real.rpow_nonneg hD0 _
  have hu1 : u ≤ 1 := (Real.rpow_le_rpow hD0 hD1 (by positivity)).trans_eq (Real.one_rpow _)
  have h2d_ge2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  let m : ℕ := 2 ^ d - 1
  have hm1 : 1 ≤ m := by omega
  have hm_add : m + 1 = 2 ^ d := by omega
  have hu_pow_2d : u ^ (2 ^ d) = D := by
    rw [show u = D ^ ((1 : ℝ) / ((2 ^ d : ℕ) : ℝ)) from rfl, one_div,
      Real.rpow_inv_natCast_pow hD0 (by positivity)]
  have hu_pow_m : D ^ (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) = u ^ m := by
    rw [show u = D ^ ((1 : ℝ) / ((2 ^ d : ℕ) : ℝ)) from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul hD0]
    congr 1
    change (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) =
      (1 : ℝ) / ((2 ^ d : ℕ) : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ)
    ring
  have hterm_le : ∀ ω₀ : Fin d → ZMod 2,
      lambdaD n d (Function.update (fun _ ↦ f) ω₀ oneA) ≤ u ^ m * (1 - u) := by
    intro ω₀
    have hupd_self : Function.update (fun _ : Fin d → ZMod 2 ↦ f) ω₀ f = (fun _ ↦ f) :=
      Function.update_eq_self ω₀ (fun _ ↦ f)
    have hsub := lambdaD_update_sub n d (fun _ ↦ f) ω₀ 1 f
    rw [← honeA_eq, hupd_self] at hsub
    have hgcs := lambdaD_one_le_diag hd hf0 ω₀
    rw [show lambdaD n d (fun _ ↦ f) = D from rfl, hu_pow_m] at hgcs
    have hD_eq : D = u ^ m * u := by
      rw [← pow_succ, hm_add, hu_pow_2d]
    have hdiff : lambdaD n d (Function.update (fun _ ↦ f) ω₀ oneA) ≤ u ^ m - u ^ m * u := by
      linarith
    calc lambdaD n d (Function.update (fun _ ↦ f) ω₀ oneA)
        ≤ u ^ m - u ^ m * u := hdiff
      _ = u ^ m * (1 - u) := by ring
  have hsum_le : labeledSingletonProb n d A ≤ ((2 ^ d : ℕ) : ℝ) * (u ^ m * (1 - u)) := by
    rw [labeledSingletonProb_eq_sum_lambdaD]
    refine (sum_le_sum fun ω₀ _ ↦ hterm_le ω₀).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  have hamgm := pow_mul_one_sub_le hm1 hu0 hu1
  have hm_div : (m : ℝ) / ((m : ℝ) + 1) = 1 - (2 : ℝ)⁻¹ ^ d := by
    have hm1_eq : (m : ℝ) + 1 = (2 : ℝ) ^ d := by
      exact_mod_cast hm_add
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ d - 1 := by
      linarith
    rw [hm1_eq, hm_eq, inv_pow, sub_div, div_self (by positivity), one_div]
  have hm1_eq' : (m : ℝ) + 1 = ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hm_add
  calc labeledSingletonProb n d A
      ≤ ((2 ^ d : ℕ) : ℝ) * (u ^ m * (1 - u)) := hsum_le
    _ ≤ ((2 ^ d : ℕ) : ℝ) * (((m : ℝ) / ((m : ℝ) + 1)) ^ m / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
        rw [hm1_eq', mul_div_cancel₀ _ (by positivity)]
    _ = (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) := by rw [hm_div]

/-- Finite-$n$ singleton upper bound: for $1 \le d \le n$,
$\lambda^*(n, d, 1) \le \frac{(1 - 2^{-d})^{2^d - 1}}{1 - \delta_{n, d}}$. -/
theorem lambdaStar_singleton_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    lambdaStar n d 1 ≤ (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) / (1 - degenerateProb n d) := by
  obtain ⟨A, hA⟩ := exists_lambdaStarA_eq_lambdaStar n d 1
  rw [← hA]
  have h1pos : 0 < 1 - degenerateProb n d := sub_pos.mpr (degenerateProb_lt_one hdn)
  rw [le_div_iff₀ h1pos, mul_comm]
  exact (mul_lambdaStarA_le_labeledSingletonProb hdn A).trans (labeledSingletonProb_le hd A)

/-- Asymptotic singleton upper bound: for every $d \ge 1$,
$\lambda^*(d, 1) \le (1 - 2^{-d})^{2^d - 1}$. -/
theorem lambdaStarLimit_singleton_le {d : ℕ} (hd : 1 ≤ d) :
    lambdaStarLimit d 1 ≤ (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) := by
  let c : ℝ := (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1)
  have ht_den : Tendsto (fun n : ℕ ↦ 1 - degenerateProb n d) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_degenerateProb_atTop d)
  have ht_rhs : Tendsto (fun n : ℕ ↦ c / (1 - degenerateProb n d)) atTop (nhds c) := by
    have hdiv := Tendsto.div (tendsto_const_nhds (x := c)) ht_den one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hev : ∀ᶠ n in atTop, lambdaStar n d 1 ≤ c / (1 - degenerateProb n d) := by
    filter_upwards [eventually_ge_atTop d] with n hdn
    exact lambdaStar_singleton_le hd hdn
  exact le_of_tendsto_of_tendsto (tendsto_lambdaStar_atTop d 1) ht_rhs hev

end FlatVsLabeled

/-! ### Random-Set Lower Bound and Exact Singleton Limit (`thm:singleton`) -/

section RandomSetLowerBoundAndMainTheorem

private lemma bernoulli_sum_powerset {α : Type*} (U : Finset α) (q : ℝ) :
    ∑ S ∈ U.powerset, q ^ S.card * (1 - q) ^ (U.card - S.card) = 1 := by
  classical
  have hprod := Finset.prod_add (fun _ : α ↦ q) (fun _ : α ↦ 1 - q) U
  have hlhs : ∏ _i ∈ U, (q + (1 - q)) = 1 := by
    refine prod_eq_one fun _ _ ↦ ?_
    ring
  rw [hlhs] at hprod
  refine (sum_congr rfl fun S hS ↦ ?_).trans hprod.symm
  have hSU : S ⊆ U := mem_powerset.mp hS
  rw [prod_const, prod_const, card_sdiff_of_subset hSU]

private lemma bernoulli_singleton_inter_sum {α : Type*} [DecidableEq α] [Fintype α]
    (F : Finset α) (q : ℝ) :
    ∑ S ∈ (univ : Finset α).powerset,
      (if (S ∩ F).card = 1 then (1 : ℝ) else 0) *
        (q ^ S.card * (1 - q) ^ (Fintype.card α - S.card)) =
      (F.card : ℝ) * q * (1 - q) ^ (F.card - 1) := by
  let Fc : Finset α := univ \ F
  have hdisj_FFc : Disjoint F Fc := disjoint_sdiff_self_right
  have hunion_FFc : F ∪ Fc = univ := union_sdiff_of_subset (subset_univ F)
  have hcard_univ : Fintype.card α = F.card + Fc.card := by
    rw [← card_univ, ← hunion_FFc, card_union_of_disjoint hdisj_FFc]
  have hbij : ∑ p ∈ F.powerset ×ˢ Fc.powerset,
        (if p.1.card = 1 then (1 : ℝ) else 0) *
          (q ^ (p.1.card + p.2.card) *
            (1 - q) ^ ((F.card - p.1.card) + (Fc.card - p.2.card))) =
      ∑ S ∈ (univ : Finset α).powerset,
        (if (S ∩ F).card = 1 then (1 : ℝ) else 0) *
          (q ^ S.card * (1 - q) ^ (Fintype.card α - S.card)) := by
    refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p _
      exact mem_powerset.mpr (subset_univ _)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_product, mem_powerset, mem_powerset] at hp₁ hp₂
      have h1 : ∀ A B : Finset α, A ⊆ F → B ⊆ Fc → (A ∪ B) ∩ F = A := by
        intro A B hAF hBFc
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxF⟩
          · exact hxA
          · exact False.elim ((mem_sdiff.mp (hBFc hxB)).2 hxF)
        · intro hxA
          exact ⟨Or.inl hxA, hAF hxA⟩
      have h2 : ∀ A B : Finset α, A ⊆ F → B ⊆ Fc → (A ∪ B) ∩ Fc = B := by
        intro A B hAF hBFc
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxFc⟩
          · exact False.elim ((mem_sdiff.mp hxFc).2 (hAF hxA))
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, hBFc hxB⟩
      ext1
      · rw [← h1 p₁.1 p₁.2 hp₁.1 hp₁.2, heq, h1 p₂.1 p₂.2 hp₂.1 hp₂.2]
      · rw [← h2 p₁.1 p₁.2 hp₁.1 hp₁.2, heq, h2 p₂.1 p₂.2 hp₂.1 hp₂.2]
    · intro S _
      refine ⟨(S ∩ F, S ∩ Fc), ?_, ?_⟩
      · rw [mem_product, mem_powerset, mem_powerset]
        exact ⟨inter_subset_right, inter_subset_right⟩
      · rw [← inter_union_distrib_left, hunion_FFc, inter_univ]
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      have hdisj_p : Disjoint p.1 p.2 := Disjoint.mono hp.1 hp.2 hdisj_FFc
      have hinter_F : (p.1 ∪ p.2) ∩ F = p.1 := by
        ext x
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hx12, hxF⟩ ↦ hx12.resolve_right fun hx2 ↦
          (mem_sdiff.mp (hp.2 hx2)).2 hxF, fun hx1 ↦ ⟨Or.inl hx1, hp.1 hx1⟩⟩
      have hcard_u : (p.1 ∪ p.2).card = p.1.card + p.2.card :=
        card_union_of_disjoint hdisj_p
      have hle1 : p.1.card ≤ F.card := card_le_card hp.1
      have hle2 : p.2.card ≤ Fc.card := card_le_card hp.2
      have hsub_u : Fintype.card α - (p.1.card + p.2.card) =
          (F.card - p.1.card) + (Fc.card - p.2.card) := by
        rw [hcard_univ]
        omega
      rw [hinter_F, hcard_u, hsub_u]
  rw [← hbij, sum_product]
  have hfactor : ∀ A ∈ F.powerset,
      (∑ B ∈ Fc.powerset,
        (if A.card = 1 then (1 : ℝ) else 0) *
          (q ^ (A.card + B.card) * (1 - q) ^ ((F.card - A.card) + (Fc.card - B.card)))) =
        if A.card = 1 then q ^ A.card * (1 - q) ^ (F.card - A.card) else 0 := by
    intro A _
    have hterm : ∀ B ∈ Fc.powerset,
        (if A.card = 1 then (1 : ℝ) else 0) *
          (q ^ (A.card + B.card) * (1 - q) ^ ((F.card - A.card) + (Fc.card - B.card))) =
        ((if A.card = 1 then (1 : ℝ) else 0) * (q ^ A.card * (1 - q) ^ (F.card - A.card))) *
          (q ^ B.card * (1 - q) ^ (Fc.card - B.card)) := by
      intro B _
      rw [pow_add, pow_add]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, bernoulli_sum_powerset Fc q, mul_one, ite_zero_mul,
      one_mul]
  rw [sum_congr rfl hfactor, ← sum_filter]
  have hpow1 : F.powerset.filter (fun A ↦ A.card = 1) = powersetCard 1 F := by
    ext A
    rw [mem_filter, mem_powersetCard, mem_powerset]
  rw [hpow1]
  have hconst : ∀ A ∈ powersetCard 1 F,
      q ^ A.card * (1 - q) ^ (F.card - A.card) = q * (1 - q) ^ (F.card - 1) := by
    intro A hA
    have hAc : A.card = 1 := (mem_powersetCard.mp hA).2
    rw [hAc, pow_one]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, Nat.choose_one_right, nsmul_eq_mul,
    mul_assoc]

/-- Finite-$n$ random-set lower bound: sampling each point of $\mathbb{F}_2^n$ independently
with probability $2^{-d}$ shows that for $d \le n$,
$(1 - 2^{-d})^{2^d - 1} \le \lambda^*(n, d, 1)$. -/
theorem le_lambdaStar_singleton {n d : ℕ} (hdn : d ≤ n) :
    (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) ≤ lambdaStar n d 1 := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    Finite.of_injective _ AffineSubspace.coe_injective
  let q : ℝ := (2 : ℝ)⁻¹ ^ d
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  let U : Finset (Fin n → ZMod 2) := univ
  let w (S : Finset (Fin n → ZMod 2)) : ℝ :=
    q ^ S.card * (1 - q) ^ (Fintype.card (Fin n → ZMod 2) - S.card)
  have hw0 : ∀ S ∈ U.powerset, 0 ≤ w S := fun S _ ↦
    mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)
  have hw_sum : ∑ S ∈ U.powerset, w S = 1 := by
    simpa [U, w, card_univ] using bernoulli_sum_powerset U q
  have hflat_exp : ∀ F ∈ (finite_affSet n d).toFinset,
      (∑ S ∈ U.powerset,
        (if ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = 1
          then (1 : ℝ) else 0) * w S) =
        (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) := by
    intro F hF
    have hFm : F ∈ affSet n d := (Set.Finite.mem_toFinset _).mp hF
    let Ffin : Finset (Fin n → ZMod 2) := (Set.toFinite (F : Set (Fin n → ZMod 2))).toFinset
    have hFfin_card : Ffin.card = 2 ^ d := by
      rw [← Set.ncard_eq_toFinset_card (F : Set (Fin n → ZMod 2)),
        ncard_points_of_mem_affSet hFm]
    have hinter_eq : ∀ S : Finset (Fin n → ZMod 2),
        ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = (S ∩ Ffin).card := by
      intro S
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [Ffin, Set.inter_comm]
    simp_rw [hinter_eq]
    rw [bernoulli_singleton_inter_sum Ffin q, hFfin_card]
    have hmul1 : ((2 ^ d : ℕ) : ℝ) * q = 1 := by
      simp only [q, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
      exact mul_inv_cancel₀ (by positivity)
    rw [hmul1, one_mul]
  have hAff_pos : (0 : ℝ) < ((affSet n d).ncard : ℝ) := by
    exact_mod_cast ncard_affSet_pos hdn
  have hlambda_S : ∀ S : Finset (Fin n → ZMod 2),
      lambdaStarA n d 1 (S : Set (Fin n → ZMod 2)) =
        (∑ F ∈ (finite_affSet n d).toFinset,
          if ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = 1
          then (1 : ℝ) else 0) / ((affSet n d).ncard : ℝ) := by
    intro S
    rw [lambdaStarA_def]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcard_filt : ((finite_affSet n d).toFinset.filter
        (fun F : AffineSubspace (ZMod 2) (Fin n → ZMod 2) ↦
          ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = 1)).card =
        {F ∈ affSet n d |
          ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = 1}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext F
      simp
    exact_mod_cast hcard_filt.symm
  have havg : (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) =
      ∑ S ∈ U.powerset, w S * lambdaStarA n d 1 (S : Set (Fin n → ZMod 2)) := by
    simp_rw [hlambda_S, mul_div_assoc', ← sum_div]
    have hcomm : (∑ S ∈ U.powerset, w S *
          ∑ F ∈ (finite_affSet n d).toFinset,
            if ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = 1
            then (1 : ℝ) else 0) =
        ∑ F ∈ (finite_affSet n d).toFinset,
          ∑ S ∈ U.powerset,
            (if ((F : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard = 1
              then (1 : ℝ) else 0) * w S := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun F _ ↦ sum_congr rfl fun S _ ↦ mul_comm _ _
    rw [hcomm, sum_congr rfl hflat_exp, sum_const,
      ← Set.ncard_eq_toFinset_card _ (finite_affSet n d), nsmul_eq_mul,
      mul_div_cancel_left₀ _ hAff_pos.ne']
  rw [havg]
  calc ∑ S ∈ U.powerset, w S * lambdaStarA n d 1 (S : Set (Fin n → ZMod 2))
      ≤ ∑ S ∈ U.powerset, w S * lambdaStar n d 1 :=
        sum_le_sum fun S hS ↦
          mul_le_mul_of_nonneg_left (lambdaStarA_le_lambdaStar n d 1 _) (hw0 S hS)
    _ = (∑ S ∈ U.powerset, w S) * lambdaStar n d 1 := (sum_mul _ _ _).symm
    _ = lambdaStar n d 1 := by rw [hw_sum, one_mul]

/-- Asymptotic random-set lower bound: for every $d \in \mathbb{N}$,
$(1 - 2^{-d})^{2^d - 1} \le \lambda^*(d, 1)$. -/
theorem le_lambdaStarLimit_singleton (d : ℕ) :
    (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) ≤ lambdaStarLimit d 1 := by
  refine le_lambdaStarLimit_of_eventually ?_
  filter_upwards [eventually_ge_atTop d] with n hdn
  exact le_lambdaStar_singleton hdn

/-- Exact evaluation of the singleton asymptotic maximum density: for every integer $d \ge 1$,
$\lambda^*(d, 1) = (1 - 2^{-d})^{2^d - 1}$. -/
theorem lambdaStarLimit_singleton_eq {d : ℕ} (hd : 1 ≤ d) :
    lambdaStarLimit d 1 = (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) :=
  le_antisymm (lambdaStarLimit_singleton_le hd) (le_lambdaStarLimit_singleton d)

/-- Asymptotic limit of the singleton maximum density:
$\lim_{d \to \infty} \lambda^*(d, 1) = e^{-1}$. -/
theorem tendsto_lambdaStarLimit_singleton :
    Tendsto (fun d : ℕ ↦ lambdaStarLimit d 1) atTop (nhds (Real.exp (-1))) := by
  have hpow2_atTop : Tendsto (fun d : ℕ ↦ (2 : ℕ) ^ d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hexp_seq : Tendsto (fun m : ℕ ↦ (1 + (-1 : ℝ) / (m : ℝ)) ^ m) atTop
      (nhds (Real.exp (-1))) :=
    Real.tendsto_one_add_div_pow_exp (-1)
  have hcomp : Tendsto (fun d : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d)) atTop
      (nhds (Real.exp (-1))) := by
    refine (hexp_seq.comp hpow2_atTop).congr fun d ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, neg_div, one_div, sub_eq_add_neg]
  have hinv_tendsto : Tendsto (fun d : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ d)⁻¹) atTop (nhds 1) := by
    have h0 : Tendsto (fun d : ℕ ↦ (2 : ℝ)⁻¹ ^ d) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have h1 : Tendsto (fun d : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ d) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h0
    simpa using h1.inv₀ one_ne_zero
  have hprod : Tendsto (fun d : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d) * (1 - (2 : ℝ)⁻¹ ^ d)⁻¹)
      atTop (nhds (Real.exp (-1))) := by
    simpa using hcomp.mul hinv_tendsto
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [lambdaStarLimit_singleton_eq hd]
  have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hbase_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ d := by
    have hlt : (2 : ℝ)⁻¹ ^ d < 1 :=
      pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hd)
    linarith
  have hsplit : (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d) =
      (1 - (2 : ℝ)⁻¹ ^ d) ^ (2 ^ d - 1) * (1 - (2 : ℝ)⁻¹ ^ d) := by
    rw [← pow_succ, Nat.sub_add_cancel h2d_pos]
  rw [hsplit, mul_assoc, mul_inv_cancel₀ hbase_pos.ne', mul_one]

/-- Sanity check at $d = 1$: $\lambda^*(1, 1) = 1 / 2$. -/
theorem lambdaStarLimit_one_one : lambdaStarLimit 1 1 = 1 / 2 := by
  rw [lambdaStarLimit_singleton_eq (le_refl 1)]
  norm_num

end RandomSetLowerBoundAndMainTheorem

end Papers.arxiv_2607_25920
