module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.LocalEulerProduct

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Multivariate Exponent-Monoid Convolution and Local Dirichlet Coefficients

This module develops the general multivariate exponent-monoid convolution algebra and single-prime
local Dirichlet coefficients used to assemble absolutely convergent ($L^1$) multivariate
Dirichlet-series expansions for the normalized Euler product $\prod_{p > w} \widetilde{E}_{p}$ in
Subsection 6.2 of `main__1_.tex` (v3).

## Main declarations

- `Papers.arxiv_2604_15042.dirichletMonomial`, `Papers.arxiv_2604_15042.dirichletMonomial_def`,
  `Papers.arxiv_2604_15042.dirichletMonomial_one`,
  `Papers.arxiv_2604_15042.norm_dirichletMonomial_le_one`,
  `Papers.arxiv_2604_15042.norm_dirichletMonomial_expToNat_le_one`,
  `Papers.arxiv_2604_15042.dirichletMonomial_primeProd`: multivariate Dirichlet monomial
  $\prod_i m_i^{-w_i} (m'_i)^{-w'_i}$ and its prime-power multiplicativity.
- `Papers.arxiv_2604_15042.expToNat`, `Papers.arxiv_2604_15042.expToNat_def`,
  `Papers.arxiv_2604_15042.expToNat_zero`, `Papers.arxiv_2604_15042.tupleAdd`,
  `Papers.arxiv_2604_15042.tupleAdd_def`, `Papers.arxiv_2604_15042.tupleAdd_zero_left`,
  `Papers.arxiv_2604_15042.tupleAdd_zero_right`: exponent-tuple embedding at prime $p$ and
  coordinatewise exponent addition.
- `Papers.arxiv_2604_15042.expConv`, `Papers.arxiv_2604_15042.expConv_def`,
  `Papers.arxiv_2604_15042.expConv_zero`,
  `Papers.arxiv_2604_15042.expConv_summable_norm_and_le`,
  `Papers.arxiv_2604_15042.expConv_tsum_eval`: $L^1$ Dirichlet convolution on the exponent monoid
  $(\mathbb{N}^K \times \mathbb{N}^K, +)$.
- `Papers.arxiv_2604_15042.zetaCoordCoeff`, `Papers.arxiv_2604_15042.zetaCoordCoeff_def`,
  `Papers.arxiv_2604_15042.zetaCoordCoeff_zero`, `Papers.arxiv_2604_15042.zetaLocalCoeff`,
  `Papers.arxiv_2604_15042.zetaLocalCoeff_def`, `Papers.arxiv_2604_15042.zetaLocalCoeff_zero`,
  `Papers.arxiv_2604_15042.summable_and_tsum_finset_pi_prod`,
  `Papers.arxiv_2604_15042.zetaLocalCoeff_props`: exact single-prime Taylor/Dirichlet
  coefficients for the zeta multiplier $Z_p$.
- `Papers.arxiv_2604_15042.elemExpFinset`, `Papers.arxiv_2604_15042.elemExpFinset_def`,
  `Papers.arxiv_2604_15042.elemExpFinset_witnesses`,
  `Papers.arxiv_2604_15042.eulerLocalCoeff`, `Papers.arxiv_2604_15042.eulerLocalCoeff_def`,
  `Papers.arxiv_2604_15042.eulerLocalCoeff_eq_zero_of_notMem`,
  `Papers.arxiv_2604_15042.eulerLocalCoeff_props`: finite support and exact single-prime
  coefficients for $E_{k_\ast, d_\ast, p}$.
- `Papers.arxiv_2604_15042.normLocalCoeff`, `Papers.arxiv_2604_15042.normLocalCoeff_def`,
  `Papers.arxiv_2604_15042.normLocalCoeff_zero_of_not_dvd`,
  `Papers.arxiv_2604_15042.normLocalCoeff_not_dvd_bounds`,
  `Papers.arxiv_2604_15042.normLocalCoeff_summable_norm`,
  `Papers.arxiv_2604_15042.normLocalCoeff_tsum_norm_dvd_le`,
  `Papers.arxiv_2604_15042.normLocalCoeff_tsum_eval`: convolved normalized local coefficient
  $c_p = e_p \ast z_p$ for $\widetilde{E}_{k_\ast, d_\ast, p}$, $O(K^2 / p^2)$ cancellation bound
  when $p \nmid d_\ast$, and $L^1$ norm bound when $p \mid d_\ast$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2
  (Lemma `\label{lem:sieve-integral}`):
  `Papers.arxiv_2604_15042.dirichletMonomial`, `Papers.arxiv_2604_15042.expConv`,
  `Papers.arxiv_2604_15042.zetaLocalCoeff`, `Papers.arxiv_2604_15042.eulerLocalCoeff`,
  `Papers.arxiv_2604_15042.normLocalCoeff`,
  `Papers.arxiv_2604_15042.normLocalCoeff_not_dvd_bounds`,
  `Papers.arxiv_2604_15042.normLocalCoeff_tsum_eval`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

/-! ### 1. Multivariate Exponent Monoid and Dirichlet Convolution -/

section ExponentConvolution

private lemma norm_nat_cpow_neg {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ‖(n : ℂ) ^ (-z)‖ = (n : ℝ) ^ (-z.re) := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn), Complex.neg_re]

private lemma norm_nat_cpow_neg_le_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(n : ℂ) ^ (-z)‖ ≤ 1 := by
  rw [norm_nat_cpow_neg (Nat.pos_of_ne_zero (by omega))]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hz)

/-- Multivariate Dirichlet monomial `∏ i, (m_i)^(-w_i) * (m'_i)^(-w'_i)`. -/
noncomputable def dirichletMonomial {K : ℕ} (w w' : Fin K → ℂ)
    (mm' : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)

/-- Defining equation for `dirichletMonomial`. -/
lemma dirichletMonomial_def {K : ℕ} (w w' : Fin K → ℂ)
    (mm' : (Fin K → ℕ) × (Fin K → ℕ)) :
    dirichletMonomial w w' mm' =
      ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i) := rfl

@[simp, grind =]
lemma dirichletMonomial_one {K : ℕ} (w w' : Fin K → ℂ) :
    dirichletMonomial w w' (fun _ ↦ 1, fun _ ↦ 1) = 1 := by
  simp [dirichletMonomial_def]

/-- Norm bound `‖dirichletMonomial w w' mm'‖ ≤ 1` when `0 < Re(w_i), 0 < Re(w'_i)` and all
entries of `mm'` are at least `1`. -/
theorem norm_dirichletMonomial_le_one {K : ℕ} {w w' : Fin K → ℂ}
    (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) {mm' : (Fin K → ℕ) × (Fin K → ℕ)}
    (hpos : ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) :
    ‖dirichletMonomial w w' mm'‖ ≤ 1 := by
  rw [dirichletMonomial_def, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_nat_cpow_neg_le_one (hpos i).2 (hw i).2.le)).trans
    (norm_nat_cpow_neg_le_one (hpos i).1 (hw i).1.le)

private lemma dirichletMonomial_mul {K : ℕ} (w w' : Fin K → ℂ)
    (a b : (Fin K → ℕ) × (Fin K → ℕ)) :
    dirichletMonomial w w' (fun i ↦ a.1 i * b.1 i, fun i ↦ a.2 i * b.2 i) =
      dirichletMonomial w w' a * dirichletMonomial w w' b := by
  simp only [dirichletMonomial_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : ((a.1 i * b.1 i : ℕ) : ℂ) ^ (-w i) =
      (a.1 i : ℂ) ^ (-w i) * (b.1 i : ℂ) ^ (-w i) := by
    rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast]
  have h2 : ((a.2 i * b.2 i : ℕ) : ℂ) ^ (-w' i) =
      (a.2 i : ℂ) ^ (-w' i) * (b.2 i : ℂ) ^ (-w' i) := by
    rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [h1, h2]; ring

/-- Embedding of an exponent pair `(e₁, e₂)` at prime `p` into `(p ^ e₁ i, p ^ e₂ i)`. -/
def expToNat {K : ℕ} (p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    (Fin K → ℕ) × (Fin K → ℕ) :=
  (fun i ↦ p ^ e.1 i, fun i ↦ p ^ e.2 i)

/-- Defining equation for `expToNat`. -/
lemma expToNat_def {K : ℕ} (p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    expToNat p e = (fun i ↦ p ^ e.1 i, fun i ↦ p ^ e.2 i) := rfl

@[simp, grind =]
lemma expToNat_zero {K : ℕ} (p : ℕ) :
    expToNat (K := K) p (fun _ ↦ 0, fun _ ↦ 0) = (fun _ ↦ 1, fun _ ↦ 1) := by
  simp [expToNat_def]

private lemma dirichletMonomial_expToNat {K p : ℕ} (w w' : Fin K → ℂ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    dirichletMonomial w w' (expToNat p e) =
      ∏ i : Fin K, ((p : ℂ) ^ (-w i)) ^ (e.1 i) * ((p : ℂ) ^ (-w' i)) ^ (e.2 i) := by
  simp only [dirichletMonomial_def, expToNat_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow (a : ℕ) (z : ℂ) : ((p ^ a : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ a := by
    induction a with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]
  rw [hpow, hpow]

/-- Norm bound `‖dirichletMonomial w w' (expToNat p e)‖ ≤ 1` when `0 < p` and
`0 < Re(w_i), 0 < Re(w'_i)`. -/
theorem norm_dirichletMonomial_expToNat_le_one {K p : ℕ} (hp : 0 < p) {w w' : Fin K → ℂ}
    (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    ‖dirichletMonomial w w' (expToNat p e)‖ ≤ 1 := by
  rw [expToNat_def]
  exact norm_dirichletMonomial_le_one hw fun i ↦ ⟨Nat.one_le_pow _ _ hp, Nat.one_le_pow _ _ hp⟩

private lemma nat_prod_cpow_eq_prod_cpow {ι : Type*} (s : Finset ι) (a : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, a i : ℕ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Nat.cast_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_natCast, ih]

/-- Multiplicativity of `dirichletMonomial` over finite prime-power factorizations. -/
theorem dirichletMonomial_primeProd {K : ℕ} {S : Finset ℕ} (w w' : Fin K → ℂ)
    (e : S → (Fin K → ℕ) × (Fin K → ℕ)) :
    dirichletMonomial w w'
        (fun i ↦ ∏ p : S, p.1 ^ (e p).1 i, fun i ↦ ∏ p : S, p.1 ^ (e p).2 i) =
      ∏ p : S, dirichletMonomial w w' (expToNat p.1 (e p)) := by
  simp only [dirichletMonomial_def, expToNat_def]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_mul_distrib, nat_prod_cpow_eq_prod_cpow, nat_prod_cpow_eq_prod_cpow]

/-- Coordinatewise addition on exponent pairs `(Fin K → ℕ) × (Fin K → ℕ)`. -/
def tupleAdd {K : ℕ} (e₁ e₂ : (Fin K → ℕ) × (Fin K → ℕ)) :
    (Fin K → ℕ) × (Fin K → ℕ) :=
  (fun i ↦ e₁.1 i + e₂.1 i, fun i ↦ e₁.2 i + e₂.2 i)

/-- Defining equation for `tupleAdd`. -/
lemma tupleAdd_def {K : ℕ} (e₁ e₂ : (Fin K → ℕ) × (Fin K → ℕ)) :
    tupleAdd e₁ e₂ = (fun i ↦ e₁.1 i + e₂.1 i, fun i ↦ e₁.2 i + e₂.2 i) := rfl

@[simp, grind =]
lemma tupleAdd_zero_left {K : ℕ} (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    tupleAdd (fun _ ↦ 0, fun _ ↦ 0) e = e := by
  ext i <;> simp [tupleAdd_def]

@[simp, grind =]
lemma tupleAdd_zero_right {K : ℕ} (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    tupleAdd e (fun _ ↦ 0, fun _ ↦ 0) = e := by
  ext i <;> simp [tupleAdd_def]

private lemma expToNat_tupleAdd {K p : ℕ} (e₁ e₂ : (Fin K → ℕ) × (Fin K → ℕ)) :
    expToNat p (tupleAdd e₁ e₂) =
      (fun i ↦ (expToNat p e₁).1 i * (expToNat p e₂).1 i,
       fun i ↦ (expToNat p e₁).2 i * (expToNat p e₂).2 i) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp [expToNat_def, tupleAdd_def, pow_add]

/-- Exponent-monoid convolution `(f * g)(e) = ∑'_{e₁ + e₂ = e} f(e₁) * g(e₂)`. -/
noncomputable def expConv {K : ℕ} (f g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  ∑' x : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
      tupleAdd x.1 x.2 = e}, f x.1.1 * g x.1.2

/-- Defining equation for `expConv`. -/
lemma expConv_def {K : ℕ} (f g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    expConv f g e =
      ∑' x : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
          tupleAdd x.1 x.2 = e}, f x.1.1 * g x.1.2 := rfl

@[simp, grind =]
theorem expConv_zero {K : ℕ} (f g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ) :
    expConv f g (fun _ ↦ 0, fun _ ↦ 0) = f (fun _ ↦ 0, fun _ ↦ 0) * g (fun _ ↦ 0, fun _ ↦ 0) := by
  let z0 : (Fin K → ℕ) × (Fin K → ℕ) := (fun _ ↦ 0, fun _ ↦ 0)
  let x0 : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
      tupleAdd x.1 x.2 = z0} := ⟨(z0, z0), by ext i <;> simp [tupleAdd_def, z0]⟩
  have huniq : ∀ x : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
      tupleAdd x.1 x.2 = z0}, x = x0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · have h : a.1 i + b.1 i = 0 := congrFun (congrArg Prod.fst hab) i
      change a.1 i = 0; omega
    · have h : a.2 i + b.2 i = 0 := congrFun (congrArg Prod.snd hab) i
      change a.2 i = 0; omega
    · have h : a.1 i + b.1 i = 0 := congrFun (congrArg Prod.fst hab) i
      change b.1 i = 0; omega
    · have h : a.2 i + b.2 i = 0 := congrFun (congrArg Prod.snd hab) i
      change b.2 i = 0; omega
  rw [expConv_def, tsum_eq_single x0 fun x hx ↦ absurd (huniq x) hx]

/-- Submultiplicativity of the `L^1` norm under `expConv`. -/
theorem expConv_summable_norm_and_le {K : ℕ}
    {f g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ}
    (hf : Summable fun e ↦ ‖f e‖) (hg : Summable fun e ↦ ‖g e‖) :
    Summable (fun e ↦ ‖expConv f g e‖) ∧
      ∑' e, ‖expConv f g e‖ ≤ (∑' e, ‖f e‖) * ∑' e, ‖g e‖ := by
  have hmul : Summable (fun x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) ↦
      ‖f x.1‖ * ‖g x.2‖) := hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let addFn : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) →
      (Fin K → ℕ) × (Fin K → ℕ) := fun x ↦ tupleAdd x.1 x.2
  have hfib := hmul.hasSum.tsum_fiberwise addFn
  have hprod_eq : (∑' x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)),
      ‖f x.1‖ * ‖g x.2‖) = (∑' e, ‖f e‖) * ∑' e, ‖g e‖ :=
    (hf.tsum_mul_tsum hg hmul).symm
  have hle (e : (Fin K → ℕ) × (Fin K → ℕ)) :
      ‖expConv f g e‖ ≤ ∑' x : addFn ⁻¹' {e}, ‖f x.1.1‖ * ‖g x.1.2‖ := by
    have hsub : Summable (fun x : addFn ⁻¹' {e} ↦ ‖f x.1.1 * g x.1.2‖) :=
      (hmul.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_mul_le _ _)
    calc ‖expConv f g e‖ ≤ ∑' x : addFn ⁻¹' {e}, ‖f x.1.1 * g x.1.2‖ :=
          norm_tsum_le_tsum_norm hsub
      _ ≤ ∑' x : addFn ⁻¹' {e}, ‖f x.1.1‖ * ‖g x.1.2‖ :=
          hsub.tsum_le_tsum (fun x ↦ norm_mul_le _ _) (hmul.subtype _)
  have hs : Summable (fun e ↦ ‖expConv f g e‖) :=
    hfib.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨hs, ?_⟩
  calc ∑' e, ‖expConv f g e‖
      ≤ ∑' e, ∑' x : addFn ⁻¹' {e}, ‖f x.1.1‖ * ‖g x.1.2‖ :=
        hs.tsum_le_tsum hle hfib.summable
    _ = ∑' x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)), ‖f x.1‖ * ‖g x.2‖ :=
        hfib.tsum_eq
    _ = (∑' e, ‖f e‖) * ∑' e, ‖g e‖ := hprod_eq

/-- Evaluation of a convolved single-prime Dirichlet series as the product of the two series. -/
theorem expConv_tsum_eval {K p : ℕ} (hp : p.Prime)
    {f g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ}
    (hf : Summable fun e ↦ ‖f e‖) (hg : Summable fun e ↦ ‖g e‖)
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    ∑' e, expConv f g e * dirichletMonomial w w' (expToNat p e) =
      (∑' e, f e * dirichletMonomial w w' (expToNat p e)) *
        (∑' e, g e * dirichletMonomial w w' (expToNat p e)) := by
  have hm_bd (e) : ‖dirichletMonomial w w' (expToNat p e)‖ ≤ 1 :=
    norm_dirichletMonomial_expToNat_le_one hp.pos hw e
  have hf' : Summable fun e ↦ ‖f e * dirichletMonomial w w' (expToNat p e)‖ :=
    hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun e ↦ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hm_bd e))
  have hg' : Summable fun e ↦ ‖g e * dirichletMonomial w w' (expToNat p e)‖ :=
    hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun e ↦ by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hm_bd e))
  rw [tsum_mul_tsum_of_summable_norm hf' hg']
  have hmul_sum : Summable (fun x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) ↦
      (f x.1 * dirichletMonomial w w' (expToNat p x.1)) *
      (g x.2 * dirichletMonomial w w' (expToNat p x.2))) :=
    summable_mul_of_summable_norm hf' hg'
  rw [← (hmul_sum.hasSum.tsum_fiberwise (fun x ↦ tupleAdd x.1 x.2)).tsum_eq]
  refine tsum_congr fun e ↦ ?_
  have hsub : Summable (fun x : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
      tupleAdd x.1 x.2 = e} ↦ f x.1.1 * g x.1.2) :=
    (summable_mul_of_summable_norm hf hg).subtype _
  rw [expConv_def, ← hsub.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  have hx : dirichletMonomial w w' (expToNat p e) =
      dirichletMonomial w w' (expToNat p x.1.1) * dirichletMonomial w w' (expToNat p x.1.2) := by
    have heq : tupleAdd x.1.1 x.1.2 = e := x.2
    calc dirichletMonomial w w' (expToNat p e)
        = dirichletMonomial w w' (expToNat p (tupleAdd x.1.1 x.1.2)) :=
          congrArg (fun t ↦ dirichletMonomial w w' (expToNat p t)) heq.symm
      _ = dirichletMonomial w w' (expToNat p x.1.1) *
            dirichletMonomial w w' (expToNat p x.1.2) := by
          rw [expToNat_tupleAdd, dirichletMonomial_mul]
  rw [hx]; ring

end ExponentConvolution

/-! ### 2. Local Zeta Multiplier Coefficients -/

section ZetaCoefficients

/-- Single-coordinate Taylor coefficient at `(a, b) ∈ ℕ × ℕ` for the local zeta factor
`(1 - p^(-(1 + z₁ + z₂))) / ((1 - p^(-(1 + z₁))) * (1 - p^(-(1 + z₂))))`. -/
noncomputable def zetaCoordCoeff (p : ℕ) (ab : ℕ × ℕ) : ℂ :=
  if ab.1 = 0 ∧ ab.2 = 0 then 1
  else if ab.1 = 0 ∨ ab.2 = 0 then (p : ℂ)⁻¹ ^ (ab.1 + ab.2)
  else (p : ℂ)⁻¹ ^ (ab.1 + ab.2) - (p : ℂ)⁻¹ ^ (ab.1 + ab.2 - 1)

/-- Defining equation for `zetaCoordCoeff`. -/
lemma zetaCoordCoeff_def (p : ℕ) (ab : ℕ × ℕ) :
    zetaCoordCoeff p ab =
      if ab.1 = 0 ∧ ab.2 = 0 then 1
      else if ab.1 = 0 ∨ ab.2 = 0 then (p : ℂ)⁻¹ ^ (ab.1 + ab.2)
      else (p : ℂ)⁻¹ ^ (ab.1 + ab.2) - (p : ℂ)⁻¹ ^ (ab.1 + ab.2 - 1) := rfl

@[simp, grind =]
lemma zetaCoordCoeff_zero (p : ℕ) : zetaCoordCoeff p (0, 0) = 1 := by
  simp [zetaCoordCoeff_def]

private lemma zetaCoordCoeff_norm_sum {p : ℕ} (hp : 4 ≤ p) :
    Summable (fun ab : ℕ × ℕ ↦ ‖zetaCoordCoeff p ab‖) ∧
      (∑' ab : ℕ × ℕ, if ab = (0, 0) then (0 : ℝ) else ‖zetaCoordCoeff p ab‖) ≤
        3 / (p : ℝ) + 4 / (p : ℝ) ^ 2 := by
  have hp4R : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1m_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hgeom : Summable (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hinv_lt
  have hgeom1 : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) = (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
  have hnorm_ab (a b : ℕ) :
      ‖zetaCoordCoeff p (a, b)‖ =
        if a = 0 ∧ b = 0 then 1
        else if a = 0 ∨ b = 0 then ((p : ℝ)⁻¹) ^ (a + b)
        else (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ (a + b - 1) := by
    simp only [zetaCoordCoeff_def]
    split_ifs with h1 h2
    · simp
    · simp [norm_pow, norm_inv]
    · push Not at h2
      have hab : a + b = (a + b - 1) + 1 := by omega
      have hpow_eq : (p : ℂ)⁻¹ ^ (a + b) = (p : ℂ)⁻¹ ^ (a + b - 1) * (p : ℂ)⁻¹ := by
        rw [← pow_succ, ← hab]
      have hfac : (p : ℂ)⁻¹ ^ (a + b) - (p : ℂ)⁻¹ ^ (a + b - 1) =
          -((1 - (p : ℂ)⁻¹) * (p : ℂ)⁻¹ ^ (a + b - 1)) := by rw [hpow_eq]; ring
      rw [hfac, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      have hreal : (1 - (p : ℂ)⁻¹) = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg h1m_pos.le]
  have hsumm : Summable (fun ab : ℕ × ℕ ↦ ‖zetaCoordCoeff p ab‖) := by
    have hprod_s : Summable (fun ab : ℕ × ℕ ↦ ((p : ℝ)⁻¹) ^ ab.1 * ((p : ℝ)⁻¹) ^ ab.2 * (p : ℝ)) :=
      (hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right (p : ℝ)
    refine hprod_s.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ab ↦ ?_
    rw [hnorm_ab ab.1 ab.2]
    split_ifs with h1 h2
    · simp only [h1.1, h1.2, pow_zero, mul_one, one_mul]; linarith
    · rw [pow_add]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    · push Not at h2
      have hab : ab.1 + ab.2 = (ab.1 + ab.2 - 1) + 1 := by omega
      rw [← pow_add, hab, pow_succ, mul_assoc, inv_mul_cancel₀ hp0.ne', mul_one]
      exact mul_le_of_le_one_left (by positivity) (by linarith [inv_nonneg.mpr hp0.le])
  refine ⟨hsumm, ?_⟩
  have hs' : Summable (fun ab : ℕ × ℕ ↦ if ab = (0, 0) then (0 : ℝ) else ‖zetaCoordCoeff p ab‖) :=
    hsumm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun ab ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  have hsplit : (∑' ab : ℕ × ℕ, if ab = (0, 0) then (0 : ℝ) else ‖zetaCoordCoeff p ab‖) =
      (∑' a : ℕ, ((p : ℝ)⁻¹) ^ (a + 1)) + (∑' b : ℕ, ((p : ℝ)⁻¹) ^ (b + 1)) +
        (1 - (p : ℝ)⁻¹) * (p : ℝ) * (∑' a : ℕ, ((p : ℝ)⁻¹) ^ (a + 1)) *
          (∑' b : ℕ, ((p : ℝ)⁻¹) ^ (b + 1)) := by
    rw [hs'.tsum_prod, (hs'.prod).tsum_eq_zero_add]
    have hrow0 : (∑' b : ℕ, if ((0 : ℕ), b) = (0, 0) then (0 : ℝ) else ‖zetaCoordCoeff p (0, b)‖) =
        ∑' b : ℕ, ((p : ℝ)⁻¹) ^ (b + 1) := by
      rw [(hs'.prod_factor 0).tsum_eq_zero_add, ite_eq_left rfl, zero_add]
      refine tsum_congr fun b ↦ ?_
      rw [ite_eq_right (by simp), hnorm_ab 0 (b + 1)]; simp
    have hrow_pos (a : ℕ) :
        (∑' b : ℕ, if (a + 1, b) = (0, 0) then (0 : ℝ) else ‖zetaCoordCoeff p (a + 1, b)‖) =
          ((p : ℝ)⁻¹) ^ (a + 1) +
            (1 - (p : ℝ)⁻¹) * (p : ℝ) * ((p : ℝ)⁻¹) ^ (a + 1) *
              (∑' b : ℕ, ((p : ℝ)⁻¹) ^ (b + 1)) := by
      rw [(hs'.prod_factor (a + 1)).tsum_eq_zero_add]
      have hb0 : (if (a + 1, (0 : ℕ)) = (0, 0) then (0 : ℝ) else ‖zetaCoordCoeff p (a + 1, 0)‖) =
          ((p : ℝ)⁻¹) ^ (a + 1) := by rw [ite_eq_right (by simp), hnorm_ab (a + 1) 0]; simp
      rw [hb0, ← tsum_mul_left]; congr 1
      refine tsum_congr fun b ↦ ?_
      rw [ite_eq_right (by simp), hnorm_ab (a + 1) (b + 1)]
      have hne1 : a + 1 ≠ 0 := Nat.succ_ne_zero a
      have hne2 : b + 1 ≠ 0 := Nat.succ_ne_zero b
      simp only [hne1, hne2, and_self, or_self, ↓reduceIte]
      have hexp : a + 1 + (b + 1) - 1 = a + (b + 1) := by omega
      rw [hexp, pow_add, pow_succ (p : ℝ)⁻¹ a]
      have hcancel : (p : ℝ) * ((p : ℝ)⁻¹ ^ a * (p : ℝ)⁻¹) = (p : ℝ)⁻¹ ^ a := by
        rw [mul_comm (p : ℝ), mul_assoc, inv_mul_cancel₀ hp0.ne', mul_one]
      calc (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹ ^ a * (p : ℝ)⁻¹ ^ (b + 1))
          = (1 - (p : ℝ)⁻¹) * ((p : ℝ) * ((p : ℝ)⁻¹ ^ a * (p : ℝ)⁻¹)) * (p : ℝ)⁻¹ ^ (b + 1) := by
            rw [hcancel]; ring
        _ = (1 - (p : ℝ)⁻¹) * (p : ℝ) * ((p : ℝ)⁻¹ ^ a * (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ (b + 1) := by
            ring
    rw [hrow0]; simp_rw [hrow_pos]
    have hg1 : Summable (fun a : ℕ ↦ ((p : ℝ)⁻¹) ^ (a + 1)) := (summable_nat_add_iff 1).mpr hgeom
    rw [hg1.tsum_add ((hg1.mul_left _).mul_right _), tsum_mul_right, tsum_mul_left]; ring
  rw [hsplit, hgeom1]
  have hne1 : 1 - (p : ℝ)⁻¹ ≠ 0 := h1m_pos.ne'
  have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ + (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ +
      (1 - (p : ℝ)⁻¹) * (p : ℝ) * ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) *
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹) =
      3 / (p : ℝ) + 3 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp; ring
  rw [heq]
  have h34 : 3 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hp0 (by linarith)) (sq_pos_of_pos hp0)]; nlinarith
  linarith

private lemma zetaCoordCoeff_tsum_eval {p : ℕ} (hp : p.Prime) {z₁ z₂ : ℂ}
    (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    ∑' ab : ℕ × ℕ, zetaCoordCoeff p ab * ((p : ℂ) ^ (-z₁)) ^ ab.1 * ((p : ℂ) ^ (-z₂)) ^ ab.2 =
      (1 - (p : ℂ) ^ (-(1 + z₁ + z₂))) /
        ((1 - (p : ℂ) ^ (-(1 + z₁))) * (1 - (p : ℂ) ^ (-(1 + z₂)))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let x : ℂ := (p : ℂ) ^ (-(1 + z₁))
  let y : ℂ := (p : ℂ) ^ (-(1 + z₂))
  have hx_lt : ‖x‖ < 1 := by
    rw [norm_nat_cpow_neg hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hy_lt : ‖y‖ < 1 := by
    rw [norm_nat_cpow_neg hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hx_eq : x = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z₁) := by
    dsimp [x]; rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  have hy_eq : y = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z₂) := by
    dsimp [y]; rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  have hxy_eq : (p : ℂ) ^ (-(1 + z₁ + z₂)) = (p : ℂ) * x * y := by
    rw [hx_eq, hy_eq, show -(1 + z₁ + z₂) = -1 + (-z₁ + -z₂) by ring,
      Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
    field_simp
  have hgx : Summable (fun a : ℕ ↦ ‖x ^ a‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx_lt
  have hgy : Summable (fun b : ℕ ↦ ‖y ^ b‖) := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg y) hy_lt
  have hprod_sum : Summable (fun ab : ℕ × ℕ ↦ x ^ ab.1 * y ^ ab.2) :=
    summable_mul_of_summable_norm hgx hgy
  have hgeo_prod : (∑' ab : ℕ × ℕ, x ^ ab.1 * y ^ ab.2) = (1 - x)⁻¹ * (1 - y)⁻¹ := by
    rw [← tsum_mul_tsum_of_summable_norm hgx hgy,
      tsum_geometric_of_norm_lt_one hx_lt, tsum_geometric_of_norm_lt_one hy_lt]
  have hshift : ∑' ab : ℕ × ℕ, (if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then (p : ℂ) * x ^ ab.1 * y ^ ab.2 else 0) =
      (p : ℂ) * x * y * ((1 - x)⁻¹ * (1 - y)⁻¹) := by
    rw [← hgeo_prod, ← tsum_mul_left]
    have hinj : Function.Injective (fun ab : ℕ × ℕ ↦ (ab.1 + 1, ab.2 + 1)) := fun a b h ↦ by
      have h1 : a.1 + 1 = b.1 + 1 := congrArg Prod.fst h
      have h2 : a.2 + 1 = b.2 + 1 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)
    refine tsum_eq_tsum_of_ne_zero_bij (fun ab ↦ (ab.1.1 + 1, ab.1.2 + 1))
      (fun a b h ↦ Subtype.ext (hinj h)) ?_ ?_
    · intro ab hab
      simp only [Function.mem_support, ne_eq] at hab
      have hge : 1 ≤ ab.1 ∧ 1 ≤ ab.2 := by by_contra hc; exact hab (ite_eq_right hc)
      refine ⟨⟨(ab.1 - 1, ab.2 - 1), ?_⟩, ?_⟩
      · simp only [Function.mem_support, ne_eq]; intro h0; apply hab; rw [ite_eq_left hge]
        have : (p : ℂ) * x ^ ab.1 * y ^ ab.2 =
            (p : ℂ) * x * y * (x ^ (ab.1 - 1) * y ^ (ab.2 - 1)) := by
          conv_lhs => rw [show ab.1 = (ab.1 - 1) + 1 by omega, show ab.2 = (ab.2 - 1) + 1 by omega,
            pow_succ, pow_succ]
          ring
        rw [this, h0]
      · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · intro ab
      change (if 1 ≤ ab.1.1 + 1 ∧ 1 ≤ ab.1.2 + 1 then
          (p : ℂ) * x ^ (ab.1.1 + 1) * y ^ (ab.1.2 + 1) else 0) =
        (p : ℂ) * x * y * (x ^ ab.1.1 * y ^ ab.1.2)
      rw [ite_eq_left ⟨Nat.succ_pos _, Nat.succ_pos _⟩, pow_succ, pow_succ]; ring
  have hterm (ab : ℕ × ℕ) :
      zetaCoordCoeff p ab * ((p : ℂ) ^ (-z₁)) ^ ab.1 * ((p : ℂ) ^ (-z₂)) ^ ab.2 =
        x ^ ab.1 * y ^ ab.2 -
          if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then (p : ℂ) * x ^ ab.1 * y ^ ab.2 else 0 := by
    have hxy_pow : x ^ ab.1 * y ^ ab.2 =
        (p : ℂ)⁻¹ ^ (ab.1 + ab.2) * ((p : ℂ) ^ (-z₁)) ^ ab.1 * ((p : ℂ) ^ (-z₂)) ^ ab.2 := by
      rw [hx_eq, hy_eq, mul_pow, mul_pow, pow_add]; ring
    by_cases h0 : ab.1 = 0 ∧ ab.2 = 0
    · have hnot : ¬ (1 ≤ ab.1 ∧ 1 ≤ ab.2) := by omega
      rw [zetaCoordCoeff_def, ite_eq_left h0, ite_eq_right hnot, h0.1, h0.2]; simp
    · by_cases hor : ab.1 = 0 ∨ ab.2 = 0
      · have hnot : ¬ (1 ≤ ab.1 ∧ 1 ≤ ab.2) := by omega
        rw [zetaCoordCoeff_def, ite_eq_right h0, ite_eq_left hor, ite_eq_right hnot, hxy_pow]; ring
      · have hge : 1 ≤ ab.1 ∧ 1 ≤ ab.2 := by omega
        rw [zetaCoordCoeff_def, ite_eq_right h0, ite_eq_right hor, ite_eq_left hge]
        have hab : ab.1 + ab.2 = (ab.1 + ab.2 - 1) + 1 := by omega
        have hp_mul : (p : ℂ) * (p : ℂ)⁻¹ ^ (ab.1 + ab.2) = (p : ℂ)⁻¹ ^ (ab.1 + ab.2 - 1) := by
          conv_lhs => rw [hab, pow_succ]
          rw [← mul_assoc, mul_comm (p : ℂ), mul_assoc, mul_inv_cancel₀ hp0, mul_one]
        rw [show (p : ℂ) * x ^ ab.1 * y ^ ab.2 = (p : ℂ) * (x ^ ab.1 * y ^ ab.2) by ring, hxy_pow]
        calc ((p : ℂ)⁻¹ ^ (ab.1 + ab.2) - (p : ℂ)⁻¹ ^ (ab.1 + ab.2 - 1)) *
              ((p : ℂ) ^ (-z₁)) ^ ab.1 * ((p : ℂ) ^ (-z₂)) ^ ab.2
            = (p : ℂ)⁻¹ ^ (ab.1 + ab.2) * ((p : ℂ) ^ (-z₁)) ^ ab.1 * ((p : ℂ) ^ (-z₂)) ^ ab.2 -
              ((p : ℂ) * (p : ℂ)⁻¹ ^ (ab.1 + ab.2)) * ((p : ℂ) ^ (-z₁)) ^ ab.1 *
                ((p : ℂ) ^ (-z₂)) ^ ab.2 := by rw [hp_mul]; ring
          _ = _ := by ring
  have hshift_summ : Summable (fun ab : ℕ × ℕ ↦
      if 1 ≤ ab.1 ∧ 1 ≤ ab.2 then (p : ℂ) * x ^ ab.1 * y ^ ab.2 else 0) := by
    refine ((hprod_sum.norm.mul_left ‖(p : ℂ)‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun ab ↦ ?_).of_norm
    split_ifs
    · rw [mul_assoc, norm_mul]
    · rw [norm_zero]; positivity
  simp_rw [hterm]
  rw [hprod_sum.tsum_sub hshift_summ, hgeo_prod, hshift, hxy_eq]
  change (1 - x)⁻¹ * (1 - y)⁻¹ - (p : ℂ) * x * y * ((1 - x)⁻¹ * (1 - y)⁻¹) =
    (1 - (p : ℂ) * x * y) / ((1 - x) * (1 - y))
  have h1x : 1 - x ≠ 0 := fun h ↦ by
    have hn : ‖x‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [hx_lt]
  have h1y : 1 - y ≠ 0 := fun h ↦ by
    have hn : ‖y‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith [hy_lt]
  field_simp

/-- Product of `zetaCoordCoeff` across coordinates `i : Fin K`, representing the local zeta
multiplier `zetaLocalMultiplier p w w'`. -/
noncomputable def zetaLocalCoeff {K : ℕ} (p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  ∏ i : Fin K, zetaCoordCoeff p (e.1 i, e.2 i)

/-- Defining equation for `zetaLocalCoeff`. -/
lemma zetaLocalCoeff_def {K : ℕ} (p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    zetaLocalCoeff p e = ∏ i : Fin K, zetaCoordCoeff p (e.1 i, e.2 i) := rfl

@[simp, grind =]
lemma zetaLocalCoeff_zero {K : ℕ} (p : ℕ) :
    zetaLocalCoeff (K := K) p (fun _ ↦ 0, fun _ ↦ 0) = 1 := by
  simp [zetaLocalCoeff_def, zetaCoordCoeff_zero]

/-- Fubini/distributivity theorem for infinite sums of finite products over functions `S → β`
when each coordinate series is norm-summable. -/
theorem summable_and_tsum_finset_pi_prod {ι β : Type*} {α : Type*}
    [NormedCommRing α] [CompleteSpace α] (S : Finset ι)
    (f : ι → β → α) (hf : ∀ i ∈ S, Summable fun b ↦ ‖f i b‖) :
    Summable (fun e : S → β ↦ ‖∏ i : S, f i.1 (e i)‖) ∧
      ∑' e : S → β, (∏ i : S, f i.1 (e i)) = ∏ i ∈ S, ∑' b : β, f i b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]; simp
  | insert a t hat ih =>
    let eEquiv : (↥(insert a t) → β) ≃ β × (↥t → β) :=
      { toFun := fun e ↦ (e ⟨a, Finset.mem_insert_self a t⟩,
          fun x ↦ e ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        invFun := fun p x ↦
          if h : x.1 = a then p.1
          else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun e ↦ funext fun x ↦ by
          dsimp only
          by_cases h : x.1 = a
          · rw [dite_eq_left h]; congr 1; exact Subtype.ext h.symm
          · rw [dite_eq_right h]
        right_inv := fun p ↦ Prod.ext (dite_eq_left rfl) (funext fun x ↦ by
          have hne : x.1 ≠ a := fun h ↦ hat (h ▸ x.2)
          exact dite_eq_right hne) }
    obtain ⟨ihs, iht⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha_s := hf a (Finset.mem_insert_self a t)
    have hprod_eq (p : β × (↥t → β)) :
        (∏ i : ↥(insert a t), f i.1 (eEquiv.symm p i)) =
          f a p.1 * ∏ i : ↥t, f i.1 (p.2 i) := by
      have h1 : (∏ i : ↥(insert a t), f i.1 (eEquiv.symm p i)) =
          ∏ i ∈ insert a t,
            if i = a then f a p.1 else if ht : i ∈ t then f i (p.2 ⟨i, ht⟩) else 1 := by
        rw [← Finset.prod_coe_sort (insert a t)]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        by_cases h : x.1 = a
        · rw [ite_eq_left h]
          change f x.1 (if h' : x.1 = a then p.1 else _) = f a p.1
          rw [dite_eq_left h, h]
        · have ht : x.1 ∈ t := (Finset.mem_insert.mp x.2).resolve_left h
          rw [ite_eq_right h, dite_eq_left ht]
          change f x.1 (if h' : x.1 = a then p.1 else p.2 ⟨x.1, _⟩) = f x.1 (p.2 ⟨x.1, ht⟩)
          rw [dite_eq_right h]
      rw [h1, Finset.prod_insert hat, ite_eq_left rfl, ← Finset.prod_coe_sort t]
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hne : x.1 ≠ a := fun h ↦ hat (h ▸ x.2)
      rw [ite_eq_right hne, dite_eq_left x.2]
    have hmul_norm := ha_s.mul_norm ihs
    have hs : Summable (fun e : ↥(insert a t) → β ↦
        ‖∏ i : ↥(insert a t), f i.1 (e i)‖) := by
      rw [← eEquiv.symm.summable_iff]
      exact hmul_norm.congr fun p ↦ by rw [Function.comp_apply, hprod_eq p]
    refine ⟨hs, ?_⟩
    rw [← eEquiv.symm.tsum_eq]
    have hcongr : (∑' p : β × (↥t → β), ∏ i : ↥(insert a t), f i.1 (eEquiv.symm p i)) =
        ∑' p : β × (↥t → β), f a p.1 * ∏ i : ↥t, f i.1 (p.2 i) := tsum_congr hprod_eq
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm ha_s ihs, iht, Finset.prod_insert hat]

private lemma summable_and_tsum_pi_prod {K : ℕ} {α : Type*} [NormedCommRing α] [CompleteSpace α]
    (f : Fin K → ℕ × ℕ → α) (hf : ∀ i, Summable fun ab ↦ ‖f i ab‖) :
    Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖∏ i : Fin K, f i (e.1 i, e.2 i)‖) ∧
      ∑' e : (Fin K → ℕ) × (Fin K → ℕ), (∏ i : Fin K, f i (e.1 i, e.2 i)) =
        ∏ i : Fin K, ∑' ab : ℕ × ℕ, f i ab := by
  let U : Finset (Fin K) := Finset.univ
  obtain ⟨hs, ht⟩ := summable_and_tsum_finset_pi_prod U f (fun i _ ↦ hf i)
  let eEquiv : ((Fin K → ℕ) × (Fin K → ℕ)) ≃ (↥U → ℕ × ℕ) :=
    { toFun := fun e i ↦ (e.1 i.1, e.2 i.1)
      invFun := fun h ↦ (fun i ↦ (h ⟨i, Finset.mem_univ i⟩).1,
        fun i ↦ (h ⟨i, Finset.mem_univ i⟩).2)
      left_inv := fun _ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl }
  have hprod_eq (e : (Fin K → ℕ) × (Fin K → ℕ)) :
      (∏ i : ↥U, f i.1 (eEquiv e i)) = ∏ i : Fin K, f i (e.1 i, e.2 i) :=
    Finset.prod_coe_sort U fun i ↦ f i (e.1 i, e.2 i)
  refine ⟨?_, ?_⟩
  · have hs' := eEquiv.summable_iff.mpr hs
    exact hs'.congr fun e ↦ by rw [Function.comp_apply, hprod_eq e]
  · rw [← ht, ← eEquiv.tsum_eq]
    exact tsum_congr fun e ↦ (hprod_eq e).symm

/-- Summability, `L^1` upper bound `≤ 1 + 8 * K / p`, and evaluation identity for `zetaLocalCoeff p`
whenever `1 ≤ K` and `8 * K ≤ p`. -/
theorem zetaLocalCoeff_props {K p : ℕ} (hp : p.Prime) (hKp : 8 * (K : ℝ) ≤ (p : ℝ))
    (hK1 : 1 ≤ K) :
    Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖zetaLocalCoeff p e‖) ∧
      (∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖) ≤ 1 + 8 * (K : ℝ) / (p : ℝ) ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∑' e : (Fin K → ℕ) × (Fin K → ℕ),
            zetaLocalCoeff p e * dirichletMonomial w w' (expToNat p e) =
          zetaLocalMultiplier p w w') := by
  have hp4 : 4 ≤ p := by
    have : (8 : ℝ) ≤ p := by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1]
    exact_mod_cast (by linarith : (4 : ℝ) ≤ p)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨hc_sum, hc_tail⟩ := zetaCoordCoeff_norm_sum hp4
  have hc_total : ∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖ ≤ 1 + 4 / (p : ℝ) := by
    rw [hc_sum.tsum_eq_add_tsum_ite (0, 0), zetaCoordCoeff_zero, norm_one]
    have h4 : 4 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp0) hp0]
      nlinarith [show (4 : ℝ) ≤ p by exact_mod_cast hp4]
    have hsum_eq : (3 / (p : ℝ) + 4 / (p : ℝ) ^ 2) ≤ 4 / (p : ℝ) := by
      linarith [show 3 / (p : ℝ) + 1 / (p : ℝ) = 4 / (p : ℝ) by ring]
    linarith
  obtain ⟨hs_norm, ht_norm⟩ := summable_and_tsum_pi_prod (K := K)
    (fun _ ab ↦ ‖zetaCoordCoeff p ab‖)
    (fun _ ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hc_sum)
  have hs : Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖zetaLocalCoeff p e‖) :=
    hs_norm.congr fun e ↦ by
      simp [zetaLocalCoeff_def, norm_prod,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  have ht_eq : ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖ =
      (∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖) ^ K := by
    have : ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖ =
        ∏ _i : Fin K, ∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖ := by
      rw [← ht_norm]; exact tsum_congr fun e ↦ by simp [zetaLocalCoeff_def, norm_prod]
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_le : (1 + 4 / (p : ℝ)) ^ K ≤ 1 + 8 * (K : ℝ) / (p : ℝ) := by
    let u : ℝ := 4 * (K : ℝ) / (p : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 2 := by rw [div_le_iff₀ hp0]; linarith
    have hexp_le : Real.exp u ≤ 1 + 2 * u := by
      have hb := Real.exp_bound' hu0 (by linarith) (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hb
      nlinarith
    calc (1 + 4 / (p : ℝ)) ^ K ≤ (Real.exp (4 / (p : ℝ))) ^ K :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 / (p : ℝ))]) K
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring
      _ ≤ 1 + 2 * u := hexp_le
      _ = 1 + 8 * (K : ℝ) / (p : ℝ) := by dsimp [u]; ring
  refine ⟨hs, ?_, fun w w' hw ↦ ?_⟩
  · rw [ht_eq]
    exact (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) hc_total K).trans hpow_le
  · obtain ⟨_, hte⟩ := summable_and_tsum_pi_prod (K := K)
      (fun i ab ↦ zetaCoordCoeff p ab * ((p : ℂ) ^ (-w i)) ^ ab.1 * ((p : ℂ) ^ (-w' i)) ^ ab.2)
      (fun i ↦ hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ab ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have h1 := pow_le_one₀ (norm_nonneg _)
          (norm_nat_cpow_neg_le_one hp.one_lt.le (hw i).1.le) (n := ab.1)
        have h2 := pow_le_one₀ (norm_nonneg _)
          (norm_nat_cpow_neg_le_one hp.one_lt.le (hw i).2.le) (n := ab.2)
        exact (mul_le_of_le_one_right (by positivity) h2).trans
          (mul_le_of_le_one_right (norm_nonneg _) h1))
    have hcongr : ∑' e : (Fin K → ℕ) × (Fin K → ℕ),
        zetaLocalCoeff p e * dirichletMonomial w w' (expToNat p e) =
        ∑' e : (Fin K → ℕ) × (Fin K → ℕ),
          ∏ i : Fin K, zetaCoordCoeff p (e.1 i, e.2 i) *
            ((p : ℂ) ^ (-w i)) ^ (e.1 i) * ((p : ℂ) ^ (-w' i)) ^ (e.2 i) :=
      tsum_congr fun e ↦ by
        rw [zetaLocalCoeff_def, dirichletMonomial_expToNat, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hcongr, hte, zetaLocalMultiplier_def]
    exact Finset.prod_congr rfl fun i _ ↦ zetaCoordCoeff_tsum_eval hp (hw i).1 (hw i).2

end ZetaCoefficients

/-! ### 3. Local Euler Factor Coefficients and Cancellation Bounds -/

section LocalFactorCoefficients

/-- Finite set of elementary exponent tuples `(0, 0)`, `(e_i, 0)`, `(0, e_i)`, `(e_i, e_i)`
supporting `eulerLocalCoeff`. -/
def elemExpFinset (K : ℕ) : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
  {(fun _ ↦ 0, fun _ ↦ 0)} ∪
  ((Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, fun _ ↦ 0)) ∪
  ((Finset.univ : Finset (Fin K)).image fun i ↦ (fun _ ↦ 0, Pi.single i 1)) ∪
  ((Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, Pi.single i 1))

/-- Defining equation for `elemExpFinset`. -/
lemma elemExpFinset_def (K : ℕ) :
    elemExpFinset K =
      {(fun _ ↦ 0, fun _ ↦ 0)} ∪
      ((Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, fun _ ↦ 0)) ∪
      ((Finset.univ : Finset (Fin K)).image fun i ↦ (fun _ ↦ 0, Pi.single i 1)) ∪
      ((Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, Pi.single i 1)) := rfl

/-- Non-vacuity and non-tautology witnesses for `elemExpFinset` on `Fin 2`. -/
theorem elemExpFinset_witnesses :
    (fun _ : Fin 2 ↦ 0, fun _ : Fin 2 ↦ 0) ∈ elemExpFinset 2 ∧
      (fun _ : Fin 2 ↦ 2, fun _ : Fin 2 ↦ 0) ∉ elemExpFinset 2 := by
  decide

private lemma pi_single_one_ne_zero {K : ℕ} (i : Fin K) :
    (Pi.single i 1 : Fin K → ℕ) ≠ fun _ ↦ 0 := fun h ↦ by
  have := congrFun h i; simp at this

private lemma pi_single_one_inj {K : ℕ} {i j : Fin K}
    (h : (Pi.single i 1 : Fin K → ℕ) = Pi.single j 1) : i = j := by
  by_contra hij
  have := congrFun h i; simp [Pi.single_eq_of_ne hij] at this

/-- Single-prime Dirichlet coefficient of `eulerLocalFactor K kStar dStar p` supported on
`elemExpFinset K`. -/
noncomputable def eulerLocalCoeff {K : ℕ} (kStar dStar p : ℕ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  if ¬ p ∣ dStar then
    if e = (fun _ ↦ 0, fun _ ↦ 0) then 1
    else if ∃ i : Fin K, e = (Pi.single i 1, fun _ ↦ 0) then -(p : ℂ)⁻¹
    else if ∃ i : Fin K, e = (fun _ ↦ 0, Pi.single i 1) then -(p : ℂ)⁻¹
    else if ∃ i : Fin K, e = (Pi.single i 1, Pi.single i 1) then (p : ℂ)⁻¹
    else 0
  else
    match matchFin K kStar p with
    | none => if e = (fun _ ↦ 0, fun _ ↦ 0) then (p : ℂ)⁻¹ else 0
    | some i =>
        if e = (fun _ ↦ 0, fun _ ↦ 0) then (p : ℂ)⁻¹
        else if e = (Pi.single i 1, fun _ ↦ 0) then -(p : ℂ)⁻¹
        else if e = (fun _ ↦ 0, Pi.single i 1) then -(p : ℂ)⁻¹
        else if e = (Pi.single i 1, Pi.single i 1) then (p : ℂ)⁻¹
        else 0

/-- Defining equation for `eulerLocalCoeff`. -/
lemma eulerLocalCoeff_def {K : ℕ} (kStar dStar p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    eulerLocalCoeff kStar dStar p e =
      if ¬ p ∣ dStar then
        if e = (fun _ ↦ 0, fun _ ↦ 0) then 1
        else if ∃ i : Fin K, e = (Pi.single i 1, fun _ ↦ 0) then -(p : ℂ)⁻¹
        else if ∃ i : Fin K, e = (fun _ ↦ 0, Pi.single i 1) then -(p : ℂ)⁻¹
        else if ∃ i : Fin K, e = (Pi.single i 1, Pi.single i 1) then (p : ℂ)⁻¹
        else 0
      else
        match matchFin K kStar p with
        | none => if e = (fun _ ↦ 0, fun _ ↦ 0) then (p : ℂ)⁻¹ else 0
        | some i =>
            if e = (fun _ ↦ 0, fun _ ↦ 0) then (p : ℂ)⁻¹
            else if e = (Pi.single i 1, fun _ ↦ 0) then -(p : ℂ)⁻¹
            else if e = (fun _ ↦ 0, Pi.single i 1) then -(p : ℂ)⁻¹
            else if e = (Pi.single i 1, Pi.single i 1) then (p : ℂ)⁻¹
            else 0 := rfl

@[simp, grind =]
lemma eulerLocalCoeff_eq_zero_of_notMem {K : ℕ} (kStar dStar p : ℕ)
    {e : (Fin K → ℕ) × (Fin K → ℕ)} (he : e ∉ elemExpFinset K) :
    eulerLocalCoeff kStar dStar p e = 0 := by
  simp only [elemExpFinset_def, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, not_or, not_exists] at he
  rcases he with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have h1' : ¬ ∃ i : Fin K, e = (Pi.single i 1, fun _ ↦ 0) := fun ⟨i, hi⟩ ↦ h1 i hi.symm
  have h2' : ¬ ∃ i : Fin K, e = (fun _ ↦ 0, Pi.single i 1) := fun ⟨i, hi⟩ ↦ h2 i hi.symm
  have h3' : ¬ ∃ i : Fin K, e = (Pi.single i 1, Pi.single i 1) := fun ⟨i, hi⟩ ↦ h3 i hi.symm
  rw [eulerLocalCoeff_def]
  by_cases hnd : ¬ p ∣ dStar
  · rw [ite_eq_left hnd, ite_eq_right h0, ite_eq_right h1', ite_eq_right h2', ite_eq_right h3']
  · rw [ite_eq_right hnd]
    cases matchFin K kStar p with
    | none => dsimp only; rw [ite_eq_right h0]
    | some i =>
      dsimp only
      rw [ite_eq_right h0, ite_eq_right (Ne.symm (h1 i)), ite_eq_right (Ne.symm (h2 i)),
        ite_eq_right (Ne.symm (h3 i))]

private lemma sum_elemExpFinset {K : ℕ} {α : Type*} [AddCommMonoid α]
    (g : (Fin K → ℕ) × (Fin K → ℕ) → α) :
    ∑ e ∈ elemExpFinset K, g e =
      g (fun _ ↦ 0, fun _ ↦ 0) +
      (∑ i : Fin K, g (Pi.single i 1, fun _ ↦ 0)) +
      (∑ i : Fin K, g (fun _ ↦ 0, Pi.single i 1)) +
      ∑ i : Fin K, g (Pi.single i 1, Pi.single i 1) := by
  let S0 : Finset ((Fin K → ℕ) × (Fin K → ℕ)) := {(fun _ ↦ 0, fun _ ↦ 0)}
  let S1 : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
    (Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, fun _ ↦ 0)
  let S2 : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
    (Finset.univ : Finset (Fin K)).image fun i ↦ (fun _ ↦ 0, Pi.single i 1)
  let S3 : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
    (Finset.univ : Finset (Fin K)).image fun i ↦ (Pi.single i 1, Pi.single i 1)
  have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun e h0 h1 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨i, -, rfl⟩
    exact pi_single_one_ne_zero i (congrArg Prod.fst (Finset.mem_singleton.mp h0))
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun e h01 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨i, -, rfl⟩
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact pi_single_one_ne_zero i (congrArg Prod.snd (Finset.mem_singleton.mp h0))
    · rcases Finset.mem_image.mp h1 with ⟨j, -, hj⟩
      exact pi_single_one_ne_zero i (congrArg Prod.snd hj).symm
  have hd012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun e h012 h3 ↦ by
    rcases Finset.mem_image.mp h3 with ⟨i, -, rfl⟩
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact pi_single_one_ne_zero i (congrArg Prod.fst (Finset.mem_singleton.mp h0))
      · rcases Finset.mem_image.mp h1 with ⟨j, -, hj⟩
        exact pi_single_one_ne_zero i (congrArg Prod.snd hj).symm
    · rcases Finset.mem_image.mp h2 with ⟨j, -, hj⟩
      exact pi_single_one_ne_zero i (congrArg Prod.fst hj).symm
  rw [elemExpFinset_def]
  change ∑ e ∈ S0 ∪ S1 ∪ S2 ∪ S3, g e = _
  rw [Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01,
    Finset.sum_singleton,
    Finset.sum_image fun _ _ _ _ h ↦ pi_single_one_inj (congrArg Prod.fst h),
    Finset.sum_image fun _ _ _ _ h ↦ pi_single_one_inj (congrArg Prod.snd h),
    Finset.sum_image fun _ _ _ _ h ↦ pi_single_one_inj (congrArg Prod.fst h)]

/-- Norm summability, `L^1` bound `≤ 4 / p` when `p ∣ dStar`, and evaluation identity to
`eulerLocalFactor` for `eulerLocalCoeff`. -/
theorem eulerLocalCoeff_props {K kStar dStar p : ℕ} (hp : p.Prime) :
    Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖eulerLocalCoeff kStar dStar p e‖) ∧
      (p ∣ dStar → ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖eulerLocalCoeff kStar dStar p e‖ ≤
        4 / (p : ℝ)) ∧
      (∀ w w' : Fin K → ℂ,
        ∑' e : (Fin K → ℕ) × (Fin K → ℕ),
            eulerLocalCoeff kStar dStar p e * dirichletMonomial w w' (expToNat p e) =
          eulerLocalFactor K kStar dStar p w w') := by
  have hs : Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖eulerLocalCoeff kStar dStar p e‖) :=
    summable_of_ne_finset_zero (s := elemExpFinset K) fun e he ↦ by
      rw [eulerLocalCoeff_eq_zero_of_notMem kStar dStar p he, norm_zero]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1ne0 (i : Fin K) :
      ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠ ((fun _ ↦ 0), (fun _ ↦ 0)) :=
    fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
  have h2ne0 (i : Fin K) :
      ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ ((fun _ ↦ 0), (fun _ ↦ 0)) :=
    fun h ↦ pi_single_one_ne_zero i (congrArg Prod.snd h)
  have h3ne0 (i : Fin K) :
      ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ ((fun _ ↦ 0), (fun _ ↦ 0)) :=
    fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
  have h2ne1 (i j : Fin K) :
      ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ (Pi.single j 1, fun _ ↦ 0) :=
    fun h ↦ pi_single_one_ne_zero j (congrArg Prod.fst h).symm
  have h3ne1 (i j : Fin K) :
      ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ (Pi.single j 1, fun _ ↦ 0) :=
    fun h ↦ pi_single_one_ne_zero i (congrArg Prod.snd h)
  have h3ne2 (i j : Fin K) :
      ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ (fun _ ↦ 0, Pi.single j 1) :=
    fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
  refine ⟨hs, ?_, fun w w' ↦ ?_⟩
  · intro hd
    rw [tsum_eq_sum (s := elemExpFinset K) fun e he ↦ by
      rw [eulerLocalCoeff_eq_zero_of_notMem kStar dStar p he, norm_zero], sum_elemExpFinset]
    simp only [eulerLocalCoeff_def, ite_eq_right (not_not.mpr hd)]
    cases matchFin K kStar p with
    | none =>
      simp only [↓reduceIte, h1ne0, h2ne0, h3ne0, norm_zero, Finset.sum_const_zero, add_zero]
      rw [norm_inv, Complex.norm_natCast, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)
    | some j =>
      have h1eq (i : Fin K) :
          (((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0)) ↔ i = j :=
        ⟨fun h ↦ pi_single_one_inj (congrArg Prod.fst h), fun h ↦ h ▸ rfl⟩
      have h2eq (i : Fin K) :
          (((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (fun _ ↦ 0, Pi.single j 1)) ↔ i = j :=
        ⟨fun h ↦ pi_single_one_inj (congrArg Prod.snd h), fun h ↦ h ▸ rfl⟩
      have h3eq (i : Fin K) :
          (((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, Pi.single j 1)) ↔ i = j :=
        ⟨fun h ↦ pi_single_one_inj (congrArg Prod.fst h), fun h ↦ h ▸ rfl⟩
      have h1ne2 (i : Fin K) :
          ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠ (fun _ ↦ 0, Pi.single j 1) :=
        (h2ne1 j i).symm
      have h1ne3 (i : Fin K) :
          ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠ (Pi.single j 1, Pi.single j 1) :=
        (h3ne1 j i).symm
      have h2ne3 (i : Fin K) :
          ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ (Pi.single j 1, Pi.single j 1) :=
        (h3ne2 j i).symm
      simp only [↓reduceIte, h1ne0, h2ne0, h3ne0, h2ne1, h3ne1, h3ne2, h1ne2, h1ne3, h2ne3,
        h1eq, h2eq, h3eq, apply_ite norm, norm_neg, norm_inv, Complex.norm_natCast, norm_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
      linarith [show (p : ℝ)⁻¹ + (p : ℝ)⁻¹ + (p : ℝ)⁻¹ + (p : ℝ)⁻¹ = 4 / (p : ℝ) by ring]
  · rw [tsum_eq_sum (s := elemExpFinset K) fun e he ↦ by
      rw [eulerLocalCoeff_eq_zero_of_notMem kStar dStar p he, zero_mul], sum_elemExpFinset]
    have hm0 : dirichletMonomial w w' (expToNat p (fun _ ↦ 0, fun _ ↦ 0)) = 1 := by
      simp [dirichletMonomial_def, expToNat_def]
    have hm1 (i : Fin K) : dirichletMonomial w w' (expToNat p (Pi.single i 1, fun _ ↦ 0)) =
        (p : ℂ) ^ (-w i) := by
      rw [dirichletMonomial_expToNat, Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hm2 (i : Fin K) : dirichletMonomial w w' (expToNat p (fun _ ↦ 0, Pi.single i 1)) =
        (p : ℂ) ^ (-w' i) := by
      rw [dirichletMonomial_expToNat, Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hm3 (i : Fin K) : dirichletMonomial w w' (expToNat p (Pi.single i 1, Pi.single i 1)) =
        (p : ℂ) ^ (-w i) * (p : ℂ) ^ (-w' i) := by
      rw [dirichletMonomial_expToNat, Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hcpow1 (z : ℂ) : (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) = (p : ℂ) ^ (-(1 + z)) := by
      rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
    have hcpow2 (z₁ z₂ : ℂ) : (p : ℂ)⁻¹ * ((p : ℂ) ^ (-z₁) * (p : ℂ) ^ (-z₂)) =
        (p : ℂ) ^ (-(1 + z₁ + z₂)) := by
      rw [show -(1 + z₁ + z₂) = -1 + (-z₁ + -z₂) by ring, Complex.cpow_add _ _ hp0,
        Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
    by_cases hnd : ¬ p ∣ dStar
    · rw [eulerLocalFactor_of_not_dvd hnd]
      have hex1 (i : Fin K) :
          ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0) := ⟨i, rfl⟩
      have hex2 (i : Fin K) :
          ∃ j : Fin K, ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (fun _ ↦ 0, Pi.single j 1) := ⟨i, rfl⟩
      have hex3 (i : Fin K) :
          ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, Pi.single j 1) := ⟨i, rfl⟩
      have hnex21 (i : Fin K) :
          ¬ ∃ j : Fin K, ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0) :=
        fun ⟨j, hj⟩ ↦ h2ne1 i j hj
      have hnex31 (i : Fin K) :
          ¬ ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0) :=
        fun ⟨j, hj⟩ ↦ h3ne1 i j hj
      have hnex32 (i : Fin K) :
          ¬ ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (fun _ ↦ 0, Pi.single j 1) :=
        fun ⟨j, hj⟩ ↦ h3ne2 i j hj
      simp only [eulerLocalCoeff_def, ite_eq_left hnd, ↓reduceIte, h1ne0, h2ne0, h3ne0, hex1, hex2,
        hex3, hnex21, hnex31, hnex32, hm0, hm1, hm2, hm3, one_mul, neg_mul, hcpow1, hcpow2,
        Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    · rw [eulerLocalFactor_def, ite_eq_right hnd]
      simp only [eulerLocalCoeff_def, ite_eq_right hnd]
      cases matchFin K kStar p with
      | none =>
        simp [h1ne0, h2ne0, h3ne0]
      | some j =>
        have h1eq (i : Fin K) :
            (((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) =
              (Pi.single j 1, fun _ ↦ 0)) ↔ i = j :=
          ⟨fun h ↦ pi_single_one_inj (congrArg Prod.fst h), fun h ↦ h ▸ rfl⟩
        have h2eq (i : Fin K) :
            (((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
              (fun _ ↦ 0, Pi.single j 1)) ↔ i = j :=
          ⟨fun h ↦ pi_single_one_inj (congrArg Prod.snd h), fun h ↦ h ▸ rfl⟩
        have h3eq (i : Fin K) :
            (((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
              (Pi.single j 1, Pi.single j 1)) ↔ i = j :=
          ⟨fun h ↦ pi_single_one_inj (congrArg Prod.fst h), fun h ↦ h ▸ rfl⟩
        have h1ne2 (i : Fin K) :
            ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠ (fun _ ↦ 0, Pi.single j 1) :=
          (h2ne1 j i).symm
        have h1ne3 (i : Fin K) :
            ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠
              (Pi.single j 1, Pi.single j 1) := (h3ne1 j i).symm
        have h2ne3 (i : Fin K) :
            ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠
              (Pi.single j 1, Pi.single j 1) := (h3ne2 j i).symm
        simp only [↓reduceIte, h1ne0, h2ne0, h3ne0, h2ne1, h3ne1, h3ne2, h1ne2, h1ne3, h2ne3,
          h1eq, h2eq, h3eq, hm0, hm1, hm2, hm3, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
        ring

/-- Single-prime normalized local coefficient `c_p := eulerLocalCoeff * zetaLocalCoeff`. -/
noncomputable def normLocalCoeff {K : ℕ} (kStar dStar p : ℕ)
    (e : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  expConv (eulerLocalCoeff kStar dStar p) (zetaLocalCoeff p) e

/-- Defining equation for `normLocalCoeff`. -/
lemma normLocalCoeff_def {K : ℕ} (kStar dStar p : ℕ) (e : (Fin K → ℕ) × (Fin K → ℕ)) :
    normLocalCoeff kStar dStar p e =
      expConv (eulerLocalCoeff kStar dStar p) (zetaLocalCoeff p) e := rfl

@[simp, grind =]
lemma normLocalCoeff_zero_of_not_dvd {K kStar dStar p : ℕ} (hnd : ¬ p ∣ dStar) :
    normLocalCoeff (K := K) kStar dStar p (fun _ ↦ 0, fun _ ↦ 0) = 1 := by
  rw [normLocalCoeff_def, expConv_zero, zetaLocalCoeff_zero, eulerLocalCoeff_def,
    ite_eq_left hnd, ite_eq_left rfl, mul_one]

/-- Cancellation bound: when `p ∤ dStar` and `8 * K ≤ p`, the non-constant `L^1` tail of
`normLocalCoeff kStar dStar p` is `≤ 75 * K^2 / p^2`. -/
theorem normLocalCoeff_not_dvd_bounds {K kStar dStar p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ dStar) (hK1 : 1 ≤ K) (hKp : 8 * (K : ℝ) ≤ (p : ℝ)) :
    normLocalCoeff (K := K) kStar dStar p (fun _ ↦ 0, fun _ ↦ 0) = 1 ∧
      Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖normLocalCoeff kStar dStar p e‖) ∧
      (∑' e : (Fin K → ℕ) × (Fin K → ℕ),
        if e = (fun _ ↦ 0, fun _ ↦ 0) then (0 : ℝ) else ‖normLocalCoeff kStar dStar p e‖) ≤
          75 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp4 : 4 ≤ p := by
    have : (8 : ℝ) ≤ p := by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1]
    exact_mod_cast (by linarith : (4 : ℝ) ≤ p)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨he_sum, _, _⟩ := eulerLocalCoeff_props (K := K) (kStar := kStar) (dStar := dStar) hp
  obtain ⟨hz_sum, hz_norm, _⟩ := zetaLocalCoeff_props hp hKp hK1
  obtain ⟨hc_sum, _⟩ := expConv_summable_norm_and_le he_sum hz_sum
  have hzero : normLocalCoeff (K := K) kStar dStar p (fun _ ↦ 0, fun _ ↦ 0) = 1 :=
    normLocalCoeff_zero_of_not_dvd hnd
  refine ⟨hzero, hc_sum, ?_⟩
  let z0 : (Fin K → ℕ) × (Fin K → ℕ) := (fun _ ↦ 0, fun _ ↦ 0)
  let delta0 : (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun e ↦ if e = z0 then 1 else 0
  let A : (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun e ↦ delta0 e - eulerLocalCoeff kStar dStar p e
  let R : (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun e ↦ zetaLocalCoeff p e - (delta0 e + A e)
  have hA_zero : A z0 = 0 := by simp [A, delta0, eulerLocalCoeff_def, hnd, z0]
  have hR_zero : R z0 = 0 := by simp [R, delta0, zetaLocalCoeff_zero, hA_zero, z0]
  have hA_sum : Summable (fun e ↦ ‖A e‖) := by
    refine summable_of_ne_finset_zero (s := elemExpFinset K) fun e he ↦ ?_
    have hne0 : e ≠ z0 := fun h ↦ he (by simp [elemExpFinset_def, h, z0])
    simp [A, delta0, hne0, eulerLocalCoeff_eq_zero_of_notMem kStar dStar p he]
  have hA_norm : ∑' e, ‖A e‖ = 3 * (K : ℝ) / (p : ℝ) := by
    rw [tsum_eq_sum (s := elemExpFinset K) fun e he ↦ by
      have hne0 : e ≠ z0 := fun h ↦ he (by simp [elemExpFinset_def, h, z0])
      simp [A, delta0, hne0, eulerLocalCoeff_eq_zero_of_notMem kStar dStar p he], sum_elemExpFinset]
    have h1ne0 (i : Fin K) : (Pi.single i 1, (fun _ ↦ 0 : Fin K → ℕ)) ≠ z0 :=
      fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
    have h2ne0 (i : Fin K) : ((fun _ ↦ 0 : Fin K → ℕ), Pi.single i 1) ≠ z0 :=
      fun h ↦ pi_single_one_ne_zero i (congrArg Prod.snd h)
    have h3ne0 (i : Fin K) : (Pi.single i 1, Pi.single i 1) ≠ z0 :=
      fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
    have hex1 (i : Fin K) :
        ∃ j : Fin K, (Pi.single i 1, (fun _ ↦ 0 : Fin K → ℕ)) = (Pi.single j 1, fun _ ↦ 0) :=
      ⟨i, rfl⟩
    have hex2 (i : Fin K) :
        ∃ j : Fin K, ((fun _ ↦ 0 : Fin K → ℕ), Pi.single i 1) = (fun _ ↦ 0, Pi.single j 1) :=
      ⟨i, rfl⟩
    have hex3 (i : Fin K) :
        ∃ j : Fin K, (Pi.single i 1, Pi.single i 1) = (Pi.single j 1, Pi.single j 1) := ⟨i, rfl⟩
    have hnex21 (i : Fin K) :
        ¬ ∃ j : Fin K, ((fun _ ↦ 0 : Fin K → ℕ), Pi.single i 1) = (Pi.single j 1, fun _ ↦ 0) :=
      fun ⟨j, hj⟩ ↦ pi_single_one_ne_zero j (congrArg Prod.fst hj).symm
    have hnex31 (i : Fin K) :
        ¬ ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
          (Pi.single j 1, (fun _ ↦ 0 : Fin K → ℕ)) :=
      fun ⟨_, hj⟩ ↦ pi_single_one_ne_zero i (congrArg Prod.snd hj)
    have hnex32 (i : Fin K) :
        ¬ ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
          ((fun _ ↦ 0 : Fin K → ℕ), Pi.single j 1) :=
      fun ⟨_, hj⟩ ↦ pi_single_one_ne_zero i (congrArg Prod.fst hj)
    have hA1 (i : Fin K) : ‖A (Pi.single i 1, fun _ ↦ 0)‖ = (p : ℝ)⁻¹ := by
      have hne0' : ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠
          (fun _ ↦ 0, fun _ ↦ 0) := h1ne0 i
      rw [show A (Pi.single i 1, fun _ ↦ 0) = (p : ℂ)⁻¹ by
        simp only [A, delta0, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right (h1ne0 i),
          ite_eq_right hne0', ite_eq_left (hex1 i)]; ring]
      simp
    have hA2 (i : Fin K) : ‖A (fun _ ↦ 0, Pi.single i 1)‖ = (p : ℝ)⁻¹ := by
      have hne0' : ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠
          (fun _ ↦ 0, fun _ ↦ 0) := h2ne0 i
      rw [show A (fun _ ↦ 0, Pi.single i 1) = (p : ℂ)⁻¹ by
        simp only [A, delta0, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right (h2ne0 i),
          ite_eq_right hne0', ite_eq_right (hnex21 i), ite_eq_left (hex2 i)]; ring]
      simp
    have hA3 (i : Fin K) : ‖A (Pi.single i 1, Pi.single i 1)‖ = (p : ℝ)⁻¹ := by
      have hne0' : ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠
          (fun _ ↦ 0, fun _ ↦ 0) := h3ne0 i
      rw [show A (Pi.single i 1, Pi.single i 1) = -(p : ℂ)⁻¹ by
        simp only [A, delta0, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right (h3ne0 i),
          ite_eq_right hne0', ite_eq_right (hnex31 i), ite_eq_right (hnex32 i),
          ite_eq_left (hex3 i)]; ring]
      simp
    have hA0' : ‖A (fun _ ↦ 0, fun _ ↦ 0)‖ = 0 := by rw [hA_zero, norm_zero]
    simp only [hA0', zero_add, hA1, hA2, hA3, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hR_sum : Summable (fun e ↦ ‖R e‖) := by
    have hd0 : Summable (fun e ↦ ‖delta0 e‖) :=
      summable_of_ne_finset_zero (s := {z0}) fun e he ↦ by
        simp [delta0, Finset.mem_singleton.not.mp he]
    exact (hz_sum.add (hd0.add hA_sum)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦
      (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have hzeta_elem : ∑ e ∈ elemExpFinset K, ‖zetaLocalCoeff p e‖ =
      1 + 3 * (K : ℝ) / (p : ℝ) - (K : ℝ) / (p : ℝ) ^ 2 := by
    rw [sum_elemExpFinset, zetaLocalCoeff_zero, norm_one]
    have h1 (i : Fin K) : ‖zetaLocalCoeff p (Pi.single i 1, fun _ ↦ 0)‖ = (p : ℝ)⁻¹ := by
      have hz1 : zetaLocalCoeff p (Pi.single i 1, fun _ ↦ 0) = (p : ℂ)⁻¹ := by
        rw [zetaLocalCoeff_def, Finset.prod_eq_single i]
        · simp [zetaCoordCoeff_def]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, zetaCoordCoeff_def]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      rw [hz1, norm_inv, Complex.norm_natCast]
    have h2 (i : Fin K) : ‖zetaLocalCoeff p (fun _ ↦ 0, Pi.single i 1)‖ = (p : ℝ)⁻¹ := by
      have hz2 : zetaLocalCoeff p (fun _ ↦ 0, Pi.single i 1) = (p : ℂ)⁻¹ := by
        rw [zetaLocalCoeff_def, Finset.prod_eq_single i]
        · simp [zetaCoordCoeff_def]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, zetaCoordCoeff_def]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      rw [hz2, norm_inv, Complex.norm_natCast]
    have h3 (i : Fin K) :
        ‖zetaLocalCoeff p (Pi.single i 1, Pi.single i 1)‖ = (p : ℝ)⁻¹ - (p : ℝ)⁻¹ ^ 2 := by
      have hz3 : zetaLocalCoeff p (Pi.single i 1, Pi.single i 1) = (p : ℂ)⁻¹ ^ 2 - (p : ℂ)⁻¹ := by
        rw [zetaLocalCoeff_def, Finset.prod_eq_single i]
        · simp [zetaCoordCoeff_def]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, zetaCoordCoeff_def]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      have heq : (p : ℂ)⁻¹ ^ 2 - (p : ℂ)⁻¹ = -(((p : ℝ)⁻¹ - (p : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hz3, heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
      have h1le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
      nlinarith [inv_nonneg.mpr hp0.le]
    simp only [h1, h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hR_elem : ∑ e ∈ elemExpFinset K, ‖R e‖ = (K : ℝ) / (p : ℝ) ^ 2 := by
    rw [sum_elemExpFinset, hR_zero, norm_zero, zero_add]
    have h1 (i : Fin K) : R (Pi.single i 1, fun _ ↦ 0) = 0 := by
      have hz1 : zetaLocalCoeff p (Pi.single i 1, fun _ ↦ 0) = (p : ℂ)⁻¹ := by
        rw [zetaLocalCoeff_def, Finset.prod_eq_single i]
        · simp [zetaCoordCoeff_def]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, zetaCoordCoeff_def]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      have hne0 : ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) ≠ (fun _ ↦ 0, fun _ ↦ 0) :=
        fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
      have hex1 :
          ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (fun _ ↦ 0 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0) := ⟨i, rfl⟩
      simp only [R, A, delta0, z0, hz1, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right hne0,
        ite_eq_left hex1]; ring
    have h2 (i : Fin K) : R (fun _ ↦ 0, Pi.single i 1) = 0 := by
      have hz2 : zetaLocalCoeff p (fun _ ↦ 0, Pi.single i 1) = (p : ℂ)⁻¹ := by
        rw [zetaLocalCoeff_def, Finset.prod_eq_single i]
        · simp [zetaCoordCoeff_def]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, zetaCoordCoeff_def]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      have hne0 : ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠ (fun _ ↦ 0, fun _ ↦ 0) :=
        fun h ↦ pi_single_one_ne_zero i (congrArg Prod.snd h)
      have hnex1 :
          ¬ ∃ j : Fin K, ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0) :=
        fun ⟨j, hj⟩ ↦ pi_single_one_ne_zero j (congrArg Prod.fst hj).symm
      have hex2 :
          ∃ j : Fin K, ((fun _ ↦ 0 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (fun _ ↦ 0, Pi.single j 1) := ⟨i, rfl⟩
      simp only [R, A, delta0, z0, hz2, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right hne0,
        ite_eq_right hnex1, ite_eq_left hex2]; ring
    have h3 (i : Fin K) : R (Pi.single i 1, Pi.single i 1) = (p : ℂ)⁻¹ ^ 2 := by
      have hz3 : zetaLocalCoeff p (Pi.single i 1, Pi.single i 1) = (p : ℂ)⁻¹ ^ 2 - (p : ℂ)⁻¹ := by
        rw [zetaLocalCoeff_def, Finset.prod_eq_single i]
        · simp [zetaCoordCoeff_def]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji, zetaCoordCoeff_def]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      have hne0 : ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) ≠
          (fun _ ↦ 0, fun _ ↦ 0) := fun h ↦ pi_single_one_ne_zero i (congrArg Prod.fst h)
      have hnex1 :
          ¬ ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, fun _ ↦ 0) :=
        fun ⟨_, hj⟩ ↦ pi_single_one_ne_zero i (congrArg Prod.snd hj)
      have hnex2 :
          ¬ ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (fun _ ↦ 0, Pi.single j 1) :=
        fun ⟨_, hj⟩ ↦ pi_single_one_ne_zero i (congrArg Prod.fst hj)
      have hex3 :
          ∃ j : Fin K, ((Pi.single i 1 : Fin K → ℕ), (Pi.single i 1 : Fin K → ℕ)) =
            (Pi.single j 1, Pi.single j 1) := ⟨i, rfl⟩
      simp only [R, A, delta0, z0, hz3, eulerLocalCoeff_def, ite_eq_left hnd, ite_eq_right hne0,
        ite_eq_right hnex1, ite_eq_right hnex2, ite_eq_left hex3]; ring
    simp only [h1, h2, h3, norm_zero, Finset.sum_const_zero, add_zero, zero_add, norm_pow,
      norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hR_eq_diff : ∑' e, ‖R e‖ =
      (∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖) -
        (1 + 3 * (K : ℝ) / (p : ℝ) - 2 * (K : ℝ) / (p : ℝ) ^ 2) := by
    have hsplit_R := hR_sum.sum_add_tsum_subtype_compl (elemExpFinset K)
    have hsplit_Z := hz_sum.sum_add_tsum_subtype_compl (elemExpFinset K)
    have hcompl : (∑' e : {e // e ∉ elemExpFinset K}, ‖R e.1‖) =
        ∑' e : {e // e ∉ elemExpFinset K}, ‖zetaLocalCoeff p e.1‖ := by
      refine tsum_congr fun ⟨e, he⟩ ↦ ?_
      have hne0 : e ≠ z0 := fun h ↦ he (by simp [elemExpFinset_def, h, z0])
      simp [R, A, delta0, hne0, eulerLocalCoeff_eq_zero_of_notMem kStar dStar p he]
    have h2K : 2 * (K : ℝ) / (p : ℝ) ^ 2 = (K : ℝ) / (p : ℝ) ^ 2 + (K : ℝ) / (p : ℝ) ^ 2 := by ring
    linarith [hR_elem, hzeta_elem, h2K]
  have hR_le : ∑' e, ‖R e‖ ≤ 22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    obtain ⟨hc_s, hc_t⟩ := zetaCoordCoeff_norm_sum hp4
    have hc_tot : ∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖ ≤ 1 + 3 / (p : ℝ) + 4 / (p : ℝ) ^ 2 := by
      rw [hc_s.tsum_eq_add_tsum_ite (0, 0), zetaCoordCoeff_zero, norm_one]; linarith
    obtain ⟨_, ht_n⟩ := summable_and_tsum_pi_prod (K := K) (fun _ ab ↦ ‖zetaCoordCoeff p ab‖)
      (fun _ ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hc_s)
    have hZ_pow : ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖ =
        (∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖) ^ K := by
      have : ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖ =
          ∏ _i : Fin K, ∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖ := by
        rw [← ht_n]; exact tsum_congr fun e ↦ by simp [zetaLocalCoeff_def, norm_prod]
      rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    let u : ℝ := (K : ℝ) * (3 / (p : ℝ) + 4 / (p : ℝ) ^ 2)
    have hu0 : 0 ≤ u := by positivity
    have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hp8 : (8 : ℝ) ≤ p := by linarith
    have hu_le : u ≤ 4 * (K : ℝ) / (p : ℝ) := by
      dsimp [u]
      have h4p : 4 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hp0) hp0]; nlinarith
      calc (K : ℝ) * (3 / (p : ℝ) + 4 / (p : ℝ) ^ 2)
          ≤ (K : ℝ) * (3 / (p : ℝ) + 1 / (p : ℝ)) := by gcongr
        _ = 4 * (K : ℝ) / (p : ℝ) := by ring
    have hu_half : u ≤ 1 / 2 := hu_le.trans (by rw [div_le_iff₀ hp0]; linarith)
    have hZ_le : ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖ ≤ 1 + u + u ^ 2 := by
      have hb := Real.exp_bound' hu0 (by linarith) (n := 2) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hb
      have hexp : Real.exp u ≤ 1 + u + u ^ 2 := by nlinarith
      calc ∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖zetaLocalCoeff p e‖
          = (∑' ab : ℕ × ℕ, ‖zetaCoordCoeff p ab‖) ^ K := hZ_pow
        _ ≤ (1 + (3 / (p : ℝ) + 4 / (p : ℝ) ^ 2)) ^ K :=
            pow_le_pow_left₀ (tsum_nonneg fun _ ↦ norm_nonneg _) (by linarith) K
        _ ≤ (Real.exp (3 / (p : ℝ) + 4 / (p : ℝ) ^ 2)) ^ K :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (3 / (p : ℝ) + 4 / (p : ℝ) ^ 2)]) K
        _ = Real.exp u := by rw [← Real.exp_nat_mul]
        _ ≤ 1 + u + u ^ 2 := hexp
    have hu2 : u ^ 2 ≤ 16 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
      calc u ^ 2 ≤ (4 * (K : ℝ) / (p : ℝ)) ^ 2 := pow_le_pow_left₀ hu0 hu_le 2
        _ = 16 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring
    have hK_le_K2 : (K : ℝ) / (p : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
      gcongr; nlinarith
    rw [hR_eq_diff]
    have hu_exp : u = 3 * (K : ℝ) / (p : ℝ) + 4 * (K : ℝ) / (p : ℝ) ^ 2 := by dsimp [u]; ring
    have h6K : 4 * (K : ℝ) / (p : ℝ) ^ 2 + 2 * (K : ℝ) / (p : ℝ) ^ 2 =
        6 * ((K : ℝ) / (p : ℝ) ^ 2) := by ring
    have h22 : 16 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 + 6 * ((K : ℝ) ^ 2 / (p : ℝ) ^ 2) =
        22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring
    linarith
  have hconv_delta_left (g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ) : expConv delta0 g = g := by
    funext e
    rw [expConv_def, tsum_eq_single (⟨(z0, e), by ext i <;> simp [tupleAdd_def, z0]⟩ :
      {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) // tupleAdd x.1 x.2 = e})]
    · simp [delta0]
    · rintro ⟨⟨a, b⟩, hab⟩ hne
      by_cases ha : a = z0
      · exfalso; apply hne; apply Subtype.ext; apply Prod.ext ha
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · have h := congrFun (congrArg Prod.fst hab) i
          simpa [tupleAdd_def, ha, z0] using h
        · have h := congrFun (congrArg Prod.snd hab) i
          simpa [tupleAdd_def, ha, z0] using h
      · simp [delta0, ha]
  have hconv_delta_right (f : (Fin K → ℕ) × (Fin K → ℕ) → ℂ) : expConv f delta0 = f := by
    funext e
    rw [expConv_def, tsum_eq_single (⟨(e, z0), by ext i <;> simp [tupleAdd_def, z0]⟩ :
      {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) // tupleAdd x.1 x.2 = e})]
    · simp [delta0]
    · rintro ⟨⟨a, b⟩, hab⟩ hne
      by_cases hb : b = z0
      · exfalso; apply hne; apply Subtype.ext; refine Prod.ext ?_ hb
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · have h := congrFun (congrArg Prod.fst hab) i
          simpa [tupleAdd_def, hb, z0] using h
        · have h := congrFun (congrArg Prod.snd hab) i
          simpa [tupleAdd_def, hb, z0] using h
      · simp [delta0, hb]
  have hd0_sum : Summable (fun e ↦ ‖delta0 e‖) :=
    summable_of_ne_finset_zero (s := {z0}) fun e he ↦ by
      simp [delta0, Finset.mem_singleton.not.mp he]
  have hident (e : (Fin K → ℕ) × (Fin K → ℕ)) :
      normLocalCoeff kStar dStar p e = delta0 e + R e - expConv A A e - expConv A R e := by
    have hmul_sub (f g : (Fin K → ℕ) × (Fin K → ℕ) → ℂ)
        (hf : Summable fun e ↦ ‖f e‖) (hg : Summable fun e ↦ ‖g e‖) :
        Summable (fun x : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
          tupleAdd x.1 x.2 = e} ↦ f x.1.1 * g x.1.2) :=
      (summable_mul_of_summable_norm hf hg).subtype _
    have hexp_pt (x : {x : ((Fin K → ℕ) × (Fin K → ℕ)) × ((Fin K → ℕ) × (Fin K → ℕ)) //
        tupleAdd x.1 x.2 = e}) :
        eulerLocalCoeff kStar dStar p x.1.1 * zetaLocalCoeff p x.1.2 =
          delta0 x.1.1 * delta0 x.1.2 + delta0 x.1.1 * A x.1.2 + delta0 x.1.1 * R x.1.2 -
          A x.1.1 * delta0 x.1.2 - A x.1.1 * A x.1.2 - A x.1.1 * R x.1.2 := by
      have he1 : eulerLocalCoeff kStar dStar p x.1.1 = delta0 x.1.1 - A x.1.1 := by simp [A]
      have hz1 : zetaLocalCoeff p x.1.2 = delta0 x.1.2 + A x.1.2 + R x.1.2 := by simp [R]
      rw [he1, hz1]; ring
    have hs1 := hmul_sub delta0 delta0 hd0_sum hd0_sum
    have hs2 := hmul_sub delta0 A hd0_sum hA_sum
    have hs3 := hmul_sub delta0 R hd0_sum hR_sum
    have hs4 := hmul_sub A delta0 hA_sum hd0_sum
    have hs5 := hmul_sub A A hA_sum hA_sum
    have hs6 := hmul_sub A R hA_sum hR_sum
    rw [normLocalCoeff_def, expConv_def]
    simp_rw [hexp_pt]
    rw [(((((hs1.add hs2).add hs3).sub hs4).sub hs5).tsum_sub hs6),
      ((((hs1.add hs2).add hs3).sub hs4).tsum_sub hs5),
      (((hs1.add hs2).add hs3).tsum_sub hs4),
      ((hs1.add hs2).tsum_add hs3), (hs1.tsum_add hs2)]
    change expConv delta0 delta0 e + expConv delta0 A e + expConv delta0 R e -
      expConv A delta0 e - expConv A A e - expConv A R e = _
    rw [hconv_delta_left, hconv_delta_left, hconv_delta_left, hconv_delta_right]; ring
  obtain ⟨hAA_sum, hAA_le⟩ := expConv_summable_norm_and_le hA_sum hA_sum
  obtain ⟨hAR_sum, hAR_le⟩ := expConv_summable_norm_and_le hA_sum hR_sum
  have hpt_le (e : (Fin K → ℕ) × (Fin K → ℕ)) :
      (if e = z0 then (0 : ℝ) else ‖normLocalCoeff kStar dStar p e‖) ≤
        ‖R e‖ + ‖expConv A A e‖ + ‖expConv A R e‖ := by
    split_ifs with he
    · positivity
    · rw [hident e]
      have hd0 : delta0 e = 0 := by simp [delta0, he]
      rw [hd0, zero_add]
      have h1 := norm_sub_le (R e - expConv A A e) (expConv A R e)
      have h2 := norm_sub_le (R e) (expConv A A e)
      linarith
  have htail_sum :
      Summable (fun e ↦ if e = z0 then (0 : ℝ) else ‖normLocalCoeff kStar dStar p e‖) :=
    hc_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
  calc (∑' e, if e = z0 then (0 : ℝ) else ‖normLocalCoeff kStar dStar p e‖)
      ≤ ∑' e, (‖R e‖ + ‖expConv A A e‖ + ‖expConv A R e‖) :=
        htail_sum.tsum_le_tsum hpt_le ((hR_sum.add hAA_sum).add hAR_sum)
    _ = (∑' e, ‖R e‖) + (∑' e, ‖expConv A A e‖) + (∑' e, ‖expConv A R e‖) := by
        rw [(hR_sum.add hAA_sum).tsum_add hAR_sum, hR_sum.tsum_add hAA_sum]
    _ ≤ 22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 + (3 * (K : ℝ) / (p : ℝ)) * (3 * (K : ℝ) / (p : ℝ)) +
          (3 * (K : ℝ) / (p : ℝ)) * (22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2) := by
        gcongr
        · exact hAA_le.trans (by rw [hA_norm])
        · exact hAR_le.trans
            (by rw [hA_norm]; exact mul_le_mul_of_nonneg_left hR_le (by positivity))
    _ ≤ 75 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
        have h3Kp : 3 * (K : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_iff₀ hp0]; linarith
        have hterm3 : (3 * (K : ℝ) / (p : ℝ)) * (22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2) ≤
            22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 :=
          mul_le_of_le_one_left (by positivity) h3Kp
        have hterm2 : (3 * (K : ℝ) / (p : ℝ)) * (3 * (K : ℝ) / (p : ℝ)) =
            9 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring
        have hnn : 0 ≤ (K : ℝ) ^ 2 / (p : ℝ) ^ 2 := by positivity
        have hsum53 : 22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 + 9 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 +
            22 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 = 53 * ((K : ℝ) ^ 2 / (p : ℝ) ^ 2) := by ring
        have h75 : 75 * (K : ℝ) ^ 2 / (p : ℝ) ^ 2 = 75 * ((K : ℝ) ^ 2 / (p : ℝ) ^ 2) := by ring
        linarith

/-- Summability of the norms of `normLocalCoeff kStar dStar p` whenever `1 ≤ K` and
`8 * K ≤ p`. -/
theorem normLocalCoeff_summable_norm {K kStar dStar p : ℕ} (hp : p.Prime)
    (hK1 : 1 ≤ K) (hKp : 8 * (K : ℝ) ≤ (p : ℝ)) :
    Summable (fun e : (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖normLocalCoeff kStar dStar p e‖) := by
  obtain ⟨he_s, _, _⟩ := eulerLocalCoeff_props (K := K) (kStar := kStar) (dStar := dStar) hp
  obtain ⟨hz_s, _, _⟩ := zetaLocalCoeff_props hp hKp hK1
  simpa only [normLocalCoeff_def] using (expConv_summable_norm_and_le he_s hz_s).1

/-- Upper bound `≤ 8 / p` on the `L^1` norm of `normLocalCoeff kStar dStar p` when `p ∣ dStar`,
`1 ≤ K`, and `8 * K ≤ p`. -/
theorem normLocalCoeff_tsum_norm_dvd_le {K kStar dStar p : ℕ} (hp : p.Prime)
    (hpd : p ∣ dStar) (hK1 : 1 ≤ K) (hKp : 8 * (K : ℝ) ≤ (p : ℝ)) :
    (∑' e : (Fin K → ℕ) × (Fin K → ℕ), ‖normLocalCoeff kStar dStar p e‖) ≤ 8 / (p : ℝ) := by
  obtain ⟨he_s, he_bd, _⟩ :=
    eulerLocalCoeff_props (K := K) (kStar := kStar) (dStar := dStar) hp
  obtain ⟨hz_s, hz_bd, _⟩ := zetaLocalCoeff_props hp hKp hK1
  have hz2 : 1 + 8 * (K : ℝ) / (p : ℝ) ≤ 2 := by
    have : 8 * (K : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]; linarith
    linarith
  calc ∑' e, ‖normLocalCoeff kStar dStar p e‖
      = ∑' e, ‖expConv (eulerLocalCoeff kStar dStar p) (zetaLocalCoeff p) e‖ := by
        simp_rw [normLocalCoeff_def]
    _ ≤ (∑' e, ‖eulerLocalCoeff kStar dStar p e‖) * ∑' e, ‖zetaLocalCoeff p e‖ :=
        (expConv_summable_norm_and_le he_s hz_s).2
    _ ≤ (4 / (p : ℝ)) * 2 :=
        mul_le_mul (he_bd hpd) (hz_bd.trans hz2) (tsum_nonneg fun _ ↦ norm_nonneg _)
          (by positivity)
    _ = 8 / (p : ℝ) := by ring

/-- Evaluation of the single-prime normalized local Dirichlet series at `w, w'`:
`∑' e, normLocalCoeff kStar dStar p e * dirichletMonomial w w' (expToNat p e) =
  normEulerLocalFactor K kStar dStar p w w'`. -/
theorem normLocalCoeff_tsum_eval {K kStar dStar p : ℕ} (hp : p.Prime)
    (hK1 : 1 ≤ K) (hKp : 8 * (K : ℝ) ≤ (p : ℝ))
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    ∑' e : (Fin K → ℕ) × (Fin K → ℕ),
        normLocalCoeff kStar dStar p e * dirichletMonomial w w' (expToNat p e) =
      normEulerLocalFactor K kStar dStar p w w' := by
  obtain ⟨he_s, _, he_ev⟩ :=
    eulerLocalCoeff_props (K := K) (kStar := kStar) (dStar := dStar) hp
  obtain ⟨hz_s, _, hz_ev⟩ := zetaLocalCoeff_props hp hKp hK1
  calc ∑' e, normLocalCoeff kStar dStar p e * dirichletMonomial w w' (expToNat p e)
      = ∑' e, expConv (eulerLocalCoeff kStar dStar p) (zetaLocalCoeff p) e *
          dirichletMonomial w w' (expToNat p e) := by simp_rw [normLocalCoeff_def]
    _ = (∑' e, eulerLocalCoeff kStar dStar p e * dirichletMonomial w w' (expToNat p e)) *
          (∑' e, zetaLocalCoeff p e * dirichletMonomial w w' (expToNat p e)) :=
        expConv_tsum_eval hp he_s hz_s hw
    _ = eulerLocalFactor K kStar dStar p w w' * zetaLocalMultiplier p w w' := by
        rw [he_ev w w', hz_ev w w' hw]
    _ = normEulerLocalFactor K kStar dStar p w w' := (normEulerLocalFactor_def ..).symm

end LocalFactorCoefficients

end Papers.arxiv_2604_15042
