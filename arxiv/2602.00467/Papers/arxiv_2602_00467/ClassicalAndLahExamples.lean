module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, "Logarithms and
   Stirling numbers associated with delta series", arXiv:2602.00467,
   https://arxiv.org/abs/2602.00467. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00467.DeltaSeries
public import Papers.arxiv_2602_00467.ClassicalAndCentralExamples
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.Stirling

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Classical, Degenerate, and Lah Examples for Delta-Series Stirling Numbers

Formalizes delta-series composition lemmas (`IsDeltaSeries.subst`, `deltaInv_subst`,
`deltaLog_subst`, `deltaStirlingSecond_subst_eq_sum`, and `deltaStirlingFirst_subst_eq_sum`) and
Section 3 Examples `(b)`, `(c)`, `(d)`, and `(e)` of Dae San Kim and Taekyun Kim,
*"Logarithms and Stirling numbers associated with delta series"* (`arXiv:2602.00467`,
`LogStirlingNUmDelta.tex`, lines 468–503):

- Example `(b)`: monomials $p_n(x) = x^n$ with $f(t) = t$ (`associatedPoly_X`,
  `deltaStirlingSecond_X`, `deltaStirlingFirst_X`, `deltaLog_X`).
- Example `(c)`: degenerate falling factorials $p_n(x) = (x)_{n,\lambda}$ with
  $f(t) = \frac{1}{\lambda}(e^{\lambda t} - 1)$ (`associatedPoly_scaledExpSubOne`,
  `deltaStirlingSecond_scaledExpSubOne`, `deltaStirlingFirst_scaledExpSubOne`,
  `deltaLog_scaledExpSubOne`).
- Example `(d)`: rising factorials $p_n(x) = \langle x \rangle_n$ with $f(t) = 1 - e^{-t}$ and
  unsigned Lah numbers $L(n, k)$ (`oneSubExpNeg`, `associatedPoly_oneSubExpNeg`,
  `deltaStirlingSecond_oneSubExpNeg`, `deltaStirlingFirst_oneSubExpNeg`, `deltaLog_oneSubExpNeg`).
- Example `(e)`: degenerate rising factorials $p_n(x) = \langle x \rangle_{n,\lambda}$ with
  $f(t) = \frac{1}{\lambda}(1 - e^{-\lambda t})$ and degenerate Lah numbers
  $L_\lambda(n, k) = S_{2,-\lambda}(n, k)$ (`degLahNumber`, `associatedPoly_scaledExpSubOne_neg`,
  `deltaStirlingSecond_scaledExpSubOne_neg`, `deltaStirlingFirst_scaledExpSubOne_neg`,
  `deltaLog_scaledExpSubOne_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset
open PowerSeries (constantCoeff exp log subst HasSubst)

/-! ### Private algebraic and coefficient helpers -/

section Helpers

private lemma rat_inv_mul_fac {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * algebraMap ℚ R (n.factorial : ℚ) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma deltaInv_congr {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hf : IsDeltaSeries f) (hg : IsDeltaSeries g) (h : f = g) :
    deltaInv f hf = deltaInv g hg := by subst h; rfl

private lemma coeff_pow_lt {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : constantCoeff h = 0) {n k : ℕ} (hnk : n < k) : PowerSeries.coeff n (h ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh))

private lemma eq_of_sum_smul_triangular {R : Type*} [CommRing R] (p : ℕ → Polynomial R)
    (hdiag : ∀ k, (p k).coeff k = 1) (habove : ∀ k j, k < j → (p k).coeff j = 0) :
    ∀ (N : ℕ) (a b : ℕ → R),
      ∑ k ∈ Finset.range N, a k • p k = ∑ k ∈ Finset.range N, b k • p k → ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hc := congrArg (fun q : Polynomial R ↦ q.coeff N) h
    have hlow (c : ℕ → R) : ∑ k ∈ Finset.range N, c k * (p k).coeff N = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [habove k N (Finset.mem_range.mp hk), mul_zero]
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hlow, zero_add, hdiag, mul_one] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hc] at h
      exact eq_of_sum_smul_triangular p hdiag habove N a b (add_right_cancel h) m hlt
    · exact hc

private lemma deltaStirlingFirst_eq_of_ascPochhammer_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f)
    (hpoly : ∀ k, associatedPoly f hf k = ascPochhammer R k) (n : ℕ) (d : ℕ → R)
    (h : descPochhammer R n = ∑ k ∈ Finset.range (n + 1), d k • ascPochhammer R k) :
    ∀ k ≤ n, deltaStirlingFirst f hf n k = d k := fun k hk ↦
  eq_of_sum_smul_triangular (ascPochhammer R)
    (fun j ↦ by rw [coeff_ascPochhammer, Nat.stirlingFirst_self, Nat.cast_one])
    (fun j m hjm ↦ by
      rw [coeff_ascPochhammer, Nat.stirlingFirst_eq_zero_of_lt hjm, Nat.cast_zero])
    (n + 1) (deltaStirlingFirst f hf n) d
    (by
      have h1 := descPochhammer_eq_sum_deltaStirlingFirst f hf n
      simp_rw [hpoly] at h1
      exact h1.symm.trans h)
    k (Nat.lt_succ_of_le hk)

private lemma subst_subst_ps {R : Type*} [CommRing R] (f a b : PowerSeries R)
    (ha : HasSubst a) (hb : HasSubst b) :
    PowerSeries.subst (PowerSeries.subst b a) f = PowerSeries.subst b (PowerSeries.subst a f) :=
  (PowerSeries.subst_comp_subst_apply ha hb f).symm

private lemma subst_sub_ps {R : Type*} [CommRing R] (f g a : PowerSeries R) (ha : HasSubst a) :
    (f - g).subst a = f.subst a - g.subst a :=
  PowerSeries.subst_sub ha f g

private lemma subst_mul_ps {R : Type*} [CommRing R] (f g a : PowerSeries R) (ha : HasSubst a) :
    (f * g).subst a = f.subst a * g.subst a :=
  PowerSeries.subst_mul ha f g

private lemma subst_pow_ps {R : Type*} [CommRing R] (f a : PowerSeries R) (ha : HasSubst a)
    (k : ℕ) : (f ^ k).subst a = (f.subst a) ^ k :=
  PowerSeries.subst_pow ha f k

private lemma subst_C_ps {R : Type*} [CommRing R] (c : R) (a : PowerSeries R) :
    (PowerSeries.C c).subst a = PowerSeries.C c :=
  PowerSeries.subst_C c

private lemma subst_one_ps {R : Type*} [CommRing R] (a : PowerSeries R) :
    (1 : PowerSeries R).subst a = 1 :=
  PowerSeries.subst_one a

private lemma rescale_eq_subst_C_mul_X {R : Type*} [CommRing R] (r : R) (f : PowerSeries R) :
    PowerSeries.rescale r f = f.subst (PowerSeries.C r * PowerSeries.X) := by
  rw [PowerSeries.rescale_eq_subst, Algebra.smul_def]; rfl

private lemma subst_X_right {R : Type*} [CommRing R] (f : PowerSeries R) :
    f.subst PowerSeries.X = f := by
  rw [← one_mul (PowerSeries.X : PowerSeries R), ← map_one PowerSeries.C,
    ← rescale_eq_subst_C_mul_X, PowerSeries.rescale_one]; rfl

private lemma constantCoeff_rescale_ps {R : Type*} [CommRing R] (r : R) (f : PowerSeries R) :
    constantCoeff (PowerSeries.rescale r f) = constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma subst_exp_zero_eq_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    (exp R).subst (0 : PowerSeries R) = 1 := by
  simp [PowerSeries.subst_zero_eq_C_constantCoeff]

private lemma subst_exp_add_of_constantCoeff_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {h₁ h₂ : PowerSeries R} (hh₁ : constantCoeff h₁ = 0) (hh₂ : constantCoeff h₂ = 0) :
    (exp R).subst (h₁ + h₂) = (exp R).subst h₁ * (exp R).subst h₂ := by
  have hc₁ : constantCoeff ((exp R).subst h₁) = 1 := PowerSeries.constantCoeff_subst_exp hh₁
  have hc₂ : constantCoeff ((exp R).subst h₂) = 1 := PowerSeries.constantCoeff_subst_exp hh₂
  rw [← PowerSeries.logOf_subst_exp hh₁, ← PowerSeries.logOf_subst_exp hh₂,
    ← PowerSeries.logOf_mul hc₁ hc₂,
    PowerSeries.subst_exp_logOf (by rw [map_mul, hc₁, hc₂, mul_one]),
    PowerSeries.logOf_subst_exp hh₁, PowerSeries.logOf_subst_exp hh₂]

private lemma coeff_invOfUnit_one_sub_X_pow {R : Type*} [CommRing R] :
    ∀ (k m : ℕ),
      PowerSeries.coeff m
          ((PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries R) 1) ^ (k + 1)) =
        ((m + k).choose m : R)
  | 0, m => by
    let I : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
    have hmul : I * (1 - PowerSeries.X) = 1 :=
      PowerSeries.invOfUnit_mul (1 - PowerSeries.X) 1 (by simp)
    rw [pow_one]
    induction m with
    | zero =>
      have hc := congrArg constantCoeff hmul
      rw [map_mul, map_sub, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
        sub_zero, mul_one] at hc
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]; simp
    | succ m ih =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
      rw [mul_sub, mul_one, map_sub, mul_comm I PowerSeries.X, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_eq_zero] at hc
      rw [hc, ih]; simp
  | k + 1, m => by
    let I : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
    have hmul : I ^ (k + 2) * (1 - PowerSeries.X) = I ^ (k + 1) := by
      calc I ^ (k + 2) * (1 - PowerSeries.X)
          = I ^ (k + 1) * (I * (1 - PowerSeries.X)) := by rw [pow_succ]; ring
        _ = I ^ (k + 1) * 1 := by
            rw [PowerSeries.invOfUnit_mul (1 - PowerSeries.X) 1 (by simp)]
        _ = I ^ (k + 1) := mul_one _
    induction m with
    | zero =>
      have hc0 : PowerSeries.coeff 0 (I ^ (k + 2)) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          PowerSeries.constantCoeff_invOfUnit]
        simp
      rw [hc0]; simp
    | succ m ih =>
      have hc := congrArg (PowerSeries.coeff (m + 1)) hmul
      rw [mul_sub, mul_one, map_sub, mul_comm (I ^ (k + 2)) PowerSeries.X,
        PowerSeries.coeff_succ_X_mul] at hc
      have hstep : PowerSeries.coeff (m + 1) (I ^ (k + 2)) =
          PowerSeries.coeff m (I ^ (k + 2)) + PowerSeries.coeff (m + 1) (I ^ (k + 1)) :=
        sub_eq_iff_eq_add'.mp hc
      rw [hstep, ih, coeff_invOfUnit_one_sub_X_pow k (m + 1), ← Nat.cast_add, add_comm]
      congr 1
      have hch : (m + 1 + k).choose (m + 1) + (m + (k + 1)).choose m =
          (m + 1 + (k + 1)).choose (m + 1) := by
        rw [show m + (k + 1) = m + 1 + k by omega,
          show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, add_comm]
        exact (Nat.choose_succ_succ (m + 1 + k) m).symm
      exact hch

end Helpers

/-! ### Composition of delta series -/

section Composition

variable {R : Type*} [CommRing R]

/-- Composition $g(h(t))$ of two delta series is a delta series. -/
theorem IsDeltaSeries.subst {g h : PowerSeries R}
    (hg : IsDeltaSeries g) (hh : IsDeltaSeries h) :
    IsDeltaSeries (g.subst h) := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero
      (by simpa [PowerSeries.constantCoeff_eq] using hh.constantCoeff_eq_zero) g
      (by simpa [PowerSeries.constantCoeff_eq] using hg.constantCoeff_eq_zero)]
  · rw [PowerSeries.coeff_one_subst hh.constantCoeff_eq_zero g, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact hg.isUnit_coeff_one.mul hh.isUnit_coeff_one

/-- Compositional inverse of a composition of delta series:
$\overline{g \circ h}(t) = \bar{h}(\bar{g}(t))$. -/
theorem deltaInv_subst {g h : PowerSeries R} (hg : IsDeltaSeries g) (hh : IsDeltaSeries h) :
    deltaInv (g.subst h) (hg.subst hh) = (deltaInv h hh).subst (deltaInv g hg) := by
  have hsub : HasSubst ((deltaInv h hh).subst (deltaInv g hg)) :=
    ((isDeltaSeries_deltaInv h hh).subst (isDeltaSeries_deltaInv g hg)).hasSubst
  rw [deltaInv_eq_iff _ hsub,
    ← subst_subst_ps g h ((deltaInv h hh).subst (deltaInv g hg)) hh.hasSubst hsub,
    subst_subst_ps h (deltaInv h hh) (deltaInv g hg)
      (hasSubst_deltaInv h hh) (hasSubst_deltaInv g hg),
    subst_deltaInv_right h hh, PowerSeries.subst_X (hasSubst_deltaInv g hg),
    subst_deltaInv_right g hg]

section QAlgebra

variable [Algebra ℚ R]

/-- Associated logarithm of a composition of delta series:
$\log_{g \circ h}(1 + t) = g(\log_h(1 + t))$. -/
theorem deltaLog_subst {g h : PowerSeries R} (hg : IsDeltaSeries g) (hh : IsDeltaSeries h) :
    deltaLog (g.subst h) (hg.subst hh) = g.subst (deltaLog h hh) := by
  rw [deltaLog_def, deltaLog_def, ← subst_subst_ps g h (log R) hh.hasSubst HasSubst.log]

/-- Composition formula for associated Stirling numbers of the second kind under $f = g \circ h$:
if $\frac{1}{l!}(\bar{g}(t))^l = \sum_{n=l}^\infty A(n, l) \frac{t^n}{n!}$, then
$S_2(n, k; g \circ h) = \sum_{l=k}^{n} A(n, l)\, S_2(l, k; h)$. -/
theorem deltaStirlingSecond_subst_eq_sum {g h : PowerSeries R}
    (hg : IsDeltaSeries g) (hh : IsDeltaSeries h) (A : ℕ → ℕ → R)
    (hA : ∀ n l, PowerSeries.coeff n ((deltaInv g hg) ^ l) =
      algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)) * A n l)
    (n k : ℕ) :
    deltaStirlingSecond (g.subst h) (hg.subst hh) n k =
      ∑ l ∈ Finset.Icc k n, A n l * deltaStirlingSecond h hh l k := by
  have hginv : HasSubst (deltaInv g hg) := hasSubst_deltaInv g hg
  have h1 : (exp R).subst (deltaInv (g.subst h) (hg.subst hh)) - 1 =
      PowerSeries.subst (R := R) (S := R) (deltaInv g hg)
        ((exp R).subst (deltaInv h hh) - 1) := by
    rw [deltaInv_subst hg hh,
      subst_subst_ps (exp R) (deltaInv h hh) (deltaInv g hg) (hasSubst_deltaInv h hh) hginv,
      subst_sub_ps ((exp R).subst (deltaInv h hh)) 1 (deltaInv g hg) hginv,
      subst_one_ps]
  have hpow : ((exp R).subst (deltaInv (g.subst h) (hg.subst hh)) - 1) ^ k =
      PowerSeries.subst (R := R) (S := R) (deltaInv g hg)
        (((exp R).subst (deltaInv h hh) - 1) ^ k) := by
    rw [h1, ← subst_pow_ps ((exp R).subst (deltaInv h hh) - 1) (deltaInv g hg) hginv k]
  rw [deltaStirlingSecond_def, hpow,
    PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_deltaInv g hg) n, Finset.mul_sum]
  have hsum_range : ∑ l ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
          (PowerSeries.coeff l (((exp R).subst (deltaInv h hh) - 1) ^ k) •
            PowerSeries.coeff n ((deltaInv g hg) ^ l)) =
      ∑ l ∈ Finset.range (n + 1), A n l * deltaStirlingSecond h hh l k := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_eq_mul, coeff_exp_deltaInv_sub_one_pow, hA]
    have hfac : algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
          algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ))) = 1 := by
      rw [← map_mul, ← map_mul]
      have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp; exact map_one _
    calc algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
              deltaStirlingSecond h hh l k *
              (algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)) * A n l))
        = (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
              algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)))) *
            (A n l * deltaStirlingSecond h hh l k) := by ring
      _ = A n l * deltaStirlingSecond h hh l k := by rw [hfac, one_mul]
  rw [hsum_range]
  symm
  refine Finset.sum_subset
    (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2))
    fun l hl hnot ↦ ?_
  have hlk : l < k := by
    rw [Finset.mem_Icc, not_and_or] at hnot
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    omega
  rw [deltaStirlingSecond_eq_zero_of_lt h hh hlk, mul_zero]

/-- Composition formula for associated Stirling numbers of the first kind under $f = g \circ h$:
if $\frac{1}{k!}(g(t))^k = \sum_{l=k}^\infty B(l, k) \frac{t^l}{l!}$, then
$S_1(n, k; g \circ h) = \sum_{l=k}^{n} S_1(n, l; h)\, B(l, k)$. -/
theorem deltaStirlingFirst_subst_eq_sum {g h : PowerSeries R}
    (hg : IsDeltaSeries g) (hh : IsDeltaSeries h) (B : ℕ → ℕ → R)
    (hB : ∀ l k, PowerSeries.coeff l (g ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) * B l k)
    (n k : ℕ) :
    deltaStirlingFirst (g.subst h) (hg.subst hh) n k =
      ∑ l ∈ Finset.Icc k n, deltaStirlingFirst h hh n l * B l k := by
  have hlog : HasSubst (deltaLog h hh) := (isDeltaSeries_deltaLog h hh).hasSubst
  have hpow : (deltaLog (g.subst h) (hg.subst hh)) ^ k = (g ^ k).subst (deltaLog h hh) := by
    rw [deltaLog_subst hg hh, subst_pow_ps g (deltaLog h hh) hlog k]
  rw [deltaStirlingFirst_def, hpow,
    PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_deltaLog h hh) n, Finset.mul_sum]
  have hsum_range : ∑ l ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
          (PowerSeries.coeff l (g ^ k) • PowerSeries.coeff n ((deltaLog h hh) ^ l)) =
      ∑ l ∈ Finset.range (n + 1), deltaStirlingFirst h hh n l * B l k := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_eq_mul, hB, coeff_deltaLog_pow]
    have hfac : algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
          algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ))) = 1 := by
      rw [← map_mul, ← map_mul]
      have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hl : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp; exact map_one _
    calc algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) * B l k *
              (algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)) *
                deltaStirlingFirst h hh n l))
        = (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ)) *
              algebraMap ℚ R ((l.factorial : ℚ) / (n.factorial : ℚ)))) *
            (deltaStirlingFirst h hh n l * B l k) := by ring
      _ = deltaStirlingFirst h hh n l * B l k := by rw [hfac, one_mul]
  rw [hsum_range]
  symm
  refine Finset.sum_subset
    (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2))
    fun l hl hnot ↦ ?_
  have hlk : l < k := by
    rw [Finset.mem_Icc, not_and_or] at hnot
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    omega
  have hcoeff0 := coeff_pow_lt hg.constantCoeff_eq_zero hlk
  rw [hB l k] at hcoeff0
  have hunit : IsUnit (algebraMap ℚ R ((k.factorial : ℚ) / (l.factorial : ℚ))) := by
    refine IsUnit.map _ (IsUnit.mk0 _ ?_)
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  have hB0 : B l k = 0 := hunit.mul_right_eq_zero.mp hcoeff0
  rw [hB0, mul_zero]

end QAlgebra

end Composition

/-! ### Section 3, Example (b): Monomials $p_n(x) = x^n$, $f(t) = t$ -/

section ExampleB

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Example `(b)`: the associated polynomial sequence for $f(t) = t$ is $p_n(x) = x^n$. -/
theorem associatedPoly_X (n : ℕ) :
    associatedPoly (PowerSeries.X : PowerSeries R) isDeltaSeries_X n = Polynomial.X ^ n := by
  rw [associatedPoly_def, deltaInv_X, PowerSeries.map_X, ← rescale_eq_subst_C_mul_X,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Polynomial.smul_eq_C_mul]
  have h1 : algebraMap ℚ (Polynomial R) (1 / (n.factorial : ℚ)) =
      Polynomial.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) := by rw [one_div]; rfl
  rw [h1, ← mul_assoc, mul_right_comm (Polynomial.C _), ← Polynomial.C_mul,
    mul_comm (algebraMap ℚ R (n.factorial : ℚ)), rat_inv_mul_fac, map_one, one_mul]

/-- Example `(b)`: $S_2(n, k; t) = S_2(n, k)$ recovers classical Stirling numbers of the second
kind. -/
theorem deltaStirlingSecond_X (n k : ℕ) :
    deltaStirlingSecond (PowerSeries.X : PowerSeries R) isDeltaSeries_X n k =
      (Nat.stirlingSecond n k : R) := by
  rw [deltaStirlingSecond_def, deltaInv_X, subst_X_right,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, ← map_natCast (algebraMap ℚ R),
    ← mul_assoc, ← map_mul, ← map_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (n.factorial : ℚ) / (k.factorial : ℚ) * (k.factorial : ℚ) *
      ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) =
      (Nat.stirlingSecond n k : ℚ) := by field_simp
  rw [hq, map_natCast]

/-- Example `(b)`: $S_1(n, k; t) = S_1(n, k)$ recovers classical signed Stirling numbers of the
first kind. -/
theorem deltaStirlingFirst_X (n k : ℕ) :
    deltaStirlingFirst (PowerSeries.X : PowerSeries R) isDeltaSeries_X n k =
      (Nat.signedStirlingFirst n k : R) := by
  rw [deltaStirlingFirst_def, deltaLog_def, PowerSeries.subst_X HasSubst.log,
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, ← map_natCast (algebraMap ℚ R),
    ← mul_assoc, ← map_mul, ← map_mul]
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : (n.factorial : ℚ) / (k.factorial : ℚ) * (k.factorial : ℚ) *
      ((Nat.signedStirlingFirst n k : ℚ) / (n.factorial : ℚ)) =
      (Nat.signedStirlingFirst n k : ℚ) := by field_simp
  rw [hq, map_intCast]

/-- Example `(b)`: $S_1(n, k; t) = \binom{n - 1}{k - 1} B_{n - k}^{(n)}$ for $1 \le k \le n$. -/
theorem deltaStirlingFirst_X_eq_choose_mul_degBernoulliNumZ {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    deltaStirlingFirst (PowerSeries.X : PowerSeries R) isDeltaSeries_X n k =
      ((n - 1).choose (k - 1) : R) * degBernoulliNumZ (0 : R) (n : ℤ) (n - k) := by
  rw [deltaStirlingFirst_X]
  exact signedStirlingFirst_eq_choose_mul_degBernoulliNumZ hk hkn

/-- Example `(b)`: $\log_t(1 + t) = \log(1 + t)$. -/
@[simp] theorem deltaLog_X :
    deltaLog (PowerSeries.X : PowerSeries R) isDeltaSeries_X = PowerSeries.log R := by
  rw [deltaLog_def, PowerSeries.subst_X HasSubst.log]

/-- Example `(b)`: coefficient formula $[t^{n+1}]\log_t(1 + t) = \frac{1}{(n+1)!} S_1(n+1, 1)$. -/
theorem coeff_deltaLog_X_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) (deltaLog (PowerSeries.X : PowerSeries R) isDeltaSeries_X) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * (Nat.signedStirlingFirst (n + 1) 1 : R) := by
  rw [coeff_deltaLog_succ, deltaStirlingFirst_X]

/-- Example `(b)`: Bernoulli form $[t^{n+1}]\log_t(1 + t) = \frac{1}{(n+1)!} B_n^{(n+1)}$. -/
theorem coeff_deltaLog_X_succ_eq_degBernoulliNumZ (n : ℕ) :
    PowerSeries.coeff (n + 1) (deltaLog (PowerSeries.X : PowerSeries R) isDeltaSeries_X) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
        degBernoulliNumZ (0 : R) ((n + 1 : ℕ) : ℤ) n := by
  rw [coeff_deltaLog_X_succ,
    (signedStirlingFirst_one_right_eq_degBernoulliNumZ (Nat.succ_pos n)).2,
    Nat.succ_sub_one]

end ExampleB

/-! ### Section 3, Example (c): Degenerate falling factorials $p_n(x) = (x)_{n,\lambda}$ -/

section ExampleC

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Example `(c)`: the associated polynomial sequence for
$f(t) = \frac{1}{\lambda}(e^{\lambda t} - 1)$ is the degenerate falling Pochhammer sequence
$p_n(x) = (x)_{n,\lambda}$. -/
theorem associatedPoly_scaledExpSubOne (lam : R) (n : ℕ) :
    associatedPoly (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) n =
      degenerateDescPochhammer R lam n := by
  rw [associatedPoly_def, deltaInv_scaledExpSubOne, PowerSeries.map_degLog,
    subst_exp_C_mul_degLog, PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc]
  have h1 : algebraMap R (Polynomial R) (algebraMap ℚ R (n.factorial : ℚ)) *
      algebraMap ℚ (Polynomial R) ((n.factorial : ℚ)⁻¹) = 1 := by
    rw [show algebraMap R (Polynomial R) (algebraMap ℚ R (n.factorial : ℚ)) =
      algebraMap ℚ (Polynomial R) (n.factorial : ℚ) from rfl, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  rw [h1, one_mul, degenerateDescFactorial_def, degenerateDescPochhammer_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_natCast]

/-- Example `(c)`: $S_2(n, k; \frac{1}{\lambda}(e^{\lambda t} - 1)) = S_{2,\lambda}(n, k)$. -/
theorem deltaStirlingSecond_scaledExpSubOne (lam : R) (n k : ℕ) :
    deltaStirlingSecond (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) n k =
      degStirlingSecond lam n k := by
  rw [deltaStirlingSecond_def, degStirlingSecond_def, deltaInv_scaledExpSubOne, subst_exp_degLog]

/-- Example `(c)`: $\log_{\frac{1}{\lambda}(e^{\lambda t} - 1)}(1 + t) = \log_\lambda(1 + t)$. -/
@[simp] theorem deltaLog_scaledExpSubOne (lam : R) :
    deltaLog (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) = paperDegLog lam := by
  have h1 : PowerSeries.degExp lam 1 - 1 =
      deltaExpSubOne (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) := by
    rw [deltaExpSubOne_def, deltaInv_scaledExpSubOne, subst_exp_degLog]
  rw [paperDegLog_def]
  exact ((deltaInv_congr _ _ h1).trans
    (deltaInv_deltaExpSubOne (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam))).symm

/-- Example `(c)`: $S_1(n, k; \frac{1}{\lambda}(e^{\lambda t} - 1)) = S_{1,\lambda}(n, k)$. -/
theorem deltaStirlingFirst_scaledExpSubOne (lam : R) (n k : ℕ) :
    deltaStirlingFirst (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) n k =
      degStirlingFirst lam n k := by
  rw [deltaStirlingFirst_def, degStirlingFirst_def, deltaLog_scaledExpSubOne]

/-- Example `(c)`:
$S_1(n, k; \frac{1}{\lambda}(e^{\lambda t} - 1))
  = \binom{n - 1}{k - 1}\beta_{n - k,\lambda}^{(n)}$
for $1 \le k \le n$. -/
theorem deltaStirlingFirst_scaledExpSubOne_eq_choose_mul_degBernoulliNumZ (lam : R) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    deltaStirlingFirst (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam) n k =
      ((n - 1).choose (k - 1) : R) * degBernoulliNumZ lam (n : ℤ) (n - k) := by
  rw [deltaStirlingFirst_scaledExpSubOne]
  exact degStirlingFirst_eq_choose_mul_degBernoulliNumZ lam hk hkn

/-- Example `(c)`: coefficient formula
$[t^{n+1}]\log_{\frac{1}{\lambda}(e^{\lambda t} - 1)}(1 + t)
  = \frac{1}{(n+1)!} S_{1,\lambda}(n+1, 1)$. -/
theorem coeff_deltaLog_scaledExpSubOne_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        (deltaLog (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam)) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degStirlingFirst lam (n + 1) 1 := by
  rw [coeff_deltaLog_succ, deltaStirlingFirst_scaledExpSubOne]

/-- Example `(c)`: degenerate Bernoulli form
$[t^{n+1}]\log_{\frac{1}{\lambda}(e^{\lambda t} - 1)}(1 + t)
  = \frac{1}{(n+1)!}\beta_{n,\lambda}^{(n+1)}$. -/
theorem coeff_deltaLog_scaledExpSubOne_succ_eq_degBernoulliNumZ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        (deltaLog (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam)) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
        degBernoulliNumZ lam ((n + 1 : ℕ) : ℤ) n := by
  rw [coeff_deltaLog_scaledExpSubOne_succ, (degStirlingFirst_one_right lam (Nat.succ_pos n)).2,
    Nat.succ_sub_one]

end ExampleC

/-! ### Section 3, Example (d): Rising factorials $p_n(x) = \langle x \rangle_n$ -/

section ExampleD

/-- The delta series $f(t) = 1 - e^{-t}$ associated with the rising factorials
$\langle x \rangle_n$. -/
noncomputable def oneSubExpNeg (R : Type*) [CommRing R] [Algebra ℚ R] : PowerSeries R :=
  1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)

/-- Definitional unfolding of `oneSubExpNeg`. -/
theorem oneSubExpNeg_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    oneSubExpNeg R = 1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := rfl

/-- $1 - e^{-t}$ is a delta series over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem isDeltaSeries_oneSubExpNeg (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (oneSubExpNeg R) := by
  refine ⟨?_, ?_⟩
  · rw [oneSubExpNeg_def, map_sub, PowerSeries.constantCoeff_one, constantCoeff_rescale_ps,
      PowerSeries.constantCoeff_exp, sub_self]
  · simp [oneSubExpNeg_def, PowerSeries.coeff_exp]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma exp_subst_deltaInv_oneSubExpNeg :
    (exp R).subst (deltaInv (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R)) =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  let g : PowerSeries R := -PowerSeries.rescale (-1 : R) (PowerSeries.log R)
  have hg0 : constantCoeff g = 0 := by
    dsimp only [g]
    rw [map_neg, constantCoeff_rescale_ps, PowerSeries.constantCoeff_log, neg_zero]
  have hgs : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have hg_mk : g = PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (1 : R) ^ n := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, PowerSeries.coeff_mk]; simp
    | succ n =>
      simp only [g, map_neg, PowerSeries.coeff_rescale, PowerSeries.coeff_log,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_mk, one_pow,
        Algebra.smul_def, mul_one]
      have hneg1 : (-1 : R) ^ (n + 1) = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1)) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg1, ← map_mul, ← map_neg]
      congr 1
      have hpow : (-1 : ℚ) ^ (n + 1 + 1) = -((-1 : ℚ) ^ (n + 1)) := by
        rw [pow_succ (-1 : ℚ) (n + 1)]; ring
      have hsq : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hpow]; field_simp; linarith
  have hexp_mul : (exp R).subst g * (1 - PowerSeries.X) = 1 := by
    rw [hg_mk]
    simpa using PowerSeries.subst_exp_mul_one_sub_C_mul_X (1 : R)
  have hexp_neg : (exp R).subst (-g) = 1 - PowerSeries.X := by
    have hinv : (exp R).subst (-g) * (exp R).subst g = 1 := by
      rw [← subst_exp_add_of_constantCoeff_zero (by rw [map_neg, hg0, neg_zero]) hg0,
        neg_add_cancel, subst_exp_zero_eq_one]
    calc (exp R).subst (-g)
        = (exp R).subst (-g) * ((exp R).subst g * (1 - PowerSeries.X)) := by
            rw [hexp_mul, mul_one]
      _ = ((exp R).subst (-g) * (exp R).subst g) * (1 - PowerSeries.X) := by ring
      _ = 1 - PowerSeries.X := by rw [hinv, one_mul]
  have hinv_eq : deltaInv (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R) = g := by
    rw [deltaInv_eq_iff _ hgs, oneSubExpNeg_def, rescale_eq_subst_C_mul_X,
      subst_sub_ps 1 ((exp R).subst (PowerSeries.C (-1 : R) * PowerSeries.X)) g hgs,
      subst_one_ps,
      ← subst_subst_ps (exp R) (PowerSeries.C (-1 : R) * PowerSeries.X) g
        (HasSubst.of_constantCoeff_zero' (by simp)) hgs,
      subst_mul_ps (PowerSeries.C (-1 : R)) PowerSeries.X g hgs,
      subst_C_ps, PowerSeries.subst_X hgs, map_neg, map_one, neg_one_mul, hexp_neg,
      sub_sub_cancel]
  have hunit : IsUnit (1 - PowerSeries.X : PowerSeries R) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  rw [hinv_eq]
  refine hunit.mul_right_cancel ?_
  calc (exp R).subst g * (1 - PowerSeries.X)
      = 1 := hexp_mul
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * (1 - PowerSeries.X) :=
        (PowerSeries.invOfUnit_mul (1 - PowerSeries.X) 1 (by simp)).symm

/-- Example `(d)`: $S_2(n, k; 1 - e^{-t}) = L(n, k)$ equals the unsigned Lah number. -/
theorem deltaStirlingSecond_oneSubExpNeg (n k : ℕ) :
    deltaStirlingSecond (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R) n k =
      (Nat.lahNumber n k : R) := by
  rw [deltaStirlingSecond_def, exp_subst_deltaInv_oneSubExpNeg]
  let I : PowerSeries R := PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  have hsub1 : I - 1 = PowerSeries.X * I := by
    have hunit : IsUnit (1 - PowerSeries.X : PowerSeries R) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    refine hunit.mul_right_cancel ?_
    have hmul : I * (1 - PowerSeries.X) = 1 :=
      PowerSeries.invOfUnit_mul (1 - PowerSeries.X) 1 (by simp)
    calc (I - 1) * (1 - PowerSeries.X)
        = I * (1 - PowerSeries.X) - (1 - PowerSeries.X) := by ring
      _ = PowerSeries.X := by rw [hmul]; ring
      _ = PowerSeries.X * (I * (1 - PowerSeries.X)) := by rw [hmul, mul_one]
      _ = (PowerSeries.X * I) * (1 - PowerSeries.X) := by ring
  cases k with
  | zero =>
    cases n <;> simp
  | succ k =>
    change algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) *
      PowerSeries.coeff n ((I - 1) ^ (k + 1)) = (Nat.lahNumber n (k + 1) : R)
    rw [hsub1, mul_pow, PowerSeries.coeff_X_pow_mul']
    by_cases hkn : k + 1 ≤ n
    · simp only [hkn, ↓reduceIte]
      rw [coeff_invOfUnit_one_sub_X_pow]
      have hlah := Nat.factorial_mul_lahNumber (by omega : 1 ≤ n) (Nat.succ_pos k)
      rw [Nat.succ_sub_one] at hlah
      have hq : algebraMap ℚ R ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) *
          (((n - (k + 1) + k).choose (n - (k + 1)) : ℕ) : R) =
          (Nat.lahNumber n (k + 1) : R) := by
        rw [← map_natCast (algebraMap ℚ R) (Nat.lahNumber n (k + 1)),
          ← map_natCast (algebraMap ℚ R), ← map_mul]
        congr 1
        have hk1 : ((k + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        have hch : (n - (k + 1) + k).choose (n - (k + 1)) = (n - 1).choose k := by
          rw [show n - (k + 1) + k = n - 1 by omega, ← Nat.choose_symm (by omega : k ≤ n - 1)]
          congr 1; omega
        rw [hch]
        have hlah_q : ((k + 1).factorial : ℚ) * (Nat.lahNumber n (k + 1) : ℚ) =
            (n.factorial : ℚ) * ((n - 1).choose k : ℚ) := by exact_mod_cast hlah
        rw [div_mul_eq_mul_div, div_eq_iff hk1, mul_comm (Nat.lahNumber n (k + 1) : ℚ)]
        exact hlah_q.symm
      exact hq
    · have hnk : n < k + 1 := Nat.not_le.mp hkn
      simp only [hkn, ↓reduceIte, mul_zero, Nat.lahNumber_eq_zero_of_lt hnk, Nat.cast_zero]

/-- Example `(d)`: the associated polynomial sequence for $f(t) = 1 - e^{-t}$ is the rising
Pochhammer sequence $p_n(x) = \langle x \rangle_n$. -/
theorem associatedPoly_oneSubExpNeg (n : ℕ) :
    associatedPoly (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R) n = ascPochhammer R n := by
  rw [associatedPoly_eq_sum_deltaStirlingSecond, ascPochhammer_eq_sum_lahNumber_descPochhammer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deltaStirlingSecond_oneSubExpNeg]

/-- Example `(d)`: $S_1(n, k; 1 - e^{-t}) = (-1)^{n - k} L(n, k)$ equals the signed Lah number. -/
theorem deltaStirlingFirst_oneSubExpNeg (n k : ℕ) :
    deltaStirlingFirst (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R) n k =
      (-1 : R) ^ (n - k) * (Nat.lahNumber n k : R) := by
  by_cases hkn : k ≤ n
  · have h := deltaStirlingFirst_eq_of_ascPochhammer_sum (oneSubExpNeg R)
      (isDeltaSeries_oneSubExpNeg R) associatedPoly_oneSubExpNeg n
      (fun j ↦ (((-1 : ℤ) ^ (n - j) * (Nat.lahNumber n j : ℤ) : ℤ) : R)) ?_ k hkn
    · simpa using h
    · rw [descPochhammer_eq_sum_signed_lahNumber_ascPochhammer R n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul R]
  · have hnk : n < k := Nat.not_le.mp hkn
    rw [deltaStirlingFirst_eq_zero_of_lt _ _ hnk, Nat.lahNumber_eq_zero_of_lt hnk, Nat.cast_zero,
      mul_zero]

/-- Example `(d)`: $\log_{1 - e^{-t}}(1 + t) = \frac{t}{1 + t}$. -/
theorem deltaLog_oneSubExpNeg :
    deltaLog (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R) =
      PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 := by
  have hunit : IsUnit (1 + PowerSeries.X : PowerSeries R) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv_mul : PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries R) 1 *
      (1 + PowerSeries.X) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  have hlog_exp : (exp R).subst (log R) = 1 + PowerSeries.X := PowerSeries.subst_exp_log R
  have hneg_log : (exp R).subst (-log R) * (1 + PowerSeries.X) = 1 := by
    rw [← hlog_exp, ← subst_exp_add_of_constantCoeff_zero (by simp) PowerSeries.constantCoeff_log,
      neg_add_cancel, subst_exp_zero_eq_one]
  have hlhs : deltaLog (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R) * (1 + PowerSeries.X) =
      PowerSeries.X := by
    rw [deltaLog_def, oneSubExpNeg_def, rescale_eq_subst_C_mul_X,
      subst_sub_ps 1 ((exp R).subst (PowerSeries.C (-1 : R) * PowerSeries.X))
        (log R) HasSubst.log,
      subst_one_ps,
      ← subst_subst_ps (exp R) (PowerSeries.C (-1 : R) * PowerSeries.X) (log R)
        (HasSubst.of_constantCoeff_zero' (by simp)) HasSubst.log,
      subst_mul_ps (PowerSeries.C (-1 : R)) PowerSeries.X (log R) HasSubst.log,
      subst_C_ps, PowerSeries.subst_X HasSubst.log, map_neg, map_one, neg_one_mul, sub_mul,
      one_mul, hneg_log, add_sub_cancel_left (1 : PowerSeries R) PowerSeries.X]
  have hrhs : (PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries R) 1) *
      (1 + PowerSeries.X) = PowerSeries.X := by
    rw [mul_assoc, hinv_mul, mul_one]
  exact hunit.mul_right_cancel (hlhs.trans hrhs.symm)

/-- Example `(d)`: coefficient formula
$[t^{n+1}]\log_{1 - e^{-t}}(1 + t) = \frac{(-1)^n}{(n+1)!} L(n+1, 1)$. -/
theorem coeff_deltaLog_oneSubExpNeg_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) (deltaLog (oneSubExpNeg R) (isDeltaSeries_oneSubExpNeg R)) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
        ((-1 : R) ^ n * (Nat.lahNumber (n + 1) 1 : R)) := by
  rw [coeff_deltaLog_succ, deltaStirlingFirst_oneSubExpNeg, Nat.add_sub_cancel]

end ExampleD

/-! ### Section 3, Example (e): Degenerate rising factorials
$p_n(x) = \langle x \rangle_{n,\lambda}$ -/

section ExampleE

/-- Degenerate Lah numbers $L_\lambda(n, k)$ over a commutative $\mathbb{Q}$-algebra $R$, defined
via $\frac{1}{k!}(e_{-\lambda}(t) - 1)^k = \sum_{n=k}^\infty L_\lambda(n, k) \frac{t^n}{n!}$,
so $L_\lambda(n, k) = S_{2,-\lambda}(n, k)$. -/
noncomputable def degLahNumber {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n k : ℕ) : R :=
  degStirlingSecond (-lam) n k

/-- Definitional unfolding of `degLahNumber`. -/
theorem degLahNumber_def {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n k : ℕ) :
    degLahNumber lam n k = degStirlingSecond (-lam) n k := rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Example `(e)`: the associated polynomial sequence for
$f(t) = \frac{1}{\lambda}(1 - e^{-\lambda t}) = \frac{1}{-\lambda}(e^{-\lambda t} - 1)$ is the
degenerate rising Pochhammer sequence $p_n(x) = \langle x \rangle_{n,\lambda} = (x)_{n,-\lambda}$.
-/
theorem associatedPoly_scaledExpSubOne_neg (lam : R) (n : ℕ) :
    associatedPoly (scaledExpSubOne (-lam)) (isDeltaSeries_scaledExpSubOne (-lam)) n =
      degenerateDescPochhammer R (-lam) n :=
  associatedPoly_scaledExpSubOne (-lam) n

/-- Example `(e)`: $S_2(n, k; \frac{1}{\lambda}(1 - e^{-\lambda t})) = L_\lambda(n, k)$. -/
theorem deltaStirlingSecond_scaledExpSubOne_neg (lam : R) (n k : ℕ) :
    deltaStirlingSecond (scaledExpSubOne (-lam)) (isDeltaSeries_scaledExpSubOne (-lam)) n k =
      degLahNumber lam n k := by
  rw [deltaStirlingSecond_scaledExpSubOne, degLahNumber_def]

/-- Example `(e)`:
$S_1(n, k; \frac{1}{\lambda}(1 - e^{-\lambda t})) = S_{1,-\lambda}(n, k)$. -/
theorem deltaStirlingFirst_scaledExpSubOne_neg (lam : R) (n k : ℕ) :
    deltaStirlingFirst (scaledExpSubOne (-lam)) (isDeltaSeries_scaledExpSubOne (-lam)) n k =
      degStirlingFirst (-lam) n k :=
  deltaStirlingFirst_scaledExpSubOne (-lam) n k

private lemma degStirlingFirst_unit_eq_pow_mul_degStirlingSecond (v : Rˣ) (n k : ℕ) :
    degStirlingFirst (v : R) n k = (v : R) ^ (n - k) * degStirlingSecond (↑(v⁻¹) : R) n k := by
  by_cases hkn : k ≤ n
  · have hscaled : scaledExpSubOne (v : R) =
        PowerSeries.C (↑(v⁻¹) : R) * (PowerSeries.rescale (v : R) (exp R) - 1) := by
      ext m
      cases m with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          (isDeltaSeries_scaledExpSubOne (v : R)).1, PowerSeries.coeff_C_mul, map_sub,
          PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_exp,
          Nat.factorial_zero, Nat.cast_one, div_one, map_one, PowerSeries.coeff_one,
          ite_eq_left rfl, sub_self, mul_zero]
      | succ m =>
        simp only [scaledExpSubOne_def, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale,
          PowerSeries.coeff_exp, PowerSeries.coeff_one, sub_zero]
        have hinv_v : (↑(v⁻¹) : R) * (v : R) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (v : R) ^ m * algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹)
            = ((↑(v⁻¹) : R) * (v : R)) * ((v : R) ^ m *
                algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹)) := by rw [hinv_v, one_mul]
          _ = (↑(v⁻¹) : R) * ((v : R) ^ (m + 1) *
                algebraMap ℚ R (1 / ((m + 1).factorial : ℚ))) := by
              rw [pow_succ (v : R) m, one_div]; ring
    have hrescale_degLog : PowerSeries.rescale (v : R) (PowerSeries.degLog (↑(v⁻¹) : R)) =
        PowerSeries.C (v : R) * log R := by
      rw [PowerSeries.degLog_def, ← PowerSeries.X_mul_daehee_eq_log, ← mul_assoc]
      ext m
      cases m with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_succ_X_mul, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale]
        have hv_inv : (v : R) * (↑(v⁻¹) : R) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc (v : R) ^ (m + 1) * ((↑(v⁻¹) : R) ^ m * PowerSeries.coeff m (PowerSeries.daehee R))
            = (v : R) * (((v : R) * (↑(v⁻¹) : R)) ^ m *
                PowerSeries.coeff m (PowerSeries.daehee R)) := by
              rw [pow_succ', mul_pow]; ring
          _ = (v : R) * PowerSeries.coeff m (PowerSeries.daehee R) := by
              rw [hv_inv, one_pow, one_mul]
    have hrescale_degExp : PowerSeries.rescale (v : R) (PowerSeries.degExp (↑(v⁻¹) : R) 1) =
        (exp R).subst (PowerSeries.C (v : R) * log R) := by
      rw [← hrescale_degLog, rescale_eq_subst_C_mul_X, rescale_eq_subst_C_mul_X,
        subst_subst_ps (exp R) (PowerSeries.degLog (↑(v⁻¹) : R))
          (PowerSeries.C (v : R) * PowerSeries.X)
          (isDeltaSeries_degLog (↑(v⁻¹) : R)).hasSubst
          (HasSubst.of_constantCoeff_zero' (by simp)),
        subst_exp_degLog]
    have hlog_eq : paperDegLog (v : R) =
        PowerSeries.C (↑(v⁻¹) : R) *
          PowerSeries.rescale (v : R) (PowerSeries.degExp (↑(v⁻¹) : R) 1 - 1) := by
      rw [← deltaLog_scaledExpSubOne, deltaLog_def, hscaled,
        subst_mul_ps (PowerSeries.C (↑(v⁻¹) : R))
          (PowerSeries.rescale (v : R) (exp R) - 1) (log R) HasSubst.log,
        subst_C_ps,
        subst_sub_ps (PowerSeries.rescale (v : R) (exp R)) 1 (log R) HasSubst.log,
        subst_one_ps, rescale_eq_subst_C_mul_X,
        ← subst_subst_ps (exp R) (PowerSeries.C (v : R) * PowerSeries.X) (log R)
          (HasSubst.of_constantCoeff_zero' (by simp)) HasSubst.log,
        subst_mul_ps (PowerSeries.C (v : R)) PowerSeries.X (log R) HasSubst.log,
        subst_C_ps, PowerSeries.subst_X HasSubst.log, ← hrescale_degExp, map_sub, map_one]
    have hpow_eq : (paperDegLog (v : R)) ^ k =
        PowerSeries.C ((↑(v⁻¹) : R) ^ k) *
          PowerSeries.rescale (v : R) ((PowerSeries.degExp (↑(v⁻¹) : R) 1 - 1) ^ k) := by
      rw [hlog_eq, mul_pow, map_pow, map_pow]
    rw [degStirlingFirst_def, degStirlingSecond_def, hpow_eq, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale]
    have hpow_sub : (↑(v⁻¹) : R) ^ k * (v : R) ^ n = (v : R) ^ (n - k) := by
      have hn : n = (n - k) + k := (Nat.sub_add_cancel hkn).symm
      calc (↑(v⁻¹) : R) ^ k * (v : R) ^ n
          = (↑(v⁻¹) : R) ^ k * ((v : R) ^ (n - k) * (v : R) ^ k) := by rw [← pow_add, ← hn]
        _ = (v : R) ^ (n - k) * ((↑(v⁻¹) : R) * (v : R)) ^ k := by rw [mul_pow]; ring
        _ = (v : R) ^ (n - k) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, mul_one]
    calc algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
            ((↑(v⁻¹) : R) ^ k * ((v : R) ^ n *
              PowerSeries.coeff n ((PowerSeries.degExp (↑(v⁻¹) : R) 1 - 1) ^ k)))
        = ((↑(v⁻¹) : R) ^ k * (v : R) ^ n) *
            (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
              PowerSeries.coeff n ((PowerSeries.degExp (↑(v⁻¹) : R) 1 - 1) ^ k)) := by ring
      _ = (v : R) ^ (n - k) *
            (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
              PowerSeries.coeff n ((PowerSeries.degExp (↑(v⁻¹) : R) 1 - 1) ^ k)) := by
          rw [hpow_sub]
  · have hnk : n < k := Nat.not_le.mp hkn
    rw [degStirlingFirst_eq_zero_of_lt _ hnk, degStirlingSecond_eq_zero_of_lt _ hnk, mul_zero]

/-- Example `(e)` (unit-$\lambda$ Lah relation): for any unit $u \in R^\times$,
$S_1(n, k; \frac{1}{u}(1 - e^{-u t})) = (-u)^{n - k} L_{u^{-1}}(n, k)$. -/
theorem deltaStirlingFirst_scaledExpSubOne_neg_unit (u : Rˣ) (n k : ℕ) :
    deltaStirlingFirst
        (scaledExpSubOne (-(u : R))) (isDeltaSeries_scaledExpSubOne (-(u : R))) n k =
      (-(u : R)) ^ (n - k) * degLahNumber (↑(u⁻¹) : R) n k := by
  rw [deltaStirlingFirst_scaledExpSubOne_neg, degLahNumber_def]
  have h := degStirlingFirst_unit_eq_pow_mul_degStirlingSecond (-u) n k
  simp only [Units.val_neg] at h
  exact h

/-- Example `(e)`:
$\log_{\frac{1}{\lambda}(1 - e^{-\lambda t})}(1 + t) = \log_{-\lambda}(1 + t)$. -/
theorem deltaLog_scaledExpSubOne_neg (lam : R) :
    deltaLog (scaledExpSubOne (-lam)) (isDeltaSeries_scaledExpSubOne (-lam)) =
      paperDegLog (-lam) :=
  deltaLog_scaledExpSubOne (-lam)

/-- Example `(e)`: coefficient formula
$[t^{n+1}]\log_{\frac{1}{\lambda}(1 - e^{-\lambda t})}(1 + t)
  = \frac{1}{(n+1)!} S_{1,-\lambda}(n+1, 1)$. -/
theorem coeff_deltaLog_scaledExpSubOne_neg_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1)
        (deltaLog (scaledExpSubOne (-lam)) (isDeltaSeries_scaledExpSubOne (-lam))) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * degStirlingFirst (-lam) (n + 1) 1 :=
  coeff_deltaLog_scaledExpSubOne_succ (-lam) n

end ExampleE

end Papers.arxiv_2602_00467
