module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19469.LimitPolynomials
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Central Limit Generating Functions and Krawtchouk Scaling Limits

Formalizes the multivariate generating function expansion and scaled Krawtchouk polynomial
limit of Subsection 4.4 of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `hasSum_mvHermiteLimitGenFun`: generating function expansion of `mvHermiteLimitGenFun`.
- `tendsto_mvKrawtchouk_scaleLimit`: scaled Krawtchouk scaling limit.

## Source correspondence

- `GaussianCircle21SPARevision.tex` §4.4 lines 1425–1460.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Topology
open Filter

public section

/-! ### 1. Multivariate Product Sums and Generating Function Expansion -/

/-- Norm bound $\le 1$ on products of powers of real numbers in $[0, 1]$. -/
lemma prod_ofReal_pow_norm_le_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (l : ι → ℕ) :
    ‖∏ i : ι, (w i : ℂ) ^ (l i)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hw i).1]
    exact pow_le_one₀ (hw i).1 (hw i).2

/-- Orthogonality of linear combinations of nontrivial $q$-th roots of unity over $\mathbb{Z}_q$. -/
lemma sum_zmod_linear_eq_zero {q : ℕ} [NeZero q]
    (w : {k : ZMod q // k ≠ 0} → ℂ) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∑ j : ZMod q, ∑ k : {k : ZMod q // k ≠ 0},
      w k * rootOfUnityPow q ((sgn : ZMod q) * (k.1 * j)) = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hrew : ∀ j : ZMod q, w k * rootOfUnityPow q ((sgn : ZMod q) * (k.1 * j)) =
      w k * rootOfUnityPow q (((sgn : ZMod q) * k.1) * j) := fun j ↦ by ring_nf
  simp_rw [hrew, ← Finset.mul_sum, sum_rootOfUnityPow_mul_eq_ite]
  have hne : (sgn : ZMod q) * k.1 ≠ 0 := by rcases hsgn with rfl | rfl <;> simpa using k.2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

private lemma sum_piAntidiag_pair_summable {q : ℕ} [NeZero q]
    {f : (ZMod q → ℕ) × ({k : ZMod q // k ≠ 0} → ℕ) → ℝ} (hf0 : ∀ p, 0 ≤ f p)
    (hsupp : ∀ a l, ∑ k : {k : ZMod q // k ≠ 0}, l k ≠ ∑ j : ZMod q, a j → f (a, l) = 0)
    (hsumm : Summable fun a : ZMod q → ℕ ↦
      ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), f (a, l)) :
    Summable f := by
  rw [summable_prod_of_nonneg hf0]
  refine ⟨fun a ↦ summable_of_ne_finset_zero (s := Finset.piAntidiag Finset.univ (∑ j, a j))
    fun l hl ↦ hsupp a l fun h ↦ hl ((mem_piAntidiag_univ_iff l _).mpr h), ?_⟩
  exact hsumm.congr fun a ↦ (tsum_eq_sum (s := Finset.piAntidiag Finset.univ (∑ j, a j))
    fun l hl ↦ hsupp a l fun h ↦ hl ((mem_piAntidiag_univ_iff l _).mpr h)).symm

private lemma hasSum_fin_prod_of_hasSum :
    ∀ (n : ℕ) (f : Fin n → ℕ → ℂ) (s : Fin n → ℂ),
      (∀ i, HasSum (f i) (s i)) → (∀ i, Summable fun k ↦ ‖f i k‖) →
      HasSum (fun a : Fin n → ℕ ↦ ∏ i, f i (a i)) (∏ i, s i) ∧
        Summable (fun a : Fin n → ℕ ↦ ‖∏ i, f i (a i)‖)
  | 0, f, s, _, _ => by
      rw [show (fun a : Fin 0 → ℕ ↦ ∏ i, f i (a i)) = fun _ ↦ (1 : ℂ) from
        funext fun _ ↦ Fin.prod_univ_zero _, Fin.prod_univ_zero]
      exact ⟨hasSum_unique _, Summable.of_finite⟩
  | n + 1, f, s, hf, hf_norm => by
      have ih := hasSum_fin_prod_of_hasSum n (fun i ↦ f i.castSucc) (fun i ↦ s i.castSucc)
        (fun i ↦ hf i.castSucc) (fun i ↦ hf_norm i.castSucc)
      have hprod_sum := summable_mul_of_summable_norm ih.2 (hf_norm (Fin.last n))
      let e := Fin.succFunEquiv ℕ n
      have he1 : (fun a : Fin (n + 1) → ℕ ↦ ∏ i, f i (a i)) =
          (fun p : (Fin n → ℕ) × ℕ ↦
            (∏ i : Fin n, f i.castSucc (p.1 i)) * f (Fin.last n) p.2) ∘ e :=
        funext fun a ↦ by simp only [Function.comp_apply, e, Fin.succFunEquiv_apply,
          Fin.prod_univ_castSucc]; rfl
      refine ⟨?_, ?_⟩
      · rw [Fin.prod_univ_castSucc, he1]
        exact (e.hasSum_iff).mpr (ih.1.mul (hf (Fin.last n)) hprod_sum)
      · rw [show (fun a : Fin (n + 1) → ℕ ↦ ‖∏ i, f i (a i)‖) =
            (fun p : (Fin n → ℕ) × ℕ ↦
              ‖(∏ i : Fin n, f i.castSucc (p.1 i)) * f (Fin.last n) p.2‖) ∘ e from
            funext fun a ↦ congrArg norm (congrFun he1 a)]
        exact (e.summable_iff).mpr hprod_sum.norm

/-- Product of absolutely convergent series indexed by a finite type. -/
lemma hasSum_pi_prod_of_hasSum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℂ) (s : ι → ℂ)
    (hf : ∀ i, HasSum (f i) (s i)) (hf_norm : ∀ i, Summable fun k ↦ ‖f i k‖) :
    HasSum (fun a : ι → ℕ ↦ ∏ i, f i (a i)) (∏ i, s i) ∧
      Summable (fun a : ι → ℕ ↦ ‖∏ i, f i (a i)‖) := by
  let eqv := Fintype.equivFin ι
  let piEqv := Equiv.piCongrLeft' (fun _ ↦ ℕ) eqv.symm
  have hfin := hasSum_fin_prod_of_hasSum (Fintype.card ι) (fun i ↦ f (eqv.symm i))
    (fun i ↦ s (eqv.symm i)) (fun i ↦ hf (eqv.symm i)) (fun i ↦ hf_norm (eqv.symm i))
  have hprod_eq (a : Fin (Fintype.card ι) → ℕ) :
      (∏ j : ι, f j (piEqv a j)) = ∏ i, f (eqv.symm i) (a i) := by
    rw [← eqv.symm.prod_comp (fun j ↦ f j (piEqv a j))]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [piEqv, Equiv.piCongrLeft'_apply]
  refine ⟨by rw [← eqv.symm.prod_comp s, ← piEqv.hasSum_iff]; exact hfin.1.congr_fun hprod_eq, ?_⟩
  rw [← piEqv.summable_iff]
  exact hfin.2.congr fun a ↦ by dsimp [Function.comp_def]; rw [hprod_eq a]

private lemma sum_piAntidiag_norm_mvKrawtchouk_le {q : ℕ} [NeZero q] (a : ZMod q → ℕ) :
    ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), ‖mvKrawtchouk q l a‖ ≤
      (q : ℝ) ^ (∑ j : ZMod q, a j) := by
  let d := ∑ j : ZMod q, a j
  let z := canonicalIndexVec q d (restrictNonzero a) (sum_restrictNonzero_le (rfl : ∑ j, a j = d))
  have hz_counts : counts z = a := by
    rw [counts_canonicalIndexVec, extendZero_restrictNonzero (rfl : ∑ j, a j = d)]
  have hterm : ∀ l ∈ Finset.piAntidiag Finset.univ d, mvKrawtchouk q l a =
      ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
        rootOfUnityPow q (innerZMod z r) := fun l hl ↦ by
    have hl_sum := (mem_piAntidiag_univ_iff l d).mp hl
    have hfilt : (Finset.univ.filter fun r : Fin d → ZMod q ↦ nonzeroCounts r = l) =
        Finset.univ.filter fun r : Fin d → ZMod q ↦ counts r = extendZero d l := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by rw [← h, extendZero_nonzeroCounts],
        fun h ↦ by rw [nonzeroCounts_eq_restrictNonzero, h, restrictNonzero_extendZero]⟩
    have hmult : (Nat.multinomial Finset.univ (extendZero d l) : ℂ) =
        (mvKrawtchoukScale q d l : ℂ)⁻¹ := by
      exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial hl_sum.le).symm
    have hdual := mvKrawtchouk_duality (sum_counts z) hl_sum.le
    rw [← nonzeroCounts_eq_restrictNonzero, hz_counts] at hdual
    rw [hfilt, Finset.sum_congr rfl fun r _ ↦ by rw [innerZMod_comm],
      sum_fiber_counts_rootOfUnityPow z (sum_extendZero hl_sum.le), hmult, mul_assoc,
      mul_left_comm (mvKrawtchoukScale q d l : ℂ)⁻¹, ← hdual, ← mul_assoc,
      scale_mul_inv_self, one_mul]
  calc ∑ l ∈ Finset.piAntidiag Finset.univ d, ‖mvKrawtchouk q l a‖
      ≤ ∑ l ∈ Finset.piAntidiag Finset.univ d,
          ((Finset.univ.filter fun r : Fin d → ZMod q ↦ nonzeroCounts r = l).card : ℝ) :=
        Finset.sum_le_sum fun l hl ↦ by
          rw [hterm l hl]; exact (norm_sum_le _ _).trans_eq (by simp [norm_rootOfUnityPow])
    _ ≤ ∑ _r : Fin d → ZMod q, (1 : ℝ) := by
        rw [← Nat.cast_sum, ← Finset.card_biUnion]
        · exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])
        · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
            hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    _ = (q : ℝ) ^ d := by simp [ZMod.card]

private lemma prod_pow_le_sum_norm_pow {ι : Type*} [Fintype ι] (w : ι → ℂ) (l : ι → ℕ) :
    ‖∏ k : ι, w k ^ (l k)‖ ≤ (1 + ∑ k : ι, ‖w k‖) ^ (∑ k : ι, l k) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
    rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have := Finset.single_le_sum (fun i _ ↦ norm_nonneg (w i)) (Finset.mem_univ k); linarith

/-- Product-of-Hermite-series majorant for `hermiteDualTerm`. -/
lemma hasSum_hermite_prod_bound (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    {U : ℝ} (hU : 0 ≤ U) :
    HasSum (fun a : ZMod q → ℕ ↦
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| * U ^ (a j) / ((a j).factorial : ℝ))
      (∏ j : ZMod q, ∑' n : ℕ, |hermiteChebyshev q n (m j)| * U ^ n / (n.factorial : ℝ)) := by
  have hC := (hasSum_pi_prod_of_hasSum
    (fun j n ↦ ((|hermiteChebyshev q n (m j)| * U ^ n / (n.factorial : ℝ) : ℝ) : ℂ))
    (fun j ↦ ((∑' n : ℕ, |hermiteChebyshev q n (m j)| * U ^ n /
      (n.factorial : ℝ) : ℝ) : ℂ))
    (fun j ↦ Complex.ofRealCLM.hasSum (summable_norm_hermiteChebyshev (q := q) (m j) hU).1.hasSum)
    (fun j ↦ (summable_norm_hermiteChebyshev (q := q) (m j) hU).1.congr fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])).1
  simpa only [← Complex.ofReal_prod, Complex.ofReal_re] using Complex.hasSum_re hC

/-- Dual-expansion summand linking `mvHermiteLimit` to `hermiteChebyshev` and `mvKrawtchouk`. -/
@[expose] noncomputable def hermiteDualTerm (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (w : {k : ZMod q // k ≠ 0} → ℂ)
    (p : (ZMod q → ℕ) × ({k : ZMod q // k ≠ 0} → ℕ)) : ℂ :=
  if ∑ k : {k : ZMod q // k ≠ 0}, p.2 k = ∑ j : ZMod q, p.1 j then
    (∏ j : ZMod q, (hermiteChebyshev q (p.1 j) (m j) : ℂ) / ((p.1 j).factorial : ℂ)) *
      mvKrawtchouk q p.2 p.1 * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (p.2 k)
  else 0

/-- Definitional unfolding of `hermiteDualTerm`. -/
lemma hermiteDualTerm_def (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (w : {k : ZMod q // k ≠ 0} → ℂ)
    (p : (ZMod q → ℕ) × ({k : ZMod q // k ≠ 0} → ℕ)) :
    hermiteDualTerm q m w p =
      if ∑ k : {k : ZMod q // k ≠ 0}, p.2 k = ∑ j : ZMod q, p.1 j then
        (∏ j : ZMod q, (hermiteChebyshev q (p.1 j) (m j) : ℂ) / ((p.1 j).factorial : ℂ)) *
          mvKrawtchouk q p.2 p.1 * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (p.2 k)
      else 0 := rfl

/-- Absolute summability and row-wise majorant for `hermiteDualTerm`. -/
lemma summable_hermiteDualTerm (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (w : {k : ZMod q // k ≠ 0} → ℂ) {U₀ : ℝ} (hU₀ : 0 ≤ U₀)
    (hw : ∀ l : {k : ZMod q // k ≠ 0} → ℕ,
      ‖∏ k : {k : ZMod q // k ≠ 0}, w k ^ (l k)‖ ≤ U₀ ^ ∑ k : {k : ZMod q // k ≠ 0}, l k) :
    Summable (fun p ↦ ‖hermiteDualTerm q m w p‖) ∧
      (∀ a : ZMod q → ℕ, ∑' l, ‖hermiteDualTerm q m w (a, l)‖ ≤
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| * ((q : ℝ) * U₀) ^ (a j) /
          ((a j).factorial : ℝ)) := by
  have hrow (a : ZMod q → ℕ) :
      ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), ‖hermiteDualTerm q m w (a, l)‖ ≤
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| * ((q : ℝ) * U₀) ^ (a j) /
          ((a j).factorial : ℝ) := by
    have hpre : ‖∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ) / ((a j).factorial : ℂ)‖ =
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ) := by
      rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    calc ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), ‖hermiteDualTerm q m w (a, l)‖
        ≤ (∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ)) *
            ((∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), ‖mvKrawtchouk q l a‖) *
              U₀ ^ (∑ j : ZMod q, a j)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
          simp only [hermiteDualTerm, (mem_piAntidiag_univ_iff l _).mp hl, ↓reduceIte,
            norm_mul, hpre, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
          rw [← (mem_piAntidiag_univ_iff l (∑ j : ZMod q, a j)).mp hl]; exact hw l
      _ ≤ (∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ)) *
            ((q : ℝ) ^ (∑ j : ZMod q, a j) * U₀ ^ (∑ j : ZMod q, a j)) := by
          gcongr; exact sum_piAntidiag_norm_mvKrawtchouk_le a
      _ = _ := by
          rw [← mul_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hsumm_a : Summable fun a : ZMod q → ℕ ↦
      ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), ‖hermiteDualTerm q m w (a, l)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hrow
      (hasSum_hermite_prod_bound q m (mul_nonneg (Nat.cast_nonneg q) hU₀)).summable
  refine ⟨sum_piAntidiag_pair_summable (fun _ ↦ norm_nonneg _)
    (fun a l hl ↦ by simp [hermiteDualTerm, hl]) hsumm_a, fun a ↦ ?_⟩
  rw [tsum_eq_sum (s := Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j)) fun l hl ↦ by
    rw [hermiteDualTerm_def, ite_eq_right_iff.mpr fun h ↦
      absurd ((mem_piAntidiag_univ_iff l _).mpr h) hl]; exact norm_zero]
  exact hrow a

/-- Column sum of `hermiteDualTerm` at index `l`. -/
lemma hasSum_hermiteDualTerm_l (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (w : {k : ZMod q // k ≠ 0} → ℂ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    HasSum (fun a ↦ hermiteDualTerm q m w (a, l))
      (mvHermiteLimit q l m * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (l k)) := by
  have hfin : ∑ a ∈ Finset.piAntidiag Finset.univ (∑ k : {k : ZMod q // k ≠ 0}, l k),
      hermiteDualTerm q m w (a, l) =
      mvHermiteLimit q l m * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (l k) := by
    rw [mvHermiteLimit_eq_dual, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ by
      simp [hermiteDualTerm, ((mem_piAntidiag_univ_iff a _).mp ha).symm]
  rw [← hfin]
  exact hasSum_sum_of_ne_finset_zero fun a ha ↦ by
    rw [hermiteDualTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd
      ((mem_piAntidiag_univ_iff a _).mpr h.symm) ha]

/-- **Generating function expansion (`GaussianCircle21SPARevision.tex:1441-1447`)**:
$\sum_l Q_l(\mathfrak{m}, (\theta_j); \infty) \prod_k w_k^{l_k} =
G(\mathfrak{m}, w, (\theta_j); \infty)$. -/
theorem hasSum_mvHermiteLimitGenFun (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (w : {k : ZMod q // k ≠ 0} → ℂ) :
    HasSum (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
        mvHermiteLimit q l m * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (l k))
      (mvHermiteLimitGenFun q m w) := by
  let L : ZMod q → ℂ := fun j ↦ ∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j)
  have hpi := hasSum_pi_prod_of_hasSum
    (fun j n ↦ (hermiteChebyshev q n (m j) : ℂ) * L j ^ n / (n.factorial : ℂ))
    (fun j ↦ Complex.exp (-L j ^ 2 / (2 * (q : ℂ)) + (m j : ℂ) * L j))
    (fun j ↦ hasSum_hermiteChebyshev_complex q (m j) (L j))
    (fun j ↦ (summable_norm_hermiteChebyshev (q := q) (m j) (norm_nonneg (L j))).1.congr
      fun n ↦ by rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast])
  have hgen_eq : (∏ j : ZMod q, Complex.exp (-L j ^ 2 / (2 * (q : ℂ)) + (m j : ℂ) * L j)) =
      mvHermiteLimitGenFun q m w := by
    rw [← Complex.exp_sum, mvHermiteLimitGenFun_def]; congr 1; rw [Finset.sum_add_distrib]
    congr 1; simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, L]; ring
  rw [hgen_eq] at hpi
  have hF_summ : Summable (hermiteDualTerm q m w) :=
    (summable_hermiteDualTerm q m w (by positivity) (prod_pow_le_sum_norm_pow w)).1.of_norm
  have hF_sum_a (a : ZMod q → ℕ) : HasSum (fun l ↦ hermiteDualTerm q m w (a, l))
      (∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ) * L j ^ (a j) /
        ((a j).factorial : ℂ)) := by
    have hfin : ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j),
        hermiteDualTerm q m w (a, l) =
        ∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ) * L j ^ (a j) /
          ((a j).factorial : ℂ) := by
      calc ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j), hermiteDualTerm q m w (a, l)
          = (∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ) / ((a j).factorial : ℂ)) *
              ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j),
                mvKrawtchouk q l a * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (l k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
            simp [hermiteDualTerm, (mem_piAntidiag_univ_iff l _).mp hl, mul_assoc]
        _ = (∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ) / ((a j).factorial : ℂ)) *
              (∏ j : ZMod q, L j ^ (a j)) := by rw [← prod_linear_eq_sum_mvKrawtchouk a w]
        _ = _ := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by ring
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun l hl ↦ by
      simp [hermiteDualTerm, ite_eq_right_iff.mpr fun h ↦
        absurd ((mem_piAntidiag_univ_iff l _).mpr h) hl]
  refine (hF_summ.prod_symm.prod.congr fun l ↦
    (hasSum_hermiteDualTerm_l q m w l).tsum_eq).hasSum_iff.mpr ?_
  rw [← hpi.1.tsum_eq, tsum_congr fun a ↦ (hF_sum_a a).tsum_eq.symm,
    ← Summable.tsum_comm (f := fun a l ↦ hermiteDualTerm q m w (a, l)) hF_summ]
  exact tsum_congr fun l ↦ (hasSum_hermiteDualTerm_l q m w l).tsum_eq.symm

/-! ### 2. Scaling Limit of Multivariate Krawtchouk Polynomials (`logcalc:05a`) -/

private noncomputable def truncLog (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (((-1 : ℂ) ^ (n + 1) / (n : ℂ)) • Polynomial.X ^ n)

private noncomputable def truncExp (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (N + 1), (((n.factorial : ℂ)⁻¹) • Polynomial.X ^ n)

private def PolyModEq (N : ℕ) (p q : Polynomial ℂ) : Prop := ∀ n ≤ N, p.coeff n = q.coeff n

private lemma polyModEq_mul {N : ℕ} {p₁ p₂ q₁ q₂ : Polynomial ℂ}
    (h₁ : PolyModEq N p₁ q₁) (h₂ : PolyModEq N p₂ q₂) : PolyModEq N (p₁ * p₂) (q₁ * q₂) :=
  fun _ hn ↦ by
    simp only [Polynomial.coeff_mul]; exact Finset.sum_congr rfl fun ab hab ↦ by
      have := Finset.mem_antidiagonal.mp hab; rw [h₁ ab.1 (by omega), h₂ ab.2 (by omega)]

private lemma coeff_pow_eq_zero_of_coeff_zero {R : Type*} [CommRing R]
    {u : Polynomial R} (hu : u.coeff 0 = 0) : ∀ {k n : ℕ}, n < k → (u ^ k).coeff n = 0
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, _, hn => by
      rw [pow_succ, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have := Finset.mem_antidiagonal.mp hab
      rcases Nat.eq_zero_or_pos ab.2 with h0 | _
      · rw [h0, hu, mul_zero]
      · rw [coeff_pow_eq_zero_of_coeff_zero hu (by omega : ab.1 < k), zero_mul]

private lemma coeff_comp_derivative_truncExp (N : ℕ) {u : Polynomial ℂ} (hu0 : u.coeff 0 = 0) :
    ∀ k < N, ((Polynomial.derivative (truncExp N)).comp u).coeff k =
      ((truncExp N).comp u).coeff k := by
  have hce (n : ℕ) : (truncExp N).coeff n = if n ≤ N then (n.factorial : ℂ)⁻¹ else 0 := by
    simp [truncExp, Polynomial.coeff_X_pow]
  have hsub : truncExp N - Polynomial.derivative (truncExp N) =
      Polynomial.C ((N.factorial : ℂ)⁻¹) * Polynomial.X ^ N := by
    ext n; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_derivative,
      hce, hce]
    rcases lt_trichotomy n N with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), Nat.factorial_succ]; push_cast; field_simp; ring
    · simp
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), zero_mul, sub_zero]
  intro k hk
  have hcomp := congrArg (fun p : Polynomial ℂ ↦ (p.comp u).coeff k) hsub
  rw [Polynomial.sub_comp, Polynomial.coeff_sub, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hu0 hk,
    mul_zero, sub_eq_zero] at hcomp
  exact hcomp.symm

private lemma coeff_comp_truncExp_zero (N : ℕ) {u : Polynomial ℂ} (hu0 : u.coeff 0 = 0) :
    ((truncExp N).comp u).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom 0) ((truncExp N).comp u) = 1
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, hu0,
    truncExp, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [Polynomial.smul_eq_C_mul, zero_pow hk]
  · simp

private lemma coeff_comp_truncExp_truncLog (N : ℕ) :
    PolyModEq N ((truncExp N).comp (truncLog N)) (1 + Polynomial.X) := by
  set P := (truncExp N).comp (truncLog N)
  have hcl (n : ℕ) :
      (truncLog N).coeff n = if 1 ≤ n ∧ n ≤ N then (-1 : ℂ) ^ (n + 1) / (n : ℂ) else 0 := by
    simp [truncLog, Polynomial.coeff_X_pow]
  have hu0 : (truncLog N).coeff 0 = 0 := by simp [hcl]
  have hdl (k : ℕ) (hk : k < N) :
      (Polynomial.derivative (truncLog N)).coeff k = (-1 : ℂ) ^ k := by
    rw [Polynomial.coeff_derivative, hcl, ite_eq_left_iff.mpr (by omega)]
    push_cast; rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k), pow_succ, pow_succ]
    ring
  have hdl_mul (k : ℕ) (hk : k < N) :
      ((1 + Polynomial.X) * Polynomial.derivative (truncLog N)).coeff k =
        (1 : Polynomial ℂ).coeff k := by
    rw [add_mul, one_mul, Polynomial.coeff_add]
    cases k with
    | zero => simp [hdl 0 hk]
    | succ m =>
      rw [Polynomial.coeff_X_mul, hdl (m + 1) hk, hdl m (by omega), Polynomial.coeff_one]
      simp [pow_succ]
  have hrec (k : ℕ) (hk : k < N) :
      ((1 + Polynomial.X) * Polynomial.derivative P).coeff k = P.coeff k := by
    have h1 := Polynomial.derivative_comp (truncExp N) (truncLog N)
    change Polynomial.derivative P = _ at h1; rw [h1, ← mul_assoc]
    simpa only [one_mul] using polyModEq_mul (N := N - 1) (fun m hm ↦ hdl_mul m (by omega))
      (fun m hm ↦ coeff_comp_derivative_truncExp N hu0 m (by omega)) k (by omega)
  have hP0 : P.coeff 0 = 1 := coeff_comp_truncExp_zero N hu0
  intro n; induction n using Nat.twoStepInduction with
  | zero => intro _; simp [hP0]
  | one =>
      intro _; have h := hrec 0 (by omega)
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_derivative, add_zero, hP0] at h
      simpa [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] using h
  | more k _ ih1 =>
      intro _; have h := hrec (k + 1) (by omega)
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_derivative, Polynomial.coeff_derivative] at h
      have hi := ih1 (by omega)
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at hi
      rcases k with _ | k'
      · rw [show P.coeff 1 = 1 by simpa using hi] at h
        have hp2 : P.coeff 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h : P.coeff 2 * 2 = 0)).resolve_right
            (by norm_num)
        simp [hp2, Polynomial.coeff_one, Polynomial.coeff_X]
      · have hk1 : P.coeff (k' + 2) = 0 := by simpa using hi
        rw [show k' + 1 + 1 = k' + 2 from rfl, hk1, zero_mul, add_zero] at h
        have hp2 : P.coeff (k' + 3) = 0 :=
          (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero (k' + 2))
        rw [show k' + 1 + 2 = k' + 3 from rfl, hp2]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma coeff_comp_truncExp_hermite (q N : ℕ) [NeZero q] (x : ℝ) :
    PolyModEq N ((truncExp N).comp (Polynomial.C (x : ℂ) * Polynomial.X -
        Polynomial.C (1 / (2 * (q : ℂ))) * Polynomial.X ^ 2))
      (∑ k ∈ Finset.range (N + 1),
        (((hermiteChebyshev q k x : ℂ) / (k.factorial : ℂ)) • Polynomial.X ^ k)) := by
  let u : Polynomial ℂ :=
    Polynomial.C (x : ℂ) * Polynomial.X - Polynomial.C (1 / (2 * (q : ℂ))) * Polynomial.X ^ 2
  set P := (truncExp N).comp u
  have hu0 : u.coeff 0 = 0 := by simp [u]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hder_u : Polynomial.derivative u =
      Polynomial.C (x : ℂ) - Polynomial.C ((q : ℂ)⁻¹) * Polynomial.X := by
    simp only [u, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X,
      Polynomial.derivative_C_mul_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    congr 2; field_simp [hq0]
  have hP_rec (k : ℕ) (hk : k < N) : ((k + 1 : ℕ) : ℂ) * P.coeff (k + 1) =
      (x : ℂ) * P.coeff k - (q : ℂ)⁻¹ * (if k = 0 then 0 else P.coeff (k - 1)) := by
    have h1 := Polynomial.derivative_comp (truncExp N) u; change Polynomial.derivative P = _ at h1
    have h2 : (Polynomial.derivative P).coeff k =
        (P * (Polynomial.C (x : ℂ) - Polynomial.C ((q : ℂ)⁻¹) * Polynomial.X)).coeff k := by
      rw [h1, mul_comm (Polynomial.derivative u), hder_u]
      exact polyModEq_mul (N := N - 1)
        (fun m hm ↦ coeff_comp_derivative_truncExp N hu0 m (by omega))
        (fun _ _ ↦ rfl) k (by omega)
    rw [Polynomial.coeff_derivative, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
      show P * (Polynomial.C (q : ℂ)⁻¹ * Polynomial.X) =
        Polynomial.C (q : ℂ)⁻¹ * (P * Polynomial.X) by ring, Polynomial.coeff_C_mul] at h2
    cases k with
    | zero => simpa [Polynomial.coeff_mul_X_zero, mul_comm] using h2
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [Polynomial.coeff_mul_X] at h2; push_cast at h2 ⊢; linear_combination h2
  have hH_rec (k : ℕ) : (hermiteChebyshev q (k + 2) x : ℂ) / ((k + 2).factorial : ℂ) =
      ((x : ℂ) * ((hermiteChebyshev q (k + 1) x : ℂ) / ((k + 1).factorial : ℂ)) -
        (q : ℂ)⁻¹ * ((hermiteChebyshev q k x : ℂ) / (k.factorial : ℂ))) / ((k + 2 : ℕ) : ℂ) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hpow1 : (q : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2) * Real.sqrt q =
        (q : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    have hpow2 : (q : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2) =
        (q : ℝ)⁻¹ * (q : ℝ) ^ (-((k : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    have hrel : hermiteChebyshev q (k + 2) x =
        x * hermiteChebyshev q (k + 1) x - ((k + 1 : ℝ) / (q : ℝ)) * hermiteChebyshev q k x := by
      rw [hermiteChebyshev_def, TauCeti.eval_hermiteℝ, Polynomial.hermite_add_two]
      simp only [map_sub, map_mul, Polynomial.aeval_X, nsmul_eq_mul, map_natCast]
      calc (q : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2) * ((Real.sqrt q * x) *
            Polynomial.aeval (Real.sqrt q * x) (Polynomial.hermite (k + 1)) -
            ((k + 1 : ℕ) : ℝ) * Polynomial.aeval (Real.sqrt q * x) (Polynomial.hermite k))
          = x * (((q : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2) * Real.sqrt q) *
              Polynomial.aeval (Real.sqrt q * x) (Polynomial.hermite (k + 1))) -
            (((k + 1 : ℕ) : ℝ) / q) * ((q : ℝ) ^ (-((k + 2 : ℕ) : ℝ) / 2) * q *
              Polynomial.aeval (Real.sqrt q * x) (Polynomial.hermite k)) := by
            field_simp [hq_pos.ne']
        _ = _ := by
            rw [hpow1, hpow2]; simp only [hermiteChebyshev_def, TauCeti.eval_hermiteℝ]
            field_simp [hq_pos.ne']; push_cast; ring
    have hC := congrArg Complex.ofReal hrel
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))), div_mul_eq_mul_div,
      div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 2)))]
    push_cast at hC; rw [hC, Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast
    field_simp [hq0, (by exact_mod_cast Nat.succ_ne_zero k : (k : ℂ) + 1 ≠ 0),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℂ) ≠ 0)]; ring
  have hP0 : P.coeff 0 = 1 := coeff_comp_truncExp_zero N hu0
  have hP_eq : ∀ k ≤ N, P.coeff k = (hermiteChebyshev q k x : ℂ) / (k.factorial : ℂ) := by
    intro k; induction k using Nat.twoStepInduction with
    | zero => intro _; simp [hP0, hermiteChebyshev_def]
    | one =>
      intro _; have h := hP_rec 0 (by omega)
      simp only [zero_add, Nat.cast_one, one_mul, ↓reduceIte, mul_zero, sub_zero, hP0,
        mul_one] at h
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      have hr : hermiteChebyshev q 1 x = x := by
        rw [hermiteChebyshev_def, TauCeti.eval_hermiteℝ, Polynomial.hermite_one,
          Polynomial.aeval_X, Nat.cast_one, neg_div, Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
      simp [h, hr]
    | more k ih0 ih1 =>
      intro _; have h := hP_rec (k + 1) (by omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
      have hdiv : P.coeff (k + 2) =
          ((x : ℂ) * P.coeff (k + 1) - (q : ℂ)⁻¹ * P.coeff k) / ((k + 2 : ℕ) : ℂ) :=
        eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (by rw [mul_comm]; exact h)
      rw [hdiv, ih1 (by omega), ih0 (by omega), hH_rec k]
  intro k hk; simp [hP_eq k hk, Nat.lt_succ_iff.mpr hk, Polynomial.coeff_X_pow]

private def MvModEq {σ : Type*} [Fintype σ] (N : ℕ) (p q : MvPolynomial σ ℂ) : Prop :=
  ∀ s : σ →₀ ℕ, ∑ i : σ, s i ≤ N → p.coeff s = q.coeff s

private def MvMinDeg {σ : Type*} [Fintype σ] (k : ℕ) (p : MvPolynomial σ ℂ) : Prop :=
  ∀ s : σ →₀ ℕ, ∑ i : σ, s i < k → p.coeff s = 0

private lemma mvMinDeg_mul {σ : Type*} [Fintype σ] {k₁ k₂ : ℕ} {p q : MvPolynomial σ ℂ}
    (hp : MvMinDeg k₁ p) (hq : MvMinDeg k₂ q) : MvMinDeg (k₁ + k₂) (p * q) := by
  classical
  intro s hs; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hadd : ∑ i : σ, ab.1 i + ∑ i : σ, ab.2 i = ∑ i : σ, s i := by
    simp_rw [← Finset.sum_add_distrib, ← Finsupp.add_apply, Finset.mem_antidiagonal.mp hab]
  by_cases h1 : ∑ i : σ, ab.1 i < k₁
  · rw [hp ab.1 h1, zero_mul]
  · rw [hq ab.2 (by omega), mul_zero]

private lemma mvMinDeg_pow {σ : Type*} [Fintype σ] {u : MvPolynomial σ ℂ}
    (hu : MvMinDeg 1 u) : ∀ k : ℕ, MvMinDeg k (u ^ k)
  | 0 => fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  | k + 1 => by rw [pow_succ]; exact mvMinDeg_mul (mvMinDeg_pow hu k) hu

private lemma mvModEq_mul {σ : Type*} [Fintype σ] {N : ℕ} {p₁ p₂ q₁ q₂ : MvPolynomial σ ℂ}
    (h₁ : MvModEq N p₁ q₁) (h₂ : MvModEq N p₂ q₂) : MvModEq N (p₁ * p₂) (q₁ * q₂) := by
  classical
  intro s hs; rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hadd : ∑ i : σ, ab.1 i + ∑ i : σ, ab.2 i = ∑ i : σ, s i := by
    simp_rw [← Finset.sum_add_distrib, ← Finsupp.add_apply, Finset.mem_antidiagonal.mp hab]
  rw [h₁ ab.1 (by omega), h₂ ab.2 (by omega)]

private lemma mvModEq_pow {σ : Type*} [Fintype σ] {N : ℕ} {p q : MvPolynomial σ ℂ}
    (h : MvModEq N p q) : ∀ k : ℕ, MvModEq N (p ^ k) (q ^ k)
  | 0 => fun _ _ ↦ rfl
  | k + 1 => by rw [pow_succ, pow_succ]; exact mvModEq_mul (mvModEq_pow h k) h

private lemma mvModEq_finset_prod {σ ι : Type*} [Fintype σ] {N : ℕ} (s : Finset ι)
    (p q : ι → MvPolynomial σ ℂ) (h : ∀ i ∈ s, MvModEq N (p i) (q i)) :
    MvModEq N (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvModEq]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mvModEq_mul (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma mvModEq_aeval_of_polyModEq {σ : Type*} [Fintype σ] {N : ℕ}
    {f g : Polynomial ℂ} (hfg : PolyModEq N f g) {u : MvPolynomial σ ℂ} (hu : MvMinDeg 1 u) :
    MvModEq N (Polynomial.aeval u f) (Polynomial.aeval u g) := fun s hs ↦ by
  rw [Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (le_max_left f.natDegree g.natDegree)) u,
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (le_max_right f.natDegree g.natDegree)) u,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  by_cases hi : i ≤ N
  · rw [hfg i hi]
  · rw [mvMinDeg_pow hu i s (by omega), mul_zero, mul_zero]

private lemma aeval_zero_truncExp {σ : Type*} (N : ℕ) :
    Polynomial.aeval (0 : MvPolynomial σ ℂ) (truncExp N) = 1 := by
  simp only [truncExp, Polynomial.smul_eq_C_mul, map_sum, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
  rw [Finset.sum_eq_single 0] <;> simp (config := { contextual := true }) [zero_pow]

private lemma mvModEq_aeval_truncExp_add {σ : Type*} [Fintype σ] (N : ℕ)
    {u v : MvPolynomial σ ℂ} (hu : MvMinDeg 1 u) (hv : MvMinDeg 1 v) :
    MvModEq N (Polynomial.aeval (u + v) (truncExp N))
      (Polynomial.aeval u (truncExp N) * Polynomial.aeval v (truncExp N)) := by
  have hL : Polynomial.aeval (u + v) (truncExp N) =
      ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
        MvPolynomial.C ((i.factorial : ℂ)⁻¹ * ((n - i).factorial : ℂ)⁻¹) *
          (u ^ i * v ^ (n - i)) := by
    simp only [truncExp, Polynomial.smul_eq_C_mul, map_sum, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hc : (n.factorial : ℂ)⁻¹ * (n.choose i : ℂ) =
        (i.factorial : ℂ)⁻¹ * ((n - i).factorial : ℂ)⁻¹ := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]; exact hch
    rw [← MvPolynomial.C_eq_natCast, mul_comm (u ^ i * v ^ (n - i)), ← mul_assoc,
      ← MvPolynomial.C_mul, hc, MvPolynomial.C_mul]
  have hR : Polynomial.aeval u (truncExp N) * Polynomial.aeval v (truncExp N) =
      ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        MvPolynomial.C ((ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹) *
          (u ^ ij.1 * v ^ ij.2) := by
    simp only [truncExp, Polynomial.smul_eq_C_mul, map_sum, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    exact Finset.sum_congr rfl fun ij _ ↦ by rw [mul_mul_mul_comm, ← MvPolynomial.C_mul]
  intro s hs; rw [hL, hR]; simp only [MvPolynomial.coeff_sum]; rw [Finset.sum_sigma']
  have hbij : ∑ ij ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ N),
        (MvPolynomial.C ((ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹) *
          (u ^ ij.1 * v ^ ij.2)).coeff s =
      ∑ p ∈ (Finset.range (N + 1)).sigma (fun n ↦ Finset.range (n + 1)),
        (MvPolynomial.C ((p.2.factorial : ℂ)⁻¹ * ((p.1 - p.2).factorial : ℂ)⁻¹) *
          (u ^ p.2 * v ^ (p.1 - p.2))).coeff s :=
    Finset.sum_bij (fun ij _ ↦ ⟨ij.1 + ij.2, ij.1⟩)
      (fun _ hij ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
        simp only [Finset.mem_sigma, Finset.mem_range]; omega)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.snd h) (by
        have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h; dsimp at h1 h2; omega))
      (fun ⟨n, j⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨(j, n - j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩,
          Sigma.ext (Nat.add_sub_of_le (by omega)) (by simp)⟩)
      (fun _ _ ↦ by simp)
  rw [← hbij]; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
  have hgt : N < ij.1 + ij.2 := by
    by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hij, by omega⟩)
  rw [MvPolynomial.coeff_C_mul,
    mvMinDeg_mul (mvMinDeg_pow hu ij.1) (mvMinDeg_pow hv ij.2) s (by omega), mul_zero]

private lemma mvModEq_aeval_truncExp_nsmul {σ : Type*} [Fintype σ] (N : ℕ)
    {u : MvPolynomial σ ℂ} (hu : MvMinDeg 1 u) :
    ∀ k : ℕ, MvModEq N ((Polynomial.aeval u (truncExp N)) ^ k)
      (Polynomial.aeval ((k : ℂ) • u) (truncExp N))
  | 0 => by simp [aeval_zero_truncExp, MvModEq]
  | k + 1 => by
      have hu_k : MvMinDeg 1 ((k : ℂ) • u) := fun s hs ↦ by
        rw [MvPolynomial.coeff_smul, hu s hs, smul_zero]
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      exact fun s hs ↦ ((mvModEq_mul (mvModEq_aeval_truncExp_nsmul N hu k)
        (fun _ _ ↦ rfl)) s hs).trans ((mvModEq_aeval_truncExp_add N hu_k hu) s hs).symm

private lemma mvModEq_aeval_truncExp_sum {σ ι : Type*} [Fintype σ] (N : ℕ)
    (s : Finset ι) (u : ι → MvPolynomial σ ℂ) (hu : ∀ i ∈ s, MvMinDeg 1 (u i)) :
    MvModEq N (∏ i ∈ s, Polynomial.aeval (u i) (truncExp N))
      (Polynomial.aeval (∑ i ∈ s, u i) (truncExp N)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aeval_zero_truncExp, MvModEq]
  | @insert a s ha ih =>
      have hu_sum : MvMinDeg 1 (∑ i ∈ s, u i) := fun t ht ↦ by
        rw [MvPolynomial.coeff_sum]
        exact Finset.sum_eq_zero fun i hi ↦ hu i (Finset.mem_insert_of_mem hi) t ht
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact fun t ht ↦ ((mvModEq_mul (fun _ _ ↦ rfl)
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))) t ht).trans
        ((mvModEq_aeval_truncExp_add N (hu a (Finset.mem_insert_self a s)) hu_sum) t ht).symm

private lemma coeff_prod_linearForm_eq {q : ℕ} [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (a : ZMod q → ℕ) :
    (∏ j : ZMod q,
      (∑ k : {k : ZMod q // k ≠ 0},
        (MvPolynomial.X k : MvPolynomial {k : ZMod q // k ≠ 0} ℂ) *
          MvPolynomial.C (rootOfUnityPow q (k.1 * j))) ^ (a j)).coeff
      (Finsupp.equivFunOnFinite.symm l) =
    if ∑ j : ZMod q, a j = ∑ k : {k : ZMod q // k ≠ 0}, l k then mvKrawtchouk q l a else 0 := by
  let σ := {k : ZMod q // k ≠ 0}
  let N := ∑ k : σ, l k
  let s₀ := Finsupp.equivFunOnFinite.symm l
  let L : ZMod q → MvPolynomial σ ℂ := fun j ↦
    ∑ k : σ, MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))
  let Q : MvPolynomial σ ℂ := ∑ l' ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm l') (mvKrawtchouk q l' a)
  have heq : (∏ j : ZMod q, L j ^ (a j)) = Q := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [Q, L, MvPolynomial.eval_prod, MvPolynomial.eval_pow, MvPolynomial.eval_sum,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_monomial]
    calc _ = ∑ l' ∈ Finset.piAntidiag Finset.univ (∑ j, a j),
          mvKrawtchouk q l' a * ∏ k : σ, w k ^ (l' k) := prod_linear_eq_sum_mvKrawtchouk a w
      _ = _ := Finset.sum_congr rfl fun l' _ ↦ by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          rfl
  rw [show (∏ j : ZMod q, L j ^ (a j)) = Q from heq, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases ha : ∑ j : ZMod q, a j = N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), Finset.sum_eq_single l]
    · simp
    · intro l' _ hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Finsupp.equivFunOnFinite.symm.injective h) hne)]
    · exact fun hnot ↦ absurd ((mem_piAntidiag_univ_iff l _).mpr ha.symm) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    exact Finset.sum_eq_zero fun l' hl' ↦ by
      have hl'_sum := (mem_piAntidiag_univ_iff l' (∑ j : ZMod q, a j)).mp hl'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by
        simpa [s₀, N, hl'_sum] using congrArg (fun f : σ →₀ ℕ ↦ ∑ k : σ, f k) h) ha)]

private lemma mvKrawtchouk_scale_eq_aeval_truncExp {q : ℕ} [NeZero q] (m : ZMod q → ℕ)
    (l : {k : ZMod q // k ≠ 0} → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    let σ := {k : ZMod q // k ≠ 0}
    let N := ∑ k : σ, l k
    let L : ZMod q → MvPolynomial σ ℂ := fun j ↦
      ∑ k : σ, MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))
    let c : ℂ := ((Real.sqrt d : ℝ)⁻¹ : ℂ)
    mvKrawtchouk q l m * ((d : ℂ) ^ (-(N : ℂ) / 2)) =
      (Polynomial.aeval (∑ j : ZMod q,
        (m j : ℂ) • Polynomial.aeval (MvPolynomial.C c * L j) (truncLog N)) (truncExp N)).coeff
        (Finsupp.equivFunOnFinite.symm l) := by
  intro σ N L c
  let s₀ := Finsupp.equivFunOnFinite.symm l
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hc_pow : c ^ N = (d : ℂ) ^ (-(N : ℂ) / 2) := by
    have hr : ((Real.sqrt d : ℝ)⁻¹) ^ N = (d : ℝ) ^ (-(N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hd_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hd_pos.le]; congr 1; ring
    have hc := congrArg Complex.ofReal hr
    push_cast at hc; rw [hc, Complex.ofReal_cpow hd_pos.le]; push_cast; rfl
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    MvPolynomial.aeval (fun k : σ ↦ MvPolynomial.C c * MvPolynomial.X k)
  have hφ_mon (t : σ →₀ ℕ) (r : ℂ) :
      φ (MvPolynomial.monomial t r) = MvPolynomial.monomial t (r * c ^ (∑ k : σ, t k)) := by
    have hprod : Finsupp.prod t (fun k e ↦ (MvPolynomial.X k : MvPolynomial σ ℂ) ^ e) =
        ∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℂ) ^ (t k) :=
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hprod, map_prod]
    simp_rw [map_pow, φ, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, ← map_pow,
      ← map_prod, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← MvPolynomial.C_mul, ← hprod,
      ← MvPolynomial.monomial_eq]
  have hφ_coeff : (φ (krawtchoukGenFun q m)).coeff s₀ = mvKrawtchouk q l m * c ^ N := by
    conv_lhs => rw [(krawtchoukGenFun q m).as_sum, map_sum, MvPolynomial.coeff_sum]
    simp_rw [hφ_mon, MvPolynomial.coeff_monomial]; rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mvKrawtchouk_def]; rfl
    · intro t _ ht; simp [ht]
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot, s₀]
  have hφ_gen : φ (krawtchoukGenFun q m) =
      ∏ j : ZMod q, (1 + MvPolynomial.C c * L j) ^ (m j) := by
    rw [krawtchoukGenFun_def, map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_add, map_one, map_sum]
    simp only [φ, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, L, Finset.mul_sum]
    exact congrArg (· ^ _) (congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ by ring))
  have hL_deg (j : ZMod q) : MvMinDeg 1 (L j) := fun s hs ↦ by
    have hs0 : s = 0 := Finsupp.ext fun k ↦ Nat.eq_zero_of_le_zero (by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ k); omega)
    subst hs0; simp only [L, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [mul_comm, MvPolynomial.coeff_C_mul]; simp
  have hcL (j : ZMod q) : MvMinDeg 1 (MvPolynomial.C c * L j) := fun s hs ↦ by
    rw [MvPolynomial.coeff_C_mul, hL_deg j s hs, mul_zero]
  let u := fun j ↦ Polynomial.aeval (MvPolynomial.C c * L j) (truncLog N)
  have hu_deg (j : ZMod q) : MvMinDeg 1 (u j) := fun s hs ↦ by
    have hs0 : s = 0 := Finsupp.ext fun k ↦ Nat.eq_zero_of_le_zero (by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ k); omega)
    subst hs0; simp only [u, truncLog, map_sum, map_smul, Polynomial.aeval_X_pow,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun n hn ↦ by
      rw [mvMinDeg_pow (hcL j) n 0 (by
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero]
        exact (Finset.mem_Icc.mp hn).1), mul_zero]
  have hstep1 : MvModEq N (∏ j : ZMod q, Polynomial.aeval (u j) (truncExp N) ^ (m j))
      (∏ j : ZMod q, (1 + MvPolynomial.C c * L j) ^ (m j)) :=
    mvModEq_finset_prod Finset.univ _ _ fun j _ ↦ mvModEq_pow (by
      simpa [u, Polynomial.aeval_comp] using
        mvModEq_aeval_of_polyModEq (coeff_comp_truncExp_truncLog N) (hcL j)) _
  have hstep2 : MvModEq N (∏ j : ZMod q, Polynomial.aeval (u j) (truncExp N) ^ (m j))
      (Polynomial.aeval (∑ j : ZMod q, (m j : ℂ) • u j) (truncExp N)) := fun s hs ↦
    (mvModEq_finset_prod Finset.univ _ _ (fun j _ ↦ mvModEq_aeval_truncExp_nsmul N (hu_deg j) _)
      s hs).trans (mvModEq_aeval_truncExp_sum N Finset.univ (fun j ↦ (m j : ℂ) • u j)
      (fun j _ t ht ↦ by rw [MvPolynomial.coeff_smul, hu_deg j t ht, smul_zero]) s hs)
  rw [← hc_pow, ← hφ_coeff, hφ_gen]; exact (hstep1 s₀ le_rfl).symm.trans (hstep2 s₀ le_rfl)

/-- **Scaled Krawtchouk limit theorem (`\label{logcalc:05a}`,
`GaussianCircle21SPARevision.tex:1425-1460`, equation at lines 1429–1435)**: for $q \ge 1$ and
$m^{(d)} \in \mathcal{P}_{d,q}$ with $(m^{(d)}_j - d/q)/\sqrt{d} \to \mathfrak{m}_j$,
$Q_l(m^{(d)}; (\theta_j)) d^{-|l|/2} \to Q_l(\mathfrak{m}, (\theta_j); \infty)$. -/
theorem tendsto_mvKrawtchouk_scaleLimit (q : ℕ) [NeZero q]
    (mSeq : ℕ → ZMod q → ℕ) (m : ZMod q → ℝ)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j)))
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    Tendsto (fun d : ℕ ↦
        mvKrawtchouk q l (mSeq d) *
          ((d : ℂ) ^ (-((∑ k : {k : ZMod q // k ≠ 0}, l k : ℕ) : ℂ) / 2)))
      atTop (𝓝 (mvHermiteLimit q l m)) := by
  let σ := {k : ZMod q // k ≠ 0}
  let N := ∑ k : σ, l k
  let s₀ := Finsupp.equivFunOnFinite.symm l
  let L : ZMod q → MvPolynomial σ ℂ := fun j ↦
    ∑ k : σ, MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))
  have hL_deg (j : ZMod q) : MvMinDeg 1 (L j) := fun s hs ↦ by
    have hs0 : s = 0 := Finsupp.ext fun k ↦ Nat.eq_zero_of_le_zero (by
      have hk := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ k); omega)
    subst hs0; simp only [L, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [mul_comm, MvPolynomial.coeff_C_mul]; simp
  have hL_sum : ∑ j : ZMod q, L j = 0 := by
    simp only [L]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum, sum_rootOfUnityPow_mul_eq_ite,
      ite_eq_right_iff.mpr (fun h ↦ absurd h k.2), map_zero, mul_zero]
  let c : ℕ → ℂ := fun d ↦ ((Real.sqrt d : ℝ)⁻¹ : ℂ)
  let E : ℕ → MvPolynomial σ ℂ := fun d ↦
    ∑ j : ZMod q, (mSeq d j : ℂ) • Polynomial.aeval (MvPolynomial.C (c d) * L j) (truncLog N)
  let E_inf := ∑ j : ZMod q,
    (MvPolynomial.C (m j : ℂ) * L j - MvPolynomial.C (1 / (2 * (q : ℂ))) * L j ^ 2)
  have hratio (j : ZMod q) :
      Tendsto (fun d : ℕ ↦ ((mSeq d j : ℝ) / d : ℂ)) atTop (𝓝 (1 / (q : ℂ))) := by
    have h := ((hmLim j).mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).const_add (1 / (q : ℝ))
    rw [mul_zero, add_zero] at h
    have hR : Tendsto (fun d : ℕ ↦ (mSeq d j : ℝ) / d) atTop (𝓝 (1 / (q : ℝ))) :=
      h.congr' (by
        filter_upwards [eventually_ge_atTop 1] with d hd
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        simp only [div_eq_mul_inv, Function.comp_apply]
        rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
        field_simp [hd0, hq0]; ring)
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
      using (Complex.continuous_ofReal.tendsto (1 / (q : ℝ))).comp hR
  have hE_coeff (s : σ →₀ ℕ) (hs : ∑ k : σ, s k ≤ N) :
      Tendsto (fun d ↦ (E d).coeff s) atTop (𝓝 (E_inf.coeff s)) := by
    have hE_eq (d : ℕ) : E d = ∑ t ∈ Finset.Icc 1 N, ((-1 : ℂ) ^ (t + 1) / (t : ℂ)) •
        ∑ j : ZMod q, ((mSeq d j : ℂ) * c d ^ t) • L j ^ t := by
      dsimp only [E, truncLog]
      simp_rw [map_sum, map_smul, Polynomial.aeval_X_pow, mul_pow, ← MvPolynomial.C_pow,
        Finset.smul_sum, smul_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [← mul_assoc, ← MvPolynomial.C_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
    have hE_t1 : Tendsto (fun d ↦ (∑ j : ZMod q, ((mSeq d j : ℂ) * c d ^ 1) • L j ^ 1).coeff s)
        atTop (𝓝 ((∑ j : ZMod q, MvPolynomial.C (m j : ℂ) * L j).coeff s)) := by
      have hsum_eq (d : ℕ) : (∑ j : ZMod q, ((mSeq d j : ℂ) * c d ^ 1) • L j ^ 1) =
          ∑ j : ZMod q, MvPolynomial.C ((((mSeq d j : ℝ) - (d : ℝ) / q) /
            Real.sqrt d : ℝ) : ℂ) * L j := by
        have hzero : ∑ j : ZMod q, MvPolynomial.C ((d : ℂ) / ((q : ℂ) * (Real.sqrt d : ℂ))) *
            L j = 0 := by rw [← Finset.mul_sum, hL_sum, mul_zero]
        rw [← sub_zero (∑ j : ZMod q, ((mSeq d j : ℂ) * c d ^ 1) • L j ^ 1), ← hzero,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [pow_one, Algebra.smul_def, MvPolynomial.algebraMap_eq, c, ← sub_mul,
            ← MvPolynomial.C_sub]; congr 2; push_cast; ring
      simp_rw [hsum_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      exact tendsto_finsetSum _ fun j _ ↦
        ((Complex.continuous_ofReal.tendsto _).comp (hmLim j)).mul tendsto_const_nhds
    have hterm (t : ℕ) (ht : t ∈ Finset.Icc 1 N) : Tendsto (fun d ↦
        (((-1 : ℂ) ^ (t + 1) / (t : ℂ)) •
          ∑ j : ZMod q, ((mSeq d j : ℂ) * c d ^ t) • L j ^ t).coeff s)
        atTop (𝓝 (if t = 1 then (∑ j : ZMod q, MvPolynomial.C (m j : ℂ) * L j).coeff s
          else if t = 2 then -(1 / (2 : ℂ)) *
            (∑ j : ZMod q, MvPolynomial.C (1 / (q : ℂ)) * L j ^ 2).coeff s else 0)) := by
      simp_rw [MvPolynomial.coeff_smul, smul_eq_mul]
      rcases lt_trichotomy t 2 with ht1 | rfl | ht3
      · obtain rfl : t = 1 := by have := (Finset.mem_Icc.mp ht).1; omega
        simpa using hE_t1
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
          show ((-1 : ℂ) ^ ((2 : ℕ) + 1) / ((2 : ℕ) : ℂ)) = -(1 / (2 : ℂ)) by norm_num,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, smul_eq_mul]
        refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ ?_))
        have hfac : Tendsto (fun d ↦ (mSeq d j : ℂ) * c d ^ 2) atTop (𝓝 (1 / (q : ℂ))) :=
          (hratio j).congr' (by
            filter_upwards [eventually_ge_atTop 1] with d _
            have hsqrt : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
              exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
            simp only [c, inv_pow, hsqrt, div_eq_mul_inv, Complex.ofReal_natCast])
        exact hfac.mul tendsto_const_nhds
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        have hlim0 : Tendsto (fun d ↦ ∑ j : ZMod q,
            ((mSeq d j : ℂ) * c d ^ t) * (L j ^ t).coeff s) atTop (𝓝 0) := by
          rw [show (0 : ℂ) = ∑ _j : ZMod q, 0 by simp]
          refine tendsto_finsetSum _ fun j _ ↦ ?_
          have hinv : Tendsto (fun d : ℕ ↦ ((Real.sqrt d) ^ (t - 2) : ℂ)⁻¹) atTop (𝓝 0) :=
            ((Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.comp
              ((tendsto_pow_atTop (by omega : t - 2 ≠ 0)).comp
                (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))).congr fun _ ↦ by
                  simp
          have hfac : Tendsto (fun d ↦ (mSeq d j : ℂ) * c d ^ t) atTop (𝓝 0) := by
            simpa only [mul_zero] using ((hratio j).mul hinv).congr' (by
              filter_upwards [eventually_ge_atTop 1] with d _
              have hsqrt : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
                exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
              have hpow : (Real.sqrt d : ℂ) ^ t = (d : ℂ) * (Real.sqrt d : ℂ) ^ (t - 2) := by
                rw [← hsqrt, ← pow_add, show 2 + (t - 2) = t by omega]
              simp only [c, inv_pow, hpow, mul_inv, div_eq_mul_inv, Complex.ofReal_natCast]; ring)
          simpa using hfac.mul tendsto_const_nhds
        simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] using
          (tendsto_const_nhds (x := (-1 : ℂ) ^ (t + 1) / (t : ℂ))).mul hlim0
    have htot := tendsto_finsetSum (Finset.Icc 1 N) hterm
    have hsum_inf : (∑ t ∈ Finset.Icc 1 N,
        if t = 1 then (∑ j : ZMod q, MvPolynomial.C (m j : ℂ) * L j).coeff s
        else if t = 2 then -(1 / (2 : ℂ)) *
          (∑ j : ZMod q, MvPolynomial.C (1 / (q : ℂ)) * L j ^ 2).coeff s else 0) =
        E_inf.coeff s := by
      have hv2_eq : -(1 / (2 : ℂ)) *
            (∑ j : ZMod q, MvPolynomial.C (1 / (q : ℂ)) * L j ^ 2).coeff s =
          -(∑ j : ZMod q, MvPolynomial.C (1 / (2 * (q : ℂ))) * L j ^ 2).coeff s := by
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, Finset.mul_sum,
          ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [E_inf]
      rw [Finset.sum_sub_distrib, MvPolynomial.coeff_sub]
      rcases N with _ | _ | n
      · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        have h1 : (∑ j : ZMod q, (m j : ℂ) * (L j).coeff s) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hL_deg j s (by omega), mul_zero]
        have h2 : (∑ j : ZMod q, (1 / (2 * (q : ℂ))) * (L j ^ 2).coeff s) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [mvMinDeg_pow (hL_deg j) 2 s (by omega), mul_zero]
        rw [h1, h2, sub_zero]
      · simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        have h2 : (∑ j : ZMod q, (1 / (2 * (q : ℂ))) * (L j ^ 2).coeff s) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [mvMinDeg_pow (hL_deg j) 2 s (by omega), mul_zero]
        rw [h2, sub_zero]
      · have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (n + 2) := fun t ht ↦ by
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_subset hsub (fun t _ hnot ↦ by
          simp [show t ≠ 1 by intro h; exact hnot (by simp [h]),
            show t ≠ 2 by intro h; exact hnot (by simp [h])]), Finset.sum_pair (by decide)]
        simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
        rw [hv2_eq, sub_eq_add_neg]
    rw [hsum_inf] at htot; simpa only [hE_eq, ← MvPolynomial.coeff_sum] using htot
  have hpow_lim : ∀ k : ℕ, ∀ s : σ →₀ ℕ, ∑ i : σ, s i ≤ N →
      Tendsto (fun d ↦ ((E d) ^ k).coeff s) atTop (𝓝 ((E_inf ^ k).coeff s)) := by
    intro k; induction k with
    | zero => intro s _; simp
    | succ k ih =>
      classical
      intro s hs; simp_rw [pow_succ, MvPolynomial.coeff_mul]
      refine tendsto_finsetSum _ fun ab hab ↦ ?_
      have hadd : ∑ i : σ, ab.1 i + ∑ i : σ, ab.2 i = ∑ i : σ, s i := by
        simp_rw [← Finset.sum_add_distrib, ← Finsupp.add_apply, Finset.mem_antidiagonal.mp hab]
      exact (ih ab.1 (by omega)).mul (hE_coeff ab.2 (by omega))
  have hlim_exp : Tendsto (fun d ↦ (Polynomial.aeval (E d) (truncExp N)).coeff s₀) atTop
      (𝓝 ((Polynomial.aeval E_inf (truncExp N)).coeff s₀)) := by
    simp_rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, MvPolynomial.coeff_sum,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
    exact tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
      (hpow_lim k s₀ (by
        change ∑ k : σ, (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm l)) k ≤ N
        rw [Finsupp.equivFunOnFinite.apply_symm_apply]))
  have hlim_final : (Polynomial.aeval E_inf (truncExp N)).coeff s₀ = mvHermiteLimit q l m := by
    let v : ZMod q → MvPolynomial σ ℂ := fun j ↦
      MvPolynomial.C (m j : ℂ) * L j - MvPolynomial.C (1 / (2 * (q : ℂ))) * L j ^ 2
    have hv_deg (j : ZMod q) : MvMinDeg 1 (v j) := fun s hs ↦ by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        hL_deg j s hs, mvMinDeg_pow (hL_deg j) 2 s (by omega), mul_zero, mul_zero, sub_zero]
    have hsplit :=
      (mvModEq_aeval_truncExp_sum N Finset.univ v (fun j _ ↦ hv_deg j) s₀ le_rfl).symm
    let Hpoly : ZMod q → Polynomial ℂ := fun j ↦ ∑ k ∈ Finset.range (N + 1),
      (((hermiteChebyshev q k (m j) : ℂ) / (k.factorial : ℂ)) • Polynomial.X ^ k)
    have hpoly : MvModEq N (∏ j : ZMod q, Polynomial.aeval (v j) (truncExp N))
        (∏ j : ZMod q, Polynomial.aeval (L j) (Hpoly j)) :=
      mvModEq_finset_prod Finset.univ _ _ fun j _ ↦ by
        simpa [v, Hpoly, Polynomial.aeval_comp, pow_two] using
          mvModEq_aeval_of_polyModEq (coeff_comp_truncExp_hermite q N (m j)) (hL_deg j)
    have hprod_expand : (∏ j : ZMod q, Polynomial.aeval (L j) (Hpoly j)) =
        ∑ a : ZMod q → Fin (N + 1),
          MvPolynomial.C (∏ j : ZMod q,
            (hermiteChebyshev q (a j : ℕ) (m j) : ℂ) / (((a j : ℕ).factorial : ℂ))) *
            ∏ j : ZMod q, L j ^ (a j : ℕ) := by
      have hterm_eq (j : ZMod q) : Polynomial.aeval (L j) (Hpoly j) =
          ∑ k : Fin (N + 1), MvPolynomial.C
            ((hermiteChebyshev q (k : ℕ) (m j) : ℂ) / ((k : ℕ).factorial : ℂ)) *
            L j ^ (k : ℕ) := by
        simp only [Hpoly, Polynomial.smul_eq_C_mul, map_sum, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
        exact (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
      simp_rw [hterm_eq, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.prod_mul_distrib, ← map_prod]
    rw [show E_inf = ∑ j : ZMod q, v j from rfl, hsplit.trans (hpoly s₀ le_rfl), hprod_expand,
      MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, show ∀ a : ZMod q → Fin (N + 1),
      (∏ j : ZMod q, L j ^ (a j : ℕ)).coeff s₀ =
        if ∑ j : ZMod q, (a j : ℕ) = N then mvKrawtchouk q l (fun j ↦ a j) else 0 from
      fun a ↦ coeff_prod_linearForm_eq l (fun j ↦ a j)]
    rw [mvHermiteLimit_eq_dual]
    refine Finset.sum_bij_ne_zero (fun a _ _ j ↦ (a j : ℕ))
      (fun a _ hnz ↦ (mem_piAntidiag_univ_iff _ _).mpr (by
        by_contra hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero] at hnz
        exact hnz rfl))
      (fun _ _ _ _ _ _ h ↦ funext fun j ↦ Fin.ext (congrFun h j))
      (fun a ha hnz ↦ ⟨fun j ↦ ⟨a j, Nat.lt_succ_of_le (by
          have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (a i)) (Finset.mem_univ j)
          have ha_sum := (mem_piAntidiag_univ_iff a N).mp ha; omega)⟩,
        Finset.mem_univ _, by simpa [(mem_piAntidiag_univ_iff a N).mp ha] using hnz, rfl⟩)
      (fun a _ hnz ↦ by
        have hsum : ∑ j : ZMod q, (a j : ℕ) = N := by
          by_contra hne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero] at hnz
          exact hnz rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)])
  rw [hlim_final] at hlim_exp
  exact hlim_exp.congr' (by
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact (mvKrawtchouk_scale_eq_aeval_truncExp (mSeq d) l hd).symm)

end

end Papers.arxiv_2602_19469
