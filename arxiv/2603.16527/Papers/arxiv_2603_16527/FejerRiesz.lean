module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fejér–Riesz Factorization on the Unit Circle

This module proves the complementary-polynomial Fejér–Riesz theorem used in Generalized Quantum
Signal Processing (Theorem `the:gqsp`, `main.tex` lines 389–394):

* `fejer_riesz_unit_circle`: for any complex polynomial `P` of degree at most `d` bounded in
  modulus by `1` on the unit circle, there exists a complex polynomial `Q` of degree at most `d`
  such that `‖P(e^{iθ})‖^2 + ‖Q(e^{iθ})‖^2 = 1` for all `θ : ℝ`.

The proof is completely unconditional under standard Lean axioms, combining the fundamental
theorem of algebra (`Complex.isAlgClosed`), the conjugate-reciprocal involution on roots, and an
elementary sign-change limit argument showing that unit-circle roots of `z^d - P(z) P#(z)` have
even multiplicity.
-/

namespace Papers.arxiv_2603_16527

public section

open Polynomial

/-- Conjugate-reciprocal polynomial `P#(z) = ∑_{k=0}^d conj(p_{d-k}) z^k` of degree bound `d`. -/
noncomputable def recipConj (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (star (P.coeff (d - k))) * X ^ k

/-- Constant term of `recipConj d P` is `star (P.coeff d)`. -/
theorem recipConj_coeff_zero (d : ℕ) (P : ℂ[X]) :
    (recipConj d P).coeff 0 = star (P.coeff d) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, recipConj]
  change (Polynomial.evalRingHom 0) (∑ k ∈ Finset.range (d + 1),
    C (star (P.coeff (d - k))) * X ^ k) = _
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro hm; exact (hm (Finset.mem_range.mpr (by omega))).elim

/-- `recipConj d P` has degree at most `d`. -/
theorem natDegree_recipConj_le (d : ℕ) (P : ℂ[X]) : (recipConj d P).natDegree ≤ d := by
  unfold recipConj
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun k hk => ?_⟩
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le k).trans hkd)

/-- Evaluation of `recipConj d P` at any nonzero `z : ℂ`:
`(recipConj d P).eval z = z^d * star (P.eval (star z⁻¹))` whenever `P.natDegree ≤ d`. -/
theorem eval_recipConj {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (recipConj d P).eval z = z ^ d * star (P.eval (star z⁻¹)) := by
  unfold recipConj
  change (Polynomial.evalRingHom z) (∑ k ∈ Finset.range (d + 1),
    C (star (P.coeff (d - k))) * X ^ k) = _
  rw [map_sum]
  change (∑ k ∈ Finset.range (d + 1),
    (C (star (P.coeff (d - k))) * X ^ k).eval z) = _
  have hP_eval : P.eval (star z⁻¹) = ∑ j ∈ Finset.range (d + 1), P.coeff j * (star z⁻¹) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  rw [hP_eval, star_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => z ^ d * star (P.coeff j * (star z⁻¹) ^ j)) (d + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hidx : d + 1 - 1 - k = d - k := by omega
  rw [hidx, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    star_mul', star_pow, star_star, inv_pow]
  have hpow : z ^ d * (z ^ (d - k))⁻¹ = z ^ k := by
    have hd_eq : d = (d - k) + k := by omega
    have hzd : z ^ d = z ^ (d - k) * z ^ k := by conv_lhs => rw [hd_eq]; rw [pow_add]
    have hnz : z ^ (d - k) ≠ 0 := pow_ne_zero _ hz
    rw [hzd]; field_simp [hnz]
  calc
    star (P.coeff (d - k)) * z ^ k
      = star (P.coeff (d - k)) * (z ^ d * (z ^ (d - k))⁻¹) := by rw [hpow]
    _ = z ^ d * (star (P.coeff (d - k)) * (z ^ (d - k))⁻¹) := by ring

/-- On the unit circle `z = exp(I * θ)`, `star z⁻¹ = z`. -/
private theorem star_inv_cexp (θ : ℝ) :
    star (Complex.exp (Complex.I * θ))⁻¹ = Complex.exp (Complex.I * θ) := by
  rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- On the unit circle `z = exp(I * θ)`, `(recipConj d P).eval z = z^d * star (P.eval z)`. -/
theorem eval_recipConj_cexp {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) (θ : ℝ) :
    (recipConj d P).eval (Complex.exp (Complex.I * θ)) =
      Complex.exp (Complex.I * θ) ^ d * star (P.eval (Complex.exp (Complex.I * θ))) := by
  rw [eval_recipConj hP (Complex.exp_ne_zero _), star_inv_cexp]

/-- Two complex polynomials agreeing on all nonzero `z` are equal. -/
private theorem poly_ext_of_eval_ne_zero {f g : ℂ[X]} (h : ∀ z : ℂ, z ≠ 0 → f.eval z = g.eval z) :
    f = g := by
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst hz
    have hcont : Continuous (fun w : ℂ => f.eval w - g.eval w) :=
      f.continuous.sub g.continuous
    have h0 : ∀ n : ℕ, (fun w : ℂ => f.eval w - g.eval w) ((1 : ℂ) / (n + 1 : ℕ)) = 0 := by
      intro n
      have hne : ((1 : ℂ) / (n + 1 : ℕ)) ≠ 0 := by
        simp [Nat.cast_add_one_ne_zero]
      dsimp only
      rw [h _ hne, sub_self]
    have htend : Filter.Tendsto (fun n : ℕ => ((1 : ℂ) / (n + 1 : ℕ))) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    have hlim1 : Filter.Tendsto (fun n : ℕ => (f.eval ((1 : ℂ) / (n + 1 : ℕ)) -
        g.eval ((1 : ℂ) / (n + 1 : ℕ)))) Filter.atTop (nhds (f.eval 0 - g.eval 0)) :=
      (hcont.tendsto 0).comp htend
    have hlim2 : Filter.Tendsto (fun n : ℕ => (f.eval ((1 : ℂ) / (n + 1 : ℕ)) -
        g.eval ((1 : ℂ) / (n + 1 : ℕ)))) Filter.atTop (nhds 0) := by
      simp_rw [h0]; exact tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)
  · exact h z hz

/-- `recipConj` is multiplicative when degree bounds match. -/
private theorem recipConj_mul {d₁ d₂ : ℕ} {f g : ℂ[X]} (hf : f.natDegree ≤ d₁)
    (hg : g.natDegree ≤ d₂) :
    recipConj (d₁ + d₂) (f * g) = recipConj d₁ f * recipConj d₂ g := by
  apply poly_ext_of_eval_ne_zero
  intro z hz
  have hfg : (f * g).natDegree ≤ d₁ + d₂ :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hf hg)
  rw [eval_recipConj hfg hz, Polynomial.eval_mul, Polynomial.eval_mul, eval_recipConj hf hz,
    eval_recipConj hg hz, star_mul', pow_add]
  ring

/-- `recipConj` of a constant polynomial. -/
private theorem recipConj_C (c : ℂ) : recipConj 0 (C c) = C (star c) := by
  simp [recipConj]

/-- `recipConj` of a linear factor `X - C r` (`r ≠ 0`). -/
private theorem recipConj_X_sub_C {r : ℂ} (hr : r ≠ 0) :
    recipConj 1 (X - C r) = C (-star r) * (X - C (star r)⁻¹) := by
  apply poly_ext_of_eval_ne_zero
  intro z hz
  have hd : (X - C r : ℂ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [Polynomial.natDegree_X, Polynomial.natDegree_C]
  rw [eval_recipConj hd hz]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    pow_one, star_sub, star_star]
  have hsr : star r ≠ 0 := star_ne_zero.mpr hr
  field_simp [hz, hsr]
  ring

/-- `recipConj` of `X^a` at degree `a` is `1`. -/
private theorem recipConj_X_pow (a : ℕ) : recipConj a (X ^ a) = 1 := by
  apply poly_ext_of_eval_ne_zero
  intro z hz
  rw [eval_recipConj (Polynomial.natDegree_X_pow_le a) hz]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, star_pow, star_star,
    inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero a hz)

/-- `recipConj (d + m) f = X^m * recipConj d f` whenever `f.natDegree ≤ d`. -/
private theorem recipConj_add {d m : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ d) :
    recipConj (d + m) f = X ^ m * recipConj d f := by
  apply poly_ext_of_eval_ne_zero
  intro z hz
  rw [eval_recipConj (hf.trans (Nat.le_add_right d m)) hz, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, eval_recipConj hf hz, pow_add]
  ring

/-- Degree bound for a product of linear factors `∏_{r ∈ M} (X - C r)`. -/
private theorem natDegree_prod_X_sub_C_le (M : Multiset ℂ) :
    (M.map fun r => X - C r).prod.natDegree ≤ M.card := by
  induction M using Multiset.induction with
  | empty => simp
  | cons w M' ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h1 : (X - C w : ℂ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h2 := Polynomial.natDegree_mul_le (p := X - C w)
      (q := (M'.map fun r => X - C r).prod)
    omega

/-- `recipConj` of a product of linear factors `∏_{r ∈ M} (X - C r)` with nonzero roots `M`. -/
private theorem recipConj_multiset_prod (M : Multiset ℂ) (hM : ∀ r ∈ M, r ≠ 0) :
    recipConj M.card (M.map fun r => X - C r).prod =
      C (M.map fun r => -star r).prod * (M.map fun r => X - C (star r)⁻¹).prod := by
  induction M using Multiset.induction with
  | empty =>
    simp only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero, map_one, mul_one]
    simpa using recipConj_C 1
  | cons r M ih =>
    have hr : r ≠ 0 := hM r (Multiset.mem_cons_self r M)
    have hM' : ∀ w ∈ M, w ≠ 0 := fun w hw => hM w (Multiset.mem_cons_of_mem hw)
    have hdeg1 : (X - C r : ℂ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdegM : (M.map fun w => X - C w).prod.natDegree ≤ M.card := natDegree_prod_X_sub_C_le M
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [show M.card + 1 = 1 + M.card by omega, recipConj_mul hdeg1 hdegM,
      recipConj_X_sub_C hr, ih hM', map_mul]
    ring

/-- The polynomial `R = X^d - P * recipConj d P` is self-reciprocal of degree `2 * d`:
`recipConj (2 * d) R = R`. -/
private theorem recipConj_self_R {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) :
    let R := X ^ d - P * recipConj d P
    recipConj (2 * d) R = R := by
  intro R
  have hRdeg : R.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_X_pow_le d).trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add hP (natDegree_recipConj_le d P)).trans (by omega))
  apply poly_ext_of_eval_ne_zero
  intro z hz
  rw [eval_recipConj hRdeg hz]
  have hsz : star z⁻¹ ≠ 0 := star_ne_zero.mpr (inv_ne_zero hz)
  simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul]
  rw [eval_recipConj hP hsz, eval_recipConj hP hz]
  simp only [star_sub, star_mul', star_pow, star_inv₀, star_star, inv_inv, inv_pow]
  have hz2d : z ^ (2 * d) = z ^ d * z ^ d := by rw [two_mul, pow_add]
  have hzd : z ^ d ≠ 0 := pow_ne_zero d hz
  rw [hz2d]
  field_simp [hzd]

/-- Unit-circle roots of a non-zero polynomial `R` satisfying
`∀ θ : ℝ, ∃ t : ℝ, 0 ≤ t ∧ R.eval (exp(I * θ)) = exp(I * d * θ) * (t : ℂ)`
must have even multiplicity. -/
private theorem even_rootMultiplicity_on_circle {d : ℕ} {R : ℂ[X]} (hR : R ≠ 0)
    (hpos : ∀ θ : ℝ, ∃ t : ℝ, 0 ≤ t ∧
      R.eval (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * θ) ^ d * (t : ℂ))
    {r : ℂ} (hr : ‖r‖ = 1) : Even (R.roots.count r) := by
  -- Write `r = exp(I * θ₀)` using `Complex.arg r`
  have hr_ne : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; norm_num at hr
  let θ₀ : ℝ := Complex.arg r
  have hr_exp : Complex.exp (Complex.I * θ₀) = r := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  set k := R.rootMultiplicity r
  have hk_eq : R.roots.count r = k := Polynomial.count_roots R
  rw [hk_eq]
  by_contra hnot_even
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp hnot_even
  -- Factor `R = (X - C r)^k * S` with `S.eval r ≠ 0`
  have hdvd : (X - C r) ^ k ∣ R := Polynomial.pow_rootMultiplicity_dvd R r
  rcases hdvd with ⟨S, hRS⟩
  have hSr_ne : S.eval r ≠ 0 := by
    intro h0
    have hdvd1 : (X - C r) ∣ S := Polynomial.dvd_iff_isRoot.mpr h0
    rcases hdvd1 with ⟨T, hST⟩
    have hR' : R = (X - C r) ^ (k + 1) * T := by
      rw [hRS, hST, pow_succ]; ring
    have hT_ne : T ≠ 0 := fun hT => hR (by rw [hR', hT, mul_zero])
    have hcnt := congrArg (Multiset.count r) (by
      rw [hR',
        Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)) hT_ne),
        Polynomial.roots_pow, Polynomial.roots_X_sub_C] :
        R.roots = (k + 1) • {r} + T.roots)
    simp only [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton_self,
      mul_one, hk_eq] at hcnt
    omega
  -- Define `g(θ) = exp(-I * d * θ) * R.eval (exp(I * θ))`
  let g : ℝ → ℂ := fun θ =>
    (Complex.exp (Complex.I * θ) ^ d)⁻¹ * R.eval (Complex.exp (Complex.I * θ))
  have hg_real_nonneg : ∀ θ : ℝ, (g θ).im = 0 ∧ 0 ≤ (g θ).re := by
    intro θ
    rcases hpos θ with ⟨t, ht0, ht⟩
    have hnz : Complex.exp (Complex.I * θ) ^ d ≠ 0 := pow_ne_zero d (Complex.exp_ne_zero _)
    have hgt : g θ = (t : ℂ) := by
      dsimp only [g]; rw [ht, inv_mul_cancel_left₀ hnz]
    rw [hgt]; simp [ht0]
  -- Compute limit of `g(θ) / (θ - θ₀)^k` as `θ → θ₀`
  let L : ℂ := (r ^ d)⁻¹ * (r * Complex.I) ^ k * S.eval r
  have hL_ne : L ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact inv_ne_zero (pow_ne_zero d hr_ne)
      · exact pow_ne_zero k (mul_ne_zero hr_ne Complex.I_ne_zero)
    · exact hSr_ne
  -- Derivative of `θ ↦ exp(I * θ)` at `θ₀` is `r * I`
  have hderiv : HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) (r * Complex.I) θ₀ := by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) (1 : ℂ) θ₀ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun θ : ℝ => Complex.I * (θ : ℂ)) (Complex.I * 1) θ₀ :=
      h1.const_mul Complex.I
    have h3 := h2.cexp
    simpa [hr_exp, mul_one] using h3
  have hslope : Filter.Tendsto
      (fun θ : ℝ => (Complex.exp (Complex.I * (θ : ℂ)) - r) / ((θ - θ₀ : ℝ) : ℂ))
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds (r * Complex.I)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv)
    refine h.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun θ _ => ?_)
    dsimp only
    rw [slope_def_module, hr_exp, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
      div_eq_inv_mul]
  have hS_tend : Filter.Tendsto (fun θ : ℝ => S.eval (Complex.exp (Complex.I * (θ : ℂ))))
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds (S.eval r)) := by
    have hc : Continuous (fun θ : ℝ => S.eval (Complex.exp (Complex.I * (θ : ℂ)))) :=
      S.continuous.comp
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    simpa [hr_exp] using (hc.tendsto θ₀).mono_left nhdsWithin_le_nhds
  have hinv_tend : Filter.Tendsto (fun θ : ℝ => (Complex.exp (Complex.I * (θ : ℂ)) ^ d)⁻¹)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds (r ^ d)⁻¹) := by
    have hcont : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) ^ d) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow d
    have hc : ContinuousAt (fun θ : ℝ => (Complex.exp (Complex.I * (θ : ℂ)) ^ d)⁻¹) θ₀ :=
      hcont.continuousAt.inv₀ (pow_ne_zero d (Complex.exp_ne_zero _))
    simpa [hr_exp] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hquot_tend : Filter.Tendsto (fun θ : ℝ => g θ / (((θ - θ₀) ^ k : ℝ) : ℂ))
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds L) := by
    have hprod := (hinv_tend.mul (hslope.pow k)).mul hS_tend
    refine hprod.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun θ hθ => ?_)
    dsimp only [g]
    rw [hRS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, div_pow, Complex.ofReal_pow, Complex.ofReal_sub]
    ring
  -- Check `L.im = 0`, `L.re ≥ 0` (from right), `L.re ≤ 0` (from left)
  have hre_tend : Filter.Tendsto (fun θ : ℝ => (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).re)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds L.re) :=
    (Complex.continuous_re.tendsto L).comp hquot_tend
  have him_tend : Filter.Tendsto (fun θ : ℝ => (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).im)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds L.im) :=
    (Complex.continuous_im.tendsto L).comp hquot_tend
  have hquot_re_im : ∀ θ : ℝ,
      (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).im = 0 ∧
      (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).re = (g θ).re / (θ - θ₀) ^ k := by
    intro θ
    rw [Complex.div_ofReal_im, Complex.div_ofReal_re, (hg_real_nonneg θ).1, zero_div]
    exact ⟨rfl, rfl⟩
  have hLim : L.im = 0 := by
    have hsub : nhdsWithin θ₀ (Set.Ioi θ₀) ≤ nhdsWithin θ₀ ({θ₀}ᶜ : Set ℝ) :=
      nhdsWithin_mono θ₀ fun θ hθ => ne_of_gt hθ
    have h0 : Filter.Tendsto (fun θ : ℝ => (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).im)
        (nhdsWithin θ₀ (Set.Ioi θ₀)) (nhds 0) := by
      simp_rw [(fun θ => (hquot_re_im θ).1)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (him_tend.mono_left hsub) h0
  have hLre_nonneg : 0 ≤ L.re := by
    have hsub : nhdsWithin θ₀ (Set.Ioi θ₀) ≤ nhdsWithin θ₀ ({θ₀}ᶜ : Set ℝ) :=
      nhdsWithin_mono θ₀ fun θ hθ => ne_of_gt hθ
    have ht := hre_tend.mono_left hsub
    have hev : ∀ᶠ θ in nhdsWithin θ₀ (Set.Ioi θ₀),
        0 ≤ (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).re :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun θ (hθ : θ₀ < θ) => by
        rw [(hquot_re_im θ).2]
        exact div_nonneg (hg_real_nonneg θ).2 (pow_nonneg (by linarith) k)
    exact ge_of_tendsto ht hev
  have hLre_nonpos : L.re ≤ 0 := by
    have hsub : nhdsWithin θ₀ (Set.Iio θ₀) ≤ nhdsWithin θ₀ ({θ₀}ᶜ : Set ℝ) :=
      nhdsWithin_mono θ₀ fun θ hθ => ne_of_lt hθ
    have ht := hre_tend.mono_left hsub
    have hev : ∀ᶠ θ in nhdsWithin θ₀ (Set.Iio θ₀),
        (g θ / (((θ - θ₀) ^ k : ℝ) : ℂ)).re ≤ 0 :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun θ (hθ : θ < θ₀) => by
        rw [(hquot_re_im θ).2]
        exact div_nonpos_of_nonneg_of_nonpos (hg_real_nonneg θ).2
          (le_of_lt (hk_odd.pow_neg (by linarith)))
    exact le_of_tendsto ht hev
  have hLre : L.re = 0 := le_antisymm hLre_nonpos hLre_nonneg
  exact hL_ne (Complex.ext hLre hLim)

/-- **Fejér–Riesz Complementary Polynomial Theorem on the Unit Circle**:
For any `d : ℕ` and any complex polynomial `P : ℂ[X]` with `P.natDegree ≤ d` satisfying
`‖P.eval (exp(I * θ))‖ ≤ 1` for all `θ : ℝ`, there exists `Q : ℂ[X]` with `Q.natDegree ≤ d`
such that `‖P.eval (exp(I * θ))‖ ^ 2 + ‖Q.eval (exp(I * θ))‖ ^ 2 = 1` for all `θ : ℝ`. -/
theorem fejer_riesz_unit_circle {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d)
    (hbound : ∀ θ : ℝ, ‖P.eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧
      ∀ θ : ℝ,
        ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 +
          ‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 1 := by
  let R : ℂ[X] := X ^ d - P * recipConj d P
  have hR_eval : ∀ θ : ℝ,
      R.eval (Complex.exp (Complex.I * θ)) =
        Complex.exp (Complex.I * θ) ^ d *
          ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
    intro θ
    simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul]
    rw [eval_recipConj_cexp hP θ]
    have hmul : P.eval (Complex.exp (Complex.I * θ)) *
        star (P.eval (Complex.exp (Complex.I * θ))) =
        ((‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hmul ⊢
    linear_combination -Complex.exp (Complex.I * θ) ^ d * hmul
  by_cases hR0 : R = 0
  · refine ⟨0, by simp, fun θ => ?_⟩
    have h := hR_eval θ
    rw [hR0, Polynomial.eval_zero] at h
    have hnz : Complex.exp (Complex.I * θ) ^ d ≠ 0 := pow_ne_zero d (Complex.exp_ne_zero _)
    have hzero : ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left hnz
    have hreal : 1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp hzero
    simp only [Polynomial.eval_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    linarith
  · -- `R ≠ 0`: factor `R = C c * X^a * ∏_{r ∈ M} (X - C r)` where `M` consists of nonzero roots
    have hsplits : R.Splits := IsAlgClosed.splits R
    have hfact : R = C R.leadingCoeff * (R.roots.map fun r => X - C r).prod := by
      have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
      let R' : ℂ[X] := C R.leadingCoeff⁻¹ * R
      have hR'_monic : R'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc]
      have hR'_splits : R'.Splits := IsAlgClosed.splits R'
      have hR'_roots : R'.roots = R.roots := by
        rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hlc)) hR0),
          Polynomial.roots_C, zero_add]
      have h1 := hR'_splits.eq_prod_roots_of_monic hR'_monic
      rw [hR'_roots] at h1
      have h2 : C R.leadingCoeff * R' = R := by
        dsimp only [R']; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc, map_one, one_mul]
      conv_lhs => rw [← h2]
      rw [h1]
    let a : ℕ := R.roots.count 0
    let M : Multiset ℂ := R.roots.filter (· ≠ 0)
    have hM_nz : ∀ r ∈ M, r ≠ 0 := fun r hr => (Multiset.mem_filter.mp hr).2
    have hroots_split : R.roots = Multiset.replicate a 0 + M := by
      ext r
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hr : r = 0
      · subst hr; simp [a]
      · simp [hr, Ne.symm hr]
    have hR_factor : R = C R.leadingCoeff * X ^ a * (M.map fun r => X - C r).prod := by
      conv_lhs => rw [hfact, hroots_split, Multiset.map_add, Multiset.prod_add]
      have hX : (Multiset.map (fun r : ℂ => X - C r) (Multiset.replicate a 0)).prod = X ^ a := by
        simp [Multiset.map_replicate, Multiset.prod_replicate]
      rw [hX, mul_assoc]
    have hdeg_R : R.natDegree = a + M.card := by
      have h1 := hsplits.natDegree_eq_card_roots
      rw [h1, hroots_split, Multiset.card_add, Multiset.card_replicate]
    have hdeg_R_le : a + M.card ≤ 2 * d := by
      rw [← hdeg_R]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le d).trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add hP (natDegree_recipConj_le d P)).trans (by omega))
    have hself : recipConj (2 * d) R = R := recipConj_self_R hP
    have hdeg_M : (M.map fun r => X - C r).prod.natDegree ≤ M.card :=
      natDegree_prod_X_sub_C_le M
    have hrecip_eq : R = C (star R.leadingCoeff * (M.map fun r => -star r).prod) *
        X ^ (2 * d - (a + M.card)) * (M.map fun r => X - C (star r)⁻¹).prod := by
      have h1 : 2 * d = (a + M.card) + (2 * d - (a + M.card)) := by omega
      have hdeg_cX : (C R.leadingCoeff * X ^ a : ℂ[X]).natDegree ≤ a :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le a)
      have hrec_cX : recipConj a (C R.leadingCoeff * X ^ a) = C (star R.leadingCoeff) := by
        have h0a : a = 0 + a := by omega
        conv_lhs => arg 1; rw [h0a]
        rw [recipConj_mul (by simp) (Polynomial.natDegree_X_pow_le a),
          recipConj_C, recipConj_X_pow, mul_one]
      calc
        R = recipConj (2 * d) R := hself.symm
        _ = X ^ (2 * d - (a + M.card)) * recipConj (a + M.card) R := by
            conv_lhs => rw [h1]
            exact recipConj_add (hdeg_R ▸ le_refl _)
        _ = X ^ (2 * d - (a + M.card)) *
              (recipConj a (C R.leadingCoeff * X ^ a) *
                recipConj M.card (M.map fun r => X - C r).prod) := by
            conv_lhs => arg 2; rw [hR_factor]
            rw [recipConj_mul hdeg_cX hdeg_M]
        _ = C (star R.leadingCoeff * (M.map fun r => -star r).prod) *
              X ^ (2 * d - (a + M.card)) * (M.map fun r => X - C (star r)⁻¹).prod := by
            rw [hrec_cX, recipConj_multiset_prod M hM_nz, map_mul]; ring
    have hc_ne : star R.leadingCoeff * (M.map fun r => -star r).prod ≠ 0 := by
      apply mul_ne_zero
      · exact star_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR0)
      · exact Multiset.prod_ne_zero fun h0 => by
          rcases Multiset.mem_map.mp h0 with ⟨r, hr, hr0⟩
          exact neg_ne_zero.mpr (star_ne_zero.mpr (hM_nz r hr)) hr0
    have hroots_rhs : R.roots =
        Multiset.replicate (2 * d - (a + M.card)) 0 + M.map (fun r => (star r)⁻¹) := by
      have h0_not_mem : (0 : ℂ[X]) ∉ M.map (fun r => X - C (star r)⁻¹) := fun h0 => by
        rcases Multiset.mem_map.mp h0 with ⟨r, _, hr0⟩
        exact Polynomial.X_sub_C_ne_zero _ hr0
      have hprod_ne : (M.map fun r => X - C (star r)⁻¹).prod ≠ 0 :=
        Multiset.prod_ne_zero h0_not_mem
      have hX_ne : (X : ℂ[X]) ^ (2 * d - (a + M.card)) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have hbind_aux : ∀ S : Multiset ℂ,
          (S.map fun r => X - C (star r)⁻¹).bind Polynomial.roots =
            S.map fun r => (star r)⁻¹ := by
        intro S
        induction S using Multiset.induction with
        | empty => simp
        | cons r S' ih =>
          rw [Multiset.map_cons, Multiset.cons_bind, Polynomial.roots_X_sub_C,
            Multiset.singleton_add, ih, Multiset.map_cons]
      have hbind := hbind_aux M
      conv_lhs => rw [hrecip_eq]
      rw [Polynomial.roots_mul
            (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hX_ne) hprod_ne),
        Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hX_ne),
        Polynomial.roots_C, zero_add, Polynomial.roots_X_pow,
        Polynomial.roots_multiset_prod _ h0_not_mem, Multiset.nsmul_singleton, hbind]
    have ha_eq : a = 2 * d - (a + M.card) := by
      have h0 := congrArg (Multiset.count 0) (hroots_split.symm.trans hroots_rhs)
      have hM0 : M.count 0 = 0 := Multiset.count_eq_zero.mpr fun h => hM_nz 0 h rfl
      have hM0' : (M.map fun r => (star r)⁻¹).count 0 = 0 :=
        Multiset.count_eq_zero.mpr fun h => by
          rcases Multiset.mem_map.mp h with ⟨r, hr, hr0⟩
          exact inv_ne_zero (star_ne_zero.mpr (hM_nz r hr)) hr0
      simp only [Multiset.count_add, Multiset.count_replicate_self, hM0, hM0', add_zero] at h0
      exact h0
    have hM_symm : M = M.map (fun r => (star r)⁻¹) := by
      have h := hroots_split.symm.trans hroots_rhs
      rw [← ha_eq] at h
      exact add_left_cancel h
    -- Split `M` into `‖r‖ < 1`, `‖r‖ > 1`, and `‖r‖ = 1`
    let M_in : Multiset ℂ := M.filter fun r => ‖r‖ < 1
    let M_out : Multiset ℂ := M.filter fun r => 1 < ‖r‖
    let M_on : Multiset ℂ := M.filter fun r => ‖r‖ = 1
    have hM_part : M = M_in + M_out + M_on := by
      ext r
      simp only [M_in, M_out, M_on, Multiset.count_add, Multiset.count_filter]
      rcases lt_trichotomy ‖r‖ 1 with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
    have hinv_inv : ∀ r : ℂ, (star (star r)⁻¹)⁻¹ = r := fun r => by
      rw [star_inv₀, star_star, inv_inv]
    have hnorm_inv : ∀ r : ℂ, ‖(star r)⁻¹‖ = ‖r‖⁻¹ := fun r => by
      rw [norm_inv, norm_star]
    have hM_out_eq : M_out = M_in.map (fun r => (star r)⁻¹) := by
      ext r
      rw [Multiset.count_filter]
      have hbij : (M_in.map fun w => (star w)⁻¹).count r = M_in.count (star r)⁻¹ := by
        have hinj : Function.Injective (fun w : ℂ => (star w)⁻¹) := fun w₁ w₂ hw => by
          have := congrArg (fun z : ℂ => (star z)⁻¹) hw
          simpa [hinv_inv] using this
        rw [← hinv_inv r, Multiset.count_map_eq_count' _ _ hinj]
        simp
      dsimp only [M_out, M_in]
      rw [hbij, Multiset.count_filter, Multiset.count_filter, hnorm_inv]
      by_cases hgt : 1 < ‖r‖
      · have hpos : 0 < ‖r‖ := by linarith
        have hlt : ‖r‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
        rw [ite_eq_left hgt, ite_eq_left hlt]
        have hsym := congrArg (Multiset.count r) hM_symm
        have hinj : Function.Injective (fun w : ℂ => (star w)⁻¹) := fun w₁ w₂ hw => by
          have := congrArg (fun z : ℂ => (star z)⁻¹) hw; simpa [hinv_inv] using this
        rw [← hinv_inv r, Multiset.count_map_eq_count' _ _ hinj] at hsym
        rw [hinv_inv, Multiset.count_filter] at hsym
        exact hsym
      · rw [ite_eq_right hgt]
        by_cases hr0 : r = 0
        · subst hr0; simp [Multiset.count_eq_zero.mpr fun h => hM_nz 0 h rfl]
        · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
          have hnlt : ¬‖r‖⁻¹ < 1 := by
            rw [not_lt, one_le_inv₀ hpos]; exact not_lt.mp hgt
          rw [ite_eq_right hnlt]
    -- Every element of `M_on` has even multiplicity
    have hM_on_even : ∀ r : ℂ, Even (M_on.count r) := by
      intro r
      rw [Multiset.count_filter]
      by_cases hr1 : ‖r‖ = 1
      · rw [ite_eq_left hr1]
        have hcount : M.count r = R.roots.count r := by
          rw [Multiset.count_filter, ite_eq_left (by
            intro h; rw [h, norm_zero] at hr1; norm_num at hr1)]
        rw [hcount]
        exact even_rootMultiplicity_on_circle hR0 (fun θ =>
          ⟨1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2,
            by nlinarith [hbound θ, norm_nonneg (P.eval (Complex.exp (Complex.I * θ)))],
            hR_eval θ⟩) hr1
      · rw [ite_eq_right hr1]; exact Even.zero
    let M_half : Multiset ℂ :=
      ∑ r ∈ M_on.toFinset, Multiset.replicate (M_on.count r / 2) r
    have hM_on_eq : M_on = M_half + M_half := by
      ext r
      rw [Multiset.count_add, ← two_mul]
      have hcnt : M_half.count r = M_on.count r / 2 := by
        dsimp only [M_half]
        rw [Multiset.count_sum']
        by_cases hrmem : r ∈ M_on.toFinset
        · rw [Finset.sum_eq_single r]
          · simp
          · intro w _ hwr; rw [Multiset.count_replicate, ite_eq_right hwr]
          · intro hm; exact (hm hrmem).elim
        · rw [Finset.sum_eq_zero]
          · have h0 : M_on.count r = 0 :=
              Multiset.count_eq_zero.mpr (by simpa using hrmem)
            simp [h0]
          · intro w hw
            have hne : w ≠ r := fun h => hrmem (h ▸ hw)
            rw [Multiset.count_replicate, ite_eq_right hne]
      rw [hcnt]
      rcases hM_on_even r with ⟨m, hm⟩
      omega
    have hM_half_circle : ∀ r ∈ M_half, ‖r‖ = 1 := by
      intro r hr
      have hr2 : r ∈ M_on := by rw [hM_on_eq]; exact Multiset.mem_add.mpr (Or.inl hr)
      exact (Multiset.mem_filter.mp hr2).2
    have hM_half_fix : M_half.map (fun r => (star r)⁻¹) = M_half := by
      have hid : ∀ r ∈ M_half, (star r)⁻¹ = r := by
        intro r hr
        have h1 : ‖r‖ = 1 := hM_half_circle r hr
        have hmul : r * star r = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
        exact inv_eq_of_mul_eq_one_left hmul
      exact (Multiset.map_congr rfl hid).trans (Multiset.map_id M_half)
    let H : Multiset ℂ := M_in + M_half
    have hH_nz : ∀ r ∈ H, r ≠ 0 := by
      intro r hr
      rcases Multiset.mem_add.mp hr with h1 | h2
      · exact hM_nz r (Multiset.mem_filter.mp h1).1
      · intro h0; have := hM_half_circle r h2; rw [h0, norm_zero] at this; norm_num at this
    have hM_eq_H : M = H + H.map (fun r => (star r)⁻¹) := by
      rw [hM_part, hM_out_eq, hM_on_eq]
      simp only [H, Multiset.map_add, hM_half_fix]
      abel
    have hH_card : a + H.card = d := by
      have hcard : M.card = 2 * H.card := by
        rw [hM_eq_H, Multiset.card_add, Multiset.card_map]; omega
      omega
    -- Define `Q₀ = ∏_{r ∈ H} (X - C r)` and prove `1 - ‖P(z)‖^2 = K * ‖Q₀(z)‖^2` on `|z| = 1`
    let Q₀ : ℂ[X] := (H.map fun r => X - C r).prod
    have hQ₀_deg : Q₀.natDegree ≤ d := by
      have h1 : Q₀.natDegree ≤ H.card := natDegree_prod_X_sub_C_le H
      omega
    have hQ₀_ne : Q₀ ≠ 0 := Multiset.prod_ne_zero fun h0 => by
      rcases Multiset.mem_map.mp h0 with ⟨r, _, hr0⟩
      exact Polynomial.X_sub_C_ne_zero r hr0
    let K : ℂ := R.leadingCoeff * (H.map fun r => (-star r)⁻¹).prod
    have hK_rel : ∀ θ : ℝ,
        ((1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) =
          K * ((‖Q₀.eval (Complex.exp (Complex.I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      intro θ
      set z := Complex.exp (Complex.I * θ)
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hz_star : star z = z⁻¹ := by
        have h := star_inv_cexp θ
        rw [star_inv₀] at h
        exact inv_eq_iff_eq_inv.mp h
      have hprod_conj_aux : ∀ S : Multiset ℂ, (∀ r ∈ S, r ≠ 0) →
          ((S.map fun r => (star r)⁻¹).map fun r => X - C r).prod.eval z =
            (S.map fun r => (-star r)⁻¹).prod * z ^ S.card *
              star ((S.map fun r => X - C r).prod.eval z) := by
        intro S
        induction S using Multiset.induction with
        | empty => intro _; simp
        | cons r S' ih =>
          intro hSnz
          have hr : r ≠ 0 := hSnz r (Multiset.mem_cons_self r S')
          have hS' : ∀ w ∈ S', w ≠ 0 := fun w hw => hSnz w (Multiset.mem_cons_of_mem hw)
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
            Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            star_mul', star_sub, ih hS']
          have hlin : z - (star r)⁻¹ = (-star r)⁻¹ * z * (star z - star r) := by
            rw [hz_star]
            have hsr : star r ≠ 0 := star_ne_zero.mpr hr
            field_simp [hz_ne, hsr]
            ring
          rw [hlin, pow_succ]
          ring
      have hprod_conj : ((H.map fun r => (star r)⁻¹).map fun r => X - C r).prod.eval z =
          (H.map fun r => (-star r)⁻¹).prod * z ^ H.card * star (Q₀.eval z) :=
        hprod_conj_aux H hH_nz
      have hR_z := hR_eval θ
      conv_lhs at hR_z => rw [hR_factor, hM_eq_H, Multiset.map_add, Multiset.prod_add]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at hR_z
      change R.leadingCoeff * z ^ a * (Q₀.eval z *
          ((H.map fun r => (star r)⁻¹).map fun r => X - C r).prod.eval z) =
        z ^ d * ((1 - ‖P.eval z‖ ^ 2 : ℝ) : ℂ) at hR_z
      rw [hprod_conj] at hR_z
      have hQsq : Q₀.eval z * star (Q₀.eval z) = ((‖Q₀.eval z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hzd : z ^ d = z ^ a * z ^ H.card := by rw [← pow_add, hH_card]
      have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz_ne
      apply mul_left_cancel₀ hzd_ne
      rw [← hR_z, hzd]
      dsimp only [K]
      linear_combination R.leadingCoeff * z ^ a * (H.map fun r => (-star r)⁻¹).prod *
        z ^ H.card * hQsq
    have hex_θ : ∃ θ₁ : ℝ, Q₀.eval (Complex.exp (Complex.I * θ₁)) ≠ 0 := by
      by_contra hall
      push Not at hall
      let seq : ℕ → ℂ := fun m => Complex.exp (Complex.I * (((1 : ℝ) / (m + 2 : ℕ) : ℝ) : ℂ))
      have hinf : Set.Infinite (Set.range seq) := by
        refine Set.infinite_range_of_injective fun m₁ m₂ hab => ?_
        let a₁ : ℝ := 1 / (m₁ + 2 : ℕ)
        let a₂ : ℝ := 1 / (m₂ + 2 : ℕ)
        have harg : Complex.exp (Complex.I * (a₁ - a₂ : ℝ)) = 1 := by
          have : Complex.I * ((a₁ - a₂ : ℝ) : ℂ) = Complex.I * a₁ - Complex.I * a₂ := by
            push_cast; ring
          rw [this, Complex.exp_sub]
          have h12 : Complex.exp (Complex.I * (a₁ : ℂ)) = Complex.exp (Complex.I * (a₂ : ℂ)) :=
            hab
          rw [h12, div_self (Complex.exp_ne_zero _)]
        have hmul := Complex.exp_eq_one_iff.mp (by simpa [mul_comm] using harg)
        rcases hmul with ⟨k, hk⟩
        have hreal : a₁ - a₂ = k * (2 * Real.pi) := by
          have h2 : (a₁ - a₂ : ℂ) = k * (2 * Real.pi) := by
            have hI : Complex.I ≠ 0 := Complex.I_ne_zero
            calc (a₁ - a₂ : ℂ) = (a₁ - a₂ : ℂ) * Complex.I / Complex.I := by
                  rw [mul_div_cancel_right₀ _ hI]
              _ = k * (2 * Real.pi * Complex.I) / Complex.I := by
                  rw [mul_comm (a₁ - a₂ : ℂ) Complex.I, hk]
              _ = k * (2 * Real.pi) := by field_simp [hI]
          exact_mod_cast h2
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have ha1_pos : 0 < a₁ := by dsimp [a₁]; positivity
        have ha2_pos : 0 < a₂ := by dsimp [a₂]; positivity
        have ha1_lt : a₁ < 1 := by
          dsimp [a₁]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < m₁ + 2 by omega)
        have ha2_lt : a₂ < 1 := by
          dsimp [a₂]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < m₂ + 2 by omega)
        have hab1 : |a₁ - a₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hk0 : k = 0 := by
          by_contra hk_ne
          have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have hbig : 4 ≤ |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by linarith)]; nlinarith
          rw [← hreal] at hbig; linarith
        rw [hk0] at hreal; simp at hreal
        have heq_a : a₁ = a₂ := by linarith
        dsimp only [a₁, a₂] at heq_a
        have hden : ((m₁ + 2 : ℕ) : ℝ) = ((m₂ + 2 : ℕ) : ℝ) := by
          have h1 : ((m₁ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((m₂ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2] at heq_a
          linarith
        have hnat : m₁ + 2 = m₂ + 2 := by exact_mod_cast hden
        omega
      have hsub : Set.range seq ⊆ (Q₀.roots.toFinset : Set ℂ) := by
        rintro _ ⟨m, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ₀_ne]
        change Q₀.eval (seq m) = 0
        exact hall ((1 : ℝ) / (m + 2 : ℕ))
      exact hinf ((Q₀.roots.toFinset.finite_toSet).subset hsub)
    rcases hex_θ with ⟨θ₁, hQ₁⟩
    have hK_real_nonneg : K = ((K.re : ℝ) : ℂ) ∧ 0 ≤ K.re := by
      have h1 := hK_rel θ₁
      have hQpos : (0 : ℝ) < ‖Q₀.eval (Complex.exp (Complex.I * θ₁))‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hQ₁)
      have hQne : ((‖Q₀.eval (Complex.exp (Complex.I * θ₁))‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hQpos)
      have hK_eq : K = (((1 - ‖P.eval (Complex.exp (Complex.I * θ₁))‖ ^ 2) /
          ‖Q₀.eval (Complex.exp (Complex.I * θ₁))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        exact eq_div_of_mul_eq hQne h1.symm
      rw [hK_eq, Complex.ofReal_re]
      refine ⟨rfl, div_nonneg ?_ (le_of_lt hQpos)⟩
      nlinarith [hbound θ₁, norm_nonneg (P.eval (Complex.exp (Complex.I * θ₁)))]
    let Q : ℂ[X] := C ((Real.sqrt K.re : ℝ) : ℂ) * Q₀
    refine ⟨Q, (Polynomial.natDegree_C_mul_le _ _).trans hQ₀_deg, fun θ => ?_⟩
    have h1 := hK_rel θ
    rw [hK_real_nonneg.1, ← Complex.ofReal_mul] at h1
    have h1r : 1 - ‖P.eval (Complex.exp (Complex.I * θ))‖ ^ 2 =
        K.re * ‖Q₀.eval (Complex.exp (Complex.I * θ))‖ ^ 2 :=
      Complex.ofReal_injective h1
    have hQnorm : ‖Q.eval (Complex.exp (Complex.I * θ))‖ ^ 2 =
        K.re * ‖Q₀.eval (Complex.exp (Complex.I * θ))‖ ^ 2 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hK_real_nonneg.2]
    linarith

end

end Papers.arxiv_2603_16527
