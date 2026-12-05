module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Jablonowski, "Unity of Jones
   polynomials in the unit circle and the plane", arXiv:2603.14585,
   https://arxiv.org/abs/2603.14585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import PaperLib.KnotTheory.JonesPolynomial.ConnectedSum
public import PaperLib.KnotTheory.JonesPolynomial.SpecialValues
public import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Double-Twist Knots and Density of Jones Unity Values in the Unit Circle

This module formalizes complex evaluation of integer Laurent polynomials (`evalLaurent`), the knot
Jones polynomial in the classical variable `t` via half-exponent compression (`jonesPoly`,
`evalJones`), the double-twist knot family `K_n = C(2n, 3)` realized as closed 3-braids
(`doubleTwistBraid`, `doubleTwistKnot`), its exact closed-form Jones polynomial, the cubic
factorization (`doubleTwist_cubic_factorization`), the evaluation at the removable singularity
`t = -1`, and the density of `{t ∈ S¹ | ∃ n ≥ 1, J_{K_n}(t) = 1}` in `Circle`.

All proofs use standard Lean axioms only.
-/

public section

open scoped LaurentPolynomial

namespace Papers.arxiv_2603_14585

open TauCeti TauCeti.BraidGroup TauCeti.MarkovBraid LaurentPolynomial

/-! ### Complex Evaluation of `ℤ[T;T⁻¹]` and the Knot Jones Polynomial -/

/-- Complex evaluation of an integer Laurent polynomial `P ∈ ℤ[T;T⁻¹]` at `t ∈ ℂ`, defined by
summing `c * t ^ k` over the support of `P`. -/
noncomputable def evalLaurent (P : ℤ[T;T⁻¹]) (t : ℂ) : ℂ :=
  P.coeff.sum fun k c ↦ (c : ℂ) * t ^ k

theorem evalLaurent_def (P : ℤ[T;T⁻¹]) (t : ℂ) :
    evalLaurent P t = P.coeff.sum fun k c ↦ (c : ℂ) * t ^ k := (rfl)

@[simp]
theorem evalLaurent_zero (t : ℂ) : evalLaurent 0 t = 0 := by
  rw [evalLaurent_def, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

theorem evalLaurent_C (c : ℤ) (t : ℂ) : evalLaurent (C c) t = (c : ℂ) := by
  rw [evalLaurent_def, ← single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), zpow_zero, mul_one]

@[simp]
theorem evalLaurent_intCast (c : ℤ) (t : ℂ) : evalLaurent (c : ℤ[T;T⁻¹]) t = (c : ℂ) := by
  rw [← eq_intCast C c, evalLaurent_C]

@[simp]
theorem evalLaurent_one (t : ℂ) : evalLaurent 1 t = 1 := by
  rw [← map_one C, evalLaurent_C, Int.cast_one]

@[simp]
theorem evalLaurent_T (k : ℤ) (t : ℂ) : evalLaurent (T k) t = t ^ k := by
  have hT : (T k : ℤ[T;T⁻¹]) = AddMonoidAlgebra.single k 1 := by
    rw [single_eq_C_mul_T, map_one, one_mul]
  rw [evalLaurent_def, hT, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]

@[simp]
theorem evalLaurent_add (P Q : ℤ[T;T⁻¹]) (t : ℂ) :
    evalLaurent (P + Q) t = evalLaurent P t + evalLaurent Q t := by
  rw [evalLaurent_def, evalLaurent_def, evalLaurent_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

@[simp]
theorem evalLaurent_neg (P : ℤ[T;T⁻¹]) (t : ℂ) : evalLaurent (-P) t = -evalLaurent P t := by
  have h := evalLaurent_add P (-P) t
  rw [add_neg_cancel, evalLaurent_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp]
theorem evalLaurent_sub (P Q : ℤ[T;T⁻¹]) (t : ℂ) :
    evalLaurent (P - Q) t = evalLaurent P t - evalLaurent Q t := by
  rw [sub_eq_add_neg, evalLaurent_add, evalLaurent_neg, sub_eq_add_neg]

/-- On nonzero complex numbers, `evalLaurent` agrees with the ring homomorphism
`LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 t ht)`. -/
theorem evalLaurent_eq_eval₂ (P : ℤ[T;T⁻¹]) {t : ℂ} (ht : t ≠ 0) :
    evalLaurent P t = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 t ht) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [evalLaurent_add, map_add, hp, hq]
  | C_mul_T k c =>
    have hmul : evalLaurent (C c * T k) t = (c : ℂ) * t ^ k := by
      rw [← single_eq_C_mul_T, evalLaurent_def, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
    rw [hmul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]; simp

@[simp]
theorem evalLaurent_mul (P Q : ℤ[T;T⁻¹]) {t : ℂ} (ht : t ≠ 0) :
    evalLaurent (P * Q) t = evalLaurent P t * evalLaurent Q t := by
  rw [evalLaurent_eq_eval₂ _ ht, evalLaurent_eq_eval₂ _ ht, evalLaurent_eq_eval₂ _ ht, map_mul]

@[simp]
theorem evalLaurent_pow (P : ℤ[T;T⁻¹]) (n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    evalLaurent (P ^ n) t = (evalLaurent P t) ^ n := by
  rw [evalLaurent_eq_eval₂ _ ht, evalLaurent_eq_eval₂ _ ht, map_pow]

@[simp]
theorem evalLaurent_invert (P : ℤ[T;T⁻¹]) {t : ℂ} (ht : t ≠ 0) :
    evalLaurent (LaurentPolynomial.invert P) t = evalLaurent P t⁻¹ := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, evalLaurent_add, evalLaurent_add, hp, hq]
  | C_mul_T k c =>
    rw [map_mul, invert_C, invert_T, evalLaurent_mul _ _ ht, evalLaurent_C, evalLaurent_T,
      evalLaurent_mul _ _ (inv_ne_zero ht), evalLaurent_C, evalLaurent_T, inv_zpow, zpow_neg]

/-- Complex evaluation of any integer Laurent polynomial is analytic on `ℂ \ {0}`. -/
theorem analyticOnNhd_evalLaurent (P : ℤ[T;T⁻¹]) :
    AnalyticOnNhd ℂ (fun t ↦ evalLaurent P t) {(0 : ℂ)}ᶜ := by
  have heq : (fun t : ℂ ↦ evalLaurent P t) =
      fun t ↦ ∑ k ∈ P.coeff.support, (P.coeff k : ℂ) * t ^ k := by
    ext t; rw [evalLaurent_def, Finsupp.sum]
  rw [heq]
  induction P.coeff.support using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (analyticOnNhd_const (v := (0 : ℂ)))
  | insert k s hks ih =>
    have hstep : (fun t : ℂ ↦ ∑ i ∈ insert k s, (P.coeff i : ℂ) * t ^ i) =
        fun t : ℂ ↦ (P.coeff k : ℂ) * t ^ k + ∑ i ∈ s, (P.coeff i : ℂ) * t ^ i := by
      ext t; exact Finset.sum_insert hks
    rw [hstep]
    exact (analyticOnNhd_const.mul (analyticOnNhd_id.zpow fun z hz ↦ hz)).add ih

/-- The knot Jones polynomial in the classical variable `t`, obtained from the half-exponent
Jones polynomial `β.jonesPolynomial` (in `t^{1/2}`) via `TauCeti.halfExponentCompress`. -/
noncomputable def jonesPoly (β : MarkovBraid) : ℤ[T;T⁻¹] :=
  TauCeti.halfExponentCompress β.jonesPolynomial

theorem jonesPoly_def (β : MarkovBraid) :
    jonesPoly β = TauCeti.halfExponentCompress β.jonesPolynomial := (rfl)

private lemma coeff_invert_eq (f : ℤ[T;T⁻¹]) (d : ℤ) :
    (LaurentPolynomial.invert f).coeff d = f.coeff (-d) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | C_mul_T a b =>
    rw [map_mul, invert_C, invert_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega

private lemma eval₂_C_genericUnit_sq_T (k : ℤ) :
    LaurentPolynomial.eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2) (T k) = T (2 * k) := by
  ext d
  rcases Int.even_or_odd' d with ⟨m, rfl | rfl⟩
  · rw [TauCeti.coeff_eval₂_sq_two_mul, T_apply, T_apply]; split_ifs <;> omega
  · rw [TauCeti.coeff_eval₂_sq_two_mul_add_one, T_apply]; split_ifs <;> omega

/-- The compressed Jones polynomial is multiplicative under connected sum of knots. -/
theorem jonesPoly_connectedSum {β₁ β₂ : MarkovBraid} (h₁ : β₁.IsKnot) (h₂ : β₂.IsKnot) :
    jonesPoly (β₁.connectedSum β₂) = jonesPoly β₁ * jonesPoly β₂ := by
  apply TauCeti.eval₂_C_genericUnit_sq_injective
  have h12 : (β₁.connectedSum β₂).IsKnot := (isKnot_connectedSum_iff β₁ β₂).mpr ⟨h₁, h₂⟩
  rw [jonesPoly_def, jonesPoly_def, jonesPoly_def, map_mul, h12.eval₂_sq_halfExponentCompress,
    h₁.eval₂_sq_halfExponentCompress, h₂.eval₂_sq_halfExponentCompress,
    jonesPolynomial_connectedSum]

/-- Taking the mirror image of a braid inverts the variable of `jonesPoly`. -/
theorem jonesPoly_mirror (β : MarkovBraid) :
    jonesPoly β.mirror = LaurentPolynomial.invert (jonesPoly β) := by
  ext k
  rw [jonesPoly_def, jonesPoly_def, TauCeti.coeff_halfExponentCompress, jonesPolynomial_mirror,
    coeff_invert_eq, coeff_invert_eq, TauCeti.coeff_halfExponentCompress, mul_neg]

/-- For any knot, the compressed Jones polynomial evaluates to `1` at `t = 1`. -/
theorem evalLaurent_jonesPoly_one_of_isKnot {β : MarkovBraid} (hβ : β.IsKnot) :
    evalLaurent (jonesPoly β) 1 = 1 := by
  rw [evalLaurent_eq_eval₂ _ one_ne_zero,
    show Units.mk0 (1 : ℂ) one_ne_zero = (1 : ℂˣ) by ext; rfl]
  have hcomp := hβ.eval₂_sq_halfExponentCompress
  rw [← jonesPoly_def] at hcomp
  have hsq : eval₂ (Int.castRingHom ℂ) (1 : ℂˣ) (jonesPoly β) =
      eval₂ (Int.castRingHom ℂ) (1 : ℂˣ) (eval₂ C (genericUnit ℤ ^ 2) (jonesPoly β)) := by
    induction (jonesPoly β) using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T k c =>
      rw [map_mul, eval₂_C, eval₂_T, map_mul, eval₂_C, eval₂_C_genericUnit_sq_T,
        map_mul, eval₂_C, eval₂_T]; simp
  rw [hsq, hcomp]
  exact hβ.eval₂_one_jonesPolynomial

/-- Complex evaluation of the knot Jones polynomial `jonesPoly β` at `t ∈ ℂ`. -/
noncomputable def evalJones (β : MarkovBraid) (t : ℂ) : ℂ :=
  evalLaurent (jonesPoly β) t

theorem evalJones_def (β : MarkovBraid) (t : ℂ) :
    evalJones β t = evalLaurent (jonesPoly β) t := (rfl)

theorem evalJones_connectedSum {β₁ β₂ : MarkovBraid} (h₁ : β₁.IsKnot) (h₂ : β₂.IsKnot)
    {t : ℂ} (ht : t ≠ 0) : evalJones (β₁.connectedSum β₂) t = evalJones β₁ t * evalJones β₂ t := by
  rw [evalJones_def, evalJones_def, evalJones_def, jonesPoly_connectedSum h₁ h₂,
    evalLaurent_mul _ _ ht]

theorem evalJones_mirror (β : MarkovBraid) {t : ℂ} (ht : t ≠ 0) :
    evalJones β.mirror t = evalJones β t⁻¹ := by
  rw [evalJones_def, evalJones_def, jonesPoly_mirror, evalLaurent_invert _ ht]

theorem evalJones_one_of_isKnot {β : MarkovBraid} (hβ : β.IsKnot) : evalJones β 1 = 1 :=
  evalLaurent_jonesPoly_one_of_isKnot hβ

theorem analyticOnNhd_evalJones (β : MarkovBraid) :
    AnalyticOnNhd ℂ (fun t ↦ evalJones β t) {(0 : ℂ)}ᶜ := by
  simpa only [evalJones_def] using analyticOnNhd_evalLaurent (jonesPoly β)

/-! ### Double-Twist Knot Family `K_n = C(2n, 3)` -/

/-- Three-strand closed braid `σ₀^{-m} σ₁⁻¹ σ₀ σ₁⁻¹` for `m ∈ ℤ`. For odd `m = 2n + 1`, its
closure is the double-twist knot `K_n = C(2n, 3)`. -/
def doubleTwistBraid (m : ℤ) : MarkovBraid :=
  ⟨2, sigma 0 ^ (-m) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹⟩

theorem doubleTwistBraid_def (m : ℤ) :
    doubleTwistBraid m = ⟨2, sigma 0 ^ (-m) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹⟩ := (rfl)

/-- The double-twist knot `K_n = C(2n, 3)` realized as `doubleTwistBraid (2n + 1)`. -/
def doubleTwistKnot (n : ℕ) : MarkovBraid := doubleTwistBraid (2 * (n : ℤ) + 1)

theorem doubleTwistKnot_def (n : ℕ) : doubleTwistKnot n = doubleTwistBraid (2 * (n : ℤ) + 1) :=
  (rfl)

/-- Every `doubleTwistKnot n` has a single closure component and is therefore a knot. -/
theorem isKnot_doubleTwistKnot (n : ℕ) : (doubleTwistKnot n).IsKnot := by
  rw [isKnot_iff, componentCount_eq_orbitCount, doubleTwistKnot_def, doubleTwistBraid_def]
  have hperm : permHom 3 (sigma (n := 3) 0 ^ (-(2 * (n : ℤ) + 1))) = permHom 3 (sigma 0) := by
    rw [map_zpow, permHom_sigma, transposition_eq_swap_castSucc_succ]
    have hsq : (Equiv.swap (Fin.castSucc (0 : Fin 2)) (Fin.succ (0 : Fin 2))) ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq, Equiv.swap_mul_self]
    rw [show -(2 * (n : ℤ) + 1) = 2 * (-(n : ℤ)) + (-1) by ring, zpow_add, zpow_mul, hsq,
      one_zpow, one_mul, zpow_neg_one, Equiv.swap_inv]
  have hfig := componentCount_figureEightBraid
  rw [figureEightBraid_def, componentCount_eq_orbitCount] at hfig
  change orbitCount (permHom 3
    (sigma (n := 3) 0 ^ (-(2 * (n : ℤ) + 1)) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹)) = 1
  simpa only [map_mul, hperm] using hfig

private lemma T_mul_T (a b : ℤ) : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (T_add a b).symm

/-- Exact second-order skein recurrence for `doubleTwistBraid`. -/
theorem jonesPolynomial_doubleTwistBraid_add_two (m : ℤ) :
    (doubleTwistBraid (m + 2)).jonesPolynomial =
      (T (-3) - T (-1)) * (doubleTwistBraid (m + 1)).jonesPolynomial +
        T (-4) * (doubleTwistBraid m).jonesPolynomial := by
  let c : BraidGroup 3 := sigma 0 ^ (-(m + 1)) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹
  have hsk := jonesPolynomial_skein (n := 2) (1 : BraidGroup 3) c 0
  have hpos : (⟨2, (1 : BraidGroup 3) * sigma 0 * c⟩ : MarkovBraid) = doubleTwistBraid m := by
    rw [doubleTwistBraid_def]; congr 1
    simp only [c, one_mul, ← mul_assoc]; congr 3; rw [← zpow_one_add]; congr 1; omega
  have hneg : (⟨2, (1 : BraidGroup 3) * (sigma 0)⁻¹ * c⟩ : MarkovBraid) =
      doubleTwistBraid (m + 2) := by
    rw [doubleTwistBraid_def]; congr 1
    simp only [c, one_mul, ← mul_assoc]; congr 3
    rw [← zpow_neg_one, ← zpow_add]; congr 1; omega
  have hzero : (⟨2, (1 : BraidGroup 3) * c⟩ : MarkovBraid) = doubleTwistBraid (m + 1) := by
    rw [doubleTwistBraid_def]; congr 1; rw [one_mul]
  rw [hpos, hneg, hzero] at hsk
  have hm := congrArg ((T (-2) : ℤ[T;T⁻¹]) * ·) hsk
  have h1 : (T (-2) : ℤ[T;T⁻¹]) * (T (-2) * (doubleTwistBraid m).jonesPolynomial -
      T 2 * (doubleTwistBraid (m + 2)).jonesPolynomial) =
      T (-4) * (doubleTwistBraid m).jonesPolynomial - (doubleTwistBraid (m + 2)).jonesPolynomial :=
    by rw [mul_sub, ← mul_assoc, ← mul_assoc, T_mul_T, T_mul_T]; norm_num
  have h2 : (T (-2) : ℤ[T;T⁻¹]) * ((T 1 - T (-1)) * (doubleTwistBraid (m + 1)).jonesPolynomial) =
      (T (-1) - T (-3)) * (doubleTwistBraid (m + 1)).jonesPolynomial := by
    rw [← mul_assoc, mul_sub, T_mul_T, T_mul_T]; norm_num
  rw [h1, h2] at hm
  linear_combination -hm

private lemma castAdd_one_sigma_zero :
    BraidGroup.castAdd 1 (sigma (n := 2) 0) = sigma (n := 3) 0 := by
  rw [BraidGroup.castAdd_sigma]; rfl

private lemma natAdd_one_sigma_zero :
    BraidGroup.natAdd 1 (sigma (n := 2) 0) = sigma (n := 3) 1 := by
  rw [BraidGroup.natAdd_sigma]; rfl

/-- Base case `m = 0`: `doubleTwistBraid 0` is Markov equivalent to the negative Hopf link. -/
theorem jonesPolynomial_doubleTwistBraid_zero :
    (doubleTwistBraid 0).jonesPolynomial = -T (-1) - T (-5) := by
  have hcs : (twoStrand 1).connectedSum (twoStrand (-2)) =
      ⟨2, sigma (n := 3) 0 * ((sigma 1)⁻¹ * (sigma 1)⁻¹)⟩ := by
    rw [twoStrand_def, twoStrand_def, connectedSum_mk]; congr 1
    rw [map_zpow, map_zpow, castAdd_one_sigma_zero, natAdd_one_sigma_zero, zpow_one,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, sq]; group
  have hconj : sigma (n := 3) 1 *
      (sigma 0 ^ (-(0 : ℤ)) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) * (sigma 1)⁻¹ =
      sigma 0 * ((sigma 1)⁻¹ * (sigma 1)⁻¹) := by
    rw [neg_zero, zpow_zero, one_mul]; group
  have hmark : MarkovEquiv (doubleTwistBraid 0) ((twoStrand 1).connectedSum (twoStrand (-2))) := by
    rw [doubleTwistBraid_def, hcs]
    have hstep := IsMarkovMove.conj
      (b := sigma (n := 3) 0 ^ (-(0 : ℤ)) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) (sigma 1)
    rw [hconj] at hstep
    exact hstep.markovEquiv.symm
  rw [hmark.jonesPolynomial_eq, jonesPolynomial_connectedSum, jonesPolynomial_twoStrand_one,
    jonesPolynomial_twoStrand_neg_two, one_mul]

/-- Base case `m = 1`: `doubleTwistBraid 1` is Markov equivalent to the unknot. -/
theorem jonesPolynomial_doubleTwistBraid_one :
    (doubleTwistBraid 1).jonesPolynomial = 1 := by
  have hinv : (sigma (n := 3) 1)⁻¹ * (sigma 0)⁻¹ * (sigma 1)⁻¹ =
      (sigma 0)⁻¹ * (sigma 1)⁻¹ * (sigma 0)⁻¹ := by
    have h := congrArg (·⁻¹) (sigma_braid (n := 3) (i := 0) (j := 1) (Or.inl rfl))
    simpa only [mul_inv_rev, mul_assoc] using h.symm
  have hrew : sigma (n := 3) 0 ^ (-(1 : ℤ)) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹ =
      sigma 1 * ((sigma 0)⁻¹ * (sigma 1)⁻¹) * (sigma 1)⁻¹ := calc
    sigma (n := 3) 0 ^ (-(1 : ℤ)) * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹
        = sigma 1 * ((sigma 1)⁻¹ * (sigma 0)⁻¹ * (sigma 1)⁻¹) * sigma 0 * (sigma 1)⁻¹ := by
            rw [zpow_neg_one]; group
    _ = sigma 1 * ((sigma 0)⁻¹ * (sigma 1)⁻¹ * (sigma 0)⁻¹) * sigma 0 * (sigma 1)⁻¹ := by
            rw [hinv]
    _ = sigma 1 * ((sigma 0)⁻¹ * (sigma 1)⁻¹) * (sigma 1)⁻¹ := by group
  have hconj : MarkovEquiv (doubleTwistBraid 1) ⟨2, (sigma (n := 3) 0)⁻¹ * (sigma 1)⁻¹⟩ := by
    rw [doubleTwistBraid_def, hrew]
    exact (IsMarkovMove.conj _ (sigma 1)).markovEquiv
  have hcs : (⟨2, (sigma (n := 3) 0)⁻¹ * (sigma 1)⁻¹⟩ : MarkovBraid) =
      (twoStrand (-1)).connectedSum (twoStrand (-1)) := by
    rw [twoStrand_def, connectedSum_mk]; congr 1
    rw [map_zpow, map_zpow, castAdd_one_sigma_zero, natAdd_one_sigma_zero,
      zpow_neg_one, zpow_neg_one]
  rw [hconj.jonesPolynomial_eq, hcs, jonesPolynomial_connectedSum,
    jonesPolynomial_twoStrand_neg_one, one_mul]

/-- Closed-form expression for `(1 + T²) * V(doubleTwistBraid m)` for every `m : ℕ`. -/
theorem mul_jonesPolynomial_doubleTwistBraid (m : ℕ) :
    (1 + T 2) * (doubleTwistBraid m).jonesPolynomial =
      (-T (-1)) ^ m * (-T (-5) - T (-1) - T 3) + (T (-3)) ^ m * (T 3 - T 1 - T (-3)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [Nat.cast_zero, pow_zero, one_mul, jonesPolynomial_doubleTwistBraid_zero]
      simp only [add_mul, mul_sub, mul_neg, one_mul, T_mul_T]; norm_num; ring
    | 1 =>
      simp only [Nat.cast_one, pow_one, mul_one, jonesPolynomial_doubleTwistBraid_one]
      simp only [neg_mul, mul_sub, mul_neg, T_mul_T]; norm_num; ring
    | k + 2 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        jonesPolynomial_doubleTwistBraid_add_two (k : ℤ),
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      have hlin : (1 + T 2) * ((T (-3) - T (-1)) * (doubleTwistBraid (k + 1 : ℕ)).jonesPolynomial +
            T (-4) * (doubleTwistBraid k).jonesPolynomial) =
          (T (-3) - T (-1)) * ((1 + T 2) * (doubleTwistBraid (k + 1 : ℕ)).jonesPolynomial) +
            T (-4) * ((1 + T 2) * (doubleTwistBraid k).jonesPolynomial) := by ring
      have hr1 : (T (-3) - T (-1)) * (-T (-1) : ℤ[T;T⁻¹]) + T (-4) = (-T (-1)) ^ 2 := by
        simp only [sub_mul, mul_neg, sq, neg_mul, neg_neg, T_mul_T]; norm_num
      have hr2 : (T (-3) - T (-1)) * (T (-3) : ℤ[T;T⁻¹]) + T (-4) = (T (-3)) ^ 2 := by
        simp only [sub_mul, sq, T_mul_T]; norm_num
      rw [hlin, h1, h0]
      calc _ = ((T (-3) - T (-1)) * (-T (-1)) + T (-4)) * (-T (-1)) ^ k *
                (-T (-5) - T (-1) - T 3) +
              ((T (-3) - T (-1)) * T (-3) + T (-4)) * (T (-3)) ^ k *
                (T 3 - T 1 - T (-3)) := by simp only [pow_succ]; ring
        _ = (-T (-1)) ^ (k + 2) * (-T (-5) - T (-1) - T 3) +
              (T (-3)) ^ (k + 2) * (T 3 - T 1 - T (-3)) := by
              rw [hr1, hr2]; simp only [pow_add]; ring

/-- Polynomial identity for the double-twist knot Jones polynomial `J_n(t)`. -/
theorem mul_jonesPoly_doubleTwistKnot (n : ℕ) :
    (1 + T 1) * jonesPoly (doubleTwistKnot n) =
      T (-3 * (n : ℤ) - 3) * (T (2 * (n : ℤ)) * (1 + T 2 + T 4) + T 3 - T 2 - 1) := by
  apply TauCeti.eval₂_C_genericUnit_sq_injective
  rw [map_mul, map_add, map_one, eval₂_C_genericUnit_sq_T, jonesPoly_def,
    (isKnot_doubleTwistKnot n).eval₂_sq_halfExponentCompress, show (2 * 1 : ℤ) = 2 by norm_num,
    doubleTwistKnot_def, show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
    mul_jonesPolynomial_doubleTwistBraid (2 * n + 1)]
  simp only [map_mul, map_add, map_sub, map_one, eval₂_C_genericUnit_sq_T]
  have hp1 : (-T (-1) : ℤ[T;T⁻¹]) ^ (2 * n + 1) = -T (-2 * (n : ℤ) - 1) := by
    rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul, T_pow]; congr 2; push_cast; ring
  have hp2 : (T (-3) : ℤ[T;T⁻¹]) ^ (2 * n + 1) = T (-6 * (n : ℤ) - 3) := by
    rw [T_pow]; congr 1; push_cast; ring
  rw [hp1, hp2]
  simp only [mul_add, mul_sub, mul_one, mul_neg, neg_mul, neg_neg, T_mul_T]
  rw [show -((2 : ℤ) * n) - 1 + -5 = -(2 * (3 * (n : ℤ))) - 2 * 3 + 2 * (2 * n) by ring,
    show -((2 : ℤ) * n) - 1 + -1 = -(2 * (3 * (n : ℤ))) - 2 * 3 + (2 * (2 * n) + 2 * 2) by ring,
    show -((2 : ℤ) * n) - 1 + 3 = -(2 * (3 * (n : ℤ))) - 2 * 3 + (2 * (2 * n) + 2 * 4) by ring,
    show -((6 : ℤ) * n) - 3 + 3 = -(2 * (3 * (n : ℤ))) - 2 * 3 + 2 * 3 by ring,
    show -((6 : ℤ) * n) - 3 + 1 = -(2 * (3 * (n : ℤ))) - 2 * 3 + 2 * 2 by ring,
    show -((6 : ℤ) * n) - 3 + -3 = -(2 * (3 * (n : ℤ))) - 2 * 3 by ring]
  ring

private lemma one_add_T_one_ne_zero : (1 + T 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← T_zero, T_apply, T_apply] at hc
  norm_num at hc

/-- Rolfsen knot `5_2 = C(2, 3)`. -/
theorem jonesPoly_doubleTwistKnot_one :
    jonesPoly (doubleTwistKnot 1) =
      T (-1) - T (-2) + 2 * T (-3) - T (-4) + T (-5) - T (-6) := by
  apply mul_left_cancel₀ one_add_T_one_ne_zero
  rw [mul_jonesPoly_doubleTwistKnot 1]
  simp only [Nat.cast_one, mul_add, mul_sub, add_mul, one_mul, mul_one, T_mul_T]; norm_num; ring

/-- Rolfsen knot `7_3 = C(4, 3)`. -/
theorem jonesPoly_doubleTwistKnot_two :
    jonesPoly (doubleTwistKnot 2) =
      T (-2) - T (-3) + 2 * T (-4) - 2 * T (-5) + 3 * T (-6) - 2 * T (-7) +
        T (-8) - T (-9) := by
  apply mul_left_cancel₀ one_add_T_one_ne_zero
  rw [mul_jonesPoly_doubleTwistKnot 2]
  simp only [Nat.cast_ofNat, mul_add, mul_sub, add_mul, one_mul, mul_one, T_mul_T]; norm_num; ring

/-- Rolfsen knot `9_3 = C(6, 3)`. -/
theorem jonesPoly_doubleTwistKnot_three :
    jonesPoly (doubleTwistKnot 3) =
      T (-3) - T (-4) + 2 * T (-5) - 2 * T (-6) + 3 * T (-7) - 3 * T (-8) +
        3 * T (-9) - 2 * T (-10) + T (-11) - T (-12) := by
  apply mul_left_cancel₀ one_add_T_one_ne_zero
  rw [mul_jonesPoly_doubleTwistKnot 3]
  simp only [Nat.cast_ofNat, mul_add, mul_sub, add_mul, one_mul, mul_one, T_mul_T]; norm_num; ring

/-! ### Theorem: Density in the Unit Circle -/

private lemma mul_evalJones_doubleTwistKnot (n : ℕ) {t : ℂ} (ht0 : t ≠ 0) :
    (1 + t) * evalJones (doubleTwistKnot n) t =
      t ^ (-3 * (n : ℤ) - 3) * (t ^ (2 * n) * (1 + t ^ 2 + t ^ 4) + t ^ 3 - t ^ 2 - 1) := by
  have h := congrArg (fun P ↦ evalLaurent P t) (mul_jonesPoly_doubleTwistKnot n)
  rw [evalLaurent_mul _ _ ht0, evalLaurent_add, evalLaurent_one, evalLaurent_T, zpow_one,
    ← evalJones_def] at h
  rw [h, evalLaurent_mul _ _ ht0, evalLaurent_T]
  congr 1
  simp only [evalLaurent_sub, evalLaurent_add, evalLaurent_mul _ _ ht0, evalLaurent_one,
    evalLaurent_T]
  rw [show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  norm_cast

/-- Exact rational closed form for `evalJones (doubleTwistKnot n) t` away from `t = 0` and
`t = -1`. -/
theorem evalJones_doubleTwistKnot_closedForm (n : ℕ) {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    evalJones (doubleTwistKnot n) t =
      t ^ (-3 * (n : ℤ) - 3) *
        ((t ^ (2 * n) * (1 + t ^ 2 + t ^ 4) + t ^ 3 - t ^ 2 - 1) / (1 + t)) := by
  have h1t : (1 : ℂ) + t ≠ 0 := fun h ↦ ht1 (by linear_combination h)
  rw [mul_div_assoc', eq_div_iff h1t]
  linear_combination mul_evalJones_doubleTwistKnot n ht0

/-- Cubic factorization used to solve `J_n(ζ) = 1` in terms of `x = ζ ^ n`. -/
theorem doubleTwist_cubic_factorization (ζ x : ℂ) :
    ζ ^ 3 * (1 + ζ) * x ^ 3 - (1 + ζ ^ 2 + ζ ^ 4) * x ^ 2 + (1 + ζ ^ 2 - ζ ^ 3) =
      (x - 1) * (ζ ^ 3 * (1 + ζ) * x ^ 2 + (ζ ^ 3 - 1 - ζ ^ 2) * (x + 1)) := by
  ring

/-- Every `n`-th root of unity `ζ ≠ -1` (with `n ≥ 1`) satisfies `J_n(ζ) = 1`. -/
theorem evalJones_doubleTwistKnot_eq_one_of_pow_eq_one {n : ℕ} {ζ : ℂ}
    (hζ1 : ζ ≠ -1) (hpow : ζ ^ n = 1) (hn : 1 ≤ n) :
    evalJones (doubleTwistKnot n) ζ = 1 := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : n ≠ 0)] at hpow; exact zero_ne_one hpow
  have h1ζ : (1 : ℂ) + ζ ≠ 0 := fun h ↦ hζ1 (by linear_combination h)
  rw [evalJones_doubleTwistKnot_closedForm n hζ0 hζ1]
  have hpow2 : ζ ^ (2 * n) = 1 := by rw [mul_comm, pow_mul, hpow, one_pow]
  have hpow3 : ζ ^ (-3 * (n : ℤ) - 3) = (ζ ^ 3)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hζ0, show -3 * (n : ℤ) = -((3 * n : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, mul_comm 3 n, pow_mul, hpow, one_pow, inv_one, one_mul,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have hfac := doubleTwist_cubic_factorization ζ (ζ ^ n)
  rw [hpow, sub_self, zero_mul] at hfac
  have hnum : ζ ^ (2 * n) * (1 + ζ ^ 2 + ζ ^ 4) + ζ ^ 3 - ζ ^ 2 - 1 = ζ ^ 3 * (1 + ζ) := by
    rw [hpow2]; linear_combination -hfac
  rw [hpow3, hnum, mul_div_cancel_right₀ _ h1ζ, inv_mul_cancel₀ (pow_ne_zero 3 hζ0)]

/-- Evaluation of `J_n(t)` at the removable singularity `t = -1`:
`J_n(-1) = (-1)^n * (6n + 1)`. -/
theorem evalJones_doubleTwistKnot_neg_one (n : ℕ) :
    evalJones (doubleTwistKnot n) (-1) = (-1 : ℂ) ^ n * (6 * (n : ℂ) + 1) := by
  let f : ℂ → ℂ := fun t ↦ evalJones (doubleTwistKnot n) t
  let N : ℂ → ℂ := fun t ↦ t ^ (2 * n) * (1 + t ^ 2 + t ^ 4) + t ^ 3 - t ^ 2 - 1
  have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
  have hderiv_lhs : HasDerivAt (fun t : ℂ ↦ (1 + t) * f t) (f (-1)) (-1) := by
    have hdiff : DifferentiableAt ℂ f (-1) :=
      (analyticOnNhd_evalJones (doubleTwistKnot n) (-1) hneg1).differentiableAt
    have h1 : HasDerivAt (fun t : ℂ ↦ (1 : ℂ) + t) 1 (-1) :=
      (hasDerivAt_id (-1 : ℂ)).const_add 1
    convert h1.mul hdiff.hasDerivAt using 1; ring
  have hN_val : N (-1) = 0 := by simp only [N, pow_mul]; norm_num
  have hderiv_N : HasDerivAt N (-(6 * (n : ℂ) + 1)) (-1) := by
    have hp1 := hasDerivAt_pow (2 * n) (-1 : ℂ)
    have hp2 : HasDerivAt (fun t : ℂ ↦ (1 : ℂ) + t ^ 2 + t ^ 4) (-6) (-1) := by
      convert ((hasDerivAt_pow 2 (-1 : ℂ)).const_add (1 : ℂ)).add (hasDerivAt_pow 4 (-1 : ℂ))
        using 1; norm_num
    have hp3 : HasDerivAt (fun t : ℂ ↦ t ^ 3) 3 (-1) := by
      convert hasDerivAt_pow 3 (-1 : ℂ) using 1; norm_num
    have hp4 : HasDerivAt (fun t : ℂ ↦ t ^ 2) (-2) (-1) := by
      convert hasDerivAt_pow 2 (-1 : ℂ) using 1; norm_num
    convert (((hp1.mul hp2).add hp3).sub hp4).sub_const (1 : ℂ) using 1
    cases n with
    | zero => norm_num
    | succ k =>
      rw [(show Odd (2 * (k + 1) - 1) from ⟨k, by omega⟩).neg_one_pow,
        (show Even (2 * (k + 1)) from ⟨k + 1, by omega⟩).neg_one_pow]; push_cast; ring
  have hderiv_rhs : HasDerivAt (fun t : ℂ ↦ t ^ (-3 * (n : ℤ) - 3) * N t)
      ((-1 : ℂ) ^ (-3 * (n : ℤ) - 3) * (-(6 * (n : ℂ) + 1))) (-1) := by
    have hmul := (hasDerivAt_zpow (-3 * (n : ℤ) - 3) (-1) (Or.inl hneg1)).mul hderiv_N
    rw [hN_val, mul_zero, zero_add] at hmul; exact hmul
  have hev : (fun t : ℂ ↦ t ^ (-3 * (n : ℤ) - 3) * N t) =ᶠ[nhds (-1 : ℂ)]
      (fun t : ℂ ↦ (1 + t) * f t) := by
    filter_upwards [(isClosed_singleton.isOpen_compl).mem_nhds hneg1] with t ht
    exact (mul_evalJones_doubleTwistKnot n ht).symm
  have heq := (hderiv_lhs.congr_of_eventuallyEq hev).unique hderiv_rhs
  have hsign : (-1 : ℂ) ^ (-3 * (n : ℤ) - 3) = -((-1 : ℂ) ^ n) := by
    rw [show -3 * (n : ℤ) - 3 = -((3 * n + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      show 3 * n + 3 = 2 * (n + 1) + (n + 1) by omega, pow_add, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_succ, mul_neg_one, inv_neg,
      neg_eq_iff_eq_neg, neg_neg]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  rw [show evalJones (doubleTwistKnot n) (-1) = f (-1) from rfl, heq, hsign]; ring

/-- For every `n ≥ 1`, `J_n(-1) ≠ 1`. -/
theorem evalJones_doubleTwistKnot_neg_one_ne_one {n : ℕ} (hn : 1 ≤ n) :
    evalJones (doubleTwistKnot n) (-1) ≠ 1 := by
  rw [evalJones_doubleTwistKnot_neg_one]
  intro h
  have hnorm := congrArg norm h
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show (6 * (n : ℂ) + 1 : ℂ) = ((6 * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For every `n ≥ 1`, the double-twist knot `K_n = C(2n, 3)` is nontrivial. -/
theorem not_markovEquiv_doubleTwistKnot_unknot {n : ℕ} (hn : 1 ≤ n) :
    ¬ MarkovEquiv (doubleTwistKnot n) ⟨0, 1⟩ := fun heq ↦ by
  have hjp : jonesPoly (doubleTwistKnot n) = 1 := by
    rw [jonesPoly_def, heq.jonesPolynomial_eq, jonesPolynomial_one_strand,
      TauCeti.halfExponentCompress_one]
  exact evalJones_doubleTwistKnot_neg_one_ne_one hn (by rw [evalJones_def, hjp, evalLaurent_one])

/-- Every root of unity other than `-1` belongs to `{t ∈ S¹ | ∃ n ≥ 1, J_n(t) = 1}`. -/
theorem rootsOfUnity_sdiff_neg_one_subset_doubleTwistUnity :
    {ζ : Circle | (∃ N : ℕ, 1 ≤ N ∧ (ζ : ℂ) ^ N = 1) ∧ (ζ : ℂ) ≠ -1} ⊆
      {t : Circle | ∃ n : ℕ, 1 ≤ n ∧ evalJones (doubleTwistKnot n) t = 1} :=
  fun _ ⟨⟨N, hN, hpow⟩, hne⟩ ↦ ⟨N, hN, evalJones_doubleTwistKnot_eq_one_of_pow_eq_one hne hpow hN⟩

/-- The set `{t ∈ S¹ | ∃ n ≥ 1, J_n(t) = 1}` is dense in the unit circle `S¹`. -/
theorem dense_doubleTwistUnity_circle :
    Dense {t : Circle | ∃ n : ℕ, 1 ≤ n ∧ evalJones (doubleTwistKnot n) t = 1} := by
  refine Dense.mono rootsOfUnity_sdiff_neg_one_subset_doubleTwistUnity ?_
  rw [Metric.dense_iff]
  intro z r hr
  let θ : ℝ := Complex.arg (z : ℂ)
  obtain ⟨δ, hδ, hdist⟩ := (Metric.continuousAt_iff.mp Circle.exp.continuous.continuousAt) r hr
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.pi / δ)
  let N : ℕ := 2 * k + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hstep : 2 * Real.pi / (N : ℝ) < δ := by
    have hkN : (k : ℝ) < (N : ℝ) := by exact_mod_cast (show k < N by omega)
    exact (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hδ).mp (lt_trans hk hkN) |> fun h ↦ by linarith)
  let m : ℤ := ⌊θ * (N : ℝ) / (2 * Real.pi)⌋
  let φ : ℝ := (m : ℝ) / (N : ℝ) * (2 * Real.pi)
  have hpow : (Circle.exp φ : ℂ) ^ N = 1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [show (N : ℂ) * (φ * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [φ]; push_cast; field_simp [hNne]]
    exact Complex.exp_int_mul_two_pi_mul_I m
  refine ⟨Circle.exp φ, ?_, ⟨⟨N, by omega, hpow⟩, fun hneg ↦ ?_⟩⟩
  · rw [Metric.mem_ball, ← Circle.exp_arg z]
    apply hdist
    rw [Real.dist_eq, abs_lt]
    have hsimp : θ * (N : ℝ) / (2 * Real.pi) * (2 * Real.pi / (N : ℝ)) = θ := by
      field_simp [h2pi_pos.ne', hNpos.ne']
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (θ * (N : ℝ) / (2 * Real.pi)))
      (div_nonneg h2pi_pos.le hNpos.le)
    have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ * (N : ℝ) / (2 * Real.pi)))
      (div_pos h2pi_pos hNpos)
    rw [hsimp] at hle hlt
    have hφ1 : (m : ℝ) * (2 * Real.pi / (N : ℝ)) = φ := by simp only [φ]; ring
    have hφ2 : ((m : ℝ) + 1) * (2 * Real.pi / (N : ℝ)) = φ + 2 * Real.pi / (N : ℝ) := by
      simp only [φ]; ring
    constructor <;> linarith
  · rw [hneg, (show Odd N from ⟨k, rfl⟩).neg_one_pow] at hpow; norm_num at hpow

end Papers.arxiv_2603_14585
