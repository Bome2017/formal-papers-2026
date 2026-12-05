module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v022a004.Defs
public import Papers.toc_v022a004.ResLinSimulation

import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Affine Sum Range Product (Lemma 4.11)

This module formalizes Lemma 4.11 of Yaroslav Alekseev, *"A Lower Bound for Polynomial Calculus
with Extension Rule"*, Theory of Computing, Vol. 22, Article 4 (2026),
`doi:10.4086/toc.2026.v022a004`.

## Main results

* `Papers.toc_v022a004.lemma_4_11_literal_plus_false`: soundness counterexample showing that the
  literal `+ k` sign in the printed statement of Lemma 4.11 (`z_k = f(x) + g(x) + k`) does not
  imply `z_0 z_1 ⋯ z_{a+b} = 0` (even with Boolean axioms and square root).
* `Papers.toc_v022a004.lemma_4_11_general` and
  `Papers.toc_v022a004.lemma_4_11_affine_sum_range`: proof of the intended `- k` version of
  Lemma 4.11 (`z_k = f(x) + g(x) - k`) in square-root-free `ΣΠΣ-PC_ℚ` via 2D dynamic programming.
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Variable-product helpers over `List.range'` -/

/-- Monomial product `∏ v ∈ vs, X v` of a list of variables. -/
noncomputable def varProd {V : Type*} (vs : List V) : MvPolynomial V ℚ :=
  (vs.map X).prod

theorem varProd_eq {V : Type*} (vs : List V) : varProd vs = (vs.map X).prod := by rfl

theorem linearEq_rhs_eq_neg_eval_zero {n : ℕ} {R : Type*} [CommRing R] (L : LinearEq n R) :
    L.rhs = -(eval 0 L.toPoly) := by
  rw [LinearEq.toPoly_eq]; simp

theorem linearEq_coeffs_eq_eval_single {n : ℕ} {R : Type*} [CommRing R] (L : LinearEq n R)
    (j : Fin n) :
    L.coeffs j = eval (Pi.single j (1 : R)) L.toPoly - eval 0 L.toPoly := by
  classical
  rw [LinearEq.toPoly_eq]
  simp [Pi.single_apply]

theorem linearEq_varEq_rhs {n : ℕ} {R : Type*} [CommRing R] (h : Fin n) (c : R) :
    (LinearEq.varEq h c).rhs = c := by
  rw [linearEq_rhs_eq_neg_eval_zero, LinearEq.toPoly_varEq]; simp

theorem linearEq_varEq_coeffs {n : ℕ} {R : Type*} [CommRing R] (h i : Fin n) (c : R) :
    (LinearEq.varEq h c).coeffs i = if i = h then 1 else 0 := by
  classical
  rw [linearEq_coeffs_eq_eval_single, LinearEq.toPoly_varEq]
  simp [Pi.single_apply, eq_comm]

theorem bvpLinearEq_rhs (n : ℕ) (R : Type*) [CommRing R] :
    (bvpLinearEq n R).rhs = -1 := by
  rw [linearEq_rhs_eq_neg_eval_zero, bvpLinearEq_toPoly, eval_bvpPoly]; simp

theorem bvpLinearEq_coeffs (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    (bvpLinearEq n R).coeffs i = (2 : R) ^ i.val := by
  classical
  rw [linearEq_coeffs_eq_eval_single, bvpLinearEq_toPoly, eval_bvpPoly, eval_bvpPoly]
  simp [Pi.single_apply]

theorem linearEq_linComb_rhs {n : ℕ} {R : Type*} [CommRing R] (α β : R) (L₁ L₂ : LinearEq n R) :
    (L₁.linComb α β L₂).rhs = α * L₁.rhs + β * L₂.rhs := by
  rw [linearEq_rhs_eq_neg_eval_zero, LinearEq.toPoly_linComb, map_add, map_mul, map_mul,
    eval_C, eval_C]
  have h1 : eval 0 L₁.toPoly = -L₁.rhs := by rw [linearEq_rhs_eq_neg_eval_zero]; ring
  have h2 : eval 0 L₂.toPoly = -L₂.rhs := by rw [linearEq_rhs_eq_neg_eval_zero]; ring
  rw [h1, h2]; ring

theorem linearEq_linComb_coeffs {n : ℕ} {R : Type*} [CommRing R] (α β : R)
    (L₁ L₂ : LinearEq n R) (j : Fin n) :
    (L₁.linComb α β L₂).coeffs j = α * L₁.coeffs j + β * L₂.coeffs j := by
  rw [linearEq_coeffs_eq_eval_single, LinearEq.toPoly_linComb]
  simp only [map_add, map_mul, eval_C]
  have h1 : eval (Pi.single j (1 : R)) L₁.toPoly - eval 0 L₁.toPoly = L₁.coeffs j :=
    (linearEq_coeffs_eq_eval_single L₁ j).symm
  have h2 : eval (Pi.single j (1 : R)) L₂.toPoly - eval 0 L₂.toPoly = L₂.coeffs j :=
    (linearEq_coeffs_eq_eval_single L₂ j).symm
  rw [← h1, ← h2]; ring

@[simp] theorem varProd_nil {V : Type*} : varProd ([] : List V) = 1 := by
  simp [varProd]

@[simp] theorem varProd_cons {V : Type*} (v : V) (vs : List V) :
    varProd (v :: vs) = X v * varProd vs := by
  simp [varProd]

@[simp] theorem varProd_append {V : Type*} (us vs : List V) :
    varProd (us ++ vs) = varProd us * varProd vs := by
  simp [varProd]

@[simp] theorem ratPolySize_varProd {V : Type*} (vs : List V) :
    ratPolySize (varProd vs) = 3 := by
  induction vs with
  | nil => simp
  | cons v vs ih => rw [varProd_cons, ratPolySize_mul_X, ih]

/-- Product `∏_{k = l}^{l + len - 1} X (v k)`. -/
noncomputable def varRangeProd {V : Type*} (v : ℕ → V) (l len : ℕ) : MvPolynomial V ℚ :=
  varProd ((List.range' l len).map v)

theorem varRangeProd_eq_varProd {V : Type*} (v : ℕ → V) (l len : ℕ) :
    varRangeProd v l len = varProd ((List.range' l len).map v) := by rfl

@[simp] theorem varRangeProd_zero {V : Type*} (v : ℕ → V) (l : ℕ) :
    varRangeProd v l 0 = 1 := by
  simp [varRangeProd]

theorem varRangeProd_succ_left {V : Type*} (v : ℕ → V) (l len : ℕ) :
    varRangeProd v l (len + 1) = X (v l) * varRangeProd v (l + 1) len := by
  simp [varRangeProd, List.range']

theorem varRangeProd_succ_right {V : Type*} (v : ℕ → V) (l len : ℕ) :
    varRangeProd v l (len + 1) = varRangeProd v l len * X (v (l + len)) := by
  simp [varRangeProd, List.range'_concat]

theorem varRangeProd_add {V : Type*} (v : ℕ → V) (l len₁ len₂ : ℕ) :
    varRangeProd v l (len₁ + len₂) = varRangeProd v l len₁ * varRangeProd v (l + len₁) len₂ := by
  induction len₁ generalizing l with
  | zero => simp
  | succ len₁ ih =>
    rw [Nat.succ_add, varRangeProd_succ_left, varRangeProd_succ_left, ih (l + 1),
      show l + 1 + len₁ = l + (len₁ + 1) by omega, mul_assoc]

theorem varRangeProd_split_one {V : Type*} (v : ℕ → V) {m k : ℕ} (hk : k < m) :
    varRangeProd v 0 m =
      X (v k) * (varRangeProd v 0 k * varRangeProd v (k + 1) (m - 1 - k)) := by
  have hm : m = k + ((m - 1 - k) + 1) := by omega
  conv_lhs => rw [hm]
  rw [varRangeProd_add, zero_add, varRangeProd_succ_left]
  ring

theorem varRangeProd_split_two {V : Type*} (v : ℕ → V) {m a b : ℕ} (hab : a < b) (hbm : b < m) :
    varRangeProd v 0 m =
      (X (v a) * X (v b)) *
        (varRangeProd v 0 a * varRangeProd v (a + 1) (b - a - 1) *
          varRangeProd v (b + 1) (m - b - 1)) := by
  rw [varRangeProd_split_one v hbm, varRangeProd_split_one v hab]
  have h1 : b - 1 - a = b - a - 1 := by omega
  have h2 : m - 1 - b = m - b - 1 := by omega
  rw [h1, h2]
  ring

@[simp] theorem ratPolySize_varRangeProd {V : Type*} (v : ℕ → V) (l len : ℕ) :
    ratPolySize (varRangeProd v l len) = 3 := by
  rw [varRangeProd_eq_varProd, ratPolySize_varProd]

/-! ### Counterexample to the literal `+ k` sign in Lemma 4.11 (`paper.md:694`) -/

/-- Literal `+ k` extension system for Lemma 4.11 with `n = 2`, `a = 1`, `b = 1`, `f = x_0`,
`g = x_1`:
* `u_0 = x_0`, `u_1 = x_0 - 1` (indices `0, 1`),
* `v_0 = x_1`, `v_1 = x_1 - 1` (indices `2, 3`),
* `z_0 = x_0 + x_1`, `z_1 = x_0 + x_1 + 1`, `z_2 = x_0 + x_1 + 2` (indices `4, 5, 6`). -/
noncomputable def lemma411LiteralPlusAxioms : List (MvPolynomial (Fin 2 ⊕ Fin 7) ℚ) :=
  let x0 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inl 0)
  let x1 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inl 1)
  let u0 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 0)
  let u1 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 1)
  let v0 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 2)
  let v1 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 3)
  let z0 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 4)
  let z1 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 5)
  let z2 : MvPolynomial (Fin 2 ⊕ Fin 7) ℚ := X (Sum.inr 6)
  [ u0 - x0, u1 - (x0 - 1),
    v0 - x1, v1 - (x1 - 1),
    z0 - (x0 + x1), z1 - (x0 + x1 + 1), z2 - (x0 + x1 + 2),
    u0 * u1, v0 * v1,
    x0 ^ 2 - x0, x1 ^ 2 - x1 ]

/-- **Source note witness (Lemma 4.11, `paper.md:694`).** With the printed `+ k` signs
`z_k = f(x) + g(x) + k`, the product `z_0 z_1 ⋯ z_{a+b}` is not derivable in `PC_ℚ` or `PC_ℚ^√`
even with Boolean axioms: at `x_0 = x_1 = 1` every hypothesis vanishes while `z_0 z_1 z_2 = 24`. -/
theorem lemma_4_11_literal_plus_false (w : Bool) (ls : List (MvPolynomial (Fin 2 ⊕ Fin 7) ℚ))
    (h : IsPCDerivation w lemma411LiteralPlusAxioms ls) :
    X (Sum.inr 4) * X (Sum.inr 5) * X (Sum.inr 6) ∉ ls := by
  let ρ : Fin 2 ⊕ Fin 7 → ℚ := fun v =>
    match v with
    | Sum.inl _ => 1
    | Sum.inr 0 => 1
    | Sum.inr 1 => 0
    | Sum.inr 2 => 1
    | Sum.inr 3 => 0
    | Sum.inr 4 => 2
    | Sum.inr 5 => 3
    | Sum.inr 6 => 4
  have hzero : ∀ p ∈ lemma411LiteralPlusAxioms, eval ρ p = 0 := by
    intro p hp
    simp only [lemma411LiteralPlusAxioms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ρ]
  intro hmem
  have hev := h.eval_eq_zero hzero _ hmem
  norm_num [ρ] at hev

/-! ### Corrected Lemma 4.11 (`z_k = f(x) + g(x) - k`) via 2D dynamic programming -/

/-- Dynamic-programming grid polynomial
`P(r, s) = (∏_{i < r} u_i) * (∏_{j < s} v_j) * (∏_{k = r + s}^{a + b} z_k)`. -/
private noncomputable def dpPoly {V : Type*} (u v z : ℕ → V) (a b r s : ℕ) :
    MvPolynomial V ℚ :=
  varRangeProd u 0 r * varRangeProd v 0 s * varRangeProd z (r + s) (a + b + 1 - (r + s))

private theorem dpPoly_zero_zero {V : Type*} (u v z : ℕ → V) (a b : ℕ) :
    dpPoly u v z a b 0 0 = varRangeProd z 0 (a + b + 1) := by
  simp [dpPoly]

/-- Single DP cell step: derive `dpPoly u v z a b r s` from `dpPoly u v z a b (r + 1) s`,
`dpPoly u v z a b r (s + 1)`, and the three extension axioms at `r`, `s`, and `r + s`. -/
private theorem dp_cell_step {V : Type*} {w : Bool} {Γ ls : List (MvPolynomial V ℚ)}
    (h : IsPCDerivation w Γ ls) (F G : MvPolynomial V ℚ) (u v z : ℕ → V)
    {a b r s B : ℕ} (hr : r ≤ a) (hs : s ≤ b)
    (h1 : dpPoly u v z a b (r + 1) s ∈ ls) (h2 : dpPoly u v z a b r (s + 1) ∈ ls)
    (hax_u : X (u r) - (F - C (r : ℚ)) ∈ Γ)
    (hax_v : X (v s) - (G - C (s : ℚ)) ∈ Γ)
    (hax_z : X (z (r + s)) - (F + G - C ((r + s : ℕ) : ℚ)) ∈ Γ)
    (hBu : ratPolySize (X (u r) - (F - C (r : ℚ))) ≤ B)
    (hBv : ratPolySize (X (v s) - (G - C (s : ℚ))) ≤ B)
    (hBz : ratPolySize (X (z (r + s)) - (F + G - C ((r + s : ℕ) : ℚ))) ≤ B) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧ dpPoly u v z a b r s ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 20 * B + 350 * (a + b) + 1500 := by
  let axU := X (u r) - (F - C (r : ℚ))
  let axV := X (v s) - (G - C (s : ℚ))
  let axZ := X (z (r + s)) - (F + G - C ((r + s : ℕ) : ℚ))
  let d1 := axZ :: ls
  have hd1 : IsPCDerivation w Γ d1 := h.mem hax_z
  let d2 := axU :: d1
  have hd2 : IsPCDerivation w Γ d2 := hd1.mem hax_u
  let d3 := axV :: d2
  have hd3 : IsPCDerivation w Γ d3 := hd2.mem hax_v
  let T1 := C (1 : ℚ) * axZ + C (-1 : ℚ) * axU
  let d4 := T1 :: d3
  have hd4 : IsPCDerivation w Γ d4 :=
    hd3.linear 1 (-1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  let E : MvPolynomial V ℚ := X (z (r + s)) - X (u r) - X (v s)
  have hE_eq : C (1 : ℚ) * T1 + C (-1 : ℚ) * axV = E := by
    simp only [T1, E, axU, axV, axZ, map_one, one_mul, map_neg, neg_mul, Nat.cast_add, map_add]
    ring
  let d5 := E :: d4
  have hd5 : IsPCDerivation w Γ d5 := by
    dsimp only [d5]; rw [← hE_eq]
    exact hd4.linear 1 (-1) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  let vs : List V :=
    (List.range' 0 r).map u ++ (List.range' 0 s).map v ++
      (List.range' (r + s + 1) (a + b - (r + s))).map z
  have hvs_len : vs.length = a + b := by
    simp only [vs, List.length_append, List.length_map, List.length_range']
    omega
  obtain ⟨d6, hd6, hsub6, hME, hsz6⟩ := exists_pc_mul_varList hd5 List.mem_cons_self vs
  have hM_eq : (vs.map X).prod =
      varRangeProd u 0 r * varRangeProd v 0 s * varRangeProd z (r + s + 1) (a + b - (r + s)) := by
    simp only [vs, List.map_append, List.prod_append, varRangeProd, varProd]
  have hmem_d5 : ∀ q ∈ ls, q ∈ d5 := fun q hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))
  have hdp_u : dpPoly u v z a b (r + 1) s = (vs.map X).prod * X (u r) := by
    rw [hM_eq, dpPoly, varRangeProd_succ_right, zero_add]
    have hidx : r + 1 + s = r + s + 1 := by omega
    have hlen : a + b + 1 - (r + s + 1) = a + b - (r + s) := by omega
    rw [hidx, hlen]
    ring
  have hdp_v : dpPoly u v z a b r (s + 1) = (vs.map X).prod * X (v s) := by
    rw [hM_eq, dpPoly, varRangeProd_succ_right, zero_add]
    have hidx : r + (s + 1) = r + s + 1 := by omega
    have hlen : a + b + 1 - (r + s + 1) = a + b - (r + s) := by omega
    rw [hidx, hlen]
    ring
  have hdp_z : dpPoly u v z a b r s = (vs.map X).prod * X (z (r + s)) := by
    rw [hM_eq, dpPoly]
    have hlen : a + b + 1 - (r + s) = (a + b - (r + s)) + 1 := by omega
    rw [hlen, varRangeProd_succ_left]
    ring
  let step1 : MvPolynomial V ℚ := (vs.map X).prod * (X (z (r + s)) - X (v s))
  have hstep1_eq : C (1 : ℚ) * ((vs.map X).prod * E) + C (1 : ℚ) * dpPoly u v z a b (r + 1) s =
      step1 := by
    rw [hdp_u]
    simp only [E, step1, map_one, one_mul]
    ring
  let d7 := step1 :: d6
  have hd7 : IsPCDerivation w Γ d7 := by
    dsimp only [d7]; rw [← hstep1_eq]
    exact hd6.linear 1 1 hME (hsub6 (hmem_d5 _ h1))
  have hstep2_eq : C (1 : ℚ) * step1 + C (1 : ℚ) * dpPoly u v z a b r (s + 1) =
      dpPoly u v z a b r s := by
    rw [hdp_v, hdp_z]
    simp only [step1, map_one, one_mul]
    ring
  let d8 := dpPoly u v z a b r s :: d7
  have hd8 : IsPCDerivation w Γ d8 := by
    dsimp only [d8]; rw [← hstep2_eq]
    exact hd7.linear 1 1 List.mem_cons_self
      (List.mem_cons_of_mem _ (hsub6 (hmem_d5 _ h2)))
  refine ⟨d8, hd8, fun q hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub6 (hmem_d5 q hq))),
    List.mem_cons_self, ?_⟩
  have hsz_T1 : ratPolySize T1 ≤ 14 * B := by
    dsimp only [T1]
    have ha := ratPolySize_add_le (C (1 : ℚ) * axZ) (C (-1 : ℚ) * axU)
    have h1' : ratPolySize (C (1 : ℚ) * axZ) ≤ B := by rw [map_one, one_mul]; exact hBz
    have h2' : ratPolySize (C (-1 : ℚ) * axU) ≤ B := by
      have : C (-1 : ℚ) * axU = -axU := by simp
      rw [this, ratPolySize_neg]
      exact hBu
    omega
  have hsz_E : ratPolySize E ≤ 315 := by
    dsimp only [E]
    have h1' := ratPolySize_sub_le (X (z (r + s)) - X (u r)) (X (v s))
    have h2' := ratPolySize_sub_le (X (z (r + s))) (X (u r))
    simp only [ratPolySize_X] at h1' h2'
    omega
  have hsz_step1 : ratPolySize step1 ≤ 42 := by
    have hsub : ratPolySize (X (z (r + s)) - X (v s)) ≤ 42 := by
      have h1' := ratPolySize_sub_le (X (z (r + s))) (X (v s))
      simp only [ratPolySize_X] at h1'
      omega
    have hprod_sz : ∀ (us : List V) (q : MvPolynomial V ℚ),
        ratPolySize ((us.map X).prod * q) = ratPolySize q := by
      intro us q
      induction us with
      | nil => simp
      | cons w₀ us ihu => rw [List.map_cons, List.prod_cons, mul_assoc, ratPolySize_mul_X, ihu]
    simpa [step1, hprod_sz] using hsub
  have hsz_dp : ratPolySize (dpPoly u v z a b r s) = 3 := by
    rw [hdp_z]
    have hprod_sz : ∀ (us : List V) (q : MvPolynomial V ℚ),
        ratPolySize ((us.map X).prod * q) = ratPolySize q := by
      intro us q
      induction us with
      | nil => simp
      | cons w₀ us ihu => rw [List.map_cons, List.prod_cons, mul_assoc, ratPolySize_mul_X, ihu]
    rw [hprod_sz, ratPolySize_X]
  have hsz_axU : ratPolySize axU ≤ B := hBu
  have hsz_axV : ratPolySize axV ≤ B := hBv
  have hsz_axZ : ratPolySize axZ ≤ B := hBz
  simp only [d8, d7, ratProofSize_cons, hsz_dp]
  simp only [d5, d4, d3, d2, d1, ratProofSize_cons, hvs_len] at hsz6
  have hmul : (a + b) * ratPolySize E ≤ (a + b) * 315 := Nat.mul_le_mul_left _ hsz_E
  omega

/-- General form of corrected Lemma 4.11 over any two polynomials `F, G : MvPolynomial V ℚ`. -/
theorem lemma_4_11_general {V : Type*} {w : Bool} {Γ ls : List (MvPolynomial V ℚ)}
    (h : IsPCDerivation w Γ ls) (F G : MvPolynomial V ℚ) (u v z : ℕ → V) (a b B : ℕ)
    (hu_prod : varRangeProd u 0 (a + 1) ∈ ls)
    (hv_prod : varRangeProd v 0 (b + 1) ∈ ls)
    (hax_u : ∀ r ≤ a, X (u r) - (F - C (r : ℚ)) ∈ Γ)
    (hax_v : ∀ s ≤ b, X (v s) - (G - C (s : ℚ)) ∈ Γ)
    (hax_z : ∀ k ≤ a + b, X (z k) - (F + G - C (k : ℚ)) ∈ Γ)
    (hBu : ∀ r ≤ a, ratPolySize (X (u r) - (F - C (r : ℚ))) ≤ B)
    (hBv : ∀ s ≤ b, ratPolySize (X (v s) - (G - C (s : ℚ))) ≤ B)
    (hBz : ∀ k ≤ a + b, ratPolySize (X (z k) - (F + G - C (k : ℚ))) ≤ B) :
    ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧ varRangeProd z 0 (a + b + 1) ∈ ls' ∧
      ratProofSize ls' ≤
        ratProofSize ls + (a + 2) * (b + 2) * (20 * B + 350 * (a + b) + 1600) := by
  let cellCost : ℕ := 20 * B + 350 * (a + b) + 1600
  -- Boundary helper for row `r = a + 1`.
  have hrow_base :
      ∃ ls₀, IsPCDerivation w Γ ls₀ ∧ ls ⊆ ls₀ ∧
        (∀ s ≤ b + 1, dpPoly u v z a b (a + 1) s ∈ ls₀) ∧
        ratProofSize ls₀ ≤ ratProofSize ls + (b + 2) * cellCost := by
    suffices haux : ∀ t ≤ b + 2,
        ∃ ls₀, IsPCDerivation w Γ ls₀ ∧ ls ⊆ ls₀ ∧
          (∀ s < t, dpPoly u v z a b (a + 1) s ∈ ls₀) ∧
          ratProofSize ls₀ ≤ ratProofSize ls + t * cellCost by
      obtain ⟨ls₀, h₀, hsub₀, hall₀, hsz₀⟩ := haux (b + 2) le_rfl
      exact ⟨ls₀, h₀, hsub₀, fun s hs => hall₀ s (by omega), hsz₀⟩
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨ls, h, List.Subset.refl _, fun s hs => absurd hs (Nat.not_lt_zero s), by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨ls₁, h₁, hsub₁, hall₁, hsz₁⟩ := ih (by omega)
      let vs : List V :=
        (List.range' 0 t).map v ++ (List.range' (a + 1 + t) (a + b + 1 - (a + 1 + t))).map z
      have hvs_len : vs.length ≤ a + b + 1 := by
        simp only [vs, List.length_append, List.length_map, List.length_range']
        omega
      obtain ⟨ls₂, h₂, hsub₂, hmem₂, hsz₂⟩ :=
        exists_pc_mul_varList h₁ (hsub₁ hu_prod) vs
      have hdp_eq : (vs.map X).prod * varRangeProd u 0 (a + 1) = dpPoly u v z a b (a + 1) t := by
        simp only [vs, List.map_append, List.prod_append, dpPoly, varRangeProd, varProd]
        ring
      refine ⟨ls₂, h₂, List.Subset.trans hsub₁ hsub₂, fun s hs => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact hsub₂ (hall₁ s hlt)
        · exact hdp_eq ▸ hmem₂
      · rw [ratPolySize_varRangeProd] at hsz₂
        have h1 : vs.length * 3 ≤ cellCost := by simp only [cellCost]; omega
        rw [Nat.succ_mul]
        omega
  -- Outer induction on `r' ≤ a + 1`, computing row `r = a + 1 - r'`.
  have hrows : ∀ r' ≤ a + 1,
      ∃ ls', IsPCDerivation w Γ ls' ∧ ls ⊆ ls' ∧
        (∀ s ≤ b + 1, dpPoly u v z a b (a + 1 - r') s ∈ ls') ∧
        ratProofSize ls' ≤ ratProofSize ls + (r' + 1) * (b + 2) * cellCost := by
    intro r'
    induction r' with
    | zero =>
      intro _
      simpa using hrow_base
    | succ r' ih =>
      intro hr'
      obtain ⟨ls₁, h₁, hsub₁, hprev, hsz₁⟩ := ih (by omega)
      let r := a - r'
      have hr_eq : a + 1 - (r' + 1) = r := by omega
      have hr_succ : r + 1 = a + 1 - r' := by omega
      have hr_le : r ≤ a := by omega
      -- Inner induction on `s' ≤ b + 1`, computing columns `s = b + 1 - s' .. b + 1`.
      have hcols : ∀ s' ≤ b + 1,
          ∃ ls₂, IsPCDerivation w Γ ls₂ ∧ ls₁ ⊆ ls₂ ∧
            (∀ s, b + 1 - s' ≤ s → s ≤ b + 1 → dpPoly u v z a b r s ∈ ls₂) ∧
            ratProofSize ls₂ ≤ ratProofSize ls₁ + (s' + 1) * cellCost := by
        intro s'
        induction s' with
        | zero =>
          intro _
          let vs : List V :=
            (List.range' 0 r).map u ++ (List.range' (r + (b + 1)) (a + b + 1 - (r + (b + 1)))).map z
          have hvs_len : vs.length ≤ a + b + 1 := by
            simp only [vs, List.length_append, List.length_map, List.length_range']
            omega
          obtain ⟨ls₂, h₂, hsub₂, hmem₂, hsz₂⟩ :=
            exists_pc_mul_varList h₁ (hsub₁ hv_prod) vs
          have hdp_eq :
              (vs.map X).prod * varRangeProd v 0 (b + 1) = dpPoly u v z a b r (b + 1) := by
            simp only [vs, List.map_append, List.prod_append, dpPoly, varRangeProd, varProd]
            ring
          refine ⟨ls₂, h₂, hsub₂, fun s hs1 hs2 => ?_, ?_⟩
          · have hsb : s = b + 1 := by omega
            subst hsb
            exact hdp_eq ▸ hmem₂
          · rw [ratPolySize_varRangeProd] at hsz₂
            have h1 : vs.length * 3 ≤ cellCost := by simp only [cellCost]; omega
            omega
        | succ s' ihs =>
          intro hs'
          obtain ⟨ls₂, h₂, hsub₂, hcol_prev, hsz₂⟩ := ihs (by omega)
          let s := b - s'
          have hs_eq : b + 1 - (s' + 1) = s := by omega
          have hs_succ : s + 1 = b + 1 - s' := by omega
          have hs_le : s ≤ b := by omega
          have h_down : dpPoly u v z a b (r + 1) s ∈ ls₂ := by
            rw [hr_succ]; exact hsub₂ (hprev s (by omega))
          have h_right : dpPoly u v z a b r (s + 1) ∈ ls₂ :=
            hcol_prev (s + 1) (by omega) (by omega)
          obtain ⟨ls₃, h₃, hsub₃, hcell, hsz₃⟩ :=
            dp_cell_step h₂ F G u v z hr_le hs_le h_down h_right
              (hax_u r hr_le) (hax_v s hs_le) (hax_z (r + s) (by omega))
              (hBu r hr_le) (hBv s hs_le) (hBz (r + s) (by omega))
          refine ⟨ls₃, h₃, List.Subset.trans hsub₂ hsub₃, fun j hj1 hj2 => ?_, ?_⟩
          · rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
            · exact hs_eq ▸ hcell
            · exact hsub₃ (hcol_prev j (by omega) hj2)
          · have hstep_le : 20 * B + 350 * (a + b) + 1500 ≤ cellCost := by
              simp only [cellCost]; omega
            have hmul : (s' + 1 + 1) * cellCost = (s' + 1) * cellCost + cellCost := by ring
            omega
      obtain ⟨ls₂, h₂, hsub₂, hrow_done, hsz₂⟩ := hcols (b + 1) le_rfl
      refine ⟨ls₂, h₂, List.Subset.trans hsub₁ hsub₂, fun s hs => ?_, ?_⟩
      · rw [hr_eq]
        exact hrow_done s (by omega) hs
      · have hmul : (r' + 1 + 1) * (b + 2) * cellCost =
            (r' + 1) * (b + 2) * cellCost + (b + 1 + 1) * cellCost := by ring
        omega
  obtain ⟨ls', h', hsub', hall', hsz'⟩ := hrows (a + 1) le_rfl
  refine ⟨ls', h', hsub', ?_, ?_⟩
  · have h0 := hall' 0 (Nat.zero_le _)
    simpa [Nat.sub_self, dpPoly_zero_zero] using h0
  · exact hsz'

/-- **Lemma 4.11 (corrected `- k` statement, `ΣΠΣ-PC_ℚ`).** Given affine forms `f, g` over `ℚ`
with extension variables `u_i = f(x) - i` (`0 ≤ i ≤ a`), `v_j = g(x) - j` (`0 ≤ j ≤ b`),
`z_k = f(x) + g(x) - k` (`0 ≤ k ≤ a + b`), and derived products `∏ u_i = 0`, `∏ v_j = 0`,
one can derive `∏ z_k = 0` in square-root-free `ΣΠΣ-PC_ℚ` of polynomial size. -/
theorem lemma_4_11_affine_sum_range {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation false Γ ls) (f g : AffineForm n ℚ)
    (u v z : ℕ → Fin m) (a b : ℕ)
    (hu_prod : varRangeProd (fun i => Sum.inr (u i)) 0 (a + 1) ∈ ls)
    (hv_prod : varRangeProd (fun j => Sum.inr (v j)) 0 (b + 1) ∈ ls)
    (hax_u : ∀ r ≤ a,
      X (Sum.inr (u r)) - (rename Sum.inl f.toPoly - C (r : ℚ)) ∈ Γ)
    (hax_v : ∀ s ≤ b,
      X (Sum.inr (v s)) - (rename Sum.inl g.toPoly - C (s : ℚ)) ∈ Γ)
    (hax_z : ∀ k ≤ a + b,
      X (Sum.inr (z k)) - (rename Sum.inl (f.toPoly + g.toPoly) - C (k : ℚ)) ∈ Γ) :
    ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
      varRangeProd (fun k => Sum.inr (z k)) 0 (a + b + 1) ∈ ls' ∧
      ratProofSize ls' ≤
        ratProofSize ls +
          (a + 2) * (b + 2) *
            (50000 * (ratPolySize f.toPoly + ratPolySize g.toPoly + a + b + 1)) := by
  let F : MvPolynomial (Fin n ⊕ Fin m) ℚ := rename Sum.inl f.toPoly
  let G : MvPolynomial (Fin n ⊕ Fin m) ℚ := rename Sum.inl g.toPoly
  have hF_sz : ratPolySize F = ratPolySize f.toPoly := ratPolySize_rename Sum.inl_injective _
  have hG_sz : ratPolySize G = ratPolySize g.toPoly := ratPolySize_rename Sum.inl_injective _
  have hrat_nat : ∀ k : ℕ, ratSize (k : ℚ) ≤ k + 3 := by
    intro k
    have h1 : ratSize (k : ℚ) = intBinSize (k : ℤ) + 1 := by
      simpa using ratSize_intCast (k : ℤ)
    have h2 : intBinSize (k : ℤ) ≤ intUnarySize (k : ℤ) := intBinSize_le_intUnarySize _
    have h3 : intUnarySize (k : ℤ) = k + 1 := by
      rw [intUnarySize_eq_one_add_natAbs, Int.natAbs_natCast]; omega
    omega
  let B : ℕ := 400 * (ratPolySize f.toPoly + ratPolySize g.toPoly + a + b + 5)
  have hBu : ∀ r ≤ a, ratPolySize (X (Sum.inr (u r)) - (F - C (r : ℚ))) ≤ B := by
    intro r hr
    have h1 := ratPolySize_sub_le (X (Sum.inr (u r))) (F - C (r : ℚ))
    have h2 := ratPolySize_sub_le F (C (r : ℚ))
    have h3 := ratPolySize_C_le (V := Fin n ⊕ Fin m) (r : ℚ)
    have h4 := hrat_nat r
    rw [ratPolySize_X] at h1
    omega
  have hBv : ∀ s ≤ b, ratPolySize (X (Sum.inr (v s)) - (G - C (s : ℚ))) ≤ B := by
    intro s hs
    have h1 := ratPolySize_sub_le (X (Sum.inr (v s))) (G - C (s : ℚ))
    have h2 := ratPolySize_sub_le G (C (s : ℚ))
    have h3 := ratPolySize_C_le (V := Fin n ⊕ Fin m) (s : ℚ)
    have h4 := hrat_nat s
    rw [ratPolySize_X] at h1
    omega
  have hBz : ∀ k ≤ a + b, ratPolySize (X (Sum.inr (z k)) - (F + G - C (k : ℚ))) ≤ B := by
    intro k hk
    have h1 := ratPolySize_sub_le (X (Sum.inr (z k))) (F + G - C (k : ℚ))
    have h2 := ratPolySize_sub_le (F + G) (C (k : ℚ))
    have h3 := ratPolySize_add_le F G
    have h4 := ratPolySize_C_le (V := Fin n ⊕ Fin m) (k : ℚ)
    have h5 := hrat_nat k
    rw [ratPolySize_X] at h1
    omega
  have hax_z' : ∀ k ≤ a + b, X (Sum.inr (z k)) - (F + G - C (k : ℚ)) ∈ Γ := by
    intro k hk
    simpa [F, G, map_add] using hax_z k hk
  obtain ⟨ls', h', hsub', hmem', hsz'⟩ :=
    lemma_4_11_general h F G (fun i => Sum.inr (u i)) (fun j => Sum.inr (v j))
      (fun k => Sum.inr (z k)) a b B hu_prod hv_prod hax_u hax_v hax_z' hBu hBv hBz
  refine ⟨ls', h', hsub', hmem', ?_⟩
  have hcoef : 20 * B + 350 * (a + b) + 1600 ≤
      50000 * (ratPolySize f.toPoly + ratPolySize g.toPoly + a + b + 1) := by
    have hf1 := one_le_ratPolySize f.toPoly
    have hg1 := one_le_ratPolySize g.toPoly
    simp only [B]; omega
  exact hsz'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left ((a + 2) * (b + 2)) hcoef) _)

end Papers.toc_v022a004
