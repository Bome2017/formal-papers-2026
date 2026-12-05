module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Horvat, Alen Orbanić, Iztok Kavkler,
   "Completing the rank identity for Hadamard powers of Euclidean distance matrices",
   arXiv:2607.09671v1, https://arxiv.org/abs/2607.09671v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2607_09671.KelvinLift

/-!
# Kernel Polynomial, Trinomial Expansion, and Monomial Identities

Formalises the two-variable polynomial kernel `K(x, y) = (‖x‖^2 - 2 x^T y + ‖y‖^2)^n`, its
evaluation to `D^{(n)}`, the trinomial expansion `\label{eq:trinomial}`, the multinomial
expansion of `(x^T y)^b`, and the monomial expansion of `‖x‖^{2m} x^ρ` via `halvesMultinomial`.

## Main declarations

* **Kernel polynomial**:
  `Papers.«arxiv-2607.09671».inlVar`, `Papers.«arxiv-2607.09671».inrVar`,
  `Papers.«arxiv-2607.09671».inlMap`, `Papers.«arxiv-2607.09671».inrMap`,
  `Papers.«arxiv-2607.09671».xyInnerPoly`, `Papers.«arxiv-2607.09671».kernelSqPoly`,
  `Papers.«arxiv-2607.09671».kernelPoly`, `Papers.«arxiv-2607.09671».eval_kernelSqPoly_coe`,
  `Papers.«arxiv-2607.09671».eval_kernelPoly_coe`,
  `Papers.«arxiv-2607.09671».eval_kernelPoly_eq_edmHadamardPow`.
* **Trinomial and monomial expansion**:
  `Papers.«arxiv-2607.09671».trinomialCoeff`,
  `Papers.«arxiv-2607.09671».kernelPoly_eq_trinomial`,
  `Papers.«arxiv-2607.09671».xyInnerPoly_pow`,
  `Papers.«arxiv-2607.09671».halvesMultinomial`,
  `Papers.«arxiv-2607.09671».coeff_normSqPoly_pow_mul_monomial`,
  `Papers.«arxiv-2607.09671».normSqPoly_pow_mul_monomial`.

## Source correspondence

* `paper.tex`:
  - Section 3.2 (`\label{sec:factorisation}`, `\label{eq:trinomial}`):
    `Papers.«arxiv-2607.09671».kernelPoly`,
    `Papers.«arxiv-2607.09671».eval_kernelPoly_eq_edmHadamardPow`,
    `Papers.«arxiv-2607.09671».kernelPoly_eq_trinomial`,
    `Papers.«arxiv-2607.09671».xyInnerPoly_pow`,
    `Papers.«arxiv-2607.09671».halvesMultinomial`,
    `Papers.«arxiv-2607.09671».normSqPoly_pow_mul_monomial`.
-/

public section

namespace Papers.arxiv_2607_09671

section KernelPolynomial

/-- The `i`-th first-argument variable `x_i` in `ℝ[x_1, ..., x_d, y_1, ..., y_d]`. -/
noncomputable def inlVar (d : ℕ) (i : Fin d) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.X (Sum.inl i)

theorem inlVar_def (d : ℕ) (i : Fin d) :
    inlVar d i = MvPolynomial.X (Sum.inl i) :=
  (rfl)

/-- The `i`-th second-argument variable `y_i` in `ℝ[x_1, ..., x_d, y_1, ..., y_d]`. -/
noncomputable def inrVar (d : ℕ) (i : Fin d) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.X (Sum.inr i)

theorem inrVar_def (d : ℕ) (i : Fin d) :
    inrVar d i = MvPolynomial.X (Sum.inr i) :=
  (rfl)

/-- Algebra embedding sending `p(x)` into `ℝ[x, y]` via the first `d` variables. -/
noncomputable def inlMap (d : ℕ) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.rename Sum.inl

theorem inlMap_def (d : ℕ) :
    inlMap d = MvPolynomial.rename (R := ℝ) Sum.inl :=
  (rfl)

/-- Algebra embedding sending `p(y)` into `ℝ[x, y]` via the second `d` variables. -/
noncomputable def inrMap (d : ℕ) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.rename Sum.inr

theorem inrMap_def (d : ℕ) :
    inrMap d = MvPolynomial.rename (R := ℝ) Sum.inr :=
  (rfl)

@[simp]
theorem inlMap_X (d : ℕ) (i : Fin d) : inlMap d (MvPolynomial.X i) = inlVar d i := by
  rw [inlMap_def, inlVar_def, MvPolynomial.rename_X]

@[simp]
theorem inrMap_X (d : ℕ) (i : Fin d) : inrMap d (MvPolynomial.X i) = inrVar d i := by
  rw [inrMap_def, inrVar_def, MvPolynomial.rename_X]

/-- The inner-product polynomial `∑ i : Fin d, x_i * y_i`. -/
noncomputable def xyInnerPoly (d : ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  ∑ i : Fin d, inlVar d i * inrVar d i

theorem xyInnerPoly_def (d : ℕ) :
    xyInnerPoly d = ∑ i : Fin d, inlVar d i * inrVar d i :=
  (rfl)

/-- The squared-distance polynomial `‖x‖^2 - 2 x^T y + ‖y‖^2`. -/
noncomputable def kernelSqPoly (d : ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  inlMap d (normSqPoly d) - 2 * xyInnerPoly d + inrMap d (normSqPoly d)

theorem kernelSqPoly_def (d : ℕ) :
    kernelSqPoly d = inlMap d (normSqPoly d) - 2 * xyInnerPoly d + inrMap d (normSqPoly d) :=
  (rfl)

/-- The kernel polynomial `K(x, y) = (‖x‖^2 - 2 x^T y + ‖y‖^2)^n`. -/
noncomputable def kernelPoly (d n : ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  kernelSqPoly d ^ n

theorem kernelPoly_def (d n : ℕ) : kernelPoly d n = kernelSqPoly d ^ n :=
  (rfl)

@[simp]
theorem eval_inlVar {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    MvPolynomial.eval (Sum.elim x y) (inlVar d i) = x i := by
  rw [inlVar_def, MvPolynomial.eval_X, Sum.elim_inl]

@[simp]
theorem eval_inrVar {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    MvPolynomial.eval (Sum.elim x y) (inrVar d i) = y i := by
  rw [inrVar_def, MvPolynomial.eval_X, Sum.elim_inr]

@[simp]
theorem eval_inlMap {d : ℕ} (x y : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval (Sum.elim x y) (inlMap d p) = MvPolynomial.eval x p := by
  rw [inlMap_def, MvPolynomial.eval_rename]
  rfl

@[simp]
theorem eval_inrMap {d : ℕ} (x y : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval (Sum.elim x y) (inrMap d p) = MvPolynomial.eval y p := by
  rw [inrMap_def, MvPolynomial.eval_rename]
  rfl

@[simp]
theorem eval_xyInnerPoly {d : ℕ} (x y : Fin d → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (xyInnerPoly d) = ∑ i : Fin d, x i * y i := by
  rw [xyInnerPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

theorem eval_xyInnerPoly_coe {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (Sum.elim (WithLp.ofLp x) (WithLp.ofLp y)) (xyInnerPoly d) =
      ∑ i : Fin d, x i * y i :=
  eval_xyInnerPoly (WithLp.ofLp x) (WithLp.ofLp y)

@[simp]
theorem eval_kernelSqPoly {d : ℕ} (x y : Fin d → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (kernelSqPoly d) =
      (∑ i : Fin d, x i ^ 2) - 2 * (∑ i : Fin d, x i * y i) + ∑ i : Fin d, y i ^ 2 := by
  rw [kernelSqPoly_def, map_add, map_sub, map_mul, map_ofNat]
  simp

theorem eval_kernelSqPoly_coe {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (Sum.elim (WithLp.ofLp x) (WithLp.ofLp y)) (kernelSqPoly d) =
      ‖x - y‖ ^ 2 := by
  rw [kernelSqPoly_def, map_add, map_sub, map_mul, map_ofNat, eval_inlMap, eval_inrMap,
    eval_normSqPoly_coe, eval_normSqPoly_coe, eval_xyInnerPoly_coe, euclidean_norm_sub_sq_eq]

@[simp]
theorem eval_kernelPoly {d n : ℕ} (x y : Fin d → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (kernelPoly d n) =
      ((∑ i : Fin d, x i ^ 2) - 2 * (∑ i : Fin d, x i * y i) + ∑ i : Fin d, y i ^ 2) ^ n := by
  rw [kernelPoly_def, map_pow, eval_kernelSqPoly]

theorem eval_kernelPoly_coe {d n : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (Sum.elim (WithLp.ofLp x) (WithLp.ofLp y)) (kernelPoly d n) =
      ‖x - y‖ ^ (2 * n) := by
  rw [kernelPoly_def, map_pow, eval_kernelSqPoly_coe, ← pow_mul]

/-- Evaluating `kernelPoly d n` at `(X i, X j)` recovers `edmHadamardPow X n i j`. -/
theorem eval_kernelPoly_eq_edmHadamardPow {m d n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin d))
    (i j : Fin m) :
    MvPolynomial.eval (Sum.elim (WithLp.ofLp (X i)) (WithLp.ofLp (X j))) (kernelPoly d n) =
      edmHadamardPow X n i j := by
  rw [eval_kernelPoly_coe, edmHadamardPow_apply_pow_two_mul]

end KernelPolynomial

section TrinomialExpansion

/-- The trinomial coefficient `(a + b + c)! / (a! * b! * c!)`. -/
def trinomialCoeff (a b c : ℕ) : ℕ :=
  Nat.multinomial Finset.univ ![a, b, c]

theorem trinomialCoeff_def (a b c : ℕ) :
    trinomialCoeff a b c = Nat.multinomial Finset.univ ![a, b, c] :=
  (rfl)

theorem trinomialCoeff_eq_multinomial (a b c : ℕ) :
    trinomialCoeff a b c = Nat.multinomial Finset.univ ![a, b, c] :=
  (rfl)

theorem trinomialCoeff_spec (a b c : ℕ) :
    Nat.factorial a * Nat.factorial b * Nat.factorial c * trinomialCoeff a b c =
      Nat.factorial (a + b + c) := by
  rw [trinomialCoeff_def]
  have h := Nat.multinomial_spec Finset.univ ![a, b, c]
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using h

theorem trinomialCoeff_eq_factorial_div (a b c : ℕ) :
    trinomialCoeff a b c =
      Nat.factorial (a + b + c) / (Nat.factorial a * Nat.factorial b * Nat.factorial c) := by
  have hpos : Nat.factorial a * Nat.factorial b * Nat.factorial c ≠ 0 := by positivity
  exact Nat.eq_div_of_mul_eq_right hpos (trinomialCoeff_spec a b c)

theorem trinomialCoeff_pos (a b c : ℕ) : 0 < trinomialCoeff a b c :=
  Nat.multinomial_pos _ _

theorem trinomialCoeff_cast_eq_div (a b c : ℕ) :
    (trinomialCoeff a b c : ℝ) =
      (Nat.factorial (a + b + c) : ℝ) /
        ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ)) := by
  have hpos : (Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ) ≠ 0 := by
    positivity
  rw [eq_div_iff hpos, mul_comm]
  exact_mod_cast trinomialCoeff_spec a b c

theorem trinomialCoeff_comm_ac (a b c : ℕ) :
    trinomialCoeff a b c = trinomialCoeff c b a := by
  have hpos : Nat.factorial a * Nat.factorial b * Nat.factorial c ≠ 0 := by positivity
  apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hpos)
  calc
    Nat.factorial a * Nat.factorial b * Nat.factorial c * trinomialCoeff a b c
      = Nat.factorial (a + b + c) := trinomialCoeff_spec a b c
    _ = Nat.factorial (c + b + a) := by congr 1; omega
    _ = Nat.factorial c * Nat.factorial b * Nat.factorial a * trinomialCoeff c b a :=
        (trinomialCoeff_spec c b a).symm
    _ = Nat.factorial a * Nat.factorial b * Nat.factorial c * trinomialCoeff c b a := by ring

/-- Trinomial expansion of `kernelPoly d n`. -/
theorem kernelPoly_eq_trinomial (d n : ℕ) :
    kernelPoly d n = ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n,
      ((trinomialCoeff (f 0) (f 1) (f 2) : ℝ) * (-2 : ℝ) ^ f 1) •
        (inlMap d (normSqPoly d) ^ f 0 * xyInnerPoly d ^ f 1 * inrMap d (normSqPoly d) ^ f 2) := by
  let t : Fin 3 → MvPolynomial (Fin d ⊕ Fin d) ℝ :=
    ![inlMap d (normSqPoly d), -2 * xyInnerPoly d, inrMap d (normSqPoly d)]
  have hsq : kernelSqPoly d = ∑ i : Fin 3, t i := by
    rw [Fin.sum_univ_three, kernelSqPoly_def]
    simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [kernelPoly_def, hsq, Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 3)) t n]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hmult : Nat.multinomial Finset.univ f = trinomialCoeff (f 0) (f 1) (f 2) := by
    rw [trinomialCoeff_eq_multinomial]
    refine Nat.multinomial_congr fun i _ ↦ ?_
    fin_cases i <;> rfl
  rw [hmult, Fin.prod_univ_three]
  simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
  rw [MvPolynomial.smul_eq_C_mul, map_mul, map_natCast, map_pow, map_neg, map_ofNat]
  ring

/-- Multinomial expansion of `(∑ i, x_i * y_i) ^ b`. -/
theorem xyInnerPoly_pow (d b : ℕ) :
    xyInnerPoly d ^ b = ∑ ρ : HomogIdx d b,
      (ρ.1.multinomial : ℝ) •
        (inlMap d (MvPolynomial.monomial ρ.1 1) * inrMap d (MvPolynomial.monomial ρ.1 1)) := by
  rw [xyInnerPoly_def, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij
    (fun f hf ↦ ⟨Finsupp.equivFunOnFinite.symm f, by
      rw [Finset.mem_piAntidiag] at hf
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by simpa using hi)]
      simpa using hf.1⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun f₁ _ f₂ _ h ↦ by
      have h1 := congrArg Subtype.val h
      exact Finsupp.equivFunOnFinite.symm.injective h1)
    (fun ρ _ ↦ ⟨ρ.1, Finset.mem_piAntidiag.mpr ⟨by
      have hdeg := ρ.2
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by simpa using hi)] at hdeg
      exact hdeg, fun _ _ ↦ Finset.mem_univ _⟩,
      Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply ρ.1)⟩)
    (fun f _ ↦ ?_)
  set ρ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm f
  have hρ : ∀ i : Fin d, ρ i = f i := fun i ↦ by simp [ρ]
  have hmult : Nat.multinomial Finset.univ f = ρ.multinomial := by
    rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ ρ.support)]
    exact Nat.multinomial_congr fun i _ ↦ (hρ i).symm
  have hmon (s : Fin d →₀ ℕ) :
      MvPolynomial.monomial s (1 : ℝ) = ∏ i : Fin d, MvPolynomial.X i ^ s i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hmult, hmon ρ, map_prod, map_prod, ← Finset.prod_mul_distrib]
  simp only [map_pow, inlMap_X, inrMap_X, ← mul_pow, hρ]
  rw [MvPolynomial.smul_eq_C_mul, map_natCast]

/-- Multinomial coefficient `(m)! / ∏ i, ((α_i - ρ_i)/2)!` when `α - ρ = 2γ` with `|γ| = m`,
and `0` otherwise. -/
noncomputable def halvesMultinomial (d m : ℕ) (α ρ : Fin d →₀ ℕ) : ℕ :=
  if (∀ i : Fin d, ρ i ≤ α i ∧ (α i - ρ i) % 2 = 0) ∧ (∑ i : Fin d, (α i - ρ i) / 2) = m then
    (Finsupp.equivFunOnFinite.symm fun i ↦ (α i - ρ i) / 2).multinomial
  else 0

theorem halvesMultinomial_def (d m : ℕ) (α ρ : Fin d →₀ ℕ) :
    halvesMultinomial d m α ρ =
      if (∀ i : Fin d, ρ i ≤ α i ∧ (α i - ρ i) % 2 = 0) ∧
          (∑ i : Fin d, (α i - ρ i) / 2) = m then
        (Finsupp.equivFunOnFinite.symm fun i ↦ (α i - ρ i) / 2).multinomial
      else 0 :=
  (rfl)

theorem halvesMultinomial_of_spec {d m : ℕ} {α ρ : Fin d →₀ ℕ}
    (h1 : ∀ i : Fin d, ρ i ≤ α i ∧ (α i - ρ i) % 2 = 0)
    (h2 : (∑ i : Fin d, (α i - ρ i) / 2) = m) :
    halvesMultinomial d m α ρ =
      (Finsupp.equivFunOnFinite.symm fun i ↦ (α i - ρ i) / 2).multinomial := by
  rw [halvesMultinomial_def, ite_eq_left ⟨h1, h2⟩]

theorem halvesMultinomial_of_not {d m : ℕ} {α ρ : Fin d →₀ ℕ}
    (h : ¬ ((∀ i : Fin d, ρ i ≤ α i ∧ (α i - ρ i) % 2 = 0) ∧
      (∑ i : Fin d, (α i - ρ i) / 2) = m)) :
    halvesMultinomial d m α ρ = 0 := by
  rw [halvesMultinomial_def, ite_eq_right h]

@[simp]
theorem halvesMultinomial_zero (d : ℕ) (α ρ : Fin d →₀ ℕ) :
    halvesMultinomial d 0 α ρ = if α = ρ then 1 else 0 := by
  by_cases hα : α = ρ
  · subst hα
    have h1 : ∀ i : Fin d, α i ≤ α i ∧ (α i - α i) % 2 = 0 := fun i ↦ ⟨le_rfl, by simp⟩
    have h2 : (∑ i : Fin d, (α i - α i) / 2) = 0 := by simp
    rw [ite_eq_left rfl, halvesMultinomial_of_spec h1 h2]
    have hz : (Finsupp.equivFunOnFinite.symm fun i : Fin d ↦ (α i - α i) / 2) = 0 := by
      ext i
      simp
    rw [hz, Finsupp.multinomial_eq]
    simp
  · rw [ite_eq_right hα]
    refine halvesMultinomial_of_not fun ⟨h1, h2⟩ ↦ hα (Finsupp.ext fun i ↦ ?_)
    have hle : (α i - ρ i) / 2 ≤ ∑ j : Fin d, (α j - ρ j) / 2 :=
      Finset.single_le_sum (f := fun j ↦ (α j - ρ j) / 2) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    rw [h2] at hle
    have hdiv : (α i - ρ i) / 2 = 0 := Nat.eq_zero_of_le_zero hle
    have hmod := (h1 i).2
    have hri := (h1 i).1
    omega

/-- Coefficient of `x^α` in `‖x‖^{2m} x^ρ`. -/
theorem coeff_normSqPoly_pow_mul_monomial (d m : ℕ) (α ρ : Fin d →₀ ℕ) :
    (normSqPoly d ^ m * MvPolynomial.monomial ρ 1).coeff α =
      (halvesMultinomial d m α ρ : ℝ) := by
  rw [normSqPoly_def, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ γ : Fin d → ℕ,
      (((Nat.multinomial Finset.univ γ : MvPolynomial (Fin d) ℝ) *
          ∏ i : Fin d, (MvPolynomial.X i ^ 2) ^ γ i) *
          MvPolynomial.monomial ρ 1).coeff α =
        if 2 • Finsupp.equivFunOnFinite.symm γ + ρ = α then
          (Nat.multinomial Finset.univ γ : ℝ)
        else 0 := by
    intro γ
    let g : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ 2 * γ i)
    have hprod : (∏ i : Fin d, (MvPolynomial.X i ^ 2) ^ γ i : MvPolynomial (Fin d) ℝ) =
        MvPolynomial.monomial g 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul]
      simp [g]
    have hg : g = 2 • Finsupp.equivFunOnFinite.symm γ := by
      ext i
      simp [g]
    rw [hprod, hg, mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
      ← map_natCast (MvPolynomial.C : ℝ →+* _), ← MvPolynomial.smul_eq_C_mul,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hcond :
      (∀ i : Fin d, ρ i ≤ α i ∧ (α i - ρ i) % 2 = 0) ∧ (∑ i : Fin d, (α i - ρ i) / 2) = m
  · let γ₀ : Fin d → ℕ := fun i ↦ (α i - ρ i) / 2
    have hmem : γ₀ ∈ Finset.piAntidiag Finset.univ m :=
      Finset.mem_piAntidiag.mpr ⟨hcond.2, fun _ _ ↦ Finset.mem_univ _⟩
    have heq₀ : 2 • Finsupp.equivFunOnFinite.symm γ₀ + ρ = α := by
      ext i
      have hi := hcond.1 i
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.equivFunOnFinite_symm_apply_apply, γ₀]
      omega
    rw [Finset.sum_eq_single γ₀]
    · rw [ite_eq_left heq₀, halvesMultinomial_of_spec hcond.1 hcond.2,
        ← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
      exact congrArg Nat.cast (Nat.multinomial_congr fun i _ ↦ by simp [γ₀])
    · intro γ _ hne
      rw [ite_eq_right]
      intro hγ
      apply hne
      ext i
      have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) hγ
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.equivFunOnFinite_symm_apply_apply] at hi
      simp only [γ₀]
      omega
    · intro hnot
      exact absurd hmem hnot
  · rw [halvesMultinomial_of_not hcond, Nat.cast_zero]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rw [ite_eq_right]
    intro heq
    apply hcond
    rw [Finset.mem_piAntidiag] at hγ
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.equivFunOnFinite_symm_apply_apply] at hi
      omega
    · rw [← hγ.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrArg (fun f : Fin d →₀ ℕ ↦ f i) heq
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.equivFunOnFinite_symm_apply_apply] at hi
      omega

/-- Homogeneous monomial expansion of `‖x‖^{2m} x^ρ`. -/
theorem normSqPoly_pow_mul_monomial (d m : ℕ) (ρ : Fin d →₀ ℕ) :
    normSqPoly d ^ m * MvPolynomial.monomial ρ 1 =
      ∑ α : HomogIdx d (2 * m + ρ.degree),
        (halvesMultinomial d m α.1 ρ : ℝ) • MvPolynomial.monomial α.1 1 := by
  have hhom : (normSqPoly d ^ m * MvPolynomial.monomial ρ (1 : ℝ)).IsHomogeneous
      (2 * m + ρ.degree) :=
    ((isHomogeneous_normSqPoly d).pow m).mul (MvPolynomial.isHomogeneous_monomial 1 rfl)
  ext β
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ α : HomogIdx d (2 * m + ρ.degree),
      ((halvesMultinomial d m α.1 ρ : ℝ) • MvPolynomial.monomial α.1 (1 : ℝ)).coeff β =
        if α.1 = β then (halvesMultinomial d m α.1 ρ : ℝ) else 0 := by
    intro α
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hdeg : β.degree = 2 * m + ρ.degree
  · rw [Finset.sum_eq_single ⟨β, hdeg⟩]
    · rw [ite_eq_left rfl, coeff_normSqPoly_pow_mul_monomial]
    · intro α _ hne
      rw [ite_eq_right]
      intro hα
      exact hne (Subtype.ext hα)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · have hzero : (normSqPoly d ^ m * MvPolynomial.monomial ρ (1 : ℝ)).coeff β = 0 :=
      hhom.coeff_eq_zero hdeg
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [ite_eq_right]
    intro hα
    exact hdeg (hα ▸ α.2)

end TrinomialExpansion

end Papers.arxiv_2607_09671
