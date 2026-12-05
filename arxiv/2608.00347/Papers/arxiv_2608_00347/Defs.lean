module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, "Ljunggren--Jacobsthal and
   Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients", arXiv:2608.00347,
   https://arxiv.org/abs/2608.00347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Supercongruence.QuadraticPadic

/-!
# Definitions and $p$-Integrality for Rectangular Gaussian Binomial Coefficients

Paper-specific definitions and Section 2 $p$-adic integrality infrastructure for Kevin Calderon's
*Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
(`arXiv:2608.00347`, `reccongruencestex.tex`):

1. **Rectangular factorials and binomial coefficients**: `orderRectFactorial`, `rectFactorial`,
   `rectToRat`, `orderRectBinom`, `rectBinom`, boundary conventions ($C = 0$ / $D = 0$),
   translated-rectangle form, five-factorial quotient formula, and Kalinin product-quotient.
2. **Auxiliary unit-block and boundary-strip products**: `rectUnitProd` ($F_k(X, Y)$),
   `baileyUnitProd` ($\mathcal{V}_p(M, N; a, b)$), `baileyStripX`, and `baileyStripY`.
3. **Preliminaries and $p$-integrality**: `valuation_coordinatewise`,
   `valuation_coordinatewise_or`, `card_multiples_Icc_ge`, `orderRectBinom_isModIntegral`,
   `orderRectBinomPadic`, `rectBinom_isModIntegral`, `rectBinom_mem_integerRing`, `rectBinomPadic`,
   and concrete rational/non-integrality witnesses.

## Main declarations

* `Papers.arxiv_2608_00347.orderRectFactorial`, `Papers.arxiv_2608_00347.rectFactorial`,
  `Papers.arxiv_2608_00347.rectToRat`, `Papers.arxiv_2608_00347.orderRectBinom`,
  `Papers.arxiv_2608_00347.rectBinom`,
  `Papers.arxiv_2608_00347.orderRectBinom_eq_rectangle`,
  `Papers.arxiv_2608_00347.rectBinom_eq_rectangle`,
  `Papers.arxiv_2608_00347.orderRectBinom_eq_rectFactorial_div`,
  `Papers.arxiv_2608_00347.rectBinom_eq_rectFactorial_div`,
  `Papers.arxiv_2608_00347.rectBinom_gaussianProductQuotient`
* `Papers.arxiv_2608_00347.rectUnitProd`, `Papers.arxiv_2608_00347.baileyUnitProd`,
  `Papers.arxiv_2608_00347.baileyStripX`, `Papers.arxiv_2608_00347.baileyStripY`
* `Papers.arxiv_2608_00347.valuation_coordinatewise`,
  `Papers.arxiv_2608_00347.valuation_coordinatewise_or`,
  `Papers.arxiv_2608_00347.card_multiples_Icc_ge`,
  `Papers.arxiv_2608_00347.orderRectBinom_isModIntegral`,
  `Papers.arxiv_2608_00347.orderRectBinomPadic`,
  `Papers.arxiv_2608_00347.rectBinom_isModIntegral`,
  `Papers.arxiv_2608_00347.rectBinom_mem_integerRing`,
  `Papers.arxiv_2608_00347.rectBinomPadic`

## Source correspondence

* `reccongruencestex.tex`: `\label{def:rectangular-coefficient}`,
  `\label{eq:omega-rectangular-coefficient}`.

## Formalization Notes

None.
-/

@[expose] public section

open ValuativeRel QuadraticAlgebra
open scoped Finset QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 1. Rectangular Factorials and Rectangular Binomial Coefficients -/

section RectangularObjects

/-- Rectangular factorial $\mathcal{P}_\omega(X, Y) = \prod_{x=1}^X \prod_{y=1}^Y (x + y\omega)$
in `QuadraticAlgebra ℤ a b`, returning $1$ when $X = 0$ or $Y = 0$. -/
def orderRectFactorial (a b : ℤ) (X Y : ℕ) : QuadraticAlgebra ℤ a b :=
  ∏ x ∈ Finset.Icc 1 X, ∏ y ∈ Finset.Icc 1 Y, ⟨(x : ℤ), (y : ℤ)⟩

/-- Definitional unfolding of `orderRectFactorial`. -/
theorem orderRectFactorial_def (a b : ℤ) (X Y : ℕ) :
    orderRectFactorial a b X Y =
      ∏ x ∈ Finset.Icc 1 X, ∏ y ∈ Finset.Icc 1 Y, ⟨(x : ℤ), (y : ℤ)⟩ := rfl
@[simp, grind =] theorem orderRectFactorial_zero_left (a b : ℤ) (Y : ℕ) :
    orderRectFactorial a b 0 Y = 1 := by simp [orderRectFactorial_def]
@[simp, grind =] theorem orderRectFactorial_zero_right (a b : ℤ) (X : ℕ) :
    orderRectFactorial a b X 0 = 1 := by simp [orderRectFactorial_def]
@[simp, grind =] theorem orderRectFactorial_one_one (a b : ℤ) :
    orderRectFactorial a b 1 1 = ⟨1, 1⟩ := by simp [orderRectFactorial_def]

/-- Under `¬ IsSquare (discr a b)`, `orderRectFactorial a b X Y` is nonzero. -/
theorem orderRectFactorial_ne_zero_of_not_isSquare {a b : ℤ} (h : ¬ IsSquare (discr a b))
    (X Y : ℕ) : orderRectFactorial a b X Y ≠ 0 := by
  have : Fact (¬ IsSquare (discr a b)) := ⟨h⟩
  rw [orderRectFactorial_def, Finset.prod_ne_zero_iff]; intro x hx
  rw [Finset.prod_ne_zero_iff]; intro y _ h0
  exact (by have := (Finset.mem_Icc.mp hx).1; omega : x ≠ 0)
    (Int.natCast_eq_zero.mp (congrArg re h0))

/-- For negative discriminant `discr a b < 0`, `orderRectFactorial a b X Y` is nonzero. -/
theorem orderRectFactorial_ne_zero {a b : ℤ} (hd : discr a b < 0) (X Y : ℕ) :
    orderRectFactorial a b X Y ≠ 0 :=
  orderRectFactorial_ne_zero_of_not_isSquare (fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]) X Y

/-- The rational image of `orderRectFactorial a b X Y` is nonzero when `discr a b < 0`. -/
theorem mapRingHom_orderRectFactorial_ne_zero {a b : ℤ} (hd : discr a b < 0) (X Y : ℕ) :
    mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b X Y) ≠ 0 := by
  intro h0; apply orderRectFactorial_ne_zero hd X Y
  apply mapRingHom_injective (Int.castRingHom ℚ) a b (fun _ _ hxy ↦ Int.cast_injective hxy)
  rw [h0, map_zero]

/-- Rectangular Gaussian factorial $\mathcal{P}(X, Y) = \prod_{x=1}^X \prod_{y=1}^Y (x + iy)$
in `QuadraticAlgebra ℤ (-1) 0`. -/
def rectFactorial (X Y : ℕ) : QuadraticAlgebra ℤ (-1) 0 := orderRectFactorial (-1) 0 X Y

/-- Definitional unfolding of `rectFactorial` in terms of `orderRectFactorial`. -/
theorem rectFactorial_def (X Y : ℕ) : rectFactorial X Y = orderRectFactorial (-1) 0 X Y := rfl
/-- Product expression for `rectFactorial`. -/
theorem rectFactorial_eq_prod (X Y : ℕ) :
    rectFactorial X Y = ∏ x ∈ Finset.Icc 1 X, ∏ y ∈ Finset.Icc 1 Y, ⟨(x : ℤ), (y : ℤ)⟩ := rfl
@[simp, grind =] theorem rectFactorial_zero_left (Y : ℕ) : rectFactorial 0 Y = 1 :=
  orderRectFactorial_zero_left (-1) 0 Y
@[simp, grind =] theorem rectFactorial_zero_right (X : ℕ) : rectFactorial X 0 = 1 :=
  orderRectFactorial_zero_right (-1) 0 X
@[simp, grind =] theorem rectFactorial_one_one : rectFactorial 1 1 = ⟨1, 1⟩ :=
  orderRectFactorial_one_one (-1) 0
/-- Every rectangular Gaussian factorial `rectFactorial X Y` is nonzero. -/
theorem rectFactorial_ne_zero (X Y : ℕ) : rectFactorial X Y ≠ 0 :=
  orderRectFactorial_ne_zero (by rw [discr_def]; decide) X Y

/-- Canonical ring embedding `QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra ℚ (-1) 0`. -/
def rectToRat : QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra ℚ (-1) 0 where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Definitional unfolding of `rectToRat`. -/
theorem rectToRat_def (z : QuadraticAlgebra ℤ (-1) 0) :
    rectToRat z = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := rfl
@[simp, grind =] theorem re_rectToRat (z : QuadraticAlgebra ℤ (-1) 0) :
    (rectToRat z).re = (z.re : ℚ) := rfl
@[simp, grind =] theorem im_rectToRat (z : QuadraticAlgebra ℤ (-1) 0) :
    (rectToRat z).im = (z.im : ℚ) := rfl

/-- `rectToRat` coincides with `mapRingHom (Int.castRingHom ℚ) (-1) 0`. -/
theorem rectToRat_eq_mapRingHom :
    rectToRat = mapRingHom (Int.castRingHom ℚ) (-1) 0 := by
  ext z <;> rfl

/-- `rectToRat (rectFactorial X Y)` is nonzero for all `X Y : ℕ`. -/
theorem rectToRat_rectFactorial_ne_zero (X Y : ℕ) : rectToRat (rectFactorial X Y) ≠ 0 := by
  intro h0
  have hre : ((rectFactorial X Y).re : ℚ) = 0 := by simpa using congrArg re h0
  have him : ((rectFactorial X Y).im : ℚ) = 0 := by simpa using congrArg im h0
  exact rectFactorial_ne_zero X Y (QuadraticAlgebra.ext
    (Int.cast_injective hre) (Int.cast_injective him))

private def orderToRat (a b : ℤ) : QuadraticAlgebra ℤ a b →+* QuadraticAlgebra ℚ a b where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

private lemma prod_Icc_split {α : Type*} [CommMonoid α] {m n : ℕ} (hmn : m ≤ n) (f : ℕ → α) :
    ∏ x ∈ Finset.Icc 1 n, f x =
      (∏ x ∈ Finset.Icc 1 m, f x) * ∏ x ∈ Finset.Icc (m + 1) n, f x := by
  have hu : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hu, Finset.prod_union hd]

/-- Four-region inclusion--exclusion identity for `orderRectFactorial` in `QuadraticAlgebra ℤ a b`.
-/
theorem orderRectFactorial_mul_orderRectFactorial_eq (a b : ℤ) (A B C D : ℕ) :
    orderRectFactorial a b A B * orderRectFactorial a b (A - C) (B - D) =
      orderRectFactorial a b (A - C) B * orderRectFactorial a b A (B - D) *
        ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B, ⟨(x : ℤ), (y : ℤ)⟩ := by
  simp only [orderRectFactorial_def]
  rw [prod_Icc_split (Nat.sub_le A C) (fun x ↦ ∏ y ∈ Finset.Icc 1 B,
      (⟨(x : ℤ), (y : ℤ)⟩ : QuadraticAlgebra ℤ a b)),
    prod_Icc_split (Nat.sub_le A C) (fun x ↦ ∏ y ∈ Finset.Icc 1 (B - D),
      (⟨(x : ℤ), (y : ℤ)⟩ : QuadraticAlgebra ℤ a b))]
  have hB : ∏ x ∈ Finset.Icc (A - C + 1) A,
      ∏ y ∈ Finset.Icc 1 B, (⟨(x : ℤ), (y : ℤ)⟩ : QuadraticAlgebra ℤ a b) =
      (∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc 1 (B - D), ⟨(x : ℤ), (y : ℤ)⟩) *
      (∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B, ⟨(x : ℤ), (y : ℤ)⟩) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ ↦
      prod_Icc_split (Nat.sub_le B D) (fun y ↦ (⟨(x : ℤ), (y : ℤ)⟩ : QuadraticAlgebra ℤ a b))
  rw [hB]; ring

/-- Rectangular binomial coefficient $\mathcal{R}_\omega(A, B; C, D)$ in
`QuadraticAlgebra ℚ a b`, returning $1$ when $C = 0$ or $D = 0$. -/
def orderRectBinom (a b : ℤ) (A B C D : ℕ) : QuadraticAlgebra ℚ a b :=
  (∏ n ∈ Finset.range C, ∏ m ∈ Finset.range D,
    (⟨(A : ℤ) - n, (B : ℤ) - m⟩ : QuadraticAlgebra ℚ a b)) /
  (mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b C D) : QuadraticAlgebra ℚ a b)

/-- Definitional unfolding of `orderRectBinom`. -/
theorem orderRectBinom_def (a b : ℤ) (A B C D : ℕ) :
    orderRectBinom a b A B C D =
      (∏ n ∈ Finset.range C, ∏ m ∈ Finset.range D,
        (⟨(A : ℤ) - n, (B : ℤ) - m⟩ : QuadraticAlgebra ℚ a b)) /
      (mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b C D) :
        QuadraticAlgebra ℚ a b) := rfl

private lemma div_one_qa {K : Type*} [Field K] {a b : K} (z : QuadraticAlgebra K a b) :
    z / 1 = z := by simp [QuadraticAlgebra.div_def, QuadraticAlgebra.inv_def]

@[simp, grind =] theorem orderRectBinom_zero_C (a b : ℤ) (A B D : ℕ) :
    orderRectBinom a b A B 0 D = 1 := by
  rw [orderRectBinom_def, Finset.prod_range_zero, orderRectFactorial_zero_left, map_one]
  exact div_one_qa 1
@[simp, grind =] theorem orderRectBinom_zero_D (a b : ℤ) (A B C : ℕ) :
    orderRectBinom a b A B C 0 = 1 := by
  rw [orderRectBinom_def]
  simp only [Finset.prod_range_zero, Finset.prod_const_one, orderRectFactorial_zero_right, map_one]
  exact div_one_qa 1

/-- Translated-rectangle form of `orderRectBinom` for `C ≤ A` and `D ≤ B`. -/
theorem orderRectBinom_eq_rectangle (a b : ℤ) {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    orderRectBinom a b A B C D =
      (∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
        (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ a b)) /
      (mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b C D) :
        QuadraticAlgebra ℚ a b) := by
  rw [orderRectBinom_def]; congr 1
  refine Finset.prod_bij (fun n _ ↦ A - n) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ _ ↦ ?_)
    (fun x hx ↦ ?_) (fun n hn ↦ ?_)
  · simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_range] at hn₁ hn₂; omega
  · simp only [Finset.mem_Icc] at hx; exact ⟨A - x, Finset.mem_range.mpr (by omega), by omega⟩
  · simp only [Finset.mem_range] at hn
    refine Finset.prod_bij (fun m _ ↦ B - m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ _ ↦ ?_)
      (fun y hy ↦ ?_) (fun m hm ↦ ?_)
    · simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_range] at hm₁ hm₂; omega
    · simp only [Finset.mem_Icc] at hy; exact ⟨B - y, Finset.mem_range.mpr (by omega), by omega⟩
    · simp only [Finset.mem_range] at hm
      ext <;> dsimp only
      · rw [Nat.cast_sub (by omega)]; push_cast; ring
      · rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- Five-factorial expression for `orderRectBinom` under `discr a b < 0`, `C ≤ A`, `D ≤ B`. -/
theorem orderRectBinom_eq_rectFactorial_div {a b : ℤ} (hd : discr a b < 0)
    {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    orderRectBinom a b A B C D =
      ((mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b A B) :
          QuadraticAlgebra ℚ a b) *
        (mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b (A - C) (B - D)) :
          QuadraticAlgebra ℚ a b)) /
      ((mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b (A - C) B) :
          QuadraticAlgebra ℚ a b) *
        (mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b A (B - D)) :
          QuadraticAlgebra ℚ a b) *
        (mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b C D) :
          QuadraticAlgebra ℚ a b)) := by
  have : Fact (¬ IsSquare (discr (a : ℚ) (b : ℚ))) := ⟨fun ⟨r, hr⟩ ↦ by
    rw [discr_intCast] at hr; have hlt : ((discr a b : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hd
    nlinarith [sq_nonneg r]⟩
  have hφ (z : QuadraticAlgebra ℤ a b) :
      (mapRingHom (Int.castRingHom ℚ) a b z : QuadraticAlgebra ℚ a b) = orderToRat a b z := rfl
  have hne (X Y : ℕ) : orderToRat a b (orderRectFactorial a b X Y) ≠ 0 := by
    rw [← hφ]; exact mapRingHom_orderRectFactorial_ne_zero hd X Y
  have hmul : orderToRat a b (orderRectFactorial a b A B) *
        orderToRat a b (orderRectFactorial a b (A - C) (B - D)) =
      orderToRat a b (orderRectFactorial a b (A - C) B) *
        orderToRat a b (orderRectFactorial a b A (B - D)) *
        ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
          (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ a b) := by
    have hz := congrArg (orderToRat a b) (orderRectFactorial_mul_orderRectFactorial_eq a b A B C D)
    simp only [map_mul, map_prod] at hz; rw [hz]; rfl
  rw [orderRectBinom_eq_rectangle a b hCA hDB]
  change _ / (orderToRat a b (orderRectFactorial a b C D)) =
    (orderToRat a b (orderRectFactorial a b A B) *
      orderToRat a b (orderRectFactorial a b (A - C) (B - D))) /
    (orderToRat a b (orderRectFactorial a b (A - C) B) *
      orderToRat a b (orderRectFactorial a b A (B - D)) *
      orderToRat a b (orderRectFactorial a b C D))
  rw [div_eq_div_iff (hne C D) (mul_ne_zero (mul_ne_zero (hne _ B) (hne A _)) (hne C D))]
  linear_combination (orderToRat a b (orderRectFactorial a b C D)) * hmul.symm

/-- Rectangular Gaussian binomial coefficient $\mathcal{R}(A, B; C, D)$ in
`QuadraticAlgebra ℚ (-1) 0`. -/
def rectBinom (A B C D : ℕ) : QuadraticAlgebra ℚ (-1) 0 := orderRectBinom (-1) 0 A B C D

/-- Definitional unfolding of `rectBinom` in terms of `orderRectBinom`. -/
theorem rectBinom_def (A B C D : ℕ) : rectBinom A B C D = orderRectBinom (-1) 0 A B C D := rfl
@[simp, grind =] theorem rectBinom_zero_C (A B D : ℕ) : rectBinom A B 0 D = 1 :=
  orderRectBinom_zero_C (-1) 0 A B D
@[simp, grind =] theorem rectBinom_zero_D (A B C : ℕ) : rectBinom A B C 0 = 1 :=
  orderRectBinom_zero_D (-1) 0 A B C

/-- Translated-rectangle form of `rectBinom` for `C ≤ A` and `D ≤ B`. -/
theorem rectBinom_eq_rectangle {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    rectBinom A B C D =
      (∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
        (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) /
      rectToRat (rectFactorial C D) :=
  orderRectBinom_eq_rectangle (-1) 0 hCA hDB

/-- Five-factorial expression for `rectBinom` when `C ≤ A` and `D ≤ B`. -/
theorem rectBinom_eq_rectFactorial_div {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    rectBinom A B C D =
      (rectToRat (rectFactorial A B) * rectToRat (rectFactorial (A - C) (B - D))) /
      (rectToRat (rectFactorial (A - C) B) * rectToRat (rectFactorial A (B - D)) *
        rectToRat (rectFactorial C D)) :=
  orderRectBinom_eq_rectFactorial_div (by rw [discr_def]; decide) hCA hDB

/-- Kalinin product-quotient identity for `rectBinom (p * A - 1) (p * B - 1) (p - 1) (p - 1)`
with `1 ≤ A`, `1 ≤ B`, and `1 < p`. -/
theorem rectBinom_gaussianProductQuotient {A B p : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 1 < p) :
    rectBinom (p * A - 1) (p * B - 1) (p - 1) (p - 1) =
      (∏ n ∈ Finset.Icc 1 (p - 1), ∏ m ∈ Finset.Icc 1 (p - 1),
        (⟨(p : ℚ) * A - n, (p : ℚ) * B - m⟩ : QuadraticAlgebra ℚ (-1) 0)) /
      (∏ n ∈ Finset.Icc 1 (p - 1), ∏ m ∈ Finset.Icc 1 (p - 1),
        (⟨(n : ℚ), (m : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) := by
  have hpA : p - 1 ≤ p * A - 1 := by have : p ≤ p * A := Nat.le_mul_of_pos_right p hA; omega
  have hpB : p - 1 ≤ p * B - 1 := by have : p ≤ p * B := Nat.le_mul_of_pos_right p hB; omega
  rw [rectBinom_eq_rectangle hpA hpB]
  have hden : rectToRat (rectFactorial (p - 1) (p - 1)) =
      ∏ n ∈ Finset.Icc 1 (p - 1), ∏ m ∈ Finset.Icc 1 (p - 1),
        (⟨(n : ℚ), (m : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) := by
    rw [rectFactorial_eq_prod, map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by ext <;> rfl
  rw [hden]; congr 1
  refine Finset.prod_bij (fun x _ ↦ p * A - x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ _ ↦ ?_)
    (fun n hn ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_Icc] at hx ⊢; omega
  · simp only [Finset.mem_Icc] at hx₁ hx₂; omega
  · simp only [Finset.mem_Icc] at hn; exact ⟨p * A - n, Finset.mem_Icc.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Icc] at hx
    refine Finset.prod_bij (fun y _ ↦ p * B - y) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ _ ↦ ?_)
      (fun m hm ↦ ?_) (fun y hy ↦ ?_)
    · simp only [Finset.mem_Icc] at hy ⊢; omega
    · simp only [Finset.mem_Icc] at hy₁ hy₂; omega
    · simp only [Finset.mem_Icc] at hm; exact ⟨p * B - m, Finset.mem_Icc.mpr (by omega), by omega⟩
    · simp only [Finset.mem_Icc] at hy
      ext <;> dsimp only
      · rw [Nat.cast_sub (by omega)]; push_cast; ring
      · rw [Nat.cast_sub (by omega)]; push_cast; ring

/-! ### 2. Auxiliary Unit-Block and Boundary-Strip Products -/

/-- Unit-factor product $F_k(X, Y)$ over $1 \le x \le p^k X$, $1 \le y \le p^k Y$ with
$\neg (p \mid x \land p \mid y)$ in `QuadraticAlgebra ℤ a b`. -/
def rectUnitProd (a b : ℤ) (p k X Y : ℕ) : QuadraticAlgebra ℤ a b :=
  ∏ x ∈ Finset.Icc 1 (p ^ k * X), ∏ y ∈ Finset.Icc 1 (p ^ k * Y),
    if (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y then 1 else ⟨(x : ℤ), (y : ℤ)⟩

/-- Definitional unfolding of `rectUnitProd`. -/
theorem rectUnitProd_def (a b : ℤ) (p k X Y : ℕ) :
    rectUnitProd a b p k X Y =
      ∏ x ∈ Finset.Icc 1 (p ^ k * X), ∏ y ∈ Finset.Icc 1 (p ^ k * Y),
        if (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y then 1 else ⟨(x : ℤ), (y : ℤ)⟩ := rfl
@[simp, grind =] theorem rectUnitProd_zero_left (a b : ℤ) (p k Y : ℕ) :
    rectUnitProd a b p k 0 Y = 1 := by simp [rectUnitProd_def]
@[simp, grind =] theorem rectUnitProd_zero_right (a b : ℤ) (p k X : ℕ) :
    rectUnitProd a b p k X 0 = 1 := by simp [rectUnitProd_def]

/-- Product over a filtered Cartesian rectangle for `rectUnitProd`. -/
theorem rectUnitProd_eq_prod_filter (a b : ℤ) (p k X Y : ℕ) :
    rectUnitProd a b p k X Y =
      ∏ xy ∈ (Finset.Icc 1 (p ^ k * X) ×ˢ Finset.Icc 1 (p ^ k * Y)).filter
        (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2)), ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
  rw [rectUnitProd_def, ← Finset.prod_product', Finset.prod_filter]
  refine Finset.prod_congr rfl fun xy _ ↦ ?_
  by_cases h : p ∣ xy.1 ∧ p ∣ xy.2 <;> simp [Int.natCast_dvd_natCast, h]

/-- Unit-factor product $\mathcal{V}_p(M, N; a, b)$ over $1 \le x \le pM + a$,
$1 \le y \le pN + b$ with $\neg (p \mid x \land p \mid y)$ in `QuadraticAlgebra ℤ a₀ b₀`. -/
def baileyUnitProd (a₀ b₀ : ℤ) (p M N a b : ℕ) : QuadraticAlgebra ℤ a₀ b₀ :=
  ∏ x ∈ Finset.Icc 1 (p * M + a), ∏ y ∈ Finset.Icc 1 (p * N + b),
    if (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y then 1 else ⟨(x : ℤ), (y : ℤ)⟩

/-- Definitional unfolding of `baileyUnitProd`. -/
theorem baileyUnitProd_def (a₀ b₀ : ℤ) (p M N a b : ℕ) :
    baileyUnitProd a₀ b₀ p M N a b =
      ∏ x ∈ Finset.Icc 1 (p * M + a), ∏ y ∈ Finset.Icc 1 (p * N + b),
        if (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y then 1 else ⟨(x : ℤ), (y : ℤ)⟩ := rfl
@[simp, grind =] theorem baileyUnitProd_zero_left (a₀ b₀ : ℤ) (p N b : ℕ) :
    baileyUnitProd a₀ b₀ p 0 N 0 b = 1 := by simp [baileyUnitProd_def]
@[simp, grind =] theorem baileyUnitProd_zero_right (a₀ b₀ : ℤ) (p M a : ℕ) :
    baileyUnitProd a₀ b₀ p M 0 a 0 = 1 := by simp [baileyUnitProd_def]

/-- Product over a filtered Cartesian rectangle for `baileyUnitProd`. -/
theorem baileyUnitProd_eq_prod_filter (a₀ b₀ : ℤ) (p M N a b : ℕ) :
    baileyUnitProd a₀ b₀ p M N a b =
      ∏ xy ∈ (Finset.Icc 1 (p * M + a) ×ˢ Finset.Icc 1 (p * N + b)).filter
        (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2)), ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ := by
  rw [baileyUnitProd_def, ← Finset.prod_product', Finset.prod_filter]
  refine Finset.prod_congr rfl fun xy _ ↦ ?_
  by_cases h : p ∣ xy.1 ∧ p ∣ xy.2 <;> simp [Int.natCast_dvd_natCast, h]

/-- For $a < p$, `baileyUnitProd a₀ b₀ p 0 0 a b` equals `orderRectFactorial a₀ b₀ a b`. -/
theorem baileyUnitProd_zero_zero_of_lt (a₀ b₀ : ℤ) {p a b : ℕ} (ha : a < p) :
    baileyUnitProd a₀ b₀ p 0 0 a b = orderRectFactorial a₀ b₀ a b := by
  rw [baileyUnitProd_def, orderRectFactorial_def]; simp only [mul_zero, zero_add]
  refine Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun y _ ↦ ?_
  have hnd : ¬ (p : ℤ) ∣ (x : ℤ) := fun hd ↦ by
    have := (Finset.mem_Icc.mp hx).1
    have := (Finset.mem_Icc.mp hx).2
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd); omega
  simp [hnd]

/-- Vertical boundary-strip factor $X_a = 2^a a!$ in `QuadraticAlgebra ℤ (-1) 0`. -/
def baileyStripX (a : ℕ) : QuadraticAlgebra ℤ (-1) 0 :=
  (2 : QuadraticAlgebra ℤ (-1) 0) ^ a * (a.factorial : QuadraticAlgebra ℤ (-1) 0)

/-- Definitional unfolding of `baileyStripX`. -/
theorem baileyStripX_def (a : ℕ) :
    baileyStripX a =
      (2 : QuadraticAlgebra ℤ (-1) 0) ^ a * (a.factorial : QuadraticAlgebra ℤ (-1) 0) := rfl
theorem baileyStripX_eq_natCast (a : ℕ) :
    baileyStripX a = ((2 ^ a * a.factorial : ℕ) : QuadraticAlgebra ℤ (-1) 0) := by
  rw [baileyStripX_def]; push_cast; rfl
@[simp, grind =] theorem baileyStripX_zero : baileyStripX 0 = 1 := by simp [baileyStripX_def]
@[simp, grind =] theorem re_baileyStripX (a : ℕ) :
    (baileyStripX a).re = (2 : ℤ) ^ a * (a.factorial : ℤ) := by
  rw [baileyStripX_eq_natCast, QuadraticAlgebra.re_natCast]; push_cast; rfl
@[simp, grind =] theorem im_baileyStripX (a : ℕ) : (baileyStripX a).im = 0 := by
  rw [baileyStripX_eq_natCast, QuadraticAlgebra.im_natCast]
/-- `baileyStripX a` is nonzero for every `a : ℕ`. -/
theorem baileyStripX_ne_zero (a : ℕ) : baileyStripX a ≠ 0 := by
  intro h0; have hre := congrArg re h0; rw [re_baileyStripX, re_zero] at hre
  exact mul_ne_zero (pow_ne_zero a two_ne_zero)
    (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero a)) hre

/-- Horizontal boundary-strip factor $Y_b = (-2i)^b b!$ in `QuadraticAlgebra ℤ (-1) 0`. -/
def baileyStripY (b : ℕ) : QuadraticAlgebra ℤ (-1) 0 :=
  ((-2 : QuadraticAlgebra ℤ (-1) 0) * ω) ^ b * (b.factorial : QuadraticAlgebra ℤ (-1) 0)

/-- Definitional unfolding of `baileyStripY`. -/
theorem baileyStripY_def (b : ℕ) :
    baileyStripY b = ((-2 : QuadraticAlgebra ℤ (-1) 0) * ω) ^ b *
      (b.factorial : QuadraticAlgebra ℤ (-1) 0) := rfl
@[simp, grind =] theorem baileyStripY_zero : baileyStripY 0 = 1 := by simp [baileyStripY_def]
/-- `baileyStripY b` is nonzero for every `b : ℕ`. -/
theorem baileyStripY_ne_zero (b : ℕ) : baileyStripY b ≠ 0 := by
  have : Fact (¬ IsSquare (discr (-1 : ℤ) 0)) :=
    ⟨by rw [discr_def]; rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩
  rw [baileyStripY_def]
  refine mul_ne_zero (pow_ne_zero b (mul_ne_zero (by norm_num) ?_)) ?_
  · intro h0; exact one_ne_zero (congrArg im h0)
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)

end RectangularObjects

/-! ### 3. Coordinatewise Valuation, Interval Counting, and $p$-Integrality -/

section Preliminaries

private theorem addVal_finset_prod {R ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]

private theorem orderValuation_indicator_sum {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hf : IsField (QuadraticAlgebra ℚ_[p] a b)) (hpD : ¬ (p : ℤ) ∣ discr a b)
    {x y : ℤ} {K : ℕ} (hK : ∀ r, K < r → ¬ ((p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y)) :
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    let z := (padicIntegerRingEquiv p hf hpD).symm ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩
    IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b] z =
      ((∑ r ∈ Finset.Icc 1 K,
        if (p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) := by
  intro _ _ _ _ _ _ z
  have hz0 : z ≠ 0 := fun h0 ↦ by
    have hxy0 : (⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ : QuadraticAlgebra ℤ_[p] a b) = 0 := by
      simpa [z] using congrArg (padicIntegerRingEquiv p hf hpD) h0
    exact hK (K + 1) (Nat.lt_succ_self K)
      ⟨(Int.cast_injective (α := ℤ_[p]) (congrArg re hxy0)) ▸ dvd_zero _,
       (Int.cast_injective (α := ℤ_[p]) (congrArg im hxy0)) ▸ dvd_zero _⟩
  set v := IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b] z
  set m : ℕ := v.toNat
  have hm_eq : (m : ℕ∞) = v :=
    ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hz0)
  have hUnram := isUnramified_padic_of_isField p hf hpD
  have hirr : Irreducible (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) := by
    simpa only [map_natCast] using TauCeti.IsUnramified.irreducible_algebraMap
      (L := QuadraticAlgebra ℚ_[p] a b) (TauCeti.Padic.irreducible_natCast_self p)
  have hdvd_iff : ∀ r : ℕ, ((p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y) ↔ r ≤ m := fun r ↦ by
    have h1 : ((p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y) ↔
        (p : QuadraticAlgebra ℤ_[p] a b) ^ r ∣ ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ := by
      rw [pow_p_dvd_padicInt_iff, PadicInt.pow_p_dvd_int_iff, PadicInt.pow_p_dvd_int_iff]
    have h2 : (p : QuadraticAlgebra ℤ_[p] a b) ^ r ∣ ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩ ↔
        (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) ^ r ∣ z := by
      let e := padicIntegerRingEquiv p hf hpD
      rw [show (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) ^ r =
        e.symm ((p : QuadraticAlgebra ℤ_[p] a b) ^ r) by rw [map_pow, map_natCast]]
      exact (map_dvd_iff e.symm).symm
    have h3 : (p : 𝒪[QuadraticAlgebra ℚ_[p] a b]) ^ r ∣ z ↔ r ≤ m := by
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
        IsDiscreteValuationRing.addVal_uniformizer hirr, nsmul_eq_mul, mul_one]
      change (r : ℕ∞) ≤ v ↔ r ≤ m; rw [← hm_eq, ENat.natCast_le_natCast]
    exact h1.trans (h2.trans h3)
  have hmK : m ≤ K := by by_contra hlt; exact hK m (Nat.lt_of_not_ge hlt) ((hdvd_iff m).mpr le_rfl)
  change v = _; rw [← hm_eq]; congr 1
  calc m = #(Finset.Icc 1 m) := by simp
    _ = #((Finset.Icc 1 K).filter (· ≤ m)) := by
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    _ = ∑ r ∈ Finset.Icc 1 K, (if r ≤ m then 1 else 0) := by rw [Finset.sum_boole, Nat.cast_id]
    _ = _ := (Finset.sum_congr rfl fun r _ ↦ by simp only [hdvd_iff r]).symm

/-- General coordinatewise valuation identity in `𝒪[QuadraticAlgebra ℚ_[p] a b]` for an inert
prime `p`, matching both `min (addVal ℤ_[p] x) (addVal ℤ_[p] y)` and the bounded indicator sum
for `p ^ r ∣ x ∧ p ^ r ∣ y`. -/
theorem orderValuation_coordinatewise_enat {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {x y : ℤ} {K : ℕ}
    (hK : ∀ r, K < r → ¬ ((p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y)) :
    let hf := isField_padic_of_legendreSym_eq_neg_one hleg
    let hpD := not_dvd_of_legendreSym_eq_neg_one hleg
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    let z := (padicIntegerRingEquiv p hf hpD).symm ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩
    IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b] z =
        min (IsDiscreteValuationRing.addVal ℤ_[p] (x : ℤ_[p]))
          (IsDiscreteValuationRing.addVal ℤ_[p] (y : ℤ_[p])) ∧
      IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b] z =
        ((∑ r ∈ Finset.Icc 1 K,
          if (p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) :=
  ⟨addVal_padicInt p _ _ ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩, orderValuation_indicator_sum _ _ hK⟩

/-- Coordinatewise valuation identity in `𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)]` for a prime
`p % 4 = 3` and nonzero integers `x, y` (nonzero hypotheses guard `padicValInt p 0 = 0`). -/
theorem valuation_coordinatewise (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) {K : ℕ}
    (hK : min (padicValInt p x) (padicValInt p y) ≤ K) :
    let hf := isField_padic_of_legendreSym_eq_neg_one
      (legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4)
    let hpD := not_dvd_of_legendreSym_eq_neg_one
      (legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4)
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    let z := (padicIntegerRingEquiv p hf hpD).symm ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩
    IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)] z =
        ((min (padicValInt p x) (padicValInt p y) : ℕ) : ℕ∞) ∧
      IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)] z =
        ((∑ r ∈ Finset.Icc 1 K,
          if (p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) := by
  have hleg := legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4
  have hK' : ∀ r, K < r → ¬ ((p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y) := fun r hr ⟨hdx, hdy⟩ ↦ by
    have hrx : r ≤ padicValInt p x := ((padicValInt_dvd_iff r x).mp hdx).resolve_left hx
    have hry : r ≤ padicValInt p y := ((padicValInt_dvd_iff r y).mp hdy).resolve_left hy
    have hmin : r ≤ min (padicValInt p x) (padicValInt p y) := le_min hrx hry; omega
  exact ⟨addVal_intCast_mk_eq_min p _ _ hx hy, (orderValuation_coordinatewise_enat hleg hK').2⟩

/-- Coordinatewise valuation identity in `ℕ∞` for integers `x, y` not both zero (`x ≠ 0 ∨ y ≠ 0`)
and a prime `p % 4 = 3`. -/
theorem valuation_coordinatewise_or (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 3)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    let hf := isField_padic_of_legendreSym_eq_neg_one
      (legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4)
    let hpD := not_dvd_of_legendreSym_eq_neg_one
      (legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4)
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    let z := (padicIntegerRingEquiv p hf hpD).symm ⟨(x : ℤ_[p]), (y : ℤ_[p])⟩
    let K := max x.natAbs y.natAbs
    IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)] z =
        min (IsDiscreteValuationRing.addVal ℤ_[p] (x : ℤ_[p]))
          (IsDiscreteValuationRing.addVal ℤ_[p] (y : ℤ_[p])) ∧
      IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)] z =
        ((∑ r ∈ Finset.Icc 1 K,
          if (p : ℤ) ^ r ∣ x ∧ (p : ℤ) ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) := by
  have hleg := legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4
  refine orderValuation_coordinatewise_enat hleg fun r hr ⟨hdx, hdy⟩ ↦ ?_
  have hlt : r < p ^ r := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left hp.out.two_le r)
  rcases hxy with hx0 | hy0
  · have hle : p ^ r ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0)
      (by simpa [← Nat.cast_pow] using Int.natCast_dvd.mp hdx)
    omega
  · have hle : p ^ r ≤ y.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hy0)
      (by simpa [← Nat.cast_pow] using Int.natCast_dvd.mp hdy)
    omega

/-- Any integer interval `[A - C + 1, A]` of length `C ≤ A` contains at least `C / p ^ r`
multiples of `p ^ r`. -/
theorem card_multiples_Icc_ge {p : ℕ} (hp : 0 < p) (r : ℕ) {A C : ℕ} (hCA : C ≤ A) :
    C / p ^ r ≤ #{x ∈ Finset.Icc (A - C + 1) A | p ^ r ∣ x} := by
  have hd : 0 < p ^ r := pow_pos hp r
  set q₀ := (A - C) / p ^ r
  calc C / p ^ r = #(Finset.range (C / p ^ r)) := (Finset.card_range _).symm
    _ ≤ #{x ∈ Finset.Icc (A - C + 1) A | p ^ r ∣ x} := by
      refine Finset.card_le_card_of_injOn (fun t ↦ (q₀ + 1 + t) * p ^ r) (fun t ht ↦ ?_)
        (fun t₁ _ t₂ _ hEq ↦ by have := mul_right_cancel₀ hd.ne' hEq; omega)
      simp only [Finset.coe_range, Set.mem_Iio] at ht
      have hdm : q₀ * p ^ r + (A - C) % p ^ r = A - C := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have h1 : A - C < (q₀ + 1) * p ^ r := by
        have hml := Nat.mod_lt (A - C) hd; rw [add_mul, one_mul]; omega
      have hlow : A - C + 1 ≤ (q₀ + 1 + t) * p ^ r :=
        lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by omega))
      have hle1 : q₀ * p ^ r ≤ A - C := Nat.div_mul_le_self (A - C) (p ^ r)
      have hle2 : (t + 1) * p ^ r ≤ C :=
        (Nat.mul_le_mul_right (p ^ r) ht).trans (Nat.div_mul_le_self C (p ^ r))
      have hup : (q₀ + 1 + t) * p ^ r ≤ A := by
        have hexp : (q₀ + 1 + t) * p ^ r = q₀ * p ^ r + (t + 1) * p ^ r := by ring
        omega
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨hlow, hup⟩, dvd_mul_left (p ^ r) _⟩

private theorem card_multiples_Icc_one_eq {d : ℕ} (hd : 0 < d) (C : ℕ) :
    #{x ∈ Finset.Icc 1 C | d ∣ x} = C / d := by
  symm; rw [← Finset.card_range (C / d)]
  refine Finset.card_bij (fun t _ ↦ (t + 1) * d) (fun t ht ↦ ?_)
    (fun t₁ _ t₂ _ hEq ↦ by have := mul_right_cancel₀ hd.ne' hEq; omega) (fun x hx ↦ ?_)
  · rw [Finset.mem_range] at ht; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith, (Nat.mul_le_mul_right d ht).trans (Nat.div_mul_le_self C d)⟩,
      dvd_mul_left d _⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hx; rcases hx.2 with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hx
    · exact ⟨k - 1, Finset.mem_range.mpr (by
        have hk_le : k ≤ C / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith [hx.1.2]); omega),
        by rw [Nat.sub_add_cancel hk, mul_comm]⟩

private theorem addVal_prod_Icc {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) (K : ℕ) (I J : Finset ℕ)
    (hI : ∀ x ∈ I, 1 ≤ x ∧ x ≤ K) :
    let hf := isField_padic_of_legendreSym_eq_neg_one hleg
    let hpD := not_dvd_of_legendreSym_eq_neg_one hleg
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    let e := padicIntegerRingEquiv p hf hpD
    let ψ := mapRingHom (Int.castRingHom ℤ_[p]) a b
    IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b]
        (e.symm (ψ (∏ x ∈ I, ∏ y ∈ J, ⟨(x : ℤ), (y : ℤ)⟩))) =
      ((∑ r ∈ Finset.Icc 1 K, #{x ∈ I | p ^ r ∣ x} * #{y ∈ J | p ^ r ∣ y} : ℕ) : ℕ∞) := by
  intro hf hpD _ _ _ _ _ _ e ψ
  have hmap : e.symm (ψ (∏ x ∈ I, ∏ y ∈ J, ⟨(x : ℤ), (y : ℤ)⟩)) =
      ∏ x ∈ I, ∏ y ∈ J, e.symm ⟨((x : ℤ) : ℤ_[p]), ((y : ℤ) : ℤ_[p])⟩ := by
    simp only [map_prod]
    exact Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun y _ ↦ by congr 1
  rw [hmap, addVal_finset_prod]
  have hinner : ∀ x ∈ I,
      IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b]
          (∏ y ∈ J, e.symm ⟨((x : ℤ) : ℤ_[p]), ((y : ℤ) : ℤ_[p])⟩) =
        ∑ y ∈ J, ((∑ r ∈ Finset.Icc 1 K,
          if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) := fun x hx ↦ by
    rw [addVal_finset_prod]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hK' : ∀ r, K < r → ¬ ((p : ℤ) ^ r ∣ (x : ℤ) ∧ (p : ℤ) ^ r ∣ (y : ℤ)) :=
      fun r hr ⟨hdx, _⟩ ↦ by
        have hle : p ^ r ≤ x := Nat.le_of_dvd (hI x hx).1 (Int.natCast_dvd_natCast.mp hdx)
        have hlt : r < p ^ r := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_left hp.out.two_le r)
        have hxK := (hI x hx).2; omega
    rw [(orderValuation_coordinatewise_enat hleg hK').2]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [Finset.sum_congr rfl hinner]
  have hcast : ∑ x ∈ I, ∑ y ∈ J,
      ((∑ r ∈ Finset.Icc 1 K, if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) =
      ((∑ x ∈ I, ∑ y ∈ J, ∑ r ∈ Finset.Icc 1 K,
        if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0 : ℕ) : ℕ∞) := by push_cast; rfl
  rw [hcast]; congr 1
  calc ∑ x ∈ I, ∑ y ∈ J, ∑ r ∈ Finset.Icc 1 K, (if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0)
      = ∑ x ∈ I, ∑ r ∈ Finset.Icc 1 K, ∑ y ∈ J, (if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 K, ∑ x ∈ I, ∑ y ∈ J, (if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ r ∈ Finset.Icc 1 K, #{x ∈ I | p ^ r ∣ x} * #{y ∈ J | p ^ r ∣ y} := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hsep : ∀ x y, (if p ^ r ∣ x ∧ p ^ r ∣ y then 1 else 0) =
            (if p ^ r ∣ x then 1 else 0) * (if p ^ r ∣ y then 1 else 0) := fun x y ↦ by
          by_cases hx : p ^ r ∣ x <;> by_cases hy : p ^ r ∣ y <;> simp [hx, hy]
        simp_rw [hsep, ← Finset.sum_mul_sum, Finset.sum_boole, Nat.cast_id]

private def orderPadicIntToPadic (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    QuadraticAlgebra ℤ_[p] a b →+* QuadraticAlgebra ℚ_[p] a b where
  toFun z := ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

private lemma mul_div_cancel_left_qa {K : Type*} [Field K] {c d : K}
    [Fact (∀ r : K, r ^ 2 ≠ c + d * r)] {x y : QuadraticAlgebra K c d} (hx : x ≠ 0) :
    (x * y) / x = y := mul_div_cancel_left₀ y hx

/-- General $p$-integrality of `orderRectBinom`: for `legendreSym p (discr a b) = -1` and
`C ≤ A`, `D ≤ B`, `QuadraticAlgebra.IsModIntegral p (orderRectBinom a b A B C D)`. -/
theorem orderRectBinom_isModIntegral {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    IsModIntegral p (orderRectBinom a b A B C D) := by
  have : Fact (¬ IsSquare (discr (a : ℚ) (b : ℚ))) :=
    ⟨fun ⟨r, hr⟩ ↦ not_isSquare_discr_padic hleg ⟨(r : ℚ_[p]), by
      rw [discr_intCast] at hr ⊢
      simpa [Rat.cast_intCast] using congrArg (Rat.cast : ℚ → ℚ_[p]) hr⟩⟩
  have : NeZero (2 : ℚ_[p]) := ⟨two_ne_zero⟩
  have : Fact (¬ IsSquare (discr (a : ℚ_[p]) (b : ℚ_[p]))) := ⟨not_isSquare_discr_padic hleg⟩
  have hf := isField_padic_of_legendreSym_eq_neg_one hleg
  have hpD := not_dvd_of_legendreSym_eq_neg_one hleg
  let ψ := mapRingHom (Int.castRingHom ℤ_[p]) a b
  let numZ : QuadraticAlgebra ℤ a b :=
    ∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B, ⟨(x : ℤ), (y : ℤ)⟩
  let denZ : QuadraticAlgebra ℤ a b := orderRectFactorial a b C D
  have hdiv : ∃ w : QuadraticAlgebra ℤ_[p] a b, ψ numZ = ψ denZ * w ∧
      toPadic p a b (orderToRat a b denZ) ≠ 0 := by
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicTopologicalSpace p hf; let _ := padicValuativeExtension p hf
    let _ := padicIsNonarchimedeanLocalField p hf; let _ := padicIntegerRingAlgebra p hf
    let e := padicIntegerRingEquiv p hf hpD
    set K := max A B
    have hNumVal := addVal_prod_Icc hleg K (Finset.Icc (A - C + 1) A) (Finset.Icc (B - D + 1) B)
      (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; exact ⟨by omega, by omega⟩)
    have hDenVal := addVal_prod_Icc hleg K (Finset.Icc 1 C) (Finset.Icc 1 D)
      (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; exact ⟨hx.1, by omega⟩)
    have hValLe : IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b] (e.symm (ψ denZ)) ≤
        IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b] (e.symm (ψ numZ)) := by
      change IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b]
          (e.symm (ψ (orderRectFactorial a b C D))) ≤ _
      rw [orderRectFactorial_def] at *; rw [hDenVal, hNumVal, ENat.natCast_le_natCast]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hrPos : 0 < p ^ r := pow_pos hp.out.pos r
      rw [card_multiples_Icc_one_eq hrPos C, card_multiples_Icc_one_eq hrPos D]
      exact Nat.mul_le_mul (card_multiples_Icc_ge hp.out.pos r hCA)
        (card_multiples_Icc_ge hp.out.pos r hDB)
    obtain ⟨w, hw⟩ := (map_dvd_iff e.symm).mp (IsDiscreteValuationRing.addVal_le_iff_dvd.mp hValLe)
    refine ⟨w, hw, fun h0 ↦ ?_⟩
    have hcoe : (e.symm (ψ denZ) : QuadraticAlgebra ℚ_[p] a b) =
        toPadic p a b (orderToRat a b denZ) := by
      rw [coe_padicIntegerRingEquiv_symm_apply]; ext <;> rfl
    have htop := congrArg (IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b])
      (Subtype.ext (by rw [hcoe, h0]; rfl) : e.symm (ψ denZ) = 0)
    rw [IsDiscreteValuationRing.addVal_zero] at htop
    change IsDiscreteValuationRing.addVal 𝒪[QuadraticAlgebra ℚ_[p] a b]
        (e.symm (ψ (orderRectFactorial a b C D))) = ⊤ at htop
    rw [orderRectFactorial_def, hDenVal] at htop; exact ENat.natCast_ne_top _ htop
  obtain ⟨w, hw, hdenNe⟩ := hdiv
  have hNumEq : toPadic p a b (orderToRat a b numZ) = toPadic p a b
      (∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
        (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ a b)) := by
    congr 1; simp only [numZ, map_prod]; rfl
  have hProdEq : toPadic p a b (orderRectBinom a b A B C D) = orderPadicIntToPadic p a b w := by
    rw [orderRectBinom_eq_rectangle a b hCA hDB]
    change toPadic p a b ((∏ x ∈ Finset.Icc (A - C + 1) A, ∏ y ∈ Finset.Icc (B - D + 1) B,
      (⟨(x : ℚ), (y : ℚ)⟩ : QuadraticAlgebra ℚ a b)) / orderToRat a b denZ) = _
    rw [map_div₀, ← hNumEq]
    have hwQ : toPadic p a b (orderToRat a b numZ) =
        toPadic p a b (orderToRat a b denZ) * orderPadicIntToPadic p a b w := by
      have hmapW := congrArg (orderPadicIntToPadic p a b) hw; rw [map_mul] at hmapW
      have hL : orderPadicIntToPadic p a b (ψ numZ) =
          toPadic p a b (orderToRat a b numZ) := by ext <;> rfl
      have hR : orderPadicIntToPadic p a b (ψ denZ) =
          toPadic p a b (orderToRat a b denZ) := by ext <;> rfl
      rwa [← hL, ← hR]
    rw [hwQ]; exact mul_div_cancel_left_qa hdenNe
  refine (mem_range_mapRingHom_padicInt_iff _).mp ⟨w, ?_⟩; rw [hProdEq]; ext <;> rfl

/-- `toPadic` of `orderRectBinom` lies in the range of `QuadraticAlgebra ℤ_[p] a b` when
`legendreSym p (discr a b) = -1` and `C ≤ A`, `D ≤ B`. -/
theorem toPadic_orderRectBinom_mem_range {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    toPadic p a b (orderRectBinom a b A B C D) ∈
      Set.range (mapRingHom (algebraMap ℤ_[p] ℚ_[p]) a b) :=
  (mem_range_mapRingHom_padicInt_iff _).mpr (orderRectBinom_isModIntegral hleg hCA hDB)

/-- Canonical lift of `orderRectBinom a b A B C D` into `QuadraticAlgebra ℤ_[p] a b` for an inert
prime `p`. -/
noncomputable def orderRectBinomPadic (a b : ℤ) (p : ℕ) [Fact p.Prime] (A B C D : ℕ)
    (hleg : legendreSym p (discr a b) = -1) (hCA : C ≤ A) (hDB : D ≤ B) :
    QuadraticAlgebra ℤ_[p] a b :=
  padicLift (orderRectBinom a b A B C D) (orderRectBinom_isModIntegral hleg hCA hDB)

/-- Definitional unfolding of `orderRectBinomPadic`. -/
theorem orderRectBinomPadic_def (a b : ℤ) (p : ℕ) [Fact p.Prime] (A B C D : ℕ)
    (hleg : legendreSym p (discr a b) = -1) (hCA : C ≤ A) (hDB : D ≤ B) :
    orderRectBinomPadic a b p A B C D hleg hCA hDB =
      padicLift (orderRectBinom a b A B C D) (orderRectBinom_isModIntegral hleg hCA hDB) := rfl

@[simp, grind =] theorem coe_re_orderRectBinomPadic {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (A B C D : ℕ) (hleg : legendreSym p (discr a b) = -1) (hCA : C ≤ A) (hDB : D ≤ B) :
    ((orderRectBinomPadic a b p A B C D hleg hCA hDB).re : ℚ_[p]) =
      ((orderRectBinom a b A B C D).re : ℚ_[p]) := rfl

@[simp, grind =] theorem coe_im_orderRectBinomPadic {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (A B C D : ℕ) (hleg : legendreSym p (discr a b) = -1) (hCA : C ≤ A) (hDB : D ≤ B) :
    ((orderRectBinomPadic a b p A B C D hleg hCA hDB).im : ℚ_[p]) =
      ((orderRectBinom a b A B C D).im : ℚ_[p]) := rfl

/-- Mapping `orderRectBinomPadic` to `QuadraticAlgebra ℚ_[p] a b` recovers `toPadic`. -/
theorem mapRingHom_orderRectBinomPadic {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (A B C D : ℕ) (hleg : legendreSym p (discr a b) = -1) (hCA : C ≤ A) (hDB : D ≤ B) :
    mapRingHom (algebraMap ℤ_[p] ℚ_[p]) a b (orderRectBinomPadic a b p A B C D hleg hCA hDB) =
      toPadic p a b (orderRectBinom a b A B C D) :=
  mapRingHom_padicLift _ _

/-- Under `legendreSym p (discr a b) = -1` and `C ≤ A`, `D ≤ B`, `toPadic p a b (orderRectBinom
a b A B C D)` lies in `𝒪[QuadraticAlgebra ℚ_[p] a b]`. -/
theorem orderRectBinom_mem_integerRing {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    let hf := isField_padic_of_legendreSym_eq_neg_one hleg
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf
    toPadic p a b (orderRectBinom a b A B C D) ∈ 𝒪[QuadraticAlgebra ℚ_[p] a b] := by
  intro hf _ _ _
  have hpD := not_dvd_of_legendreSym_eq_neg_one hleg
  let _ := padicIntegerRingAlgebra p hf
  let z := (padicIntegerRingEquiv p hf hpD).symm (orderRectBinomPadic a b p A B C D hleg hCA hDB)
  rw [← mapRingHom_orderRectBinomPadic A B C D hleg hCA hDB,
    ← coe_padicIntegerRingEquiv_symm_apply p hf hpD]
  exact z.2

/-- For every prime `p % 4 = 3` and `C ≤ A`, `D ≤ B`, `rectBinom A B C D` is $p$-integral. -/
theorem rectBinom_isModIntegral {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) : IsModIntegral p (rectBinom A B C D) :=
  orderRectBinom_isModIntegral (legendreSym_neg_four_of_mod_four_eq_three hp4) hCA hDB

/-- Canonical lift of `rectBinom A B C D` into `QuadraticAlgebra ℤ_[p] (-1) 0` for `p % 4 = 3`. -/
noncomputable def rectBinomPadic (p : ℕ) [Fact p.Prime] (A B C D : ℕ) (hp4 : p % 4 = 3)
    (hCA : C ≤ A) (hDB : D ≤ B) : QuadraticAlgebra ℤ_[p] (-1 : ℤ) (0 : ℤ) :=
  orderRectBinomPadic (-1) 0 p A B C D (legendreSym_neg_four_of_mod_four_eq_three hp4) hCA hDB

/-- Definitional unfolding of `rectBinomPadic`. -/
theorem rectBinomPadic_def (p : ℕ) [Fact p.Prime] (A B C D : ℕ) (hp4 : p % 4 = 3)
    (hCA : C ≤ A) (hDB : D ≤ B) :
    rectBinomPadic p A B C D hp4 hCA hDB =
      orderRectBinomPadic (-1) 0 p A B C D
        (legendreSym_neg_four_of_mod_four_eq_three hp4) hCA hDB := rfl

/-- Mapping `rectBinomPadic` to `QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)` recovers `toPadic`. -/
theorem mapRingHom_rectBinomPadic {p : ℕ} [Fact p.Prime] (A B C D : ℕ)
    (hp4 : p % 4 = 3) (hCA : C ≤ A) (hDB : D ≤ B) :
    mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (-1 : ℤ) (0 : ℤ)
        (rectBinomPadic p A B C D hp4 hCA hDB) =
      toPadic p (-1) 0 (rectBinom A B C D) :=
  mapRingHom_orderRectBinomPadic A B C D _ hCA hDB

/-- For every prime `p % 4 = 3` and `C ≤ A`, `D ≤ B`, `toPadic p (-1) 0 (rectBinom A B C D)` lies
in `𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)]`. -/
theorem rectBinom_mem_integerRing {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {A B C D : ℕ} (hCA : C ≤ A) (hDB : D ≤ B) :
    let hf := isField_padic_of_legendreSym_eq_neg_one
      (legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4)
    let _ := padicFieldOfIsField p hf; let _ := padicValuativeRel p hf
    let _ := padicValuativeExtension p hf
    toPadic p (-1) 0 (rectBinom A B C D) ∈ 𝒪[QuadraticAlgebra ℚ_[p] (-1 : ℤ) (0 : ℤ)] :=
  orderRectBinom_mem_integerRing (legendreSym_neg_four_of_mod_four_eq_three hp4) hCA hDB

end Preliminaries

/-! ### 4. Concrete Non-Vacuity and Non-Integrality Witnesses -/

section Witnesses

private lemma fact_not_isSquare_neg_four : Fact (¬ IsSquare (discr (-1 : ℚ) 0)) :=
  ⟨by rw [discr_def]; rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]⟩

/-- Concrete evaluation $\mathcal{R}(2, 2; 1, 1) = 2$. -/
theorem rectBinom_two_two_one_one : rectBinom 2 2 1 1 = 2 := by
  have := fact_not_isSquare_neg_four
  rw [rectBinom_eq_rectangle (by decide) (by decide),
    div_eq_iff (rectToRat_rectFactorial_ne_zero 1 1)]
  simp only [Finset.Icc_self, Finset.prod_singleton, Nat.reduceSub, Nat.reduceAdd,
    rectFactorial_one_one]
  ext <;> norm_num

/-- Concrete evaluation $\mathcal{R}(4, 4; 2, 2) = 30$. -/
theorem rectBinom_four_four_two_two : rectBinom 4 4 2 2 = 30 := by
  have := fact_not_isSquare_neg_four
  rw [rectBinom_eq_rectangle (by decide) (by decide),
    div_eq_iff (rectToRat_rectFactorial_ne_zero 2 2), rectFactorial_eq_prod]
  have h34 : Finset.Icc (4 - 2 + 1) 4 = {3, 4} := by decide
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h34, h12, map_prod]
  simp only [Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton, Nat.reduceEqDiff,
    not_false_eq_true, map_mul]
  ext <;> norm_num

/-- Concrete evaluation $\mathcal{R}(6, 6; 3, 3) = 20008 / 5$. -/
theorem rectBinom_six_six_three_three :
    rectBinom 6 6 3 3 = ((20008 / 5 : ℚ) : QuadraticAlgebra ℚ (-1) 0) := by
  have := fact_not_isSquare_neg_four
  rw [rectBinom_eq_rectangle (by decide) (by decide),
    div_eq_iff (rectToRat_rectFactorial_ne_zero 3 3), rectFactorial_eq_prod]
  have h46 : Finset.Icc (6 - 3 + 1) 6 = {4, 5, 6} := by decide
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h46, h13, map_prod]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, map_mul]
  ext <;> norm_num [QuadraticAlgebra.norm_def]

/-- `rectBinom 6 6 3 3 = 20008 / 5` is $7$-integral ($7 \equiv 3 \pmod 4$) and not $5$-integral
($5 \equiv 1 \pmod 4$). -/
theorem rectBinom_six_six_three_three_integrality_witness :
    IsModIntegral 7 (rectBinom 6 6 3 3) ∧ ¬ IsModIntegral 5 (rectBinom 6 6 3 3) := by
  rw [rectBinom_six_six_three_three, isModIntegral_iff, isModIntegral_iff]
  norm_num [Rat.isModIntegral_iff]

end Witnesses

end Papers.arxiv_2608_00347
