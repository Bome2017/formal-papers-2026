module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Pratsiovytyi, O. P. Makarchuk, S. P.
   Ratushniak, "An analogue of the Gauss-Kuzmin problem for continued A2-fractions",
   arXiv:2606.03229 (v1), https://arxiv.org/abs/2606.03229. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continued $A_2$-Fractions, Continuants, and Cylinders

Foundational definitions and structural lemmas for continued fractions over the two-symbol
alphabet $A_2 = \{1/2, 1\}$ on the interval $I = [1/2, 1]$, corresponding to the Introduction
of Pratsiovytyi, Makarchuk, and Ratushniak (`arXiv:2606.03229v1`).

## Main declarations

- `a2UnitInterval`, `symmIcc`, `symmIoo`: the interval $I = [1/2, 1]$ and symmetric segment
  notation $[x; y]^* = [\min(x, y), \max(x, y)]$.
- `IsA2Digit`, `a2Digit`, `a2Word`: the alphabet $A_2 = \{1/2, 1\}$ and finite $A_2$-words.
- `a2Den`, `a2PrevDen`, `a2Num`, `a2PrevNum`: real continuant denominators and numerators
  $q_n, q_{n-1}, p_n, p_{n-1}$ built on `GenContFract.continuant`.
- `a2Num_mul_a2PrevDen_sub`: Cassini's determinant identity
  $p_n q_{n-1} - q_n p_{n-1} = (-1)^{n+1}$.
- `finContFract`: finite continued fraction evaluation $[0; a_1, \dots, a_n]$, with Möbius tail
  substitution and Galois reversal $q_n / q_{n-1} = [\alpha_n; \alpha_{n-1}, \dots, \alpha_1]$.
- `five_sixths_le_a2Den_div_a2PrevDen`, `a2Den_div_a2PrevDen_le_three`: sharp ratio bounds
  $q_n / q_{n-1} \in [5/6, 3]$ for all $n \ge 2$ (at $n = 1$, $q_1 / q_0 = \alpha_1 \in \{1/2, 1\}$
  with $1/2 < 5/6$).
- `a2MinDen`, `a2MinDen_eq_binet`, `a2MinDen_le_a2Den`: Fibonacci-type minimal denominator
  sequence and Binet closed form.
- `sum_a2Cylinder_weight_eq_one`: exact partition identity
  $\sum_{(\alpha_1, \dots, \alpha_n) \in A_2^n}
  ((q_n + \frac{1}{2} q_{n-1})(q_n + q_{n-1}))^{-1} = 1$.

## Source correspondence

- `PMR_2026.tex`, Introduction (lines 140–188), Eq. (2), and
  Section 2–3 identities (lines 297–310, 523–525).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_03229

/-! ### The $A_2$ Alphabet and Interval -/

/-- The canonical interval $I = [1/2, 1]$ for $A_2$-continued fractions. -/
noncomputable def a2UnitInterval : Set ℝ := Set.Icc (1 / 2 : ℝ) 1

/-- Definitional unfolding of `a2UnitInterval`. -/
theorem a2UnitInterval_def : a2UnitInterval = Set.Icc (1 / 2 : ℝ) 1 := rfl

/-- Membership characterization for `a2UnitInterval`. -/
@[simp] theorem a2UnitInterval_iff {x : ℝ} : x ∈ a2UnitInterval ↔ (1 / 2 : ℝ) ≤ x ∧ x ≤ 1 := Iff.rfl

/-- Symmetric closed interval $[x; y]^* = [\min(x, y), \max(x, y)]$. -/
def symmIcc (x y : ℝ) : Set ℝ := Set.Icc (min x y) (max x y)

/-- Definitional unfolding of `symmIcc`. -/
theorem symmIcc_def (x y : ℝ) : symmIcc x y = Set.Icc (min x y) (max x y) := rfl

/-- Membership characterization for `symmIcc`. -/
theorem symmIcc_iff {x y z : ℝ} : z ∈ symmIcc x y ↔ min x y ≤ z ∧ z ≤ max x y := Iff.rfl

/-- Symmetric open interval $(x; y)^* = (\min(x, y), \max(x, y))$. -/
def symmIoo (x y : ℝ) : Set ℝ := Set.Ioo (min x y) (max x y)

/-- Definitional unfolding of `symmIoo`. -/
theorem symmIoo_def (x y : ℝ) : symmIoo x y = Set.Ioo (min x y) (max x y) := rfl

/-- Membership characterization for `symmIoo`. -/
theorem symmIoo_iff {x y z : ℝ} : z ∈ symmIoo x y ↔ min x y < z ∧ z < max x y := Iff.rfl

/-- Symmetric closed interval is symmetric in its endpoints. -/
theorem symmIcc_comm (x y : ℝ) : symmIcc x y = symmIcc y x := by
  simp [symmIcc, min_comm, max_comm]

/-- Symmetric open interval is symmetric in its endpoints. -/
theorem symmIoo_comm (x y : ℝ) : symmIoo x y = symmIoo y x := by
  simp [symmIoo, min_comm, max_comm]

/-- Length of a symmetric closed interval `symmIcc x y`. -/
theorem volume_real_symmIcc (x y : ℝ) : volume.real (symmIcc x y) = |y - x| := by
  rw [symmIcc, Real.volume_real_Icc_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]

/-- Length of a symmetric open interval `symmIoo x y`. -/
theorem volume_real_symmIoo (x y : ℝ) : volume.real (symmIoo x y) = |y - x| := by
  rw [symmIoo, Real.volume_real_Ioo, max_sub_min_eq_abs, abs_sub_comm, max_eq_left (abs_nonneg _)]

/-- Predicate characterizing elements of the alphabet $A_2 = \{1/2, 1\}$. -/
def IsA2Digit (a : ℝ) : Prop := a = 1 / 2 ∨ a = 1

/-- Boolean-indexed $A_2$ digit: `false ↦ 1/2`, `true ↦ 1`. -/
noncomputable def a2Digit (b : Bool) : ℝ := if b then 1 else 1 / 2

/-- Definitional unfolding of `a2Digit`. -/
theorem a2Digit_def (b : Bool) : a2Digit b = if b then 1 else 1 / 2 := rfl

/-- Value of `a2Digit false`. -/
@[simp] theorem a2Digit_false : a2Digit false = 1 / 2 := rfl

/-- Value of `a2Digit true`. -/
@[simp] theorem a2Digit_true : a2Digit true = 1 := rfl

/-- Every `a2Digit b` belongs to $A_2$. -/
theorem isA2Digit_a2Digit (b : Bool) : IsA2Digit (a2Digit b) := by
  cases b <;> simp [IsA2Digit]

/-- Lower bound `1/2 ≤ a2Digit b`. -/
theorem one_half_le_a2Digit (b : Bool) : 1 / 2 ≤ a2Digit b := by
  cases b <;> norm_num

/-- Upper bound `a2Digit b ≤ 1`. -/
theorem a2Digit_le_one (b : Bool) : a2Digit b ≤ 1 := by
  cases b <;> norm_num

/-- Positivity `0 < a2Digit b`. -/
theorem a2Digit_pos (b : Bool) : 0 < a2Digit b := by
  linarith [one_half_le_a2Digit b]

/-- Lower bound `1/2 ≤ a` for `IsA2Digit a`. -/
theorem IsA2Digit.one_half_le {a : ℝ} (ha : IsA2Digit a) : 1 / 2 ≤ a := by
  rcases ha with rfl | rfl <;> norm_num

/-- Upper bound `a ≤ 1` for `IsA2Digit a`. -/
theorem IsA2Digit.le_one {a : ℝ} (ha : IsA2Digit a) : a ≤ 1 := by
  rcases ha with rfl | rfl <;> norm_num

/-- Positivity `0 < a` for `IsA2Digit a`. -/
theorem IsA2Digit.pos {a : ℝ} (ha : IsA2Digit a) : 0 < a := by
  linarith [ha.one_half_le]

/-- Convert a finite Boolean word `u : Fin n → Bool` to a list of real $A_2$-digits. -/
noncomputable def a2Word {n : ℕ} (u : Fin n → Bool) : List ℝ :=
  List.ofFn fun i ↦ a2Digit (u i)

/-- Definitional unfolding of `a2Word`. -/
theorem a2Word_def {n : ℕ} (u : Fin n → Bool) :
    a2Word u = List.ofFn (fun i ↦ a2Digit (u i)) := rfl

/-- Length of `a2Word u`. -/
@[simp] theorem a2Word_length {n : ℕ} (u : Fin n → Bool) : (a2Word u).length = n := by
  simp [a2Word]

/-- Every entry of `a2Word u` is an $A_2$-digit. -/
theorem isA2Digit_mem_a2Word {n : ℕ} (u : Fin n → Bool) {a : ℝ} (ha : a ∈ a2Word u) :
    IsA2Digit a := by
  rw [a2Word, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact isA2Digit_a2Digit (u i)

/-- Every entry of `a2Word u` is strictly positive. -/
theorem pos_mem_a2Word {n : ℕ} (u : Fin n → Bool) {a : ℝ} (ha : a ∈ a2Word u) : 0 < a :=
  (isA2Digit_mem_a2Word u ha).pos

/-- Empty word `a2Word u = []` for `n = 0`. -/
@[simp] theorem a2Word_zero (u : Fin 0 → Bool) : a2Word u = [] := by
  simp [a2Word]

/-- Single-digit word `a2Word u = [a2Digit (u 0)]` for `n = 1`. -/
@[simp] theorem a2Word_one (u : Fin 1 → Bool) : a2Word u = [a2Digit (u 0)] := by
  simp [a2Word, List.ofFn_succ]

/-- Cons decomposition of `a2Word u` for `u : Fin (n + 1) → Bool`. -/
theorem a2Word_succ_cons {n : ℕ} (u : Fin (n + 1) → Bool) :
    a2Word u = a2Digit (u 0) :: a2Word (Fin.tail u) := by
  simp [a2Word, List.ofFn_succ, Fin.tail]

/-- Snoc (right-append) decomposition of `a2Word u` for `u : Fin (n + 1) → Bool`. -/
theorem a2Word_succ_append {n : ℕ} (u : Fin (n + 1) → Bool) :
    a2Word u = a2Word (Fin.init u) ++ [a2Digit (u (Fin.last n))] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [a2Word, Fin.init, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.getElem_singleton]
    split_ifs with h
    · rfl
    · have hi : i = n := by
        simp only [a2Word_length] at h1
        omega
      subst hi
      rfl

/-! ### Real Continuants and Cassini's Identity -/

/-- Continuant denominator $q_n = K(\alpha_1, \dots, \alpha_n)$ for a real list `w`. -/
def a2Den (w : List ℝ) : ℝ := GenContFract.continuant w

/-- Previous continuant denominator $q_{n-1}$ (`0` for `[]`, $K(\alpha_1, \dots, \alpha_{n-1})$
otherwise). -/
def a2PrevDen : List ℝ → ℝ
  | [] => 0
  | a :: rest => GenContFract.continuant (a :: rest).dropLast

/-- Continuant numerator $p_n$ for $[0; \alpha_1, \dots, \alpha_n]$ (`0` for `[]`,
$K(\alpha_2, \dots, \alpha_n)$ otherwise). -/
def a2Num : List ℝ → ℝ
  | [] => 0
  | _ :: rest => GenContFract.continuant rest

/-- Previous continuant numerator $p_{n-1}$ (`1` for `[]`, `0` for `[a]`,
$K(\alpha_2, \dots, \alpha_{n-1})$ otherwise). -/
def a2PrevNum : List ℝ → ℝ
  | [] => 1
  | [_] => 0
  | _ :: b :: rest => GenContFract.continuant (b :: rest).dropLast

@[simp] theorem a2Den_nil : a2Den [] = 1 := GenContFract.continuant_nil
@[simp] theorem a2Den_singleton (a : ℝ) : a2Den [a] = a := GenContFract.continuant_singleton a
@[simp] theorem a2Den_cons_cons (a b : ℝ) (rest : List ℝ) :
    a2Den (a :: b :: rest) = a * a2Den (b :: rest) + a2Den rest :=
  GenContFract.continuant_cons_cons a b rest

@[simp] theorem a2PrevDen_nil : a2PrevDen [] = 0 := rfl
@[simp] theorem a2PrevDen_singleton (a : ℝ) : a2PrevDen [a] = 1 := GenContFract.continuant_nil
@[simp] theorem a2PrevDen_cons_cons (a b : ℝ) (rest : List ℝ) :
    a2PrevDen (a :: b :: rest) = GenContFract.continuant (a :: (b :: rest).dropLast) := rfl

@[simp] theorem a2Num_nil : a2Num [] = 0 := rfl
@[simp] theorem a2Num_cons (a : ℝ) (rest : List ℝ) : a2Num (a :: rest) = a2Den rest := rfl

@[simp] theorem a2PrevNum_nil : a2PrevNum [] = 1 := rfl
@[simp] theorem a2PrevNum_singleton (a : ℝ) : a2PrevNum [a] = 0 := rfl
@[simp] theorem a2PrevNum_cons (a : ℝ) (rest : List ℝ) :
    a2PrevNum (a :: rest) = a2PrevDen rest := by
  cases rest <;> rfl

/-- Right-append recurrence `a2PrevDen (w ++ [c]) = a2Den w`. -/
@[simp] theorem a2PrevDen_append_singleton (w : List ℝ) (c : ℝ) :
    a2PrevDen (w ++ [c]) = a2Den w := by
  cases w with
  | nil => rfl
  | cons a rest =>
    rw [List.cons_append, a2PrevDen]
    have hdl : (a :: (rest ++ [c])).dropLast = a :: rest := by
      simpa using (List.dropLast_concat (l₁ := a :: rest) (b := c))
    rw [hdl, a2Den]

/-- Right-append recurrence `a2Den (w ++ [c]) = a2Den w * c + a2PrevDen w`. -/
@[simp] theorem a2Den_append_singleton (w : List ℝ) (c : ℝ) :
    a2Den (w ++ [c]) = a2Den w * c + a2PrevDen w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b _ =>
    rw [List.append_assoc, List.singleton_append, a2Den, GenContFract.continuant_concat_two]
    simp [a2Den]

/-- Right-append recurrence `a2PrevNum (w ++ [c]) = a2Num w`. -/
@[simp] theorem a2PrevNum_append_singleton (w : List ℝ) (c : ℝ) :
    a2PrevNum (w ++ [c]) = a2Num w := by
  cases w with
  | nil => rfl
  | cons a rest => simp

/-- Right-append recurrence `a2Num (w ++ [c]) = a2Num w * c + a2PrevNum w`. -/
@[simp] theorem a2Num_append_singleton (w : List ℝ) (c : ℝ) :
    a2Num (w ++ [c]) = a2Num w * c + a2PrevNum w := by
  cases w with
  | nil => simp
  | cons a rest => simp

/-- Left-prepend recurrence `a2Den (a :: w) = a * a2Den w + a2Num w`. -/
theorem a2Den_cons (a : ℝ) (w : List ℝ) :
    a2Den (a :: w) = a * a2Den w + a2Num w := by
  cases w <;> simp

/-- Left-prepend recurrence `a2PrevDen (a :: w) = a * a2PrevDen w + a2PrevNum w`. -/
theorem a2PrevDen_cons (a : ℝ) (w : List ℝ) :
    a2PrevDen (a :: w) = a * a2PrevDen w + a2PrevNum w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u c _ =>
    rw [← List.cons_append, a2PrevDen_append_singleton, a2PrevDen_append_singleton,
      a2PrevNum_append_singleton, a2Den_cons]

/-- Cassini's determinant identity: $p_n q_{n-1} - q_n p_{n-1} = (-1)^{n+1}$. -/
theorem a2Num_mul_a2PrevDen_sub (w : List ℝ) :
    a2Num w * a2PrevDen w - a2Den w * a2PrevNum w = (-1 : ℝ) ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u c ih =>
    simp only [a2Num_append_singleton, a2PrevDen_append_singleton, a2Den_append_singleton,
      a2PrevNum_append_singleton, List.length_append, List.length_singleton]
    have hpow : (-1 : ℝ) ^ (u.length + 1 + 1) = -((-1 : ℝ) ^ (u.length + 1)) := by
      rw [pow_succ]; ring
    rw [hpow]
    linear_combination -ih

/-- Positivity and nonnegativity of continuant denominators for positive entries. -/
theorem a2Den_pos_and_a2PrevDen_nonneg (w : List ℝ) (hw : ∀ a ∈ w, 0 < a) :
    0 < a2Den w ∧ 0 ≤ a2PrevDen w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u c ih =>
    obtain ⟨hq, hqp⟩ := ih fun a ha ↦ hw a (List.mem_append_left _ ha)
    have hc : 0 < c := hw c (List.mem_append_right _ (List.mem_singleton_self c))
    simp only [a2Den_append_singleton, a2PrevDen_append_singleton]
    exact ⟨add_pos_of_pos_of_nonneg (mul_pos hq hc) hqp, hq.le⟩

/-- Strict positivity of `a2Den w` when every entry of `w` is positive. -/
theorem a2Den_pos {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) : 0 < a2Den w :=
  (a2Den_pos_and_a2PrevDen_nonneg w hw).1

/-- Nonnegativity of `a2PrevDen w` when every entry of `w` is positive. -/
theorem a2PrevDen_nonneg {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) : 0 ≤ a2PrevDen w :=
  (a2Den_pos_and_a2PrevDen_nonneg w hw).2

/-- Strict positivity of `a2PrevDen w` when `w ≠ []` and every entry of `w` is positive. -/
theorem a2PrevDen_pos {w : List ℝ} (hne : w ≠ []) (hw : ∀ a ∈ w, 0 < a) : 0 < a2PrevDen w := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, c, rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append] at hw ⊢
    rw [a2PrevDen_append_singleton]
    exact a2Den_pos fun a ha ↦ hw a (List.mem_append_left _ ha)

/-! ### Finite Continued Fractions, Möbius Substitution, and Reversal -/

/-- Finite continued fraction evaluation $[0; a_1, \dots, a_n]$. -/
noncomputable def finContFract : List ℝ → ℝ
  | [] => 0
  | a :: rest => 1 / (a + finContFract rest)

@[simp] theorem finContFract_nil : finContFract [] = 0 := rfl
@[simp] theorem finContFract_cons (a : ℝ) (rest : List ℝ) :
    finContFract (a :: rest) = 1 / (a + finContFract rest) := rfl

/-- Nonnegativity of `finContFract w` when all entries are positive. -/
theorem finContFract_nonneg {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) : 0 ≤ finContFract w := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    have ha : 0 < a := hw a List.mem_cons_self
    have hr : 0 ≤ finContFract rest := ih fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    rw [finContFract_cons]
    positivity

/-- Quotient representation `finContFract w = a2Num w / a2Den w` for positive entries. -/
theorem finContFract_eq_a2Num_div_a2Den {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) :
    finContFract w = a2Num w / a2Den w := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    have ha : 0 < a := hw a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    have hden_pos : 0 < a2Den rest := a2Den_pos hrest
    have hnum_nonneg : 0 ≤ a2Num rest := by
      cases rest with
      | nil => simp
      | cons b tl => exact (a2Den_pos fun x hx ↦ hrest x (List.mem_cons_of_mem b hx)).le
    rw [finContFract_cons, ih hrest, a2Num_cons, a2Den_cons]
    have hne1 : a2Den rest ≠ 0 := hden_pos.ne'
    have hne2 : a * a2Den rest + a2Num rest ≠ 0 := by positivity
    field_simp [hne1, hne2]

/-- Right-tail Möbius evaluation
$[0; a_1, \dots, a_n, t] = (p_n t + p_{n-1}) / (q_n t + q_{n-1})$. -/
theorem finContFract_append_singleton {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) {t : ℝ} (ht : 0 < t) :
    finContFract (w ++ [t]) =
      (a2Num w * t + a2PrevNum w) / (a2Den w * t + a2PrevDen w) := by
  have hwt : ∀ a ∈ w ++ [t], 0 < a := by
    intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hw a ha
    · exact ht
  rw [finContFract_eq_a2Num_div_a2Den hwt, a2Num_append_singleton, a2Den_append_singleton]

/-- Inverse-tail Möbius evaluation
$[0; a_1, \dots, a_n, x^{-1}] = (p_n + x p_{n-1}) / (q_n + x q_{n-1})$. -/
theorem finContFract_append_inv {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) {x : ℝ} (hx : 0 < x) :
    finContFract (w ++ [x⁻¹]) =
      (a2Num w + x * a2PrevNum w) / (a2Den w + x * a2PrevDen w) := by
  rw [finContFract_append_singleton hw (inv_pos.mpr hx)]
  have hden1 : a2Den w * x⁻¹ + a2PrevDen w ≠ 0 := by
    have := a2Den_pos hw
    have := a2PrevDen_nonneg hw
    positivity
  have hden2 : a2Den w + x * a2PrevDen w ≠ 0 := by
    have := a2Den_pos hw
    have := a2PrevDen_nonneg hw
    positivity
  have hx0 : x ≠ 0 := hx.ne'
  field_simp [hx0, hden1, hden2]

/-- Difference between two Möbius-tail evaluations:
$[0; w, \alpha^{-1}] - [0; w, \beta^{-1}] =
(-1)^{n+1} (\beta - \alpha) / ((q_n + \alpha q_{n-1})(q_n + \beta q_{n-1}))$. -/
theorem finContFract_append_inv_sub {w : List ℝ} (hw : ∀ a ∈ w, 0 < a) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    finContFract (w ++ [α⁻¹]) - finContFract (w ++ [β⁻¹]) =
      (-1 : ℝ) ^ (w.length + 1) * (β - α) /
        ((a2Den w + α * a2PrevDen w) * (a2Den w + β * a2PrevDen w)) := by
  rw [finContFract_append_inv hw hα, finContFract_append_inv hw hβ]
  have hq : 0 < a2Den w := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen w := a2PrevDen_nonneg hw
  have hd1 : a2Den w + α * a2PrevDen w ≠ 0 := by positivity
  have hd2 : a2Den w + β * a2PrevDen w ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2]
  congr 1
  have hcas := a2Num_mul_a2PrevDen_sub w
  linear_combination (β - α) * hcas

/-- Reversal symmetry for numerators: `a2Num u.reverse = a2PrevDen u`. -/
theorem a2Num_reverse (u : List ℝ) : a2Num u.reverse = a2PrevDen u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b _ =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, a2Num_cons,
      a2PrevDen_append_singleton]
    exact GenContFract.continuant_reverse v

/-- Galois reversal for denominator ratios: for $w = u ++ [c]$ with positive entries,
$q_n(w) / q_{n-1}(w) = c + [0; u^{\mathrm{rev}}]$. -/
theorem a2Den_div_a2PrevDen_append_singleton {u : List ℝ} (hu : ∀ a ∈ u, 0 < a) (c : ℝ) :
    a2Den (u ++ [c]) / a2PrevDen (u ++ [c]) = c + finContFract u.reverse := by
  have hu_rev : ∀ a ∈ u.reverse, 0 < a := fun a ha ↦ hu a (List.mem_reverse.mp ha)
  have hq_pos : 0 < a2Den u := a2Den_pos hu
  rw [a2Den_append_singleton, a2PrevDen_append_singleton, finContFract_eq_a2Num_div_a2Den hu_rev,
    a2Num_reverse]
  have hrev_den : a2Den u.reverse = a2Den u := GenContFract.continuant_reverse u
  rw [hrev_den]
  have hne : a2Den u ≠ 0 := hq_pos.ne'
  field_simp [hne]

/-! ### Ratio Bounds $q_n / q_{n-1} \in [5/6, 3]$ for $n \ge 2$ -/

/-- Bounds `1/3 ≤ finContFract l ≤ 2` for every nonempty $A_2$-list `l`. -/
theorem finContFract_a2_bounds {l : List ℝ} (hne : l ≠ []) (hl : ∀ a ∈ l, IsA2Digit a) :
    1 / 3 ≤ finContFract l ∧ finContFract l ≤ 2 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    have ha : IsA2Digit a := hl a List.mem_cons_self
    cases rest with
    | nil =>
      rw [finContFract_cons, finContFract_nil, add_zero]
      rcases ha with rfl | rfl <;> constructor <;> norm_num
    | cons b tl =>
      obtain ⟨hlo, hhi⟩ := ih (by simp) fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      rw [finContFract_cons]
      rcases ha with rfl | rfl
      · constructor
        · rw [one_div_le_one_div (by positivity) (by linarith)]
          linarith
        · rw [one_div_le (by linarith) (by norm_num)]
          linarith
      · constructor
        · rw [one_div_le_one_div (by positivity) (by linarith)]
          linarith
        · rw [one_div_le (by linarith) (by norm_num)]
          linarith

/-- Sharp ratio bounds $5/6 \le q_n / q_{n-1} \le 3$ for every $A_2$-word of length $n \ge 2$. -/
theorem five_sixths_le_a2Den_div_a2PrevDen_and_le_three {w : List ℝ} (hlen : 2 ≤ w.length)
    (hw : ∀ a ∈ w, IsA2Digit a) :
    5 / 6 ≤ a2Den w / a2PrevDen w ∧ a2Den w / a2PrevDen w ≤ 3 := by
  rcases w.eq_nil_or_concat with rfl | ⟨u, c, rfl⟩
  · simp at hlen
  · rw [List.concat_eq_append] at hlen hw ⊢
    have hu_ne : u ≠ [] := by
      intro hnil
      subst hnil
      simp at hlen
    have hu : ∀ a ∈ u, IsA2Digit a := fun a ha ↦ hw a (List.mem_append_left _ ha)
    have hu_pos : ∀ a ∈ u, 0 < a := fun a ha ↦ (hu a ha).pos
    have hc : IsA2Digit c := hw c (List.mem_append_right _ (List.mem_singleton_self c))
    have hrev_ne : u.reverse ≠ [] := by simpa using hu_ne
    have hrev_a2 : ∀ a ∈ u.reverse, IsA2Digit a := fun a ha ↦ hu a (List.mem_reverse.mp ha)
    obtain ⟨hlo, hhi⟩ := finContFract_a2_bounds hrev_ne hrev_a2
    rw [a2Den_div_a2PrevDen_append_singleton hu_pos c]
    exact ⟨by linarith [hc.one_half_le], by linarith [hc.le_one]⟩

/-- Lower ratio bound $5/6 \le q_n / q_{n-1}$ for $n \ge 2$. -/
theorem five_sixths_le_a2Den_div_a2PrevDen {w : List ℝ} (hlen : 2 ≤ w.length)
    (hw : ∀ a ∈ w, IsA2Digit a) :
    5 / 6 ≤ a2Den w / a2PrevDen w :=
  (five_sixths_le_a2Den_div_a2PrevDen_and_le_three hlen hw).1

/-- Upper ratio bound $q_n / q_{n-1} \le 3$ for $n \ge 2$. -/
theorem a2Den_div_a2PrevDen_le_three {w : List ℝ} (hlen : 2 ≤ w.length)
    (hw : ∀ a ∈ w, IsA2Digit a) :
    a2Den w / a2PrevDen w ≤ 3 :=
  (five_sixths_le_a2Den_div_a2PrevDen_and_le_three hlen hw).2

/-! ### Minimal Denominator Sequence and Binet Closed Form -/

/-- Minimal denominator sequence $\tilde{q}_n$ attained at the all-$1/2$ word:
$\tilde{q}_0 = 1$, $\tilde{q}_1 = 1/2$,
$\tilde{q}_{n+2} = \frac{1}{2}\tilde{q}_{n+1} + \tilde{q}_n$. -/
noncomputable def a2MinDen : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | n + 2 => (1 / 2 : ℝ) * a2MinDen (n + 1) + a2MinDen n

@[simp] theorem a2MinDen_zero : a2MinDen 0 = 1 := rfl
@[simp] theorem a2MinDen_one : a2MinDen 1 = 1 / 2 := rfl
@[simp] theorem a2MinDen_add_two (n : ℕ) :
    a2MinDen (n + 2) = (1 / 2 : ℝ) * a2MinDen (n + 1) + a2MinDen n := rfl

theorem a2MinDen_two : a2MinDen 2 = 5 / 4 := by
  rw [a2MinDen_add_two 0, a2MinDen_one, a2MinDen_zero]; norm_num

theorem a2MinDen_three : a2MinDen 3 = 9 / 8 := by
  rw [a2MinDen_add_two 1, a2MinDen_two, a2MinDen_one]; norm_num

theorem a2MinDen_five : a2MinDen 5 = 65 / 32 := by
  have h4 : a2MinDen 4 = 29 / 16 := by
    rw [a2MinDen_add_two 2, a2MinDen_three, a2MinDen_two]; norm_num
  rw [a2MinDen_add_two 3, h4, a2MinDen_three]; norm_num

theorem a2MinDen_six : a2MinDen 6 = 181 / 64 := by
  have h4 : a2MinDen 4 = 29 / 16 := by
    rw [a2MinDen_add_two 2, a2MinDen_three, a2MinDen_two]; norm_num
  rw [a2MinDen_add_two 4, a2MinDen_five, h4]; norm_num

/-- Strict positivity of `a2MinDen n`. -/
theorem a2MinDen_pos (n : ℕ) : 0 < a2MinDen n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · norm_num
    · norm_num
    · rw [a2MinDen_add_two]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      positivity

/-- Lower bound `a2MinDen w.length ≤ a2Den w` and `a2MinDen (w.length - 1) ≤ a2PrevDen w`
for every $A_2$-word `w`. -/
theorem a2MinDen_le_a2Den_and_prev (w : List ℝ) (hw : ∀ a ∈ w, IsA2Digit a) :
    a2MinDen w.length ≤ a2Den w ∧ (1 ≤ w.length → a2MinDen (w.length - 1) ≤ a2PrevDen w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u c ih =>
    obtain ⟨hq, hqp⟩ := ih fun a ha ↦ hw a (List.mem_append_left _ ha)
    have hc : IsA2Digit c := hw c (List.mem_append_right _ (List.mem_singleton_self c))
    simp only [a2Den_append_singleton, a2PrevDen_append_singleton, List.length_append,
      List.length_singleton, Nat.add_sub_cancel]
    refine ⟨?_, fun _ ↦ hq⟩
    cases hu : u.length with
    | zero =>
      have hnil : u = [] := List.length_eq_zero_iff.mp hu
      subst hnil
      simp only [a2Den_nil, a2PrevDen_nil, one_mul, add_zero]
      exact hc.one_half_le
    | succ k =>
      have h1 : 1 ≤ u.length := by omega
      have hqp' : a2MinDen k ≤ a2PrevDen u := by
        have := hqp h1
        rwa [hu, Nat.add_sub_cancel] at this
      have hq' : a2MinDen (k + 1) ≤ a2Den u := by rwa [hu] at hq
      rw [a2MinDen_add_two]
      have hmul : (1 / 2 : ℝ) * a2MinDen (k + 1) ≤ a2Den u * c := by
        calc (1 / 2 : ℝ) * a2MinDen (k + 1)
            = a2MinDen (k + 1) * (1 / 2) := by ring
          _ ≤ a2Den u * c :=
              mul_le_mul hq' hc.one_half_le (by norm_num)
                (a2Den_pos fun a ha ↦ (hw a (List.mem_append_left _ ha)).pos).le
      linarith

/-- Minimal denominator lower bound $q_n \ge \tilde{q}_n$ for every $A_2$-word of length $n$. -/
theorem a2MinDen_le_a2Den {w : List ℝ} (hw : ∀ a ∈ w, IsA2Digit a) :
    a2MinDen w.length ≤ a2Den w :=
  (a2MinDen_le_a2Den_and_prev w hw).1

/-- Previous denominator lower bound $q_{n-1} \ge \tilde{q}_{n-1}$ for $n \ge 1$. -/
theorem a2MinDen_le_a2PrevDen {w : List ℝ} (hlen : 1 ≤ w.length) (hw : ∀ a ∈ w, IsA2Digit a) :
    a2MinDen (w.length - 1) ≤ a2PrevDen w :=
  (a2MinDen_le_a2Den_and_prev w hw).2 hlen

/-- Exact Binet closed form (Eq. (13) in `PMR_2026.tex`, line 525):
$\tilde{q}_n = \frac{2\sqrt{17}}{17}\left(\left(\frac{1+\sqrt{17}}{4}\right)^{n+1} -
\left(\frac{1-\sqrt{17}}{4}\right)^{n+1}\right)$. -/
theorem a2MinDen_eq_binet (n : ℕ) :
    a2MinDen n = (2 * Real.sqrt 17 / 17) *
      (((1 + Real.sqrt 17) / 4) ^ (n + 1) - ((1 - Real.sqrt 17) / 4) ^ (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    rcases n with _ | _ | k
    · simp only [a2MinDen_zero, zero_add, pow_one]
      have hdiff : (1 + Real.sqrt 17) / 4 - (1 - Real.sqrt 17) / 4 = Real.sqrt 17 / 2 := by ring
      rw [hdiff]
      calc (1 : ℝ) = (2 * Real.sqrt 17 ^ 2 / 17) / 2 := by rw [hsq]; norm_num
        _ = (2 * Real.sqrt 17 / 17) * (Real.sqrt 17 / 2) := by ring
    · change a2MinDen 1 = _
      rw [a2MinDen_one]
      have hdiff : ((1 + Real.sqrt 17) / 4) ^ 2 - ((1 - Real.sqrt 17) / 4) ^ 2 =
          Real.sqrt 17 / 4 := by ring
      rw [hdiff]
      calc (1 / 2 : ℝ) = (2 * Real.sqrt 17 ^ 2 / 17) / 4 := by rw [hsq]; norm_num
        _ = (2 * Real.sqrt 17 / 17) * (Real.sqrt 17 / 4) := by ring
    · rw [a2MinDen_add_two, ih (k + 1) (by omega), ih k (by omega)]
      set r1 : ℝ := (1 + Real.sqrt 17) / 4
      set r2 : ℝ := (1 - Real.sqrt 17) / 4
      have hr1 : r1 ^ 2 = (1 / 2 : ℝ) * r1 + 1 := by
        dsimp [r1]
        linear_combination (1 / 16 : ℝ) * hsq
      have hr2 : r2 ^ 2 = (1 / 2 : ℝ) * r2 + 1 := by
        dsimp [r2]
        linear_combination (1 / 16 : ℝ) * hsq
      have hp1 : r1 ^ (k + 2 + 1) = r1 ^ (k + 1) * r1 ^ 2 := by
        rw [← pow_add]
      have hp2 : r2 ^ (k + 2 + 1) = r2 ^ (k + 1) * r2 ^ 2 := by
        rw [← pow_add]
      rw [hp1, hp2, hr1, hr2]
      ring

/-! ### Cylinder Weight Partition Identity -/

/-- Exact partition sum identity over all $2^n$ words in $A_2^n$ (line 310 of `PMR_2026.tex`):
$\sum_{(\alpha_1, \dots, \alpha_n) \in A_2^n}
\frac{1}{(q_n + \frac{1}{2} q_{n-1})(q_n + q_{n-1})} = 1$. -/
theorem sum_a2Cylinder_weight_eq_one (n : ℕ) :
    ∑ u : Fin n → Bool,
      1 / ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
        (a2Den (a2Word u) + a2PrevDen (a2Word u))) = 1 := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply]
    rw [Finset.sum_comm]
    have hsplit : ∀ v : Fin k → Bool,
        (∑ b : Bool,
          1 / ((a2Den (a2Word (Fin.snoc v b)) + (1 / 2 : ℝ) * a2PrevDen (a2Word (Fin.snoc v b))) *
            (a2Den (a2Word (Fin.snoc v b)) + a2PrevDen (a2Word (Fin.snoc v b))))) =
        1 / ((a2Den (a2Word v) + (1 / 2 : ℝ) * a2PrevDen (a2Word v)) *
          (a2Den (a2Word v) + a2PrevDen (a2Word v))) := by
      intro v
      have hword : ∀ b : Bool, a2Word (Fin.snoc v b) = a2Word v ++ [a2Digit b] := by
        intro b
        rw [a2Word_succ_append]
        simp [Fin.init_snoc]
      rw [Fintype.sum_bool, hword true, hword false]
      simp only [a2Digit_true, a2Digit_false, a2Den_append_singleton, a2PrevDen_append_singleton]
      set q : ℝ := a2Den (a2Word v)
      set qp : ℝ := a2PrevDen (a2Word v)
      have hq : 0 < q := a2Den_pos fun a ha ↦ pos_mem_a2Word v ha
      have hqp : 0 ≤ qp := a2PrevDen_nonneg fun a ha ↦ pos_mem_a2Word v ha
      have hd1 : q + qp ≠ 0 := by positivity
      have hd2 : (3 / 2 : ℝ) * q + qp ≠ 0 := by positivity
      have hd3 : 2 * q + qp ≠ 0 := by positivity
      have hd4 : q + (1 / 2 : ℝ) * qp ≠ 0 := by positivity
      have heq1 : (q * 1 + qp + (1 / 2 : ℝ) * q) * (q * 1 + qp + q) =
          ((3 / 2 : ℝ) * q + qp) * (2 * q + qp) := by ring
      have heq2 : (q * (1 / 2 : ℝ) + qp + (1 / 2 : ℝ) * q) * (q * (1 / 2 : ℝ) + qp + q) =
          (q + qp) * ((3 / 2 : ℝ) * q + qp) := by ring
      rw [heq1, heq2]
      field_simp [hd1, hd2, hd3, hd4]
      ring
    exact (Finset.sum_congr rfl fun v _ ↦ hsplit v).trans ih

end Papers.arxiv_2606_03229
