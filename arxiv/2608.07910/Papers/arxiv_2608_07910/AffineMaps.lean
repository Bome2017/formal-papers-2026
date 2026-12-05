module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hofstadter's $ab - 1$ Set and Affine Word Compositions

This module formalizes Hofstadter's $ab - 1$ set $A$, the allowed coding multipliers
$\{2, 3, 5, 9, 14\}$, single-step affine maps $T_a(x) = a x - 1$, inverse branches
$h_a(x) = (x + 1) / a$, non-freeness of the generated affine semigroup, and closed-form word
compositions evaluated at the seed $17$.

## Main declarations

* `InHofstadterSet`, `hofstadterSet`, `isLeast_hofstadterSet`,
  `isLeast_image_coe_int_hofstadterSet`: inductive and order-theoretic definitions of Hofstadter's
  $ab - 1$ set $A$ in `ℕ` and `ℤ`.
* `isAllowedMultiplier`, `five_mem_hofstadterSet`, `nine_mem_hofstadterSet`,
  `fourteen_mem_hofstadterSet`, `seventeen_mem_hofstadterSet`,
  `allowedMultiplier_mem_hofstadterSet`: membership of $\{2, 3, 5, 9, 14\}$ and $17$ in $A$.
* `affineStep`, `invStep`, `natAffineStep`, `nonfree_affineStep_nine_two`: single-step affine maps,
  inverse branches, interval image identities, and the non-freeness witness
  $T_9 \circ T_2 = T_3 \circ T_2 \circ T_3$.
* `affineComp`, `natAffineComp`, `affineIntercept`, `affineComp_eq_prod_mul_sub_intercept`,
  `affineComp_eq_iff`, `affineIntercept_pos_and_lt_prod`: word compositions $G_\gamma(x) = Q x - C$
  with $0 < C < Q$, strict monotonicity, and injectivity.
* `natAffineComp_mem_hofstadterSet`, `natAffineComp_seventeen_mem_hofstadterSet`,
  `natAffineComp_seventeen_bounds`, `affineComp_eq_of_prod_eq_of_natAffineComp_seventeen_eq`,
  `natAffineComp_seventeen_ne_of_affineComp_ne`: preservation of membership in $A$ at $17$, the
  bounds $16 Q < G_\gamma(17) < 17 Q$, and distinctness at $17$ for distinct maps of equal slope.

## Source correspondence

* Section 1 (Introduction): definition of $A$, multiplier and seed memberships
  $2, 3, 5, 9, 14, 17 \in A$, strict growth $T_a(x) > x$, and non-freeness witness
  $T_9 \circ T_2 = T_3 \circ T_2 \circ T_3$.
* Section 2 (A Finite Interval Coding): single-step affine maps $T_a$ and inverse branches $h_a$.
* Section 4 (Return Paths and Renewal): word compositions $G_\gamma(x) = Q x - C$, intercept bounds
  $0 < C < Q$, evaluation bounds $16 Q < G_\gamma(17) < 17 Q$, and distinctness of values at $17$
  for distinct maps of equal slope.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2608_07910

/-! ### 1. Hofstadter's $ab - 1$ Set and Allowed Multipliers -/

/-- Inductive membership predicate for Hofstadter's $ab - 1$ set $A$: the smallest subset of
$\mathbb{N}$ containing $2$ and $3$ and closed under $(a, b) \mapsto a b - 1$ for distinct
$a \neq b$. -/
inductive InHofstadterSet : ℕ → Prop
  | two : InHofstadterSet 2
  | three : InHofstadterSet 3
  | mul_sub_one {a b : ℕ} :
      InHofstadterSet a → InHofstadterSet b → a ≠ b → InHofstadterSet (a * b - 1)

/-- Hofstadter's $ab - 1$ set $A \subseteq \mathbb{N}$ (OEIS A005244 / Erdős Problem 424). -/
def hofstadterSet : Set ℕ :=
  {n | InHofstadterSet n}

/-- Definitional equality for `hofstadterSet`. -/
theorem hofstadterSet_def : hofstadterSet = {n | InHofstadterSet n} :=
  rfl

/-- Membership in `hofstadterSet` is equivalent to `InHofstadterSet`. -/
@[simp, grind =]
theorem mem_hofstadterSet_iff {n : ℕ} : n ∈ hofstadterSet ↔ InHofstadterSet n :=
  Iff.rfl

/-- The generator $2$ belongs to `hofstadterSet`. -/
theorem two_mem_hofstadterSet : 2 ∈ hofstadterSet :=
  InHofstadterSet.two

/-- The generator $3$ belongs to `hofstadterSet`. -/
theorem three_mem_hofstadterSet : 3 ∈ hofstadterSet :=
  InHofstadterSet.three

/-- Closure of `hofstadterSet` under $(a, b) \mapsto a b - 1$ for distinct elements. -/
theorem mul_sub_one_mem_hofstadterSet {a b : ℕ} (ha : a ∈ hofstadterSet)
    (hb : b ∈ hofstadterSet) (hab : a ≠ b) : a * b - 1 ∈ hofstadterSet :=
  InHofstadterSet.mul_sub_one ha hb hab

/-- Every element of `hofstadterSet` is at least $2$. -/
theorem two_le_of_mem_hofstadterSet {n : ℕ} (hn : n ∈ hofstadterSet) : 2 ≤ n := by
  induction hn with
  | two => exact le_rfl
  | three => omega
  | mul_sub_one _ _ _ iha ihb =>
    have hmul : 4 ≤ _ * _ := Nat.mul_le_mul iha ihb
    omega

/-- Every element of `hofstadterSet` is strictly greater than $1$. -/
theorem one_lt_of_mem_hofstadterSet {n : ℕ} (hn : n ∈ hofstadterSet) : 1 < n := by
  have h := two_le_of_mem_hofstadterSet hn
  omega

/-- Every element of `hofstadterSet` is a positive integer. -/
theorem pos_of_mem_hofstadterSet {n : ℕ} (hn : n ∈ hofstadterSet) : 0 < n := by
  have h := two_le_of_mem_hofstadterSet hn
  omega

/-- For any two elements of `hofstadterSet`, natural-number subtraction in $a b - 1$ agrees with
exact integer subtraction. -/
theorem coe_int_mul_sub_one_of_mem_hofstadterSet {a b : ℕ} (ha : a ∈ hofstadterSet)
    (hb : b ∈ hofstadterSet) : ((a * b - 1 : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) - 1 := by
  have ha2 : 2 ≤ a := two_le_of_mem_hofstadterSet ha
  have hb2 : 2 ≤ b := two_le_of_mem_hofstadterSet hb
  have hmul : 1 ≤ a * b := by
    have h4 : 4 ≤ a * b := Nat.mul_le_mul ha2 hb2
    omega
  rw [Nat.cast_sub hmul, Nat.cast_mul, Nat.cast_one]

/-- Minimality of `hofstadterSet` among subsets of `ℕ` containing $2$ and $3$ and closed under
$a b - 1$ for distinct inputs. -/
theorem hofstadterSet_subset {S : Set ℕ} (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (hclosed : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a * b - 1 ∈ S) : hofstadterSet ⊆ S := by
  intro n hn
  induction hn with
  | two => exact h2
  | three => exact h3
  | mul_sub_one _ _ hab iha ihb => exact hclosed _ iha _ ihb hab

/-- Order-theoretic characterization of `hofstadterSet` as the least set of positive natural
numbers containing $2$ and $3$ and closed under $a b - 1$ for distinct inputs. -/
theorem isLeast_hofstadterSet :
    IsLeast
      {S : Set ℕ |
        (∀ n ∈ S, 0 < n) ∧ 2 ∈ S ∧ 3 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a * b - 1 ∈ S}
      hofstadterSet :=
  ⟨⟨fun _ hn ↦ pos_of_mem_hofstadterSet hn, two_mem_hofstadterSet, three_mem_hofstadterSet,
      fun _ ha _ hb hab ↦ mul_sub_one_mem_hofstadterSet ha hb hab⟩,
    fun _ ⟨_, h2, h3, hc⟩ ↦ hofstadterSet_subset h2 h3 hc⟩

/-- Exact `ℤ` characterization of `(Nat.cast : ℕ → ℤ) '' hofstadterSet` as the least set of
positive integers containing $2$ and $3$ and closed under exact integer $a b - 1$ for distinct
inputs. -/
theorem isLeast_image_coe_int_hofstadterSet :
    IsLeast
      {S : Set ℤ |
        (∀ z ∈ S, 0 < z) ∧ (2 : ℤ) ∈ S ∧ (3 : ℤ) ∈ S ∧
          ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a * b - 1 ∈ S}
      ((Nat.cast : ℕ → ℤ) '' hofstadterSet) := by
  refine ⟨⟨?_, ⟨2, two_mem_hofstadterSet, rfl⟩, ⟨3, three_mem_hofstadterSet, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact Int.natCast_pos.mpr (pos_of_mem_hofstadterSet hn)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hab_nat : a ≠ b := fun h ↦ hab (congrArg Nat.cast h)
    exact ⟨a * b - 1, mul_sub_one_mem_hofstadterSet ha hb hab_nat,
      coe_int_mul_sub_one_of_mem_hofstadterSet ha hb⟩
  · rintro S ⟨_, h2, h3, hclosed⟩ _ ⟨n, hn, rfl⟩
    induction hn with
    | two => exact h2
    | three => exact h3
    | mul_sub_one ha hb hab iha ihb =>
      rw [coe_int_mul_sub_one_of_mem_hofstadterSet ha hb]
      exact hclosed _ iha _ ihb (fun h ↦ hab (Int.ofNat.inj h))

/-- $5 = 2 \cdot 3 - 1$ belongs to `hofstadterSet`. -/
theorem five_mem_hofstadterSet : 5 ∈ hofstadterSet :=
  mul_sub_one_mem_hofstadterSet two_mem_hofstadterSet three_mem_hofstadterSet (by decide)

/-- $9 = 2 \cdot 5 - 1$ belongs to `hofstadterSet`. -/
theorem nine_mem_hofstadterSet : 9 ∈ hofstadterSet :=
  mul_sub_one_mem_hofstadterSet two_mem_hofstadterSet five_mem_hofstadterSet (by decide)

/-- $14 = 3 \cdot 5 - 1$ belongs to `hofstadterSet`. -/
theorem fourteen_mem_hofstadterSet : 14 ∈ hofstadterSet :=
  mul_sub_one_mem_hofstadterSet three_mem_hofstadterSet five_mem_hofstadterSet (by decide)

/-- The seed $17 = 2 \cdot 9 - 1$ belongs to `hofstadterSet`. -/
theorem seventeen_mem_hofstadterSet : 17 ∈ hofstadterSet :=
  mul_sub_one_mem_hofstadterSet two_mem_hofstadterSet nine_mem_hofstadterSet (by decide)

/-- Predicate selecting the five multipliers $\{2, 3, 5, 9, 14\}$ used in the interval coding. -/
def isAllowedMultiplier (a : ℕ) : Prop :=
  a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 14

/-- Definitional equality for `isAllowedMultiplier`. -/
theorem isAllowedMultiplier_def (a : ℕ) :
    isAllowedMultiplier a = (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 14) :=
  rfl

/-- Unfolding equivalence for `isAllowedMultiplier`. -/
@[simp, grind =]
theorem isAllowedMultiplier_iff {a : ℕ} :
    isAllowedMultiplier a ↔ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 14 :=
  Iff.rfl

/-- Decidability of `isAllowedMultiplier`. -/
instance instDecidablePredIsAllowedMultiplier : DecidablePred isAllowedMultiplier :=
  fun _ ↦ decidable_of_iff' _ isAllowedMultiplier_iff

/-- Every allowed multiplier in $\{2, 3, 5, 9, 14\}$ belongs to `hofstadterSet`. -/
theorem allowedMultiplier_mem_hofstadterSet {a : ℕ} (ha : isAllowedMultiplier a) :
    a ∈ hofstadterSet := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact two_mem_hofstadterSet
  · exact three_mem_hofstadterSet
  · exact five_mem_hofstadterSet
  · exact nine_mem_hofstadterSet
  · exact fourteen_mem_hofstadterSet

/-- Every allowed multiplier is at least $2$. -/
theorem two_le_of_isAllowedMultiplier {a : ℕ} (ha : isAllowedMultiplier a) : 2 ≤ a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every allowed multiplier is positive. -/
theorem pos_of_isAllowedMultiplier {a : ℕ} (ha : isAllowedMultiplier a) : 0 < a := by
  have h := two_le_of_isAllowedMultiplier ha
  omega

/-- Every allowed multiplier is nonzero. -/
theorem ne_zero_of_isAllowedMultiplier {a : ℕ} (ha : isAllowedMultiplier a) : a ≠ 0 :=
  (pos_of_isAllowedMultiplier ha).ne'

/-- Every allowed multiplier is strictly less than the seed $17$. -/
theorem lt_seventeen_of_isAllowedMultiplier {a : ℕ} (ha : isAllowedMultiplier a) : a < 17 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### 2. Affine Maps $T_a$, Inverse Branches $h_a$, Non-Freeness, and Word Compositions -/

/-- The real affine map $T_a(x) = a x - 1$. -/
def affineStep (a : ℕ) (x : ℝ) : ℝ :=
  (a : ℝ) * x - 1

/-- Definitional equality for `affineStep`. -/
theorem affineStep_def (a : ℕ) : affineStep a = fun x : ℝ ↦ (a : ℝ) * x - 1 :=
  rfl

/-- Evaluation of `affineStep`. -/
@[simp, grind =]
theorem affineStep_apply (a : ℕ) (x : ℝ) : affineStep a x = (a : ℝ) * x - 1 :=
  rfl

/-- The inverse affine branch $h_a(x) = (x + 1) / a$. -/
noncomputable def invStep (a : ℕ) (x : ℝ) : ℝ :=
  (x + 1) / (a : ℝ)

/-- Definitional equality for `invStep`. -/
theorem invStep_def (a : ℕ) : invStep a = fun x : ℝ ↦ (x + 1) / (a : ℝ) :=
  rfl

/-- Evaluation of `invStep`. -/
@[simp, grind =]
theorem invStep_apply (a : ℕ) (x : ℝ) : invStep a x = (x + 1) / (a : ℝ) :=
  rfl

/-- The natural-number step $T_a(x) = a x - 1$ on $\mathbb{N}$. -/
def natAffineStep (a x : ℕ) : ℕ :=
  a * x - 1

/-- Definitional equality for `natAffineStep`. -/
theorem natAffineStep_def (a : ℕ) : natAffineStep a = fun x : ℕ ↦ a * x - 1 :=
  rfl

/-- Evaluation of `natAffineStep`. -/
@[simp, grind =]
theorem natAffineStep_apply (a x : ℕ) : natAffineStep a x = a * x - 1 :=
  rfl

/-- Casting `natAffineStep a x` to `ℝ` agrees with `affineStep a x` whenever $a \ge 1$ and
$x \ge 1$. -/
theorem coe_real_natAffineStep {a x : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    ((natAffineStep a x : ℕ) : ℝ) = affineStep a (x : ℝ) := by
  have hax : 1 ≤ a * x := Nat.mul_le_mul ha hx
  rw [natAffineStep_apply, Nat.cast_sub hax, Nat.cast_mul, Nat.cast_one, affineStep_apply]

/-- Strict growth $x < a x - 1$ whenever $a \ge 2$ and $x > 1$. -/
theorem lt_natAffineStep {a x : ℕ} (ha : 2 ≤ a) (hx : 1 < x) : x < natAffineStep a x := by
  rw [natAffineStep_apply]
  have hax : 2 * x ≤ a * x := Nat.mul_le_mul_right x ha
  omega

/-- Right-inverse identity $T_a(h_a(x)) = x$ for $a > 0$. -/
theorem affineStep_invStep {a : ℕ} (ha : 0 < a) (x : ℝ) : affineStep a (invStep a x) = x := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [affineStep_apply, invStep_apply, mul_div_cancel₀ _ ha0, add_sub_cancel_right]

/-- Left-inverse identity $h_a(T_a(x)) = x$ for $a > 0$. -/
theorem invStep_affineStep {a : ℕ} (ha : 0 < a) (x : ℝ) : invStep a (affineStep a x) = x := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [affineStep_apply, invStep_apply, sub_add_cancel, mul_div_cancel_left₀ _ ha0]

/-- `affineStep a` is strictly increasing for $a > 0$. -/
theorem strictMono_affineStep {a : ℕ} (ha : 0 < a) : StrictMono (affineStep a) := by
  intro x y hxy
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  simp only [affineStep_apply]
  linarith [mul_lt_mul_of_pos_left hxy ha_pos]

/-- `invStep a` is strictly increasing for $a > 0$. -/
theorem strictMono_invStep {a : ℕ} (ha : 0 < a) : StrictMono (invStep a) := by
  intro x y hxy
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  simp only [invStep_apply]
  exact div_lt_div_of_pos_right (by linarith) ha_pos

/-- `affineStep a` is injective for $a > 0$. -/
theorem affineStep_injective {a : ℕ} (ha : 0 < a) : Injective (affineStep a) :=
  (strictMono_affineStep ha).injective

/-- `invStep a` is injective for $a > 0$. -/
theorem invStep_injective {a : ℕ} (ha : 0 < a) : Injective (invStep a) :=
  (strictMono_invStep ha).injective

/-- Preimage under $T_a$ equals forward image under $h_a$ for $a > 0$. -/
theorem preimage_affineStep {a : ℕ} (ha : 0 < a) (s : Set ℝ) :
    affineStep a ⁻¹' s = invStep a '' s := by
  ext x
  constructor
  · intro hx
    exact ⟨affineStep a x, hx, invStep_affineStep ha x⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_preimage, affineStep_invStep ha y]
    exact hy

/-- Image of a half-open interval $[u, v)$ under $T_a$ for $a > 0$. -/
theorem image_affineStep_Ico {a : ℕ} (ha : 0 < a) (u v : ℝ) :
    affineStep a '' Set.Ico u v = Set.Ico (affineStep a u) (affineStep a v) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hux, hxv⟩, rfl⟩
    exact ⟨(strictMono_affineStep ha).monotone hux, strictMono_affineStep ha hxv⟩
  · rintro ⟨huy, hyv⟩
    refine ⟨invStep a y, ⟨?_, ?_⟩, affineStep_invStep ha y⟩
    · have hu := (strictMono_invStep ha).monotone huy
      rwa [invStep_affineStep ha u] at hu
    · have hv := strictMono_invStep ha hyv
      rwa [invStep_affineStep ha v] at hv

/-- Image of a half-open interval $[u, v)$ under $h_a$ for $a > 0$. -/
theorem image_invStep_Ico {a : ℕ} (ha : 0 < a) (u v : ℝ) :
    invStep a '' Set.Ico u v = Set.Ico (invStep a u) (invStep a v) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hux, hxv⟩, rfl⟩
    exact ⟨(strictMono_invStep ha).monotone hux, strictMono_invStep ha hxv⟩
  · rintro ⟨huy, hyv⟩
    refine ⟨affineStep a y, ⟨?_, ?_⟩, invStep_affineStep ha y⟩
    · have hu := (strictMono_affineStep ha).monotone huy
      rwa [affineStep_invStep ha u] at hu
    · have hv := strictMono_affineStep ha hyv
      rwa [affineStep_invStep ha v] at hv

/-- Non-freeness witness for the affine semigroup generated by $\{T_2, T_3, T_5, T_9, T_{14}\}$:
$T_9 \circ T_2 = T_3 \circ T_2 \circ T_3$. -/
theorem nonfree_affineStep_nine_two :
    affineStep 9 ∘ affineStep 2 = affineStep 3 ∘ affineStep 2 ∘ affineStep 3 := by
  funext x
  simp only [comp_apply, affineStep_apply]
  norm_num
  ring

/-- Composition $G_\gamma = T_{a_{r - 1}} \circ \cdots \circ T_{a_0}$ along a list of multipliers
`[a₀, ..., aᵣ₋₁]`, applying the head multiplier first. -/
def affineComp : List ℕ → ℝ → ℝ
  | [] => id
  | a :: as => affineComp as ∘ affineStep a

/-- Empty-word evaluation of `affineComp`. -/
@[simp, grind =]
theorem affineComp_nil : affineComp [] = id :=
  rfl

/-- Cons recurrence for `affineComp`. -/
@[simp, grind =]
theorem affineComp_cons (a : ℕ) (as : List ℕ) :
    affineComp (a :: as) = affineComp as ∘ affineStep a :=
  rfl

/-- Singleton evaluation of `affineComp`. -/
theorem affineComp_singleton (a : ℕ) : affineComp [a] = affineStep a :=
  rfl

/-- Concatenation law for `affineComp`: `as₁` acts first, followed by `as₂`. -/
@[simp, grind =]
theorem affineComp_append (as₁ as₂ : List ℕ) :
    affineComp (as₁ ++ as₂) = affineComp as₂ ∘ affineComp as₁ := by
  induction as₁ with
  | nil => rfl
  | cons a as₁ ih => rw [List.cons_append, affineComp_cons, ih, comp_assoc, ← affineComp_cons]

/-- `affineComp as` is strictly increasing whenever every multiplier in `as` is positive. -/
theorem strictMono_affineComp {as : List ℕ} (has : ∀ a ∈ as, 0 < a) :
    StrictMono (affineComp as) := by
  induction as with
  | nil => exact strictMono_id
  | cons a as ih =>
    have ha : 0 < a := has a List.mem_cons_self
    have has' : ∀ b ∈ as, 0 < b := fun b hb ↦ has b (List.mem_cons_of_mem a hb)
    rw [affineComp_cons]
    exact (ih has').comp (strictMono_affineStep ha)

/-- `affineComp as` is injective whenever every multiplier in `as` is positive. -/
theorem affineComp_injective {as : List ℕ} (has : ∀ a ∈ as, 0 < a) : Injective (affineComp as) :=
  (strictMono_affineComp has).injective

/-- Preimage recursion for `affineComp (a :: as)` in terms of `invStep a` when $a > 0$. -/
theorem preimage_affineComp_cons {a : ℕ} (ha : 0 < a) (as : List ℕ) (s : Set ℝ) :
    affineComp (a :: as) ⁻¹' s = invStep a '' (affineComp as ⁻¹' s) := by
  rw [affineComp_cons, Set.preimage_comp, preimage_affineStep ha]

/-- Preimage of a concatenated composition `affineComp (as₁ ++ as₂)`. -/
theorem preimage_affineComp_append (as₁ as₂ : List ℕ) (s : Set ℝ) :
    affineComp (as₁ ++ as₂) ⁻¹' s = affineComp as₁ ⁻¹' (affineComp as₂ ⁻¹' s) := by
  rw [affineComp_append, Set.preimage_comp]

/-- Iterated natural-number affine composition along a list of multipliers `[a₀, ..., aᵣ₋₁]`. -/
def natAffineComp : List ℕ → ℕ → ℕ
  | [], x => x
  | a :: as, x => natAffineComp as (natAffineStep a x)

/-- Empty-word evaluation of `natAffineComp`. -/
@[simp, grind =]
theorem natAffineComp_nil (x : ℕ) : natAffineComp [] x = x :=
  rfl

/-- Cons recurrence for `natAffineComp`. -/
@[simp, grind =]
theorem natAffineComp_cons (a : ℕ) (as : List ℕ) (x : ℕ) :
    natAffineComp (a :: as) x = natAffineComp as (natAffineStep a x) :=
  rfl

/-- Concatenation law for `natAffineComp`. -/
@[simp, grind =]
theorem natAffineComp_append (as₁ as₂ : List ℕ) (x : ℕ) :
    natAffineComp (as₁ ++ as₂) x = natAffineComp as₂ (natAffineComp as₁ x) := by
  induction as₁ generalizing x with
  | nil => rfl
  | cons a as₁ ih => rw [List.cons_append, natAffineComp_cons, ih, natAffineComp_cons]

/-- Explicit intercept $C \in \mathbb{N}$ in the closed form $G_\gamma(x) = Q x - C$ of
`affineComp`. -/
def affineIntercept : List ℕ → ℕ
  | [] => 0
  | _ :: as => as.prod + affineIntercept as

/-- Intercept of the empty composition is $0$. -/
@[simp, grind =]
theorem affineIntercept_nil : affineIntercept [] = 0 :=
  rfl

/-- Cons recurrence for `affineIntercept`. -/
@[simp, grind =]
theorem affineIntercept_cons (a : ℕ) (as : List ℕ) :
    affineIntercept (a :: as) = as.prod + affineIntercept as :=
  rfl

/-- Concatenation law for `affineIntercept`:
`affineIntercept (as₁ ++ as₂) = as₂.prod * affineIntercept as₁ + affineIntercept as₂`. -/
@[simp, grind =]
theorem affineIntercept_append (as₁ as₂ : List ℕ) :
    affineIntercept (as₁ ++ as₂) = as₂.prod * affineIntercept as₁ + affineIntercept as₂ := by
  induction as₁ with
  | nil => simp
  | cons a as₁ ih =>
    rw [List.cons_append, affineIntercept_cons, affineIntercept_cons, ih, List.prod_append]
    ring

/-- Closed-form affine identity $G_\gamma(x) = Q x - C$ for every multiplier list `as : List ℕ`. -/
theorem affineComp_eq_prod_mul_sub_intercept (as : List ℕ) (x : ℝ) :
    affineComp as x = (as.prod : ℝ) * x - (affineIntercept as : ℝ) := by
  induction as generalizing x with
  | nil => simp
  | cons a as ih =>
    simp only [affineComp_cons, comp_apply, affineStep_apply, ih, List.prod_cons,
      affineIntercept_cons, Nat.cast_mul, Nat.cast_add]
    ring

/-- Two affine word compositions agree as functions `ℝ → ℝ` if and only if they have equal slope
`as.prod` and equal intercept `affineIntercept as`. -/
theorem affineComp_eq_iff (as₁ as₂ : List ℕ) :
    affineComp as₁ = affineComp as₂ ↔
      as₁.prod = as₂.prod ∧ affineIntercept as₁ = affineIntercept as₂ := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [affineComp_eq_prod_mul_sub_intercept, mul_zero, zero_sub, mul_one, neg_inj,
      Nat.cast_inj] at h0 h1
    have hprod_real : (as₁.prod : ℝ) = (as₂.prod : ℝ) := by
      rw [h0] at h1
      linarith
    exact ⟨Nat.cast_inj.mp hprod_real, h0⟩
  · rintro ⟨hprod, hint⟩
    funext x
    rw [affineComp_eq_prod_mul_sub_intercept, affineComp_eq_prod_mul_sub_intercept, hprod, hint]

/-- Every nonempty multiplier list has strictly positive intercept $C > 0$. -/
theorem affineIntercept_pos {as : List ℕ} (hne : as ≠ []) : 0 < affineIntercept as := by
  induction as with
  | nil => exact (hne rfl).elim
  | cons a bs ih =>
    cases bs with
    | nil => simp
    | cons b cs =>
      have hpos : 0 < affineIntercept (b :: cs) := ih (List.cons_ne_nil b cs)
      rw [affineIntercept_cons]
      omega

/-- Whenever all multipliers in `as` are at least $2$, the intercept satisfies $C < Q$. -/
theorem affineIntercept_lt_prod {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) :
    affineIntercept as < as.prod := by
  induction as with
  | nil => simp
  | cons a bs ih =>
    have ha : 2 ≤ a := has a List.mem_cons_self
    have ih_bs : affineIntercept bs < bs.prod :=
      ih fun b hb ↦ has b (List.mem_cons_of_mem a hb)
    have hmul : 2 * bs.prod ≤ a * bs.prod := Nat.mul_le_mul_right bs.prod ha
    rw [affineIntercept_cons, List.prod_cons]
    omega

/-- Combined intercept inequalities $0 < C < Q$ for any nonempty list of multipliers $\ge 2$. -/
theorem affineIntercept_pos_and_lt_prod {as : List ℕ} (hne : as ≠ []) (has : ∀ a ∈ as, 2 ≤ a) :
    0 < affineIntercept as ∧ affineIntercept as < as.prod :=
  ⟨affineIntercept_pos hne, affineIntercept_lt_prod has⟩

/-- Monotonicity $x \le G_\gamma(x)$ on $\mathbb{N}$ when all multipliers satisfy $a \ge 2$ and
$x \ge 2$. -/
theorem le_natAffineComp {as : List ℕ} {x : ℕ} (has : ∀ a ∈ as, 2 ≤ a) (hx : 2 ≤ x) :
    x ≤ natAffineComp as x := by
  induction as generalizing x with
  | nil => exact le_rfl
  | cons a as ih =>
    have ha : 2 ≤ a := has a List.mem_cons_self
    have hlt : x < natAffineStep a x := lt_natAffineStep ha (by omega)
    exact hlt.le.trans (ih (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) (by omega))

/-- Coercion of `natAffineComp as x` to `ℝ` agrees with `affineComp as x` whenever all
multipliers are at least $2$ and $x \ge 2$. -/
theorem coe_real_natAffineComp {as : List ℕ} {x : ℕ} (has : ∀ a ∈ as, 2 ≤ a) (hx : 2 ≤ x) :
    ((natAffineComp as x : ℕ) : ℝ) = affineComp as (x : ℝ) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    have ha : 2 ≤ a := has a List.mem_cons_self
    have hlt : x < natAffineStep a x := lt_natAffineStep ha (by omega)
    rw [natAffineComp_cons, ih (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) (by omega),
      coe_real_natAffineStep (by omega) (by omega), affineComp_cons, comp_apply]

/-- Closed-form natural-number identity
`natAffineComp as x = as.prod * x - affineIntercept as` for multipliers $\ge 2$ and $x \ge 2$. -/
theorem natAffineComp_eq_prod_mul_sub_intercept {as : List ℕ} {x : ℕ} (has : ∀ a ∈ as, 2 ≤ a)
    (hx : 2 ≤ x) : natAffineComp as x = as.prod * x - affineIntercept as := by
  have hint_lt : affineIntercept as < as.prod := affineIntercept_lt_prod has
  have hle : affineIntercept as ≤ as.prod * x := by
    have h1 : as.prod * 1 ≤ as.prod * x := Nat.mul_le_mul_left as.prod (by omega)
    omega
  apply Nat.cast_inj (R := ℝ).mp
  rw [coe_real_natAffineComp has hx, affineComp_eq_prod_mul_sub_intercept, Nat.cast_sub hle,
    Nat.cast_mul]

/-- Lower bound $16 Q < G_\gamma(17)$ whenever all multipliers in `as` are at least $2$. -/
theorem sixteen_mul_prod_lt_natAffineComp_seventeen {as : List ℕ} (has : ∀ a ∈ as, 2 ≤ a) :
    16 * as.prod < natAffineComp as 17 := by
  have hint_lt : affineIntercept as < as.prod := affineIntercept_lt_prod has
  rw [natAffineComp_eq_prod_mul_sub_intercept has (by omega)]
  omega

/-- Upper bound $G_\gamma(17) < 17 Q$ for any nonempty list of multipliers $\ge 2$. -/
theorem natAffineComp_seventeen_lt_seventeen_mul_prod {as : List ℕ} (hne : as ≠ [])
    (has : ∀ a ∈ as, 2 ≤ a) : natAffineComp as 17 < 17 * as.prod := by
  have hint_pos : 0 < affineIntercept as := affineIntercept_pos hne
  have hint_lt : affineIntercept as < as.prod := affineIntercept_lt_prod has
  rw [natAffineComp_eq_prod_mul_sub_intercept has (by omega)]
  omega

/-- Two-sided interval localization $16 Q < G_\gamma(17) < 17 Q$ for any nonempty composition of
multipliers $\ge 2$. -/
theorem natAffineComp_seventeen_bounds {as : List ℕ} (hne : as ≠ []) (has : ∀ a ∈ as, 2 ≤ a) :
    16 * as.prod < natAffineComp as 17 ∧ natAffineComp as 17 < 17 * as.prod :=
  ⟨sixteen_mul_prod_lt_natAffineComp_seventeen has,
    natAffineComp_seventeen_lt_seventeen_mul_prod hne has⟩

/-- Applying any word of allowed multipliers $\{2, 3, 5, 9, 14\}$ to an input $x \in A$ with
$x \ge 17$ preserves membership in `hofstadterSet`, because every intermediate value exceeds $17$
and is therefore distinct from every allowed multiplier. -/
theorem natAffineComp_mem_hofstadterSet {as : List ℕ} {x : ℕ}
    (has : ∀ a ∈ as, isAllowedMultiplier a) (hx_mem : x ∈ hofstadterSet) (hx_ge : 17 ≤ x) :
    natAffineComp as x ∈ hofstadterSet := by
  induction as generalizing x with
  | nil => exact hx_mem
  | cons a as ih =>
    have ha : isAllowedMultiplier a := has a List.mem_cons_self
    have ha_mem : a ∈ hofstadterSet := allowedMultiplier_mem_hofstadterSet ha
    have ha_lt : a < 17 := lt_seventeen_of_isAllowedMultiplier ha
    have ha_ge : 2 ≤ a := two_le_of_isAllowedMultiplier ha
    have hstep_mem : natAffineStep a x ∈ hofstadterSet :=
      mul_sub_one_mem_hofstadterSet ha_mem hx_mem (by omega)
    have hstep_gt : x < natAffineStep a x := lt_natAffineStep ha_ge (by omega)
    exact ih (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) hstep_mem (by omega)

/-- Evaluating any word of allowed multipliers $\{2, 3, 5, 9, 14\}$ at the seed $17$ produces an
element of `hofstadterSet`. -/
theorem natAffineComp_seventeen_mem_hofstadterSet {as : List ℕ}
    (has : ∀ a ∈ as, isAllowedMultiplier a) : natAffineComp as 17 ∈ hofstadterSet :=
  natAffineComp_mem_hofstadterSet has seventeen_mem_hofstadterSet le_rfl

/-- Two compositions of multipliers $\ge 2$ having the same slope `as₁.prod = as₂.prod` and the
same value at $17$ define the exact same affine map `ℝ → ℝ`. -/
theorem affineComp_eq_of_prod_eq_of_natAffineComp_seventeen_eq {as₁ as₂ : List ℕ}
    (h₁ : ∀ a ∈ as₁, 2 ≤ a) (h₂ : ∀ a ∈ as₂, 2 ≤ a) (hprod : as₁.prod = as₂.prod)
    (heval : natAffineComp as₁ 17 = natAffineComp as₂ 17) :
    affineComp as₁ = affineComp as₂ := by
  have hr : ((natAffineComp as₁ 17 : ℕ) : ℝ) = ((natAffineComp as₂ 17 : ℕ) : ℝ) :=
    congrArg Nat.cast heval
  rw [coe_real_natAffineComp h₁ (by omega), coe_real_natAffineComp h₂ (by omega),
    affineComp_eq_prod_mul_sub_intercept, affineComp_eq_prod_mul_sub_intercept, hprod] at hr
  have hint : affineIntercept as₁ = affineIntercept as₂ :=
    Nat.cast_inj (R := ℝ).mp (by linarith)
  exact (affineComp_eq_iff as₁ as₂).mpr ⟨hprod, hint⟩

/-- Distinct affine compositions with the same slope take distinct values at $17$. -/
theorem natAffineComp_seventeen_ne_of_affineComp_ne {as₁ as₂ : List ℕ}
    (h₁ : ∀ a ∈ as₁, 2 ≤ a) (h₂ : ∀ a ∈ as₂, 2 ≤ a) (hprod : as₁.prod = as₂.prod)
    (hne : affineComp as₁ ≠ affineComp as₂) :
    natAffineComp as₁ 17 ≠ natAffineComp as₂ 17 :=
  fun heval ↦ hne (affineComp_eq_of_prod_eq_of_natAffineComp_seventeen_eq h₁ h₂ hprod heval)

end Papers.arxiv_2608_07910
