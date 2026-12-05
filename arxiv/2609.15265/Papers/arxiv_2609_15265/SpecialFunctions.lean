module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michalis Kokkinos, Oliver Roche-Newton,
"Growth beyond exponent $3/2$ for convexity and iterated sum sets", arXiv:2609.15265 (v1),
https://arxiv.org/abs/2609.15265v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2609_15265/README.md.
-/

public import PaperLib.Combinatorics.Additive.ConvexSumset.InverseDeriv
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic Inverse Branches and Sumset Helpers

This module develops the quadratic inverse-branch derivative-zero bounds and finite-sumset
reduction lemmas for Michalis Kokkinos and Oliver Roche-Newton, *Growth beyond exponent 3/2 for
convexity and iterated sum sets* (`arXiv:2609.15265`, Section 2; the negative integer power
developments for Section 3 live in `Papers.arxiv_2609_15265.NegativePowers`):

1. **Iterated-sumset monotonicity and sign-reflection invariance**: monotonicity of `k ↦ #(k • B)`
   for `1 ≤ k ≤ l` and invariance of `#(k • B)` under negation of elements or function values.
2. **Quadratic inverse branches `f_±` and explicit shift-difference inverse**: the maximal smooth
   domain `(c - b^2 / (4a), ∞)` for `f_±(x) = (-b ± √(b^2 - 4ac + 4ax)) / (2a)` (`a > 0`), `C^4`
   regularity, strict concavity/convexity, explicit closed-form inverse `quadShiftInv` of the
   forward shift difference `(f_±)_d` together with its first four derivatives, the combined
   derivative-zero bound `≤ 2`, and left-inverse identities on the two half-lines separated by the
   vertex `-b / (2a)`.

## Main declarations

* `Papers.arxiv_2609_15265.card_nsmul_le_of_le`,
  `Papers.arxiv_2609_15265.card_nsmul_neg_finset`,
  `Papers.arxiv_2609_15265.card_nsmul_image_neg`: iterated-sumset cardinality monotonicity and
  negation invariance.
* `Papers.arxiv_2609_15265.quadBranchDomain`,
  `Papers.arxiv_2609_15265.quadBranchDomain_def`,
  `Papers.arxiv_2609_15265.mem_quadBranchDomain_iff`,
  `Papers.arxiv_2609_15265.isOpen_quadBranchDomain`,
  `Papers.arxiv_2609_15265.ordConnected_quadBranchDomain`,
  `Papers.arxiv_2609_15265.shiftDomain_quadBranchDomain_eq`,
  `Papers.arxiv_2609_15265.quadInversePlus`,
  `Papers.arxiv_2609_15265.quadInversePlus_def`,
  `Papers.arxiv_2609_15265.quadInverseMinus`,
  `Papers.arxiv_2609_15265.quadInverseMinus_def`,
  `Papers.arxiv_2609_15265.quadShiftInv`, `Papers.arxiv_2609_15265.quadShiftInv_def`:
  quadratic inverse branches and explicit shift-difference inverse.
* `Papers.arxiv_2609_15265.iteratedDeriv_one_quadShiftInv`,
  `Papers.arxiv_2609_15265.iteratedDeriv_two_quadShiftInv`,
  `Papers.arxiv_2609_15265.iteratedDeriv_three_quadShiftInv`,
  `Papers.arxiv_2609_15265.iteratedDeriv_four_quadShiftInv`,
  `Papers.arxiv_2609_15265.contDiffOn_four_quadInversePlus`,
  `Papers.arxiv_2609_15265.strictConcaveOn_quadInversePlus`,
  `Papers.arxiv_2609_15265.contDiffOn_four_quadInverseMinus`,
  `Papers.arxiv_2609_15265.strictConvexOn_quadInverseMinus`,
  `Papers.arxiv_2609_15265.image_shiftDiff_quadInversePlus_eq`,
  `Papers.arxiv_2609_15265.invFunOn_shiftDiff_quadInversePlus_eq`,
  `Papers.arxiv_2609_15265.quadInversePlus_shiftDiff_invFunOn_deriv_zero_encard_le`,
  `Papers.arxiv_2609_15265.image_shiftDiff_quadInverseMinus_eq`,
  `Papers.arxiv_2609_15265.invFunOn_shiftDiff_quadInverseMinus_eq`,
  `Papers.arxiv_2609_15265.quadInverseMinus_shiftDiff_invFunOn_deriv_zero_encard_le`,
  `Papers.arxiv_2609_15265.quad_mem_quadBranchDomain_of_ne`,
  `Papers.arxiv_2609_15265.quadInverseMinus_quad_of_le`,
  `Papers.arxiv_2609_15265.quadInversePlus_quad_of_ge`: derivatives, regularity, convexity, range,
  inverse agreement, derivative-zero bound, and quadratic left-inverse properties for `f_±`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`):

* `\label{inversequad}` (lines 218–242): `quadBranchDomain`, `quadInversePlus`,
  `quadInverseMinus`, `quadShiftInv`, `iteratedDeriv_one_quadShiftInv`,
  `iteratedDeriv_two_quadShiftInv`, `iteratedDeriv_three_quadShiftInv`,
  `iteratedDeriv_four_quadShiftInv`, `contDiffOn_four_quadInversePlus`,
  `strictConcaveOn_quadInversePlus`, `contDiffOn_four_quadInverseMinus`,
  `strictConvexOn_quadInverseMinus`, `image_shiftDiff_quadInversePlus_eq`,
  `invFunOn_shiftDiff_quadInversePlus_eq`,
  `quadInversePlus_shiftDiff_invFunOn_deriv_zero_encard_le`,
  `image_shiftDiff_quadInverseMinus_eq`, `invFunOn_shiftDiff_quadInverseMinus_eq`,
  `quadInverseMinus_shiftDiff_invFunOn_deriv_zero_encard_le`.
* `\label{cor:quadpoly}` proof helpers (lines 243–256): `card_nsmul_le_of_le`,
  `card_nsmul_neg_finset`, `card_nsmul_image_neg`, `quad_mem_quadBranchDomain_of_ne`,
  `quadInverseMinus_quad_of_le`, `quadInversePlus_quad_of_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped ContDiff Finset Pointwise Topology

namespace Papers.arxiv_2609_15265

/-! ### 1. Iterated-Sumset Monotonicity and Sign-Reflection Invariance -/

/-- For `1 ≤ k ≤ l` and any finite set `B ⊆ ℝ`, the `k`-fold sumset `k • B` has cardinality at
most `#(l • B)`. -/
theorem card_nsmul_le_of_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (B : Finset ℝ) :
    #(k • B) ≤ #(l • B) :=
  Finset.card_nsmul_mono (Nat.one_le_iff_ne_zero.mp hk) hkl

private lemma nsmul_image_neg_eq (B : Finset ℝ) :
    ∀ k : ℕ, k • B.image Neg.neg = (k • B).image Neg.neg
  | 0 => by
    rw [zero_nsmul, zero_nsmul, ← Finset.singleton_zero, Finset.image_singleton, neg_zero]
  | k + 1 => by
    rw [succ_nsmul, succ_nsmul, nsmul_image_neg_eq B k]
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by ring⟩

/-- Negating every element of a finite set `B ⊆ ℝ` preserves the cardinality of the `k`-fold
sumset `k • B`. -/
theorem card_nsmul_neg_finset (k : ℕ) (B : Finset ℝ) :
    #(k • B.image Neg.neg) = #(k • B) := by
  rw [nsmul_image_neg_eq, Finset.card_image_of_injective _ neg_injective]

/-- Negating a real-valued function `f` preserves the cardinality of the `k`-fold sumset of its
image on any finite set `B ⊆ ℝ`. -/
theorem card_nsmul_image_neg (k : ℕ) (B : Finset ℝ) (f : ℝ → ℝ) :
    #(k • B.image (fun x ↦ -f x)) = #(k • B.image f) := by
  rw [show (fun x ↦ -f x) = Neg.neg ∘ f from rfl, ← Finset.image_image, card_nsmul_neg_finset]

/-! ### 2. Quadratic Inverse Branches `f_±` and Explicit Shift-Difference Inverse -/

/-- The maximal open domain `(c - b^2 / (4a), ∞)` on which the quadratic inverse branches
`quadInversePlus a b c` and `quadInverseMinus a b c` (`a > 0`) are real-valued and smooth. -/
noncomputable def quadBranchDomain (a b c : ℝ) : Set ℝ :=
  Set.Ioi (c - b ^ 2 / (4 * a))

/-- Definitional unfolding of `quadBranchDomain`. -/
theorem quadBranchDomain_def (a b c : ℝ) :
    quadBranchDomain a b c = Set.Ioi (c - b ^ 2 / (4 * a)) :=
  rfl

@[simp, grind =]
theorem mem_quadBranchDomain_iff {a b c x : ℝ} :
    x ∈ quadBranchDomain a b c ↔ c - b ^ 2 / (4 * a) < x :=
  Iff.rfl

/-- `quadBranchDomain a b c` is an open subset of `ℝ`. -/
theorem isOpen_quadBranchDomain (a b c : ℝ) : IsOpen (quadBranchDomain a b c) :=
  isOpen_Ioi

/-- `quadBranchDomain a b c` is order-connected in `ℝ`. -/
theorem ordConnected_quadBranchDomain (a b c : ℝ) : (quadBranchDomain a b c).OrdConnected :=
  Set.ordConnected_Ioi

/-- Shifting `quadBranchDomain a b c` by any nonnegative step `d ≥ 0` leaves it unchanged. -/
theorem shiftDomain_quadBranchDomain_eq {a b c d : ℝ} (hd : 0 ≤ d) :
    (quadBranchDomain a b c).shiftDomain d = quadBranchDomain a b c :=
  Set.shiftDomain_Ioi hd

/-- Upper inverse branch `f_+(x) = (-b + √(b^2 - 4ac + 4ax)) / (2a)` of `g(t) = at^2 + bt + c`. -/
noncomputable def quadInversePlus (a b c x : ℝ) : ℝ :=
  (-b + Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * x)) / (2 * a)

/-- Definitional unfolding of `quadInversePlus`. -/
theorem quadInversePlus_def (a b c x : ℝ) :
    quadInversePlus a b c x = (-b + Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * x)) / (2 * a) :=
  rfl

/-- Lower inverse branch `f_-(x) = (-b - √(b^2 - 4ac + 4ax)) / (2a)` of `g(t) = at^2 + bt + c`. -/
noncomputable def quadInverseMinus (a b c x : ℝ) : ℝ :=
  (-b - Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * x)) / (2 * a)

/-- Definitional unfolding of `quadInverseMinus`. -/
theorem quadInverseMinus_def (a b c x : ℝ) :
    quadInverseMinus a b c x = (-b - Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * x)) / (2 * a) :=
  rfl

/-- Closed-form expression `(a^2 x^4 + 4ac x^2 - 2ad x^2 - b^2 x^2 + d^2) / (4a x^2)` for the
inverse of the forward shift difference `(f_±)_d` of either quadratic inverse branch. -/
noncomputable def quadShiftInv (a b c d x : ℝ) : ℝ :=
  (a ^ 2 * x ^ 4 + 4 * a * c * x ^ 2 - 2 * a * d * x ^ 2 - b ^ 2 * x ^ 2 + d ^ 2) /
    (4 * a * x ^ 2)

/-- Definitional unfolding of `quadShiftInv`. -/
theorem quadShiftInv_def (a b c d x : ℝ) :
    quadShiftInv a b c d x =
      (a ^ 2 * x ^ 4 + 4 * a * c * x ^ 2 - 2 * a * d * x ^ 2 - b ^ 2 * x ^ 2 + d ^ 2) /
        (4 * a * x ^ 2) :=
  rfl

private lemma hasDerivAt_quadShiftInv {a : ℝ} (ha : 0 < a) (b c d : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (quadShiftInv a b c d) ((a ^ 2 * z ^ 4 - d ^ 2) / (2 * a * z ^ 3)) z := by
  have hnum : HasDerivAt
      (fun y : ℝ ↦ a ^ 2 * y ^ 4 + 4 * a * c * y ^ 2 - 2 * a * d * y ^ 2 - b ^ 2 * y ^ 2 + d ^ 2)
      (a ^ 2 * (4 * z ^ 3) + 4 * a * c * (2 * z) - 2 * a * d * (2 * z) - b ^ 2 * (2 * z) + 0)
      z := by
    have hp4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * z ^ 3) z := by simpa using hasDerivAt_pow 4 z
    have hp2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hraw := ((((hp4.const_mul (a ^ 2)).add (hp2.const_mul (4 * a * c))).sub
      (hp2.const_mul (2 * a * d))).sub (hp2.const_mul (b ^ 2))).add (hasDerivAt_const z (d ^ 2))
    have hfun_eq :
        (((((fun y : ℝ ↦ a ^ 2 * y ^ 4) + fun y ↦ 4 * a * c * y ^ 2) -
          fun y ↦ 2 * a * d * y ^ 2) - fun y ↦ b ^ 2 * y ^ 2) + fun _ ↦ d ^ 2) =
        fun y ↦ a ^ 2 * y ^ 4 + 4 * a * c * y ^ 2 - 2 * a * d * y ^ 2 - b ^ 2 * y ^ 2 + d ^ 2 :=
      funext fun y ↦ by simp
    have hder_eq :
        (ContinuousLinearMap.toSpanSingleton ℝ (a ^ 2 * (4 * z ^ 3)) +
            ContinuousLinearMap.toSpanSingleton ℝ (4 * a * c * (2 * z)) -
          ContinuousLinearMap.toSpanSingleton ℝ (2 * a * d * (2 * z)) -
        ContinuousLinearMap.toSpanSingleton ℝ (b ^ 2 * (2 * z)) +
        ContinuousLinearMap.toSpanSingleton ℝ 0) =
        ContinuousLinearMap.toSpanSingleton ℝ
          (a ^ 2 * (4 * z ^ 3) + 4 * a * c * (2 * z) - 2 * a * d * (2 * z) - b ^ 2 * (2 * z) +
            0) :=
      ContinuousLinearMap.ext fun t ↦ by simp; ring
    rwa [hfun_eq, hder_eq] at hraw
  have hden : HasDerivAt (fun y : ℝ ↦ 4 * a * y ^ 2) (4 * a * (2 * z)) z :=
    (by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z) z).const_mul
      (4 * a)
  have hden_ne : 4 * a * z ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') (pow_ne_zero 2 hz)
  have hfun : quadShiftInv a b c d =
      (fun y : ℝ ↦ a ^ 2 * y ^ 4 + 4 * a * c * y ^ 2 - 2 * a * d * y ^ 2 - b ^ 2 * y ^ 2 + d ^ 2) /
        (fun y : ℝ ↦ 4 * a * y ^ 2) :=
    funext (quadShiftInv_def a b c d)
  rw [hfun]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hz]
  ring

/-- First derivative of `quadShiftInv a b c d` at any `x ≠ 0` (`a > 0`). -/
theorem iteratedDeriv_one_quadShiftInv {a : ℝ} (ha : 0 < a) (b c d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 1 (quadShiftInv a b c d) x = (a ^ 2 * x ^ 4 - d ^ 2) / (2 * a * x ^ 3) := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_quadShiftInv ha b c d hx).deriv

/-- Second derivative of `quadShiftInv a b c d` at any `x ≠ 0` (`a > 0`). -/
theorem iteratedDeriv_two_quadShiftInv {a : ℝ} (ha : 0 < a) (b c d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 (quadShiftInv a b c d) x = (a ^ 2 * x ^ 4 + 3 * d ^ 2) / (2 * a * x ^ 4) := by
  have hev : iteratedDeriv 1 (quadShiftInv a b c d) =ᶠ[𝓝 x]
      (fun z ↦ a ^ 2 * z ^ 4 - d ^ 2) / (fun z ↦ 2 * a * z ^ 3) :=
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun z hz ↦
      iteratedDeriv_one_quadShiftInv ha b c d hz
  have hnum : HasDerivAt (fun z : ℝ ↦ a ^ 2 * z ^ 4 - d ^ 2) (a ^ 2 * (4 * x ^ 3) - 0) x := by
    have hraw :=
      ((by simpa using hasDerivAt_pow 4 x : HasDerivAt (fun z : ℝ ↦ z ^ 4)
        (4 * x ^ 3) x).const_mul (a ^ 2)).sub (hasDerivAt_const x (d ^ 2))
    have hfun_eq : ((fun z : ℝ ↦ a ^ 2 * z ^ 4) - fun _ ↦ d ^ 2) =
        fun z ↦ a ^ 2 * z ^ 4 - d ^ 2 := funext fun z ↦ by simp
    have hder_eq :
        (ContinuousLinearMap.toSpanSingleton ℝ (a ^ 2 * (4 * x ^ 3)) -
          ContinuousLinearMap.toSpanSingleton ℝ 0) =
        ContinuousLinearMap.toSpanSingleton ℝ (a ^ 2 * (4 * x ^ 3) - 0) :=
      ContinuousLinearMap.ext fun t ↦ by simp
    rwa [hfun_eq, hder_eq] at hraw
  have hden : HasDerivAt (fun z : ℝ ↦ 2 * a * z ^ 3) (2 * a * (3 * x ^ 2)) x :=
    (by simpa using hasDerivAt_pow 3 x : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * x ^ 2) x).const_mul
      (2 * a)
  have hden_ne : 2 * a * x ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') (pow_ne_zero 3 hx)
  change iteratedDeriv (1 + 1) (quadShiftInv a b c d) x = _
  rw [iteratedDeriv_succ, hev.deriv_eq, (hnum.div hden hden_ne).deriv]
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hx]
  ring

/-- Third derivative of `quadShiftInv a b c d` at any `x ≠ 0` (`a > 0`). -/
theorem iteratedDeriv_three_quadShiftInv {a : ℝ} (ha : 0 < a) (b c d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 3 (quadShiftInv a b c d) x = -6 * d ^ 2 / (a * x ^ 5) := by
  have hev : iteratedDeriv 2 (quadShiftInv a b c d) =ᶠ[𝓝 x]
      (fun z ↦ a ^ 2 * z ^ 4 + 3 * d ^ 2) / (fun z ↦ 2 * a * z ^ 4) :=
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun z hz ↦
      iteratedDeriv_two_quadShiftInv ha b c d hz
  have hnum : HasDerivAt (fun z : ℝ ↦ a ^ 2 * z ^ 4 + 3 * d ^ 2) (a ^ 2 * (4 * x ^ 3) + 0) x := by
    have hraw :=
      ((by simpa using hasDerivAt_pow 4 x : HasDerivAt (fun z : ℝ ↦ z ^ 4)
        (4 * x ^ 3) x).const_mul (a ^ 2)).add (hasDerivAt_const x (3 * d ^ 2))
    have hfun_eq : ((fun z : ℝ ↦ a ^ 2 * z ^ 4) + fun _ ↦ 3 * d ^ 2) =
        fun z ↦ a ^ 2 * z ^ 4 + 3 * d ^ 2 := funext fun z ↦ by simp
    have hder_eq :
        (ContinuousLinearMap.toSpanSingleton ℝ (a ^ 2 * (4 * x ^ 3)) +
          ContinuousLinearMap.toSpanSingleton ℝ 0) =
        ContinuousLinearMap.toSpanSingleton ℝ (a ^ 2 * (4 * x ^ 3) + 0) :=
      ContinuousLinearMap.ext fun t ↦ by simp
    rwa [hfun_eq, hder_eq] at hraw
  have hden : HasDerivAt (fun z : ℝ ↦ 2 * a * z ^ 4) (2 * a * (4 * x ^ 3)) x :=
    (by simpa using hasDerivAt_pow 4 x : HasDerivAt (fun z : ℝ ↦ z ^ 4) (4 * x ^ 3) x).const_mul
      (2 * a)
  have hden_ne : 2 * a * x ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') (pow_ne_zero 4 hx)
  change iteratedDeriv (2 + 1) (quadShiftInv a b c d) x = _
  rw [iteratedDeriv_succ, hev.deriv_eq, (hnum.div hden hden_ne).deriv]
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hx]
  ring

/-- Fourth derivative of `quadShiftInv a b c d` at any `x ≠ 0` (`a > 0`). -/
theorem iteratedDeriv_four_quadShiftInv {a : ℝ} (ha : 0 < a) (b c d : ℝ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 4 (quadShiftInv a b c d) x = 30 * d ^ 2 / (a * x ^ 6) := by
  have hev : iteratedDeriv 3 (quadShiftInv a b c d) =ᶠ[𝓝 x]
      (fun _ ↦ -6 * d ^ 2) / (fun z ↦ a * z ^ 5) :=
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun z hz ↦
      iteratedDeriv_three_quadShiftInv ha b c d hz
  have hnum : HasDerivAt (fun _ : ℝ ↦ -6 * d ^ 2) 0 x := hasDerivAt_const x (-6 * d ^ 2)
  have hden : HasDerivAt (fun z : ℝ ↦ a * z ^ 5) (a * (5 * x ^ 4)) x :=
    (by simpa using hasDerivAt_pow 5 x : HasDerivAt (fun z : ℝ ↦ z ^ 5) (5 * x ^ 4) x).const_mul a
  have hden_ne : a * x ^ 5 ≠ 0 := mul_ne_zero ha.ne' (pow_ne_zero 5 hx)
  change iteratedDeriv (3 + 1) (quadShiftInv a b c d) x = _
  rw [iteratedDeriv_succ, hev.deriv_eq, (hnum.div hden hden_ne).deriv]
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hx]
  ring

private lemma disc_pos_of_mem_quadBranchDomain {a b c x : ℝ} (ha : 0 < a)
    (hx : x ∈ quadBranchDomain a b c) : 0 < b ^ 2 - 4 * a * c + 4 * a * x := by
  rw [mem_quadBranchDomain_iff] at hx
  have h4a : 0 < 4 * a := by positivity
  have hmul : (c - b ^ 2 / (4 * a)) * (4 * a) < x * (4 * a) := mul_lt_mul_of_pos_right hx h4a
  have hsimp : (c - b ^ 2 / (4 * a)) * (4 * a) = 4 * a * c - b ^ 2 := by
    field_simp [h4a.ne']
  linarith

/-- For `a > 0`, `quadInversePlus a b c` is `C^4` on `quadBranchDomain a b c`. -/
theorem contDiffOn_four_quadInversePlus {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ContDiffOn ℝ 4 (quadInversePlus a b c) (quadBranchDomain a b c) := by
  have hdisc : ContDiffOn ℝ 4 (fun x : ℝ ↦ b ^ 2 - 4 * a * c + 4 * a * x)
      (quadBranchDomain a b c) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hsqrt : ContDiffOn ℝ 4 (fun x : ℝ ↦ Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * x))
      (quadBranchDomain a b c) :=
    hdisc.sqrt fun x hx ↦ (disc_pos_of_mem_quadBranchDomain ha hx).ne'
  exact (contDiffOn_const.add hsqrt).div_const (2 * a)

/-- For `a > 0`, `quadInversePlus a b c` is strictly concave on `quadBranchDomain a b c`. -/
theorem strictConcaveOn_quadInversePlus {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    StrictConcaveOn ℝ (quadBranchDomain a b c) (quadInversePlus a b c) := by
  refine ⟨convex_Ioi _, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  set dx : ℝ := b ^ 2 - 4 * a * c + 4 * a * x
  set dy : ℝ := b ^ 2 - 4 * a * c + 4 * a * y
  have hdx : 0 ≤ dx := (disc_pos_of_mem_quadBranchDomain ha hx).le
  have hdy : 0 ≤ dy := (disc_pos_of_mem_quadBranchDomain ha hy).le
  have hd_ne : dx ≠ dy := fun h ↦ hxy (by
    have hsub : 4 * a * (x - y) = dx - dy := by dsimp [dx, dy]; ring
    rw [h, sub_self] at hsub
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left (by positivity)))
  have hsc := Real.strictConcaveOn_sqrt.2 hdx hdy hd_ne hu hv huv
  have hcomb : b ^ 2 - 4 * a * c + 4 * a * (u * x + v * y) = u * dx + v * dy := by
    dsimp [dx, dy]
    linear_combination (b ^ 2 - 4 * a * c) * huv.symm
  simp only [quadInversePlus_def, smul_eq_mul] at hsc ⊢
  change u * ((-b + Real.sqrt dx) / (2 * a)) + v * ((-b + Real.sqrt dy) / (2 * a)) <
    (-b + Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * (u * x + v * y))) / (2 * a)
  rw [hcomb]
  have h2a : 0 < 2 * a := by positivity
  have hnum : u * (-b + Real.sqrt dx) + v * (-b + Real.sqrt dy) <
      -b + Real.sqrt (u * dx + v * dy) := by
    have hb_eq : u * (-b) + v * (-b) = -b := by linear_combination -b * huv
    linarith
  calc u * ((-b + Real.sqrt dx) / (2 * a)) + v * ((-b + Real.sqrt dy) / (2 * a))
      = (u * (-b + Real.sqrt dx) + v * (-b + Real.sqrt dy)) / (2 * a) := by ring
    _ < (-b + Real.sqrt (u * dx + v * dy)) / (2 * a) := div_lt_div_of_pos_right hnum h2a

/-- For `a > 0`, `quadInverseMinus a b c` is `C^4` on `quadBranchDomain a b c`. -/
theorem contDiffOn_four_quadInverseMinus {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ContDiffOn ℝ 4 (quadInverseMinus a b c) (quadBranchDomain a b c) := by
  have hdisc : ContDiffOn ℝ 4 (fun x : ℝ ↦ b ^ 2 - 4 * a * c + 4 * a * x)
      (quadBranchDomain a b c) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hsqrt : ContDiffOn ℝ 4 (fun x : ℝ ↦ Real.sqrt (b ^ 2 - 4 * a * c + 4 * a * x))
      (quadBranchDomain a b c) :=
    hdisc.sqrt fun x hx ↦ (disc_pos_of_mem_quadBranchDomain ha hx).ne'
  exact (contDiffOn_const.sub hsqrt).div_const (2 * a)

/-- For `a > 0`, `quadInverseMinus a b c` is strictly convex on `quadBranchDomain a b c`. -/
theorem strictConvexOn_quadInverseMinus {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    StrictConvexOn ℝ (quadBranchDomain a b c) (quadInverseMinus a b c) := by
  have hrel : quadInverseMinus a b c = fun x ↦ -b / a - quadInversePlus a b c x := by
    ext x
    simp only [quadInverseMinus_def, quadInversePlus_def]
    field_simp [ha.ne']
    ring
  rw [hrel]
  refine ⟨convex_Ioi _, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hneg := (strictConcaveOn_quadInversePlus ha b c).neg.2 hx hy hxy hu hv huv
  simp only [Pi.neg_apply, smul_eq_mul] at hneg ⊢
  linear_combination hneg - (-b / a) * huv

private lemma shiftDiff_quadInverseMinus_eq_neg (a b c d x : ℝ) :
    Real.shiftDiff (quadInverseMinus a b c) d x =
      -Real.shiftDiff (quadInversePlus a b c) d x := by
  simp only [Real.shiftDiff_apply, quadInverseMinus_def, quadInversePlus_def]
  ring

private lemma quadShiftInv_disc_eq {a : ℝ} (ha : 0 < a) (b c d : ℝ) {y : ℝ} (hy : y ≠ 0) :
    b ^ 2 - 4 * a * c + 4 * a * quadShiftInv a b c d y = ((d - a * y ^ 2) / y) ^ 2 := by
  rw [quadShiftInv_def]
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hy]
  ring

private lemma quadShiftInv_mem_and_apply_plus {a : ℝ} (ha : 0 < a) (b c : ℝ) {d : ℝ} (hd : 0 < d)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.sqrt (d / a))) :
    quadShiftInv a b c d y ∈ (quadBranchDomain a b c).shiftDomain d ∧
      Real.shiftDiff (quadInversePlus a b c) d (quadShiftInv a b c d y) = y := by
  rcases hy with ⟨hy0, hysqrt⟩
  have hda : 0 < d / a := div_pos hd ha
  have hysq : y ^ 2 < d / a := by
    have hlt := pow_lt_pow_left₀ hysqrt hy0.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hda.le] at hlt
  have hay : a * y ^ 2 < d := by
    have h := mul_lt_mul_of_pos_left hysq ha
    rwa [mul_div_cancel₀ d ha.ne'] at h
  have hsub_pos : 0 < d - a * y ^ 2 := sub_pos.2 hay
  have hadd_pos : 0 < d + a * y ^ 2 := by positivity
  set x : ℝ := quadShiftInv a b c d y
  have hdisc_x : b ^ 2 - 4 * a * c + 4 * a * x = ((d - a * y ^ 2) / y) ^ 2 :=
    quadShiftInv_disc_eq ha b c d hy0.ne'
  have hdisc_xd : b ^ 2 - 4 * a * c + 4 * a * (x + d) = ((d + a * y ^ 2) / y) ^ 2 := by
    calc b ^ 2 - 4 * a * c + 4 * a * (x + d)
        = (b ^ 2 - 4 * a * c + 4 * a * x) + 4 * a * d := by ring
      _ = ((d - a * y ^ 2) / y) ^ 2 + 4 * a * d := by rw [hdisc_x]
      _ = ((d + a * y ^ 2) / y) ^ 2 := by field_simp [hy0.ne']; ring
  have hx_mem : x ∈ (quadBranchDomain a b c).shiftDomain d := by
    rw [shiftDomain_quadBranchDomain_eq hd.le, mem_quadBranchDomain_iff]
    have hpos : 0 < b ^ 2 - 4 * a * c + 4 * a * x := by
      rw [hdisc_x]
      exact sq_pos_of_pos (div_pos hsub_pos hy0)
    have h4a : 0 < 4 * a := by positivity
    have hdiv : (4 * a * c - b ^ 2) / (4 * a) < (4 * a * x) / (4 * a) :=
      div_lt_div_of_pos_right (by linarith) h4a
    have h1 : (4 * a * c - b ^ 2) / (4 * a) = c - b ^ 2 / (4 * a) := by
      field_simp [h4a.ne']
    have h2 : (4 * a * x) / (4 * a) = x := mul_div_cancel_left₀ x h4a.ne'
    linarith
  refine ⟨hx_mem, ?_⟩
  rw [Real.shiftDiff_apply, quadInversePlus_def, quadInversePlus_def, hdisc_xd, hdisc_x,
    Real.sqrt_sq (div_nonneg hadd_pos.le hy0.le), Real.sqrt_sq (div_nonneg hsub_pos.le hy0.le)]
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hy0.ne']
  ring

/-- For `a > 0` and `d > 0`, the forward shift difference of `quadInversePlus a b c` maps
`(quadBranchDomain a b c).shiftDomain d` onto `(0, √(d / a))`. -/
theorem image_shiftDiff_quadInversePlus_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) {d : ℝ} (hd : 0 < d) :
    Real.shiftDiff (quadInversePlus a b c) d '' (quadBranchDomain a b c).shiftDomain d =
      Set.Ioo 0 (Real.sqrt (d / a)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [shiftDomain_quadBranchDomain_eq hd.le] at hx
    set u : ℝ := b ^ 2 - 4 * a * c + 4 * a * x
    have hu : 0 < u := disc_pos_of_mem_quadBranchDomain ha hx
    have hud : b ^ 2 - 4 * a * c + 4 * a * (x + d) = u + 4 * a * d := by dsimp [u]; ring
    have heq : Real.shiftDiff (quadInversePlus a b c) d x =
        (Real.sqrt (u + 4 * a * d) - Real.sqrt u) / (2 * a) := by
      rw [Real.shiftDiff_apply, quadInversePlus_def, quadInversePlus_def, hud]
      ring
    rw [heq]
    have h2a : 0 < 2 * a := by positivity
    have h4ad : 0 < 4 * a * d := by positivity
    have hlt1 : Real.sqrt u < Real.sqrt (u + 4 * a * d) :=
      Real.sqrt_lt_sqrt hu.le (by linarith)
    have hlt2 : Real.sqrt (u + 4 * a * d) < Real.sqrt u + Real.sqrt (4 * a * d) := by
      have hsq1 : (Real.sqrt (u + 4 * a * d)) ^ 2 = u + 4 * a * d :=
        Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt u + Real.sqrt (4 * a * d)) ^ 2 =
          u + 4 * a * d + 2 * (Real.sqrt u * Real.sqrt (4 * a * d)) := by
        calc (Real.sqrt u + Real.sqrt (4 * a * d)) ^ 2
            = (Real.sqrt u) ^ 2 + (Real.sqrt (4 * a * d)) ^ 2 +
                2 * (Real.sqrt u * Real.sqrt (4 * a * d)) := by ring
          _ = u + 4 * a * d + 2 * (Real.sqrt u * Real.sqrt (4 * a * d)) := by
              rw [Real.sq_sqrt hu.le, Real.sq_sqrt h4ad.le]
      have hprod_pos : 0 < Real.sqrt u * Real.sqrt (4 * a * d) :=
        mul_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 h4ad)
      nlinarith [Real.sqrt_nonneg (u + 4 * a * d), Real.sqrt_nonneg u,
        Real.sqrt_nonneg (4 * a * d)]
    have hsqrt_div : Real.sqrt (4 * a * d) / (2 * a) = Real.sqrt (d / a) := by
      rw [← Real.sqrt_sq h2a.le, ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [ha.ne']
      ring
    exact ⟨div_pos (sub_pos.2 hlt1) h2a,
      (div_lt_div_of_pos_right (by linarith) h2a).trans_eq hsqrt_div⟩
  · intro hy
    obtain ⟨hx, hxy⟩ := quadShiftInv_mem_and_apply_plus ha b c hd hy
    exact ⟨quadShiftInv a b c d y, hx, hxy⟩

/-- On `(0, √(d / a))`, `Function.invFunOn` of `Real.shiftDiff (quadInversePlus a b c) d` agrees
pointwise with `quadShiftInv a b c d`. -/
theorem invFunOn_shiftDiff_quadInversePlus_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) {d : ℝ}
    (hd : 0 < d) :
    ∀ y ∈ Set.Ioo 0 (Real.sqrt (d / a)),
      Function.invFunOn (Real.shiftDiff (quadInversePlus a b c) d)
        ((quadBranchDomain a b c).shiftDomain d) y = quadShiftInv a b c d y := by
  intro y hy
  obtain ⟨hx, hxy⟩ := quadShiftInv_mem_and_apply_plus ha b c hd hy
  have hinj := (strictConcaveOn_quadInversePlus ha b c).injOn_shiftDiff hd
  have hleft := hinj.leftInvOn_invFunOn hx
  rwa [hxy] at hleft

/-- For `a > 0` and `d > 0`, the forward shift difference of `quadInverseMinus a b c` maps
`(quadBranchDomain a b c).shiftDomain d` onto `(-√(d / a), 0)`. -/
theorem image_shiftDiff_quadInverseMinus_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) {d : ℝ} (hd : 0 < d) :
    Real.shiftDiff (quadInverseMinus a b c) d '' (quadBranchDomain a b c).shiftDomain d =
      Set.Ioo (-Real.sqrt (d / a)) 0 := by
  have hfun : Real.shiftDiff (quadInverseMinus a b c) d =
      fun x ↦ -Real.shiftDiff (quadInversePlus a b c) d x :=
    funext (shiftDiff_quadInverseMinus_eq_neg a b c d)
  ext y
  rw [hfun]
  have himg := Set.ext_iff.1 (image_shiftDiff_quadInversePlus_eq ha b c hd) (-y)
  simp only [Set.mem_image, Set.mem_Ioo] at himg ⊢
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    have hmem : -y ∈ Set.Ioo 0 (Real.sqrt (d / a)) :=
      himg.1 ⟨x, hx, by linarith⟩
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · rintro ⟨hy1, hy2⟩
    obtain ⟨x, hx, hxy⟩ := himg.2 ⟨by linarith, by linarith⟩
    exact ⟨x, hx, by linarith⟩

/-- On `(-√(d / a), 0)`, `Function.invFunOn` of `Real.shiftDiff (quadInverseMinus a b c) d` agrees
pointwise with `quadShiftInv a b c d`. -/
theorem invFunOn_shiftDiff_quadInverseMinus_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) {d : ℝ}
    (hd : 0 < d) :
    ∀ y ∈ Set.Ioo (-Real.sqrt (d / a)) 0,
      Function.invFunOn (Real.shiftDiff (quadInverseMinus a b c) d)
        ((quadBranchDomain a b c).shiftDomain d) y = quadShiftInv a b c d y := by
  intro y hy
  have hny : -y ∈ Set.Ioo 0 (Real.sqrt (d / a)) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨hx, hxy⟩ := quadShiftInv_mem_and_apply_plus ha b c hd hny
  have heven : quadShiftInv a b c d (-y) = quadShiftInv a b c d y := by
    simp only [quadShiftInv_def]
    ring
  rw [heven] at hx hxy
  have hminus : Real.shiftDiff (quadInverseMinus a b c) d (quadShiftInv a b c d y) = y := by
    rw [shiftDiff_quadInverseMinus_eq_neg, hxy, neg_neg]
  have hinj := (strictConvexOn_quadInverseMinus ha b c).injOn_shiftDiff hd
  have hleft := hinj.leftInvOn_invFunOn hx
  rwa [hminus] at hleft

private lemma iteratedDeriv_eq_of_eqOn_open {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g U) : ∀ (k : ℕ) {y : ℝ}, y ∈ U → iteratedDeriv k f y = iteratedDeriv k g y
  | 0, _, hy => by simpa using hfg hy
  | k + 1, y, hy => by
    have hev : iteratedDeriv k f =ᶠ[𝓝 y] iteratedDeriv k g :=
      eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ iteratedDeriv_eq_of_eqOn_open hU hfg k hz
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]

private lemma quadShiftInv_open_deriv_zero_encard_le {a : ℝ} (ha : 0 < a) (b c : ℝ) {d : ℝ}
    (hd : 0 < d) {U : Set ℝ} (hU : IsOpen U) (hUne : ∀ y ∈ U, y ≠ 0) {g : ℝ → ℝ}
    (hfg : Set.EqOn g (quadShiftInv a b c d) U) :
    ∑ k ∈ Finset.Icc 1 4, {y ∈ U | iteratedDeriv k g y = 0}.encard ≤ (2 : ℕ∞) := by
  have hcongr : ∀ k : ℕ, {y ∈ U | iteratedDeriv k g y = 0} =
      {y ∈ U | iteratedDeriv k (quadShiftInv a b c d) y = 0} := fun k ↦ by
    ext y
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hy
    rw [iteratedDeriv_eq_of_eqOn_open hU hfg k hy]
  have h1 : {y ∈ U | iteratedDeriv 1 (quadShiftInv a b c d) y = 0}.encard ≤ 2 := by
    set r : ℝ := Real.sqrt (d / a)
    have hsub : {y ∈ U | iteratedDeriv 1 (quadShiftInv a b c d) y = 0} ⊆ ({r, -r} : Set ℝ) := by
      rintro y ⟨hyU, hy0⟩
      have hyne : y ≠ 0 := hUne y hyU
      rw [iteratedDeriv_one_quadShiftInv ha b c d hyne] at hy0
      have hden : 2 * a * y ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') (pow_ne_zero 3 hyne)
      have hnum : a ^ 2 * y ^ 4 - d ^ 2 = 0 := (div_eq_zero_iff.1 hy0).resolve_right hden
      have hfac : (a * y ^ 2 - d) * (a * y ^ 2 + d) = 0 := by linear_combination hnum
      have hpos : 0 < a * y ^ 2 + d := by positivity
      have hay : a * y ^ 2 = d := sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hpos.ne')
      have hysq : y ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt (div_pos hd ha).le, eq_div_iff ha.ne', mul_comm]
        exact hay
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using sq_eq_sq_iff_eq_or_eq_neg.1 hysq
    calc {y ∈ U | iteratedDeriv 1 (quadShiftInv a b c d) y = 0}.encard
        ≤ ({r, -r} : Set ℝ).encard := Set.encard_le_encard hsub
      _ ≤ ({-r} : Set ℝ).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; rfl
  have h2 : {y ∈ U | iteratedDeriv 2 (quadShiftInv a b c d) y = 0}.encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyU, hy0⟩
    have hyne : y ≠ 0 := hUne y hyU
    rw [iteratedDeriv_two_quadShiftInv ha b c d hyne] at hy0
    have hpos : 0 < (a ^ 2 * y ^ 4 + 3 * d ^ 2) / (2 * a * y ^ 4) :=
      div_pos (by positivity) (mul_pos (by positivity) (Even.pow_pos ⟨2, rfl⟩ hyne))
    exact hpos.ne' hy0
  have h3 : {y ∈ U | iteratedDeriv 3 (quadShiftInv a b c d) y = 0}.encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyU, hy0⟩
    have hyne : y ≠ 0 := hUne y hyU
    rw [iteratedDeriv_three_quadShiftInv ha b c d hyne] at hy0
    have hne : -6 * d ^ 2 / (a * y ^ 5) ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd.ne'))
        (mul_ne_zero ha.ne' (pow_ne_zero 5 hyne))
    exact hne hy0
  have h4 : {y ∈ U | iteratedDeriv 4 (quadShiftInv a b c d) y = 0}.encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyU, hy0⟩
    have hyne : y ≠ 0 := hUne y hyU
    rw [iteratedDeriv_four_quadShiftInv ha b c d hyne] at hy0
    have hpos : 0 < 30 * d ^ 2 / (a * y ^ 6) :=
      div_pos (by positivity) (mul_pos ha (Even.pow_pos ⟨3, rfl⟩ hyne))
    exact hpos.ne' hy0
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, or_self, Finset.sum_singleton, hcongr, h2, h3, h4, add_zero]
  exact h1

/-- For `a > 0` and `d > 0`, the first four derivatives of `Function.invFunOn` of
`Real.shiftDiff (quadInversePlus a b c) d` have a combined total of at most `2` zeroes on its
range. -/
theorem quadInversePlus_shiftDiff_invFunOn_deriv_zero_encard_le {a : ℝ} (ha : 0 < a) (b c : ℝ)
    {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 4,
      {y ∈ Real.shiftDiff (quadInversePlus a b c) d '' (quadBranchDomain a b c).shiftDomain d |
        iteratedDeriv k
          (Function.invFunOn (Real.shiftDiff (quadInversePlus a b c) d)
            ((quadBranchDomain a b c).shiftDomain d)) y = 0}.encard ≤ (2 : ℕ∞) := by
  rw [image_shiftDiff_quadInversePlus_eq ha b c hd]
  exact quadShiftInv_open_deriv_zero_encard_le ha b c hd isOpen_Ioo (fun _ hy ↦ hy.1.ne')
    (invFunOn_shiftDiff_quadInversePlus_eq ha b c hd)

/-- For `a > 0` and `d > 0`, the first four derivatives of `Function.invFunOn` of
`Real.shiftDiff (quadInverseMinus a b c) d` have a combined total of at most `2` zeroes on its
range. -/
theorem quadInverseMinus_shiftDiff_invFunOn_deriv_zero_encard_le {a : ℝ} (ha : 0 < a) (b c : ℝ)
    {d : ℝ} (hd : 0 < d) :
    ∑ k ∈ Finset.Icc 1 4,
      {y ∈ Real.shiftDiff (quadInverseMinus a b c) d '' (quadBranchDomain a b c).shiftDomain d |
        iteratedDeriv k
          (Function.invFunOn (Real.shiftDiff (quadInverseMinus a b c) d)
            ((quadBranchDomain a b c).shiftDomain d)) y = 0}.encard ≤ (2 : ℕ∞) := by
  rw [image_shiftDiff_quadInverseMinus_eq ha b c hd]
  exact quadShiftInv_open_deriv_zero_encard_le ha b c hd isOpen_Ioo (fun _ hy ↦ hy.2.ne)
    (invFunOn_shiftDiff_quadInverseMinus_eq ha b c hd)

/-- Every value of `g(x) = ax^2 + bx + c` (`a > 0`) away from the vertex `x = -b / (2a)` lies in
the open interval `quadBranchDomain a b c`. -/
theorem quad_mem_quadBranchDomain_of_ne {a : ℝ} (ha : 0 < a) (b c : ℝ) {x : ℝ}
    (hx : x ≠ -b / (2 * a)) :
    a * x ^ 2 + b * x + c ∈ quadBranchDomain a b c := by
  rw [mem_quadBranchDomain_iff]
  have hne : x + b / (2 * a) ≠ 0 := by
    intro h
    apply hx
    rw [neg_div]
    linarith
  have hsq : 0 < a * (x + b / (2 * a)) ^ 2 := mul_pos ha (sq_pos_of_ne_zero hne)
  have hid : a * x ^ 2 + b * x + c - (c - b ^ 2 / (4 * a)) = a * (x + b / (2 * a)) ^ 2 := by
    field_simp [ha.ne']
    ring
  linarith

/-- On `(-∞, -b / (2a)]`, `quadInverseMinus a b c` is a left inverse to `x ↦ ax^2 + bx + c`
(`a > 0`). -/
theorem quadInverseMinus_quad_of_le {a : ℝ} (ha : 0 < a) (b c : ℝ) {x : ℝ}
    (hx : x ≤ -b / (2 * a)) :
    quadInverseMinus a b c (a * x ^ 2 + b * x + c) = x := by
  rw [quadInverseMinus_def]
  have h2a : 0 < 2 * a := by positivity
  have hle : x * (2 * a) ≤ (-b / (2 * a)) * (2 * a) := mul_le_mul_of_nonneg_right hx h2a.le
  have hsimp : (-b / (2 * a)) * (2 * a) = -b := div_mul_cancel₀ (-b) h2a.ne'
  have hnn : 0 ≤ -(2 * a * x + b) := by linarith
  have hdisc : b ^ 2 - 4 * a * c + 4 * a * (a * x ^ 2 + b * x + c) = (-(2 * a * x + b)) ^ 2 := by
    ring
  rw [hdisc, Real.sqrt_sq hnn]
  field_simp [ha.ne']
  ring

/-- On `[-b / (2a), ∞)`, `quadInversePlus a b c` is a left inverse to `x ↦ ax^2 + bx + c`
(`a > 0`). -/
theorem quadInversePlus_quad_of_ge {a : ℝ} (ha : 0 < a) (b c : ℝ) {x : ℝ}
    (hx : -b / (2 * a) ≤ x) :
    quadInversePlus a b c (a * x ^ 2 + b * x + c) = x := by
  rw [quadInversePlus_def]
  have h2a : 0 < 2 * a := by positivity
  have hle : (-b / (2 * a)) * (2 * a) ≤ x * (2 * a) := mul_le_mul_of_nonneg_right hx h2a.le
  have hsimp : (-b / (2 * a)) * (2 * a) = -b := div_mul_cancel₀ (-b) h2a.ne'
  have hnn : 0 ≤ 2 * a * x + b := by linarith
  have hdisc : b ^ 2 - 4 * a * c + 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 := by
    ring
  rw [hdisc, Real.sqrt_sq hnn]
  field_simp [ha.ne']
  ring

end Papers.arxiv_2609_15265
