module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00668.ResonantExamples

/-!
# Sheared Helicoids and Repeated-Weight Counterexamples in Every Dimension

This module constructs higher-dimensional sheared helicoid patches in `ℝ^n` (`3 ≤ n`) and proves
that any positive diagonal dilation family with two equal weights preserves a connected, embedded
real-analytic, nonflat Euclidean minimal hypersurface patch, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.shearedMidIndices`,
  `Papers.arxiv_2609_00668.shearedHelicoidDomain`,
  `Papers.arxiv_2609_00668.shearedHelicoidDefiningFun`,
  `Papers.arxiv_2609_00668.shearedHelicoidPatch`: sheared helicoid graph patches
  `x_{n-1} = \sum_{2 \le k < n-1} a_k x_k + c \arctan(x_1 / x_0)` on `{x_0, x_1 > 0}` (`3 ≤ n`)
  and their global regular defining functions.
- `Papers.arxiv_2609_00668.isEuclideanMinimal_diagDilation_shearedHelicoidPatch`: minimality of
  every positive diagonal dilation image of `shearedHelicoidPatch n a c` whenever `g_0 = g_1`.
- `Papers.arxiv_2609_00668.prop_repeatedweights`: existence of a connected, embedded
  real-analytic, nonflat minimal hypersurface patch invariant in minimality under all `D_t`
  (`t > 0`) whenever two weights coincide (`3 ≤ n`).

## Source correspondence

- `\label{prop:repeatedweights}`, `\label{eq:shearedhelicoid}`: `shearedHelicoidPatch`,
  `shearedHelicoidDefiningFun`, `isEuclideanMinimal_diagDilation_shearedHelicoidPatch`,
  `prop_repeatedweights`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Sheared helicoid patches and repeated weights in every dimension -/

section RepeatedWeightsExample

/-- Interior coordinate indices `{k : Fin n | 2 ≤ k.val ∧ k.val + 1 < n}` (`3 ≤ n`). -/
def shearedMidIndices (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val ∧ k.val + 1 < n

theorem mem_shearedMidIndices_iff {n : ℕ} {k : Fin n} :
    k ∈ shearedMidIndices n ↔ 2 ≤ k.val ∧ k.val + 1 < n := by simp [shearedMidIndices]

/-- The open quadrant `{x \in ℝ^n : x_0 > 0, x_1 > 0}` (`3 ≤ n`). -/
def shearedHelicoidDomain (n : ℕ) (hn : 3 ≤ n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < x ⟨0, by omega⟩ ∧ 0 < x ⟨1, by omega⟩}

theorem isOpen_shearedHelicoidDomain (n : ℕ) (hn : 3 ≤ n) :
    IsOpen (shearedHelicoidDomain n hn) :=
  (isOpen_lt continuous_const (contDiff_coord (n := n) (r := 1) ⟨0, by omega⟩).continuous).inter
    (isOpen_lt continuous_const (contDiff_coord (n := n) (r := 1) ⟨1, by omega⟩).continuous)

/-- Defining function
`F(x) = x_{n-1} - (\sum_{2 \le k < n-1} a_k x_k + c \arctan(x_1 / x_0))` for `3 ≤ n` (`0` if
`n < 3`). -/
def shearedHelicoidDefiningFun (n : ℕ) (a : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hn : 3 ≤ n then
    x ⟨n - 1, by omega⟩ -
      ((∑ k ∈ shearedMidIndices n, a k * x k) +
        c * Real.arctan (x ⟨1, by omega⟩ / x ⟨0, by omega⟩))
  else 0

theorem shearedHelicoidDefiningFun_of_three_le {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    shearedHelicoidDefiningFun n a c x =
      x ⟨n - 1, by omega⟩ -
        ((∑ k ∈ shearedMidIndices n, a k * x k) +
          c * Real.arctan (x ⟨1, by omega⟩ / x ⟨0, by omega⟩)) := by
  rw [shearedHelicoidDefiningFun, dite_eq_left hn]

/-- The sheared helicoid graph patch
`\{x \in ℝ^n : x_0 > 0, x_1 > 0, x_{n-1} = \sum_{2 \le k < n-1} a_k x_k + c \arctan(x_1 / x_0)\}`
for `3 ≤ n` (`∅` if `n < 3`). -/
def shearedHelicoidPatch (n : ℕ) (a : Fin n → ℝ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  if hn : 3 ≤ n then
    {x | 0 < x ⟨0, by omega⟩ ∧ 0 < x ⟨1, by omega⟩ ∧
      x ⟨n - 1, by omega⟩ =
        (∑ k ∈ shearedMidIndices n, a k * x k) +
          c * Real.arctan (x ⟨1, by omega⟩ / x ⟨0, by omega⟩)}
  else ∅

theorem shearedHelicoidPatch_of_three_le {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ) :
    shearedHelicoidPatch n a c =
      {x | 0 < x ⟨0, by omega⟩ ∧ 0 < x ⟨1, by omega⟩ ∧
        x ⟨n - 1, by omega⟩ =
          (∑ k ∈ shearedMidIndices n, a k * x k) +
            c * Real.arctan (x ⟨1, by omega⟩ / x ⟨0, by omega⟩)} := by
  rw [shearedHelicoidPatch, dite_eq_left hn]

/-- In dimension `n = 3`, `shearedHelicoidPatch 3 a c` coincides with `helicoidPatch c`. -/
theorem shearedHelicoidPatch_three_eq_helicoidPatch (a : Fin 3 → ℝ) (c : ℝ) :
    shearedHelicoidPatch 3 a c = helicoidPatch c := by
  rw [shearedHelicoidPatch_of_three_le (by norm_num)]
  have hemp : shearedMidIndices 3 = ∅ := by decide
  ext x; simp [hemp, mem_helicoidPatch_iff]

theorem shearedHelicoidPatch_subset_domain {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ) :
    shearedHelicoidPatch n a c ⊆ shearedHelicoidDomain n hn := by
  rw [shearedHelicoidPatch_of_three_le hn]; exact fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- Real-analytic (`C^ω`) regularity of `shearedHelicoidDefiningFun n a c` on
`shearedHelicoidDomain n hn`. -/
theorem contDiffOn_omega_shearedHelicoidDefiningFun {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ) :
    ContDiffOn ℝ ω (shearedHelicoidDefiningFun n a c) (shearedHelicoidDomain n hn) := by
  refine ContDiffOn.congr ?_ fun x _ ↦ shearedHelicoidDefiningFun_of_three_le hn a c x
  have hsum : ContDiffOn ℝ ω
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ shearedMidIndices n, a k * x k)
      (shearedHelicoidDomain n hn) :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (contDiff_coord k).contDiffOn
  have hdiv : ContDiffOn ℝ ω
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨1, by omega⟩ / x ⟨0, by omega⟩)
      (shearedHelicoidDomain n hn) :=
    (contDiff_coord ⟨1, by omega⟩).contDiffOn.fun_div
      (contDiff_coord ⟨0, by omega⟩).contDiffOn fun x hx ↦ hx.1.ne'
  exact (contDiff_coord ⟨n - 1, by omega⟩).contDiffOn.sub
    (hsum.add (contDiffOn_const.mul ((Real.contDiff_arctan (n := ω)).comp_contDiffOn hdiv)))

private theorem coordPartial_midSum {n : ℕ} (a : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ shearedMidIndices n, a k * z k) i x =
      if 2 ≤ i.val ∧ i.val + 1 < n then a i else 0 := by
  classical
  have hsum : ∀ s : Finset (Fin n),
      coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ s, a k * z k) i x =
        ∑ k ∈ s, coordPartial (fun z : EuclideanSpace ℝ (Fin n) ↦ a k * z k) i x := by
    intro s; refine Finset.induction_on s (by simp [coordPartial_const]) fun k s' hks ih ↦ ?_
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ m ∈ insert k s', a m * z m) =
        fun z ↦ a k * z k + ∑ m ∈ s', a m * z m := by ext z; rw [Finset.sum_insert hks]
    rw [heq, @coordPartial_add n (fun z ↦ a k * z k) (fun z ↦ ∑ m ∈ s', a m * z m) x
      ((differentiableAt_coord k x).const_mul _)
      (DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_coord m x).const_mul _) i,
      ih, Finset.sum_insert hks]
  rw [hsum]
  simp only [coordPartial_const_mul, coordPartial_coord, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_shearedMidIndices_iff]

private theorem coordPartial_shearedHelicoidDefiningFun_apply {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) (i : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordPartial (shearedHelicoidDefiningFun n a c) i x =
      (if i = ⟨n - 1, by omega⟩ then 1 else 0) -
        ((if 2 ≤ i.val ∧ i.val + 1 < n then a i else 0) +
          c * ((x ⟨0, by omega⟩ ^ 2 / (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2)) *
            (((if i = ⟨1, by omega⟩ then 1 else 0) * x ⟨0, by omega⟩ -
              x ⟨1, by omega⟩ * (if i = ⟨0, by omega⟩ then 1 else 0)) /
              x ⟨0, by omega⟩ ^ 2))) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  have hx0 : x i₀ ≠ 0 := hx.1.ne'
  have hr2 : x i₀ ^ 2 + x i₁ ^ 2 ≠ 0 := by have := hx.1; have := hx.2; positivity
  have hsum_diff : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ shearedMidIndices n, a k * z k) x :=
    DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_coord k x).const_mul (a k)
  have hdiv_diff := differentiableAt_div_fun (differentiableAt_coord i₁ x)
    (differentiableAt_coord i₀ x) hx0
  have hev : shearedHelicoidDefiningFun n a c =ᶠ[𝓝 x]
      fun z ↦ z iL - ((∑ k ∈ shearedMidIndices n, a k * z k) + c * Real.arctan (z i₁ / z i₀)) :=
    Eventually.of_forall fun z ↦ shearedHelicoidDefiningFun_of_three_le hn a c z
  rw [coordPartial_congr_nhds hev i,
    @coordPartial_sub n (fun z ↦ z iL)
      (fun z ↦ (∑ k ∈ shearedMidIndices n, a k * z k) + c * Real.arctan (z i₁ / z i₀)) x
      (differentiableAt_coord iL x) (hsum_diff.fun_add (hdiv_diff.arctan.const_mul c)) i,
    @coordPartial_add n (fun z ↦ ∑ k ∈ shearedMidIndices n, a k * z k)
      (fun z ↦ c * Real.arctan (z i₁ / z i₀)) x
      hsum_diff (hdiv_diff.arctan.const_mul c) i,
    coordPartial_coord, coordPartial_midSum, coordPartial_const_mul,
    coordPartial_arctan hdiv_diff,
    coordPartial_div (differentiableAt_coord i₁ x) (differentiableAt_coord i₀ x) hx0,
    coordPartial_coord, coordPartial_coord,
    show 1 / (1 + (x i₁ / x i₀) ^ 2) = x i₀ ^ 2 / (x i₀ ^ 2 + x i₁ ^ 2) by field_simp [hx0, hr2]]

/-- First coordinate partial derivatives of `shearedHelicoidDefiningFun n a c` on
`shearedHelicoidDomain n hn`. -/
theorem coordPartial_shearedHelicoidDefiningFun_zero {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordPartial (shearedHelicoidDefiningFun n a c) ⟨0, by omega⟩ x =
      c * x ⟨1, by omega⟩ / (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) := by
  have hx0 : x ⟨0, by omega⟩ ≠ 0 := hx.1.ne'
  have hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; positivity
  rw [coordPartial_shearedHelicoidDefiningFun_apply hn a c ⟨0, by omega⟩ hx]
  have h0L : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  simp only [h0L, h01, ↓reduceIte, not_le.2 (by decide : (0 : ℕ) < 2), false_and]
  field_simp [hx0, hr2]; ring

theorem coordPartial_shearedHelicoidDefiningFun_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordPartial (shearedHelicoidDefiningFun n a c) ⟨1, by omega⟩ x =
      -c * x ⟨0, by omega⟩ / (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) := by
  have hx0 : x ⟨0, by omega⟩ ≠ 0 := hx.1.ne'
  have hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; positivity
  rw [coordPartial_shearedHelicoidDefiningFun_apply hn a c ⟨1, by omega⟩ hx]
  have h1L : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  simp only [h1L, h10, ↓reduceIte, not_le.2 (by decide : (1 : ℕ) < 2), false_and]
  field_simp [hx0, hr2]; ring

theorem coordPartial_shearedHelicoidDefiningFun_mid {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn)
    {k : Fin n} (hk1 : 2 ≤ k.val) (hk2 : k.val + 1 < n) :
    coordPartial (shearedHelicoidDefiningFun n a c) k x = -a k := by
  rw [coordPartial_shearedHelicoidDefiningFun_apply hn a c k hx]
  have hkL : k ≠ ⟨n - 1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  have hk0 : k ≠ ⟨0, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  have hk1' : k ≠ ⟨1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  simp [hkL, hk0, hk1', hk1, hk2]

theorem coordPartial_shearedHelicoidDefiningFun_last {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordPartial (shearedHelicoidDefiningFun n a c) ⟨n - 1, by omega⟩ x = 1 := by
  rw [coordPartial_shearedHelicoidDefiningFun_apply hn a c ⟨n - 1, by omega⟩ hx]
  have hL0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  have hL1 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  simp only [hL0, hL1, ↓reduceIte, mul_zero, sub_zero]
  split_ifs
  · omega
  · ring

/-- `shearedHelicoidDefiningFun n a c` is a global regular defining function for
`shearedHelicoidPatch n a c` on `shearedHelicoidDomain n hn`. -/
theorem isRegularDefiningFunction_shearedHelicoidDefiningFun {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (c : ℝ) :
    IsRegularDefiningFunction (shearedHelicoidPatch n a c) (shearedHelicoidDomain n hn)
      (shearedHelicoidDefiningFun n a c) := by
  rw [isRegularDefiningFunction_iff]
  refine ⟨isOpen_shearedHelicoidDomain n hn,
    (contDiffOn_omega_shearedHelicoidDefiningFun hn a c).of_le (by simp), ?_, ?_⟩
  · ext x; simp only [mem_inter_iff, shearedHelicoidPatch_of_three_le hn, shearedHelicoidDomain,
      mem_ofPred_eq, shearedHelicoidDefiningFun_of_three_le hn, sub_eq_zero]; tauto
  · intro x hx hgrad0
    have hL := coordPartial_shearedHelicoidDefiningFun_last hn a c hx.2
    rw [coordPartial_eq_gradient_apply, hgrad0] at hL; simp at hL

/-- Second coordinate partial derivatives of `shearedHelicoidDefiningFun n a c` on
`shearedHelicoidDomain n hn`. -/
theorem coordHessian_shearedHelicoidDefiningFun_zero_zero {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordHessian (shearedHelicoidDefiningFun n a c) ⟨0, by omega⟩ ⟨0, by omega⟩ x =
      -2 * c * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ /
        (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ 2 := by
  have hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; positivity
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  rw [coordHessian_coord_div (by omega)
    ((isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c).contDiffAt hx) hr2
    ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ c
    (Filter.eventuallyEq_of_mem ((isOpen_shearedHelicoidDomain n hn).mem_nhds hx)
      fun _ hz ↦ coordPartial_shearedHelicoidDefiningFun_zero hn a c hz)]
  simp only [hne, ↓reduceIte]; ring

theorem coordHessian_shearedHelicoidDefiningFun_one_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordHessian (shearedHelicoidDefiningFun n a c) ⟨1, by omega⟩ ⟨1, by omega⟩ x =
      2 * c * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ /
        (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ 2 := by
  have hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; positivity
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  rw [coordHessian_coord_div (by omega)
    ((isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c).contDiffAt hx) hr2
    ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ (-c)
    (Filter.eventuallyEq_of_mem ((isOpen_shearedHelicoidDomain n hn).mem_nhds hx)
      fun _ hz ↦ coordPartial_shearedHelicoidDefiningFun_one hn a c hz)]
  simp only [hne, ↓reduceIte]; ring

theorem coordHessian_shearedHelicoidDefiningFun_zero_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    coordHessian (shearedHelicoidDefiningFun n a c) ⟨0, by omega⟩ ⟨1, by omega⟩ x =
      c * (x ⟨0, by omega⟩ ^ 2 - x ⟨1, by omega⟩ ^ 2) /
        (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ 2 := by
  have hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; positivity
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ext_iff.not.2 (by dsimp; omega)
  rw [coordHessian_coord_div (by omega)
    ((isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c).contDiffAt hx) hr2
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ c
    (Filter.eventuallyEq_of_mem ((isOpen_shearedHelicoidDomain n hn).mem_nhds hx)
      fun _ hz ↦ coordPartial_shearedHelicoidDefiningFun_zero hn a c hz)]
  simp only [hne, ↓reduceIte]; ring

theorem coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ shearedHelicoidDomain n hn) {i : Fin n} (hi : 2 ≤ i.val) (j : Fin n) :
    coordHessian (shearedHelicoidDefiningFun n a c) i j x = 0 := by
  rw [coordHessian_eq_coordPartial_coordPartial
    ((isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c).contDiffAt hx) i j]
  by_cases hlast : i.val + 1 < n
  · rw [coordPartial_congr_nhds (Filter.eventuallyEq_of_mem
        ((isOpen_shearedHelicoidDomain n hn).mem_nhds hx) fun _ hz ↦
          coordPartial_shearedHelicoidDefiningFun_mid hn a c hz hi hlast) j, coordPartial_const]
  · have hiL : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
    rw [hiL, coordPartial_congr_nhds (Filter.eventuallyEq_of_mem
        ((isOpen_shearedHelicoidDomain n hn).mem_nhds hx) fun _ hz ↦
          coordPartial_shearedHelicoidDefiningFun_last hn a c hz) j, coordPartial_const]

theorem coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_right {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ shearedHelicoidDomain n hn) (i : Fin n) {j : Fin n} (hj : 2 ≤ j.val) :
    coordHessian (shearedHelicoidDefiningFun n a c) i j x = 0 := by
  rw [coordHessian_comm
      ((isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c).contDiffAt hx) i j,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left hn a c hx hj i]

/-- Pair coefficients of `shearedHelicoidDefiningFun n a c` on `shearedHelicoidDomain n hn`. -/
theorem pairCoeff_shearedHelicoidDefiningFun_zero_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    pairCoeff (shearedHelicoidDefiningFun n a c) ⟨0, by omega⟩ ⟨1, by omega⟩ x = 0 := by
  have hr2 : x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; positivity
  rw [pairCoeff_def, coordPartial_shearedHelicoidDefiningFun_zero hn a c hx,
    coordPartial_shearedHelicoidDefiningFun_one hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_zero_zero hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_one_one hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_zero_one hn a c hx]
  field_simp [hr2]; ring

theorem pairCoeff_shearedHelicoidDefiningFun_eq_zero_of_two_le {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (c : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ shearedHelicoidDomain n hn) {i j : Fin n} (hi : 2 ≤ i.val) (hij : i < j) :
    pairCoeff (shearedHelicoidDefiningFun n a c) i j x = 0 := by
  rw [pairCoeff_def, coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left hn a c hx hi i,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left hn a c hx
      (le_trans hi (le_of_lt hij)) j,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left hn a c hx hi j]; ring

theorem pairCoeff_shearedHelicoidDefiningFun_zero_add_one {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn)
    {j : Fin n} (hj : 2 ≤ j.val) :
    pairCoeff (shearedHelicoidDefiningFun n a c) ⟨0, by omega⟩ j x +
      pairCoeff (shearedHelicoidDefiningFun n a c) ⟨1, by omega⟩ j x = 0 := by
  rw [pairCoeff_def, pairCoeff_def, coordHessian_shearedHelicoidDefiningFun_zero_zero hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_one_one hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left hn a c hx hj j,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_right hn a c hx
      ⟨0, by omega⟩ hj,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_right hn a c hx
      ⟨1, by omega⟩ hj]; ring

theorem pairCoeff_shearedHelicoidDefiningFun_zero_last {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (c : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ shearedHelicoidDomain n hn) :
    pairCoeff (shearedHelicoidDefiningFun n a c) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ x =
      -2 * c * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ /
        (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) ^ 2 := by
  have hL2 : 2 ≤ (⟨n - 1, by omega⟩ : Fin n).val := by dsimp; omega
  rw [pairCoeff_def, coordPartial_shearedHelicoidDefiningFun_last hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_zero_zero hn a c hx,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_left hn a c hx hL2 ⟨n - 1, by omega⟩,
    coordHessian_shearedHelicoidDefiningFun_eq_zero_of_two_le_right hn a c hx
      ⟨0, by omega⟩ hL2]; ring

/-- Whenever `g ⟨0, _⟩ = g ⟨1, _⟩` (`3 ≤ n`), every positive diagonal dilation image
`diagDilation g t '' shearedHelicoidPatch n a c` (`t > 0`) is Euclidean minimal. -/
theorem isEuclideanMinimal_diagDilation_shearedHelicoidPatch {n : ℕ} (hn : 3 ≤ n)
    {g : Fin n → ℝ} (hg : g ⟨0, by omega⟩ = g ⟨1, by omega⟩) (a : Fin n → ℝ) (c : ℝ)
    {t : ℝ} (ht : 0 < t) :
    IsEuclideanMinimal (diagDilation g t '' shearedHelicoidPatch n a c) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hF := isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c
  rw [prop_minop (by omega : 2 ≤ n) (Set.image_mono (shearedHelicoidPatch_subset_domain hn a c))
    (hF.transported g ht)]
  rintro _ ⟨x, hxS, rfl⟩
  have hxD : x ∈ shearedHelicoidDomain n hn := shearedHelicoidPatch_subset_domain hn a c hxS
  rw [prop_dilationidentity g ht (hF.contDiffAt hxD)]
  have huniv : (Finset.univ : Finset (Fin n)) =
      insert i₀ (insert i₁ (Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val)) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val) with h0 | h1 | h2
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr h2)
  have hnot0 : i₀ ∉ insert i₁ (Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val) := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨Fin.ext_iff.not.2 (by dsimp [i₀, i₁]; omega), by dsimp [i₀]; omega⟩
  have hnot1 : i₁ ∉ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val) := by simp [i₁]
  conv_lhs => rw [huniv, Finset.sum_insert hnot0, Finset.sum_insert hnot1]
  have htail : (∑ i ∈ Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val), ∑ j ∈ Finset.Ioi i,
      t ^ (-2 * (g i + g j)) * pairCoeff (shearedHelicoidDefiningFun n a c) i j x) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [pairCoeff_shearedHelicoidDefiningFun_eq_zero_of_two_le hn a c hxD
      (Finset.mem_filter.1 hi).2 (Finset.mem_Ioi.1 hj), mul_zero]
  have hIoi0 : Finset.Ioi i₀ = insert i₁ (Finset.univ.filter fun k : Fin n ↦ 2 ≤ k.val) := by
    ext k; simp only [Finset.mem_Ioi, Fin.lt_def, i₀, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ (by omega : k.val = 1 ∨ 2 ≤ k.val).elim (fun h ↦ Or.inl (Fin.ext h)) Or.inr,
      fun h ↦ h.elim (fun h ↦ by subst h; dsimp [i₁]; omega) (fun h ↦ by omega)⟩
  have hIoi1 : Finset.Ioi i₁ = Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val) := by
    ext k
    simp only [Finset.mem_Ioi, Fin.lt_def, i₁, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [htail, add_zero, hIoi0, Finset.sum_insert hnot1,
    pairCoeff_shearedHelicoidDefiningFun_zero_one hn a c hxD, mul_zero, zero_add, hIoi1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hg, ← mul_add, pairCoeff_shearedHelicoidDefiningFun_zero_add_one hn a c hxD
    (Finset.mem_filter.1 hj).2, mul_zero]

/-- `shearedHelicoidPatch n a c` (`3 ≤ n`) is connected in `EuclideanSpace ℝ (Fin n)`. -/
theorem isConnected_shearedHelicoidPatch {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ) (c : ℝ) :
    IsConnected (shearedHelicoidPatch n a c) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  let Q : Set (Fin (n - 1) → ℝ) := {u | 0 < u ⟨0, by omega⟩ ∧ 0 < u ⟨1, by omega⟩}
  have hQ_ne : Q.Nonempty := ⟨fun _ ↦ 1, by simp [Q]⟩
  have hQ_conv : Convex ℝ Q := by
    intro u hu v hv a' b' ha' hb' hab
    simp only [Q, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le ha' with ha0 | rfl
      · nlinarith [hu.1, hv.1]
      · simp only [zero_add] at hab; subst hab; simpa using hv.1
    · rcases lt_or_eq_of_le ha' with ha0 | rfl
      · nlinarith [hu.2, hv.2]
      · simp only [zero_add] at hab; subst hab; simpa using hv.2
  let φ : (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦
    WithLp.toLp 2 fun k : Fin n ↦
      if hk : k.val + 1 < n then u ⟨k.val, by omega⟩
      else (∑ j ∈ shearedMidIndices n,
          if hj : j.val + 1 < n then a j * u ⟨j.val, by omega⟩ else 0) +
        c * Real.arctan (u ⟨1, by omega⟩ / u ⟨0, by omega⟩)
  have hcont : ContinuousOn φ Q := by
    refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.2 fun k ↦ ?_)
      (Set.mapsTo_univ _ _)
    by_cases hk : k.val + 1 < n
    · exact (continuous_apply _).continuousOn.congr fun u _ ↦ dite_eq_left hk
    · refine ContinuousOn.congr ?_ fun u _ ↦ dite_eq_right hk
      have hsum_cont : Continuous (fun u : Fin (n - 1) → ℝ ↦ ∑ j ∈ shearedMidIndices n,
          if hj : j.val + 1 < n then a j * u ⟨j.val, by omega⟩ else 0) := by
        classical
        refine Finset.induction_on (shearedMidIndices n) (by simpa using continuous_const) ?_
        intro j s hjs ih; simp only [Finset.sum_insert hjs]; refine Continuous.add ?_ ih
        by_cases hj : j.val + 1 < n
        · rw [show (fun u : Fin (n - 1) → ℝ ↦
              if hj' : j.val + 1 < n then a j * u ⟨j.val, by omega⟩ else 0) =
              fun u ↦ a j * u ⟨j.val, by omega⟩ from funext fun _ ↦ dite_eq_left hj]
          exact continuous_const.mul (continuous_apply (⟨j.val, by omega⟩ : Fin (n - 1)))
        · rw [show (fun u : Fin (n - 1) → ℝ ↦
              if hj' : j.val + 1 < n then a j * u ⟨j.val, by omega⟩ else 0) =
              fun _ ↦ (0 : ℝ) from funext fun _ ↦ dite_eq_right hj]
          exact continuous_const
      exact hsum_cont.continuousOn.add
        (continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn
          ((continuous_apply _).continuousOn.div (continuous_apply _).continuousOn
            fun u hu ↦ hu.1.ne')))
  have himg : φ '' Q = shearedHelicoidPatch n a c := by
    rw [shearedHelicoidPatch_of_three_le hn]; ext x; simp only [mem_image, Q, mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have h0 : φ u i₀ = u ⟨0, by omega⟩ := by simp [φ, i₀, show 0 + 1 < n by omega]
      have h1 : φ u i₁ = u ⟨1, by omega⟩ := by simp [φ, i₁, show 1 + 1 < n by omega]
      have hL : φ u iL = (∑ j ∈ shearedMidIndices n,
            if hj : j.val + 1 < n then a j * u ⟨j.val, by omega⟩ else 0) +
          c * Real.arctan (u ⟨1, by omega⟩ / u ⟨0, by omega⟩) := by
        simp [φ, iL, show ¬ (n - 1 + 1 < n) by omega]
      refine ⟨by rw [h0]; exact hu0, by rw [h1]; exact hu1, ?_⟩
      rw [hL, h0, h1]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : j.val + 1 < n := (mem_shearedMidIndices_iff.1 hj).2
      rw [dite_eq_left hj2]; simp [φ, hj2]
    · rintro ⟨hx0, hx1, hxL⟩
      refine ⟨fun r ↦ x ⟨r.val, by omega⟩, ⟨hx0, hx1⟩, ?_⟩
      ext k; by_cases hk : k.val + 1 < n
      · simp [φ, hk]
      · have hkL : k = iL := Fin.ext (by have := k.2; dsimp [iL]; omega); subst hkL
        have hnot : ¬ (iL.val + 1 < n) := by dsimp [iL]; omega
        change (if hk' : iL.val + 1 < n then x ⟨iL.val, by omega⟩ else
          (∑ j ∈ shearedMidIndices n,
            if hj : j.val + 1 < n then a j * x ⟨j.val, by omega⟩ else 0) +
            c * Real.arctan (x ⟨1, by omega⟩ / x ⟨0, by omega⟩)) = x iL
        rw [dite_eq_right hnot, hxL]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ dite_eq_left (mem_shearedMidIndices_iff.1 hj).2
  rw [← himg]; exact (hQ_conv.isConnected hQ_ne).image φ hcont

/-- `shearedHelicoidPatch n a c` (`3 ≤ n`) is an embedded real-analytic hypersurface in `ℝ^n`. -/
theorem isEmbeddedAnalyticHypersurface_shearedHelicoidPatch {n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → ℝ) (c : ℝ) :
    IsEmbeddedAnalyticHypersurface (shearedHelicoidPatch n a c) :=
  isEmbeddedAnalyticHypersurface_of_global_regularDefiningFunction (by omega)
    (shearedHelicoidPatch_subset_domain hn a c)
    (isRegularDefiningFunction_shearedHelicoidDefiningFun hn a c)
    (contDiffOn_omega_shearedHelicoidDefiningFun hn a c)

private theorem exists_perm_three_distinct {n : ℕ} (hn : 3 ≤ n) {a b d : Fin n}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b ∧ σ ⟨n - 1, by omega⟩ = d := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have h0L : i₀ ≠ iL := by intro h; have := congrArg Fin.val h; dsimp [i₀, iL] at this; omega
  have h1L : i₁ ≠ iL := by intro h; have := congrArg Fin.val h; dsimp [i₁, iL] at this; omega
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ a
  have hσ₁_0 : σ₁ i₀ = a := Equiv.swap_apply_left i₀ a
  let b' : Fin n := σ₁.symm b
  have hb'_ne0 : b' ≠ i₀ := fun h ↦ hab (by rw [← hσ₁_0, ← h, σ₁.apply_symm_apply])
  let σ₂ : Equiv.Perm (Fin n) := (Equiv.swap i₁ b').trans σ₁
  have hσ₂_0 : σ₂ i₀ = a := by
    change σ₁ (Equiv.swap i₁ b' i₀) = a; rw [Equiv.swap_apply_of_ne_of_ne h01 hb'_ne0.symm, hσ₁_0]
  have hσ₂_1 : σ₂ i₁ = b := by
    change σ₁ (Equiv.swap i₁ b' i₁) = b; rw [Equiv.swap_apply_left, σ₁.apply_symm_apply]
  let d' : Fin n := σ₂.symm d
  have hd'_ne0 : d' ≠ i₀ := fun h ↦ had (by rw [← hσ₂_0, ← h, σ₂.apply_symm_apply])
  have hd'_ne1 : d' ≠ i₁ := fun h ↦ hbd (by rw [← hσ₂_1, ← h, σ₂.apply_symm_apply])
  refine ⟨(Equiv.swap iL d').trans σ₂, ?_, ?_, ?_⟩
  · change σ₂ (Equiv.swap iL d' i₀) = a; rw [Equiv.swap_apply_of_ne_of_ne h0L hd'_ne0.symm, hσ₂_0]
  · change σ₂ (Equiv.swap iL d' i₁) = b; rw [Equiv.swap_apply_of_ne_of_ne h1L hd'_ne1.symm, hσ₂_1]
  · change σ₂ (Equiv.swap iL d' iL) = d; rw [Equiv.swap_apply_left, σ₂.apply_symm_apply]

/-- **Repeated-weight failure of rigidity in every dimension `n \ge 3`**: whenever `g` has two
equal weights, there exists a connected, embedded real-analytic, nonflat Euclidean minimal
hypersurface patch `S \subset ℝ^n` whose image `D_t S` is Euclidean minimal for every `t > 0`. -/
theorem prop_repeatedweights {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    (hg_pos : IsPosWeights g) (hg_not_inj : ¬ Function.Injective g) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      IsConnected S ∧ IsEmbeddedAnalyticHypersurface S ∧ IsEuclideanMinimal S ∧
      (∃ x ∈ S, secondFundamentalFormVec S x ≠ 0) ∧
      ∀ t > 0, IsEuclideanMinimal (diagDilation g t '' S) := by
  have hex : ∃ a b : Fin n, g a = g b ∧ a ≠ b := by by_contra h; push Not at h; exact hg_not_inj h
  obtain ⟨a, b, hgab, hab⟩ := hex
  have hcard : 0 < ((Finset.univ.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 hcard
  rw [Finset.mem_erase, Finset.mem_erase] at hd
  obtain ⟨hdb, hda, -⟩ := hd
  obtain ⟨σ, hσ0, hσ1, -⟩ := exists_perm_three_distinct hn hab hda.symm hdb.symm
  let L := permLinearIsometryEquiv σ; let c₀ : ℝ := g ⟨0, by omega⟩
  have hc₀ : c₀ ≠ 0 := (isPosWeights_iff.1 hg_pos ⟨0, by omega⟩).ne'
  let S₀ := shearedHelicoidPatch n 0 c₀
  have hF₀ := isRegularDefiningFunction_shearedHelicoidDefiningFun hn (0 : Fin n → ℝ) c₀
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦
    if k = i₀ then 1 else if k = i₁ then 1 else if k = iL then c₀ * (Real.pi / 4) else 0
  have hx₀_0 : x₀ i₀ = 1 := by simp [x₀]
  have hx₀_1 : x₀ i₁ = 1 := by
    have hne : i₁ ≠ i₀ := Fin.ext_iff.not.2 (by dsimp [i₀, i₁]; omega); simp [x₀, hne]
  have hx₀_L : x₀ iL = c₀ * (Real.pi / 4) := by
    have hne0 : iL ≠ i₀ := Fin.ext_iff.not.2 (by dsimp [i₀, iL]; omega)
    have hne1 : iL ≠ i₁ := Fin.ext_iff.not.2 (by dsimp [i₁, iL]; omega); simp [x₀, hne0, hne1]
  have hx₀S : x₀ ∈ S₀ := by
    dsimp only [S₀]; rw [shearedHelicoidPatch_of_three_le hn]
    refine ⟨by rw [hx₀_0]; exact zero_lt_one, by rw [hx₀_1]; exact zero_lt_one, ?_⟩
    change x₀ iL = (∑ k ∈ shearedMidIndices n, (0 : ℝ) * x₀ k) + c₀ * Real.arctan (x₀ i₁ / x₀ i₀)
    rw [hx₀_L, hx₀_0, hx₀_1]; simp [Real.arctan_one]
  have hx₀D : x₀ ∈ shearedHelicoidDomain n hn := shearedHelicoidPatch_subset_domain hn 0 c₀ hx₀S
  have hC0L : pairCoeff (shearedHelicoidDefiningFun n 0 c₀) i₀ iL x₀ ≠ 0 := by
    rw [pairCoeff_shearedHelicoidDefiningFun_zero_last hn 0 c₀ hx₀D]
    change -2 * c₀ * x₀ i₀ * x₀ i₁ / (x₀ i₀ ^ 2 + x₀ i₁ ^ 2) ^ 2 ≠ 0
    rw [hx₀_0, hx₀_1, show -2 * c₀ * 1 * 1 / (1 ^ 2 + 1 ^ 2) ^ 2 = -c₀ / 2 by ring]
    exact div_ne_zero (neg_ne_zero.2 hc₀) (by norm_num)
  have hgσ : (g ∘ σ) ⟨0, by omega⟩ = (g ∘ σ) ⟨1, by omega⟩ := by
    simp [Function.comp_apply, hσ0, hσ1, hgab]
  have hmin_orb : ∀ t > 0, IsEuclideanMinimal (diagDilation g t '' (L '' S₀)) := fun t ht ↦ by
    rw [image_diagDilation_permLinearIsometryEquiv]
    exact (isEuclideanMinimal_diagDilation_shearedHelicoidPatch hn hgσ 0 c₀ ht
      ).image_linearIsometryEquiv L
  exact ⟨L '' S₀, (isConnected_shearedHelicoidPatch hn 0 c₀).image L L.continuous.continuousOn,
    (isEmbeddedAnalyticHypersurface_shearedHelicoidPatch hn 0 c₀).image_continuousLinearEquiv
      L.toContinuousLinearEquiv, by simpa [diagDilation_one] using hmin_orb 1 zero_lt_one,
    ⟨L x₀, ⟨x₀, hx₀S, rfl⟩, secondFundamentalFormVec_ne_zero_image_linearIsometryEquiv L hF₀
      ⟨hx₀S, hx₀D⟩ (secondFundamentalFormVec_ne_zero_of_pairCoeff_ne_zero hF₀ ⟨hx₀S, hx₀D⟩ hC0L)⟩,
    hmin_orb⟩

end RepeatedWeightsExample

end Papers.arxiv_2609_00668
end
