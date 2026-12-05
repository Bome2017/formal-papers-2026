module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "On number of cyclic $n$-roots
   and disjointness of Fourier supports", arXiv:2608.06335, https://arxiv.org/abs/2608.06335.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PrincipalMinorConjecture
public import Papers.arxiv_2608_06335.SingleVectorSupport

import Mathlib.NumberTheory.Wilson

/-!
# Elementary Abelian $p$-Groups $\mathbb{Z}_p^d$ and the Finite Abelian Conjecture

This module formalizes the constructions of non-zero functions with self-disjoint Fourier support
on elementary abelian $p$-groups $\mathbb{Z}_p^d$ ($d \ge 2$) and the bridges to the finite abelian
disjoint-Fourier-support conjecture from Weiqi Zhou, *On number of cyclic $n$-roots and disjointness
of Fourier supports* (`arXiv:2608.06335`), under standard Lean axioms:

1. **Case 1 ($p = 2$, $d \ge 2$)**: `zpdTwoVec` ($\delta_0 - \delta_{(1, 1, 0, \dots, 0)}$) with
   support size `2` and singular $2 \times 2$ Fourier principal submatrix.
2. **Case 2 ($p = 4k + 1$, $d \ge 2$)**: `one_add_sq_factorial_eq_zero` ($1 + ((2k)!)^2 = 0$ in
   $\mathbb{Z}_p$ via Wilson's theorem) and `zpdModFourOneVec`
   ($\delta_0 - \delta_{(1, (2k)!, 0, \dots, 0)}$) of support size `2`.
3. **Case 3 ($p = 4k + 3$, $d \ge 3$)**: `zpdQuadraticResidues_card` ($|Q| = (p + 1)/2$),
   `exists_one_add_sq_add_sq_eq_zero` ($1 + a^2 + b^2 = 0$ via pigeonhole intersection of $Q$ and
   $-1 - Q$), and `zpdThreeDimVec` ($\delta_0 - \delta_{(1, a, b, 0, \dots, 0)}$) of support
   size `2`.
4. **Case 4 (odd prime $p \ge 3$, $d = 2$)**: planar cyclic subgroup difference
   `zpdPlanarSubgroupDiff` ($\mathbf{1}_{\langle(1, 0)\rangle} - \mathbf{1}_{\langle(1, 1)\rangle}$)
   of support size $2p - 2$, exact Fourier transform
   $\mathbf{1}_{\langle(0, 1)\rangle} - \mathbf{1}_{\langle(1, -1)\rangle}$, self-disjointness for
   $p \ne 2$, and sharpness failure at $p = 2$
   (`not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two`).
5. **Main existence theorem and conjecture bridges**: `exists_abelianSelfDisjointSupport_zmod_pow`
   for every prime $p$ and $d \ge 2$, together with
   `abelianDisjointFourierSupportConjectureFor_iff_paper`,
   `abelianDisjointFourierSupportConjecture_iff_paper`, and
   `abelianDisjointFourierSupportConjectureFor_zmod_pow`.

## Main declarations

* `Papers.arxiv_2608_06335.zpdTwoVec`, `Papers.arxiv_2608_06335.one_add_sq_factorial_eq_zero`,
  `Papers.arxiv_2608_06335.zpdModFourOneVec`,
  `Papers.arxiv_2608_06335.exists_one_add_sq_add_sq_eq_zero`,
  `Papers.arxiv_2608_06335.zpdThreeDimVec`, `Papers.arxiv_2608_06335.zpdPlanarSubgroupDiff`,
  `Papers.arxiv_2608_06335.not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two`,
  `Papers.arxiv_2608_06335.exists_abelianSelfDisjointSupport_zmod_pow`,
  `Papers.arxiv_2608_06335.abelianDisjointFourierSupportConjectureFor_iff_paper`,
  `Papers.arxiv_2608_06335.abelianDisjointFourierSupportConjecture_iff_paper`,
  `Papers.arxiv_2608_06335.abelianDisjointFourierSupportConjectureFor_zmod_pow`.

## Source correspondence

* Section 2.3 (`bspqr.tex`, lines 280–317):
  - `\label{PropZPD}` & `\label{EqAB}` (lines 280–310): `zpdTwoVec`, `ncard_support_zpdTwoVec`,
    `abelianFourierSubmatrix_zpdTwoSupport`, `hasAbelianSelfDisjointSupport_zpdTwoVec`,
    `one_add_sq_factorial_eq_zero`, `zpdModFourOneVec`, `ncard_support_zpdModFourOneVec`,
    `hasAbelianSelfDisjointSupport_zpdModFourOneVec`, `zpdQuadraticResidues_card`,
    `exists_one_add_sq_add_sq_eq_zero`, `zpdThreeDimVec`, `ncard_support_zpdThreeDimVec`,
    `hasAbelianSelfDisjointSupport_zpdThreeDimVec`, `zpdPlanarSubgroupDiff`,
    `support_zpdPlanarSubgroupDiff`, `ncard_support_zpdPlanarSubgroupDiff`,
    `abelianFourierTransform_zpdPlanarSubgroupDiff`,
    `hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff`,
    `not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two`,
    `exists_abelianSelfDisjointSupport_zmod_pow`.
  - Finite abelian conjecture (lines 314–316):
    `abelianDisjointFourierSupportConjectureFor_iff_paper`,
    `abelianDisjointFourierSupportConjecture_iff_paper`,
    `abelianDisjointFourierSupportConjectureFor_zmod_pow`.

## Formalization Notes

* In `bspqr.tex` (`arXiv:2608.06335`, Section 2.3, proof of `\label{PropZPD}`, line 285), an
  introductory remark notes that the planar subgroup-difference construction
  $x = \mathbf{1}_{\langle(1, 0)\rangle} - \mathbf{1}_{\langle(1, 1)\rangle}$ works for all cases.
  This holds for every odd prime $p \neq 2$ (`hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff`),
  whereas at $p = 2$ one has $(1, -1) = (1, 1)$ in $\mathbb{Z}_2^2$ so
  $\mathrm{supp}(x) \cap \mathrm{supp}(\hat x) = \{(1, 1)\}$
  (`not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two`). `\label{PropZPD}` itself holds
  for all primes $p$ and $d \ge 2$ (`exists_abelianSelfDisjointSupport_zmod_pow`) because the proof
  treats $p = 2$ separately via `{0, (1, 1, 0, ...)}` on line 287
  (`hasAbelianSelfDisjointSupport_zpdTwoVec`).
-/

public section

open scoped BigOperators ComplexConjugate Matrix ZMod

namespace Papers.arxiv_2608_06335

/-! ### Elementary Abelian $p$-Groups $\mathbb{Z}_p^d$ and the Abelian Conjecture -/

section Proposition3AndConjecture3

private lemma prod_const_zmod (p d : ℕ) : (∏ _ : Fin d, p) = p ^ d := by
  simp

private lemma abelianChar_zmod_pow {p d : ℕ} [NeZero p] (s t : Fin d → ZMod p) :
    abelianChar s t = ZMod.stdAddChar (∑ k : Fin d, s k * t k) := by
  rw [abelianChar_apply]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, ih]

private lemma twoPoint_vec_properties {p d : ℕ} [NeZero p] {v : Fin d → ZMod p} (hv : v ≠ 0)
    (hiso : ∑ k : Fin d, v k * v k = 0) :
    let f : (Fin d → ZMod p) → ℂ := Pi.single 0 1 - Pi.single v 1
    let S : Finset (Fin d → ZMod p) := {0, v}
    f ≠ 0 ∧
      Function.support f = ({0, v} : Set (Fin d → ZMod p)) ∧
      (Function.support f).ncard = 2 ∧
      abelianFourierSubmatrix S S =
        ((Real.sqrt ((p ^ d : ℕ) : ℝ) : ℂ)⁻¹) • Matrix.of 1 ∧
      (abelianFourierSubmatrix S S).det = 0 ∧
      HasAbelianSelfDisjointSupport f := by
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  intro f S
  have h0v : (0 : Fin d → ZMod p) ≠ v := hv.symm
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hval := congrFun hf0 0
    simp [f, Pi.single_eq_of_ne h0v] at hval
  have hsupp : Function.support f = ({0, v} : Set (Fin d → ZMod p)) := by
    ext u
    by_cases hu0 : u = 0
    · subst hu0
      simp [f, Pi.single_eq_of_ne h0v, h1]
    · by_cases huv : u = v
      · subst huv
        simp [f, Pi.single_eq_of_ne hv, h1]
      · simp [f, hu0, huv]
  have hncard : (Function.support f).ncard = 2 := by
    rw [hsupp, Set.ncard_pair h0v]
  have hsubmat :
      abelianFourierSubmatrix S S =
        ((Real.sqrt ((p ^ d : ℕ) : ℝ) : ℂ)⁻¹) • Matrix.of 1 := by
    ext i j
    rw [abelianFourierSubmatrix_apply, prod_const_zmod, ← abelianChar_apply, abelianChar_zmod_pow,
      Matrix.smul_apply, Matrix.of_apply, Pi.one_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hi : (i : Fin d → ZMod p) = 0 ∨ (i : Fin d → ZMod p) = v := by
      have hiS : (i : Fin d → ZMod p) ∈ ({0, v} : Finset (Fin d → ZMod p)) := i.2
      exact (Finset.mem_insert.mp hiS).imp id Finset.mem_singleton.mp
    have hj : (j : Fin d → ZMod p) = 0 ∨ (j : Fin d → ZMod p) = v := by
      have hjS : (j : Fin d → ZMod p) ∈ ({0, v} : Finset (Fin d → ZMod p)) := j.2
      exact (Finset.mem_insert.mp hjS).imp id Finset.mem_singleton.mp
    have hdot : ∑ k : Fin d, (i : Fin d → ZMod p) k * (j : Fin d → ZMod p) k = 0 := by
      rcases hi with hi0 | hiv
      · simp [hi0]
      · rcases hj with hj0 | hjv
        · simp [hj0]
        · simpa [hiv, hjv] using hiso
    rw [hdot, AddChar.map_zero_eq_one, mul_one]
  have hdet : (abelianFourierSubmatrix S S).det = 0 := by
    let i₀ : S := ⟨0, by simp [S]⟩
    let iᵥ : S := ⟨v, by simp [S]⟩
    have hine : i₀ ≠ iᵥ := fun h ↦ h0v (congrArg Subtype.val h)
    refine Matrix.det_zero_of_row_eq hine (funext fun j ↦ ?_)
    rw [hsubmat]
    simp
  have hdisj : HasAbelianSelfDisjointSupport f := by
    rw [hasAbelianSelfDisjointSupport_iff, hsupp, Set.disjoint_left]
    intro t ht hhat
    have hsum :
        abelianFourierTransform f t =
          (Real.sqrt ((p ^ d : ℕ) : ℝ) : ℂ)⁻¹ * (1 - abelianChar v t) := by
      rw [abelianFourierTransform_apply, prod_const_zmod]
      congr 1
      simp only [f, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (0 : Fin d → ZMod p), Finset.sum_eq_single v]
      · simp [abelianChar_apply]
      · intro s _ hsv; simp [Pi.single_eq_of_ne hsv]
      · intro hmem; exact absurd (Finset.mem_univ v) hmem
      · intro s _ hs0; simp [Pi.single_eq_of_ne hs0]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    have hzero : abelianFourierTransform f t = 0 := by
      rw [hsum]
      rcases ht with rfl | rfl
      · rw [abelianChar_zero_right, sub_self, mul_zero]
      · rw [abelianChar_zmod_pow, hiso, AddChar.map_zero_eq_one, sub_self, mul_zero]
    exact hhat hzero
  exact ⟨hf_ne, hsupp, hncard, hsubmat, hdet, hdisj⟩

/-! #### Case 1: $p = 2$, $d \ge 2$ -/

/-- The weight-$2$ vector $(1, 1, 0, \dots, 0) \in \mathbb{Z}_2^d$. -/
def zpdTwoPoint (d : ℕ) : Fin d → ZMod 2 := fun i ↦ if i.val < 2 then 1 else 0

/-- Definitional expansion of `zpdTwoPoint`. -/
theorem zpdTwoPoint_def (d : ℕ) :
    zpdTwoPoint d = fun i : Fin d ↦ if i.val < 2 then (1 : ZMod 2) else 0 := by rfl

/-- Coordinate evaluation of `zpdTwoPoint`. -/
@[simp, grind =]
theorem zpdTwoPoint_apply (d : ℕ) (i : Fin d) :
    zpdTwoPoint d i = if i.val < 2 then 1 else 0 := by rfl

/-- The two-element support $\{0, (1, 1, 0, \dots, 0)\} \subseteq \mathbb{Z}_2^d$. -/
def zpdTwoSupport (d : ℕ) : Finset (Fin d → ZMod 2) := {0, zpdTwoPoint d}

/-- Definitional expansion of `zpdTwoSupport`. -/
theorem zpdTwoSupport_def (d : ℕ) : zpdTwoSupport d = {0, zpdTwoPoint d} := by rfl

/-- Explicit two-point vector $\delta_0 - \delta_{(1, 1, 0, \dots, 0)}$ on $\mathbb{Z}_2^d$. -/
noncomputable def zpdTwoVec (d : ℕ) : (Fin d → ZMod 2) → ℂ :=
  Pi.single 0 1 - Pi.single (zpdTwoPoint d) 1

/-- Definitional expansion of `zpdTwoVec`. -/
theorem zpdTwoVec_def (d : ℕ) :
    zpdTwoVec d = Pi.single 0 1 - Pi.single (zpdTwoPoint d) 1 := by rfl

private lemma zpdTwoPoint_ne_zero {d : ℕ} (hd : 2 ≤ d) : zpdTwoPoint d ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, by omega⟩
  simp at hval

private lemma zpdTwoPoint_sum_sq_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∑ k : Fin d, zpdTwoPoint d k * zpdTwoPoint d k = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  have hsub :
      (∑ k : Fin d, zpdTwoPoint d k * zpdTwoPoint d k) =
        ∑ k ∈ ({i₀, i₁} : Finset (Fin d)), zpdTwoPoint d k * zpdTwoPoint d k := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    have hk_ge : ¬ k.val < 2 := by
      intro hlt
      apply hk
      rcases (show k.val = 0 ∨ k.val = 1 by omega) with h0 | h1
      · simp [i₀, Fin.ext_iff, h0]
      · simp [i₁, Fin.ext_iff, h1]
    simp [zpdTwoPoint_apply, hk_ge]
  rw [hsub, Finset.sum_pair hi01]
  simp only [zpdTwoPoint_apply, i₀, i₁, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte, mul_one]
  decide

/-- For $d \ge 2$, `zpdTwoVec d` is non-zero. -/
theorem zpdTwoVec_ne_zero {d : ℕ} (hd : 2 ≤ d) : zpdTwoVec d ≠ 0 :=
  (twoPoint_vec_properties (zpdTwoPoint_ne_zero hd) (zpdTwoPoint_sum_sq_eq_zero hd)).1

/-- For $d \ge 2$, the support of `zpdTwoVec d` has cardinality `2`. -/
theorem ncard_support_zpdTwoVec {d : ℕ} (hd : 2 ≤ d) :
    (Function.support (zpdTwoVec d)).ncard = 2 :=
  (twoPoint_vec_properties (zpdTwoPoint_ne_zero hd) (zpdTwoPoint_sum_sq_eq_zero hd)).2.2.1

/-- For $d \ge 2$, the $2 \times 2$ principal submatrix of `abelianFourierMatrix` on
`zpdTwoSupport d` equals $(2^d)^{-1/2}$ times the all-ones matrix. -/
theorem abelianFourierSubmatrix_zpdTwoSupport {d : ℕ} (hd : 2 ≤ d) :
    abelianFourierSubmatrix (zpdTwoSupport d) (zpdTwoSupport d) =
      ((Real.sqrt ((2 ^ d : ℕ) : ℝ) : ℂ)⁻¹) • Matrix.of 1 :=
  (twoPoint_vec_properties (zpdTwoPoint_ne_zero hd) (zpdTwoPoint_sum_sq_eq_zero hd)).2.2.2.1

/-- For $d \ge 2$, the $2 \times 2$ principal minor on `zpdTwoSupport d` vanishes. -/
theorem det_abelianFourierSubmatrix_zpdTwoSupport {d : ℕ} (hd : 2 ≤ d) :
    (abelianFourierSubmatrix (zpdTwoSupport d) (zpdTwoSupport d)).det = 0 :=
  (twoPoint_vec_properties (zpdTwoPoint_ne_zero hd) (zpdTwoPoint_sum_sq_eq_zero hd)).2.2.2.2.1

/-- For $d \ge 2$, `zpdTwoVec d` has self-disjoint Fourier support on $\mathbb{Z}_2^d$. -/
theorem hasAbelianSelfDisjointSupport_zpdTwoVec {d : ℕ} (hd : 2 ≤ d) :
    HasAbelianSelfDisjointSupport (zpdTwoVec d) :=
  (twoPoint_vec_properties (zpdTwoPoint_ne_zero hd) (zpdTwoPoint_sum_sq_eq_zero hd)).2.2.2.2.2

/-! #### Case 2: $p = 4k + 1$, $d \ge 2$ via Wilson's Theorem -/

/-- For a prime $p = 4k + 1$, Wilson's theorem gives $1 + ((2k)!)^2 \equiv 0 \pmod p$. -/
theorem one_add_sq_factorial_eq_zero {p k : ℕ} [Fact p.Prime] (hp : p = 4 * k + 1) :
    1 + ((2 * k).factorial : ZMod p) ^ 2 = 0 := by
  have hodd : Odd p := ⟨2 * k, by omega⟩
  have hhalf : (p - 1) / 2 = 2 * k := by omega
  have heven : Even (2 * k) := even_two_mul k
  have hw := ZMod.wilsons_lemma p
  rw [ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq hodd, hhalf, heven.neg_one_pow,
    one_mul] at hw
  rw [hw, add_neg_cancel]

/-- The vector $(1, (2k)!, 0, \dots, 0) \in \mathbb{Z}_p^d$ for primes $p = 4k + 1$. -/
def zpdModFourOnePoint (p k d : ℕ) : Fin d → ZMod p :=
  fun i ↦ if i.val = 0 then 1 else if i.val = 1 then ((2 * k).factorial : ZMod p) else 0

/-- Definitional expansion of `zpdModFourOnePoint`. -/
theorem zpdModFourOnePoint_def (p k d : ℕ) :
    zpdModFourOnePoint p k d = fun i : Fin d ↦
      if i.val = 0 then 1 else if i.val = 1 then ((2 * k).factorial : ZMod p) else 0 := by rfl

/-- The two-element support $\{0, (1, (2k)!, 0, \dots, 0)\} \subseteq \mathbb{Z}_p^d$. -/
def zpdModFourOneSupport (p k d : ℕ) : Finset (Fin d → ZMod p) :=
  {0, zpdModFourOnePoint p k d}

/-- Definitional expansion of `zpdModFourOneSupport`. -/
theorem zpdModFourOneSupport_def (p k d : ℕ) :
    zpdModFourOneSupport p k d = {0, zpdModFourOnePoint p k d} := by rfl

/-- Explicit two-point vector $\delta_0 - \delta_{(1, (2k)!, 0, \dots, 0)}$ on $\mathbb{Z}_p^d$. -/
noncomputable def zpdModFourOneVec (p k d : ℕ) : (Fin d → ZMod p) → ℂ :=
  Pi.single 0 1 - Pi.single (zpdModFourOnePoint p k d) 1

/-- Definitional expansion of `zpdModFourOneVec`. -/
theorem zpdModFourOneVec_def (p k d : ℕ) :
    zpdModFourOneVec p k d = Pi.single 0 1 - Pi.single (zpdModFourOnePoint p k d) 1 := by rfl

private lemma zpdModFourOnePoint_ne_zero {p k d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    zpdModFourOnePoint p k d ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, by omega⟩
  simp [zpdModFourOnePoint_def] at hval

private lemma zpdModFourOnePoint_sum_sq_eq_zero {p k d : ℕ} [Fact p.Prime] (hp : p = 4 * k + 1)
    (hd : 2 ≤ d) :
    ∑ i : Fin d, zpdModFourOnePoint p k d i * zpdModFourOnePoint p k d i = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hsub :
      (∑ i : Fin d, zpdModFourOnePoint p k d i * zpdModFourOnePoint p k d i) =
        ∑ i ∈ ({i₀, i₁} : Finset (Fin d)),
          zpdModFourOnePoint p k d i * zpdModFourOnePoint p k d i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hne0 : i.val ≠ 0 := fun h0 ↦ hi (by simp [i₀, Fin.ext_iff, h0])
    have hne1 : i.val ≠ 1 := fun h1 ↦ hi (by simp [i₁, Fin.ext_iff, h1])
    simp [zpdModFourOnePoint_def, hne0, hne1]
  rw [hsub, Finset.sum_pair hi01]
  simp only [zpdModFourOnePoint_def, i₀, i₁, ↓reduceIte, Nat.one_ne_zero, ← sq, one_pow]
  exact one_add_sq_factorial_eq_zero hp

/-- For prime $p$ and $d \ge 2$, `zpdModFourOneVec p k d` is non-zero. -/
theorem zpdModFourOneVec_ne_zero {p k d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    zpdModFourOneVec p k d ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  simp [zpdModFourOneVec_def, Pi.single_eq_of_ne (zpdModFourOnePoint_ne_zero hd).symm] at hval

/-- For prime $p = 4k + 1$ and $d \ge 2$, the support of `zpdModFourOneVec p k d` has size `2`. -/
theorem ncard_support_zpdModFourOneVec {p k d : ℕ} [Fact p.Prime] (hp : p = 4 * k + 1)
    (hd : 2 ≤ d) :
    (Function.support (zpdModFourOneVec p k d)).ncard = 2 :=
  (twoPoint_vec_properties (zpdModFourOnePoint_ne_zero hd)
    (zpdModFourOnePoint_sum_sq_eq_zero hp hd)).2.2.1

/-- For prime $p = 4k + 1$ and $d \ge 2$, the $2 \times 2$ principal submatrix on
`zpdModFourOneSupport p k d` equals $(p^d)^{-1/2}$ times the all-ones matrix. -/
theorem abelianFourierSubmatrix_zpdModFourOneSupport {p k d : ℕ} [Fact p.Prime]
    (hp : p = 4 * k + 1) (hd : 2 ≤ d) :
    abelianFourierSubmatrix (zpdModFourOneSupport p k d) (zpdModFourOneSupport p k d) =
      ((Real.sqrt ((p ^ d : ℕ) : ℝ) : ℂ)⁻¹) • Matrix.of 1 :=
  (twoPoint_vec_properties (zpdModFourOnePoint_ne_zero hd)
    (zpdModFourOnePoint_sum_sq_eq_zero hp hd)).2.2.2.1

/-- For prime $p = 4k + 1$ and $d \ge 2$, `zpdModFourOneVec p k d` has self-disjoint Fourier
support on $\mathbb{Z}_p^d$. -/
theorem hasAbelianSelfDisjointSupport_zpdModFourOneVec {p k d : ℕ} [Fact p.Prime]
    (hp : p = 4 * k + 1) (hd : 2 ≤ d) :
    HasAbelianSelfDisjointSupport (zpdModFourOneVec p k d) :=
  (twoPoint_vec_properties (zpdModFourOnePoint_ne_zero hd)
    (zpdModFourOnePoint_sum_sq_eq_zero hp hd)).2.2.2.2.2

/-! #### Case 3: $p = 4k + 3$ (and General Primes $p$), $d \ge 3$ via Quadratic Residues -/

private lemma two_ne_zero_zmod_of_prime_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

/-- The `Finset` $Q = \{r^2 : r \in \mathbb{Z}_p\}$ of squares (including $0$) in `ZMod p`. -/
def zpdQuadraticResidues (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image fun r : ZMod p ↦ r ^ 2

/-- Definitional expansion of `zpdQuadraticResidues`. -/
theorem zpdQuadraticResidues_def (p : ℕ) [NeZero p] :
    zpdQuadraticResidues p = Finset.univ.image fun r : ZMod p ↦ r ^ 2 := by rfl

/-- For every odd prime $p$, `zpdQuadraticResidues p` has cardinality $(p + 1) / 2$. -/
theorem zpdQuadraticResidues_card {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (zpdQuadraticResidues p).card = (p + 1) / 2 := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let Qpos : Finset (ZMod p) := (zpdQuadraticResidues p).erase 0
  have h0_mem : (0 : ZMod p) ∈ zpdQuadraticResidues p :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
  have hQ_card : Qpos.card + 1 = (zpdQuadraticResidues p).card :=
    Finset.card_erase_add_one h0_mem
  have hU_card : U.card = p - 1 := by
    have h : U.card + 1 = (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_erase_add_one (Finset.mem_univ (0 : ZMod p))
    rw [Finset.card_univ, ZMod.card] at h
    omega
  have hmaps : ∀ x ∈ U, x ^ 2 ∈ Qpos := fun x hx ↦ by
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    exact Finset.mem_erase.mpr
      ⟨pow_ne_zero 2 hx0, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have hfib : ∀ y ∈ Qpos, (U.filter fun x ↦ x ^ 2 = y).card = 2 := fun y hy ↦ by
    have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
    obtain ⟨r, _, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
    subst hy_eq
    have hr0 : r ≠ 0 := fun hr ↦ hy0 (by simp [hr])
    have hfilter_eq : (U.filter fun x ↦ x ^ 2 = r ^ 2) = {r, -r} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases h with hx_eq | hx_eq
      · rw [hx_eq]
        exact Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ r⟩
      · rw [hx_eq]
        exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hr0, Finset.mem_univ (-r)⟩
    have hr_ne_neg : r ≠ -r := by
      intro heq
      have h2r : (2 : ZMod p) * r = 0 := by
        calc (2 : ZMod p) * r = r + r := two_mul r
          _ = r + (-r) := by congr 1
          _ = 0 := add_neg_cancel r
      exact hr0 ((mul_eq_zero.mp h2r).resolve_left (two_ne_zero_zmod_of_prime_ne_two hp2))
    rw [hfilter_eq, Finset.card_pair hr_ne_neg]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hU_card] at hsum
  omega

/-- For every prime $p$, the quadratic equation $1 + a^2 + b^2 = 0$ admits a solution
$(a, b) \in \mathbb{Z}_p^2$ via the pigeonhole intersection of $Q$ and $-1 - Q$. -/
theorem exists_one_add_sq_add_sq_eq_zero (p : ℕ) [Fact p.Prime] :
    ∃ a b : ZMod p, 1 + a ^ 2 + b ^ 2 = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, 0, by norm_num; rfl⟩
  · let Q : Finset (ZMod p) := zpdQuadraticResidues p
    let Q' : Finset (ZMod p) := Q.image fun q ↦ -1 - q
    have hQ : Q.card = (p + 1) / 2 := zpdQuadraticResidues_card hp2
    have hQ' : Q'.card = (p + 1) / 2 := by
      rw [Finset.card_image_of_injective Q fun q₁ q₂ h ↦ by linear_combination -h, hQ]
    have hunion_le : (Q ∪ Q').card ≤ p := by
      calc (Q ∪ Q').card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    have hinter_pos : 0 < (Q ∩ Q').card := by
      have hcard := Finset.card_union_add_card_inter Q Q'
      have hodd : p % 2 = 1 :=
        Nat.odd_iff.mp ((Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2)
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hyQ, hyQ'⟩ := Finset.mem_inter.mp hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hyQ
    obtain ⟨q, hqQ, hqy⟩ := Finset.mem_image.mp hyQ'
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hqQ
    refine ⟨a, b, ?_⟩
    rw [ha, ← hqy, ← hb]
    ring

/-- The vector $(1, a, b, 0, \dots, 0) \in \mathbb{Z}_p^d$ with $1 + a^2 + b^2 = 0$. -/
noncomputable def zpdThreeDimPoint (p d : ℕ) [Fact p.Prime] : Fin d → ZMod p :=
  let a : ZMod p := (exists_one_add_sq_add_sq_eq_zero p).choose
  let b : ZMod p := (exists_one_add_sq_add_sq_eq_zero p).choose_spec.choose
  fun i ↦ if i.val = 0 then 1 else if i.val = 1 then a else if i.val = 2 then b else 0

/-- Definitional expansion of `zpdThreeDimPoint`. -/
theorem zpdThreeDimPoint_def (p d : ℕ) [Fact p.Prime] :
    zpdThreeDimPoint p d = fun i : Fin d ↦
      if i.val = 0 then 1
      else if i.val = 1 then (exists_one_add_sq_add_sq_eq_zero p).choose
      else if i.val = 2 then (exists_one_add_sq_add_sq_eq_zero p).choose_spec.choose
      else 0 := by rfl

/-- The two-element support $\{0, (1, a, b, 0, \dots, 0)\} \subseteq \mathbb{Z}_p^d$. -/
noncomputable def zpdThreeDimSupport (p d : ℕ) [Fact p.Prime] : Finset (Fin d → ZMod p) :=
  {0, zpdThreeDimPoint p d}

/-- Definitional expansion of `zpdThreeDimSupport`. -/
theorem zpdThreeDimSupport_def (p d : ℕ) [Fact p.Prime] :
    zpdThreeDimSupport p d = {0, zpdThreeDimPoint p d} := by rfl

/-- Explicit two-point vector $\delta_0 - \delta_{(1, a, b, 0, \dots, 0)}$ on $\mathbb{Z}_p^d$ for
$d \ge 3$. -/
noncomputable def zpdThreeDimVec (p d : ℕ) [Fact p.Prime] : (Fin d → ZMod p) → ℂ :=
  Pi.single 0 1 - Pi.single (zpdThreeDimPoint p d) 1

/-- Definitional expansion of `zpdThreeDimVec`. -/
theorem zpdThreeDimVec_def (p d : ℕ) [Fact p.Prime] :
    zpdThreeDimVec p d = Pi.single 0 1 - Pi.single (zpdThreeDimPoint p d) 1 := by rfl

private lemma zpdThreeDimPoint_ne_zero {p d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d) :
    zpdThreeDimPoint p d ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, by omega⟩
  simp [zpdThreeDimPoint_def] at hval

private lemma zpdThreeDimPoint_sum_sq_eq_zero {p d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d) :
    ∑ i : Fin d, zpdThreeDimPoint p d i * zpdThreeDimPoint p d i = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have h012 : i₀ ∉ ({i₁, i₂} : Finset (Fin d)) := by
    simp [i₀, i₁, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i₁, i₂] at hv
  have hsub :
      (∑ i : Fin d, zpdThreeDimPoint p d i * zpdThreeDimPoint p d i) =
        ∑ i ∈ ({i₀, i₁, i₂} : Finset (Fin d)),
          zpdThreeDimPoint p d i * zpdThreeDimPoint p d i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hne0 : i.val ≠ 0 := fun h0 ↦ hi (by simp [i₀, Fin.ext_iff, h0])
    have hne1 : i.val ≠ 1 := fun h1 ↦ hi (by simp [i₁, Fin.ext_iff, h1])
    have hne2 : i.val ≠ 2 := fun h2 ↦ hi (by simp [i₂, Fin.ext_iff, h2])
    simp [zpdThreeDimPoint_def, hne0, hne1, hne2]
  rw [hsub, Finset.sum_insert h012, Finset.sum_pair h12]
  simp only [zpdThreeDimPoint_def, i₀, i₁, i₂, ↓reduceIte, Nat.one_ne_zero,
    (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ← sq, one_pow, ← add_assoc]
  exact (exists_one_add_sq_add_sq_eq_zero p).choose_spec.choose_spec

/-- For prime $p$ and $d \ge 3$, `zpdThreeDimVec p d` is non-zero. -/
theorem zpdThreeDimVec_ne_zero {p d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d) :
    zpdThreeDimVec p d ≠ 0 :=
  (twoPoint_vec_properties (zpdThreeDimPoint_ne_zero hd3)
    (zpdThreeDimPoint_sum_sq_eq_zero hd3)).1

/-- For prime $p$ and $d \ge 3$, the support of `zpdThreeDimVec p d` has cardinality `2`. -/
theorem ncard_support_zpdThreeDimVec {p d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d) :
    (Function.support (zpdThreeDimVec p d)).ncard = 2 :=
  (twoPoint_vec_properties (zpdThreeDimPoint_ne_zero hd3)
    (zpdThreeDimPoint_sum_sq_eq_zero hd3)).2.2.1

/-- For prime $p$ and $d \ge 3$, the $2 \times 2$ principal submatrix on `zpdThreeDimSupport p d`
equals $(p^d)^{-1/2}$ times the all-ones matrix. -/
theorem abelianFourierSubmatrix_zpdThreeDimSupport {p d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d) :
    abelianFourierSubmatrix (zpdThreeDimSupport p d) (zpdThreeDimSupport p d) =
      ((Real.sqrt ((p ^ d : ℕ) : ℝ) : ℂ)⁻¹) • Matrix.of 1 :=
  (twoPoint_vec_properties (zpdThreeDimPoint_ne_zero hd3)
    (zpdThreeDimPoint_sum_sq_eq_zero hd3)).2.2.2.1

/-- For prime $p$ and $d \ge 3$, `zpdThreeDimVec p d` has self-disjoint Fourier support on
$\mathbb{Z}_p^d$. -/
theorem hasAbelianSelfDisjointSupport_zpdThreeDimVec {p d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d) :
    HasAbelianSelfDisjointSupport (zpdThreeDimVec p d) :=
  (twoPoint_vec_properties (zpdThreeDimPoint_ne_zero hd3)
    (zpdThreeDimPoint_sum_sq_eq_zero hd3)).2.2.2.2.2

/-! #### Case 4: Odd Prime $p \ge 3$, $d = 2$ via Planar Cyclic Subgroup Differences -/

/-- Difference of cyclic subgroup indicators
$x = \mathbf{1}_{\langle(1, 0)\rangle} - \mathbf{1}_{\langle(1, 1)\rangle}$ on $\mathbb{Z}_p^2$. -/
noncomputable def zpdPlanarSubgroupDiff (p : ℕ) : (Fin 2 → ZMod p) → ℂ :=
  setIndicator {v | ∃ t : ZMod p, v = ![t, 0]} - setIndicator {v | ∃ t : ZMod p, v = ![t, t]}

/-- Definitional expansion of `zpdPlanarSubgroupDiff`. -/
theorem zpdPlanarSubgroupDiff_def (p : ℕ) :
    zpdPlanarSubgroupDiff p =
      setIndicator {v | ∃ t : ZMod p, v = ![t, 0]} -
        setIndicator {v | ∃ t : ZMod p, v = ![t, t]} := by rfl

private lemma mem_planar_line_10_iff {p : ℕ} (v : Fin 2 → ZMod p) :
    v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![t, 0]} ↔ v 1 = 0 := by
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, hv⟩ ↦ by rw [hv]; rfl, fun hv1 ↦ ⟨v 0, ?_⟩⟩
  ext i
  fin_cases i
  · rfl
  · exact hv1

private lemma mem_planar_line_11_iff {p : ℕ} (v : Fin 2 → ZMod p) :
    v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![t, t]} ↔ v 0 = v 1 := by
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, hv⟩ ↦ by rw [hv]; rfl, fun hv ↦ ⟨v 0, ?_⟩⟩
  ext i
  fin_cases i
  · rfl
  · exact hv.symm

private lemma mem_planar_line_01_iff {p : ℕ} (v : Fin 2 → ZMod p) :
    v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![0, t]} ↔ v 0 = 0 := by
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, hv⟩ ↦ by rw [hv]; rfl, fun hv0 ↦ ⟨v 1, ?_⟩⟩
  ext i
  fin_cases i
  · exact hv0
  · rfl

private lemma mem_planar_line_1neg1_iff {p : ℕ} (v : Fin 2 → ZMod p) :
    v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![t, -t]} ↔ v 1 = -v 0 := by
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨t, hv⟩ ↦ by rw [hv]; rfl, fun hv ↦ ⟨v 0, ?_⟩⟩
  ext i
  fin_cases i
  · rfl
  · exact hv

private lemma fin_two_eq_zero_iff {p : ℕ} (v : Fin 2 → ZMod p) :
    v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Spatial support of `zpdPlanarSubgroupDiff p`:
$\mathrm{supp}(x) = (\langle(1, 0)\rangle \cup \langle(1, 1)\rangle) \setminus \{0\}$. -/
theorem support_zpdPlanarSubgroupDiff {p : ℕ} [Fact p.Prime] :
    Function.support (zpdPlanarSubgroupDiff p) =
      ({v | ∃ t : ZMod p, v = ![t, 0]} ∪ {v | ∃ t : ZMod p, v = ![t, t]}) \ {0} := by
  ext v
  rw [Function.mem_support, zpdPlanarSubgroupDiff_def, Pi.sub_apply, Set.mem_sdiff, Set.mem_union,
    Set.mem_singleton_iff]
  by_cases h10 : v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![t, 0]} <;>
    by_cases h11 : v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![t, t]}
  · have hv0 : v = 0 := by
      have hv1 : v 1 = 0 := (mem_planar_line_10_iff v).mp h10
      have hv01 : v 0 = v 1 := (mem_planar_line_11_iff v).mp h11
      exact (fin_two_eq_zero_iff v).mpr ⟨hv01.trans hv1, hv1⟩
    rw [setIndicator_of_mem h10, setIndicator_of_mem h11]
    simp [hv0]
  · have hv0 : v ≠ 0 := fun hv ↦ h11 ((mem_planar_line_11_iff v).mpr (by simp [hv]))
    rw [setIndicator_of_mem h10, setIndicator_of_notMem h11]
    simp [h10, hv0]
  · have hv0 : v ≠ 0 := fun hv ↦ h10 ((mem_planar_line_10_iff v).mpr (by simp [hv]))
    rw [setIndicator_of_notMem h10, setIndicator_of_mem h11]
    simp [h11, hv0]
  · rw [setIndicator_of_notMem h10, setIndicator_of_notMem h11]
    simp [h10, h11]

/-- For prime $p$, `zpdPlanarSubgroupDiff p` is non-zero. -/
theorem zpdPlanarSubgroupDiff_ne_zero {p : ℕ} [Fact p.Prime] :
    zpdPlanarSubgroupDiff p ≠ 0 := by
  rw [← Function.support_nonempty_iff, support_zpdPlanarSubgroupDiff]
  refine ⟨![1, 0], Or.inl ⟨1, rfl⟩, ?_⟩
  intro h0
  have hval := congrFun h0 0
  simp at hval

/-- For prime $p$, the support of `zpdPlanarSubgroupDiff p` has cardinality $2p - 2$. -/
theorem ncard_support_zpdPlanarSubgroupDiff {p : ℕ} [Fact p.Prime] :
    (Function.support (zpdPlanarSubgroupDiff p)).ncard = 2 * p - 2 := by
  let L10 : Set (Fin 2 → ZMod p) := {v | ∃ t : ZMod p, v = ![t, 0]}
  let L11 : Set (Fin 2 → ZMod p) := {v | ∃ t : ZMod p, v = ![t, t]}
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsplit : (L10 ∪ L11) \ {0} = (L10 \ {0}) ∪ (L11 \ {0}) := by
    ext v
    simp [or_and_right]
  have hdisj : Disjoint (L10 \ {0}) (L11 \ {0}) := by
    rw [Set.disjoint_left]
    intro v hv10 hv11
    have hv1 : v 1 = 0 := (mem_planar_line_10_iff v).mp hv10.1
    have hv01 : v 0 = v 1 := (mem_planar_line_11_iff v).mp hv11.1
    exact hv10.2 ((fin_two_eq_zero_iff v).mpr ⟨hv01.trans hv1, hv1⟩)
  have hL10_img : L10 = (fun t : ZMod p ↦ (![t, 0] : Fin 2 → ZMod p)) '' Set.univ := by
    ext v
    simp [L10, eq_comm]
  have hL11_img : L11 = (fun t : ZMod p ↦ (![t, t] : Fin 2 → ZMod p)) '' Set.univ := by
    ext v
    simp [L11, eq_comm]
  have hL10_card : L10.ncard = p := by
    rw [hL10_img, Set.ncard_image_of_injective _ fun t₁ t₂ h ↦ congrFun h 0, Set.ncard_univ,
      Nat.card_eq_fintype_card, ZMod.card]
  have hL11_card : L11.ncard = p := by
    rw [hL11_img, Set.ncard_image_of_injective _ fun t₁ t₂ h ↦ congrFun h 0, Set.ncard_univ,
      Nat.card_eq_fintype_card, ZMod.card]
  have h0_10 : (0 : Fin 2 → ZMod p) ∈ L10 := (mem_planar_line_10_iff 0).mpr rfl
  have h0_11 : (0 : Fin 2 → ZMod p) ∈ L11 := (mem_planar_line_11_iff 0).mpr rfl
  rw [support_zpdPlanarSubgroupDiff]
  change ((L10 ∪ L11) \ {0}).ncard = 2 * p - 2
  rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0_10),
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0_11), Set.ncard_singleton, hL10_card, hL11_card]
  omega

private lemma sqrt_prime_sq_inv {p : ℕ} :
    (Real.sqrt ((∏ _ : Fin 2, p : ℕ) : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
  have hprod : (∏ _ : Fin 2, p) = p * p := by simp [sq]
  rw [hprod, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg p), Complex.ofReal_natCast]

private lemma sum_stdAddChar_zmod {n : ℕ} [NeZero n] (a : ZMod n) :
    (∑ t : ZMod n, ZMod.stdAddChar (a * t)) = if a = 0 then (n : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n ha)

/-- Exact abelian Fourier transform of `zpdPlanarSubgroupDiff p`:
$\widehat{\mathbf{1}_{\langle(1, 0)\rangle} - \mathbf{1}_{\langle(1, 1)\rangle}} =
\mathbf{1}_{\langle(0, 1)\rangle} - \mathbf{1}_{\langle(1, -1)\rangle}$. -/
theorem abelianFourierTransform_zpdPlanarSubgroupDiff {p : ℕ} [Fact p.Prime] :
    abelianFourierTransform (zpdPlanarSubgroupDiff p) =
      setIndicator {v | ∃ t : ZMod p, v = ![0, t]} -
        setIndicator {v | ∃ t : ZMod p, v = ![t, -t]} := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h10 :
      abelianFourierTransform (setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, 0]}) =
        setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![0, t]} := by
    ext w
    let img10 : Finset (Fin 2 → ZMod p) := Finset.univ.image fun t : ZMod p ↦ ![t, 0]
    have hsum :
        (∑ s : Fin 2 → ZMod p,
            setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, 0]} s *
              ∏ k : Fin 2, ZMod.stdAddChar (s k * w k)) =
          ∑ t : ZMod p, ZMod.stdAddChar (w 0 * t) := by
      have hsub :
          (∑ s : Fin 2 → ZMod p,
              setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, 0]} s *
                ∏ k : Fin 2, ZMod.stdAddChar (s k * w k)) =
            ∑ s ∈ img10,
              setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, 0]} s *
                ∏ k : Fin 2, ZMod.stdAddChar (s k * w k) := by
        refine (Finset.sum_subset (Finset.subset_univ img10) fun s _ hs ↦ ?_).symm
        have hnot : s ∉ {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, 0]} := fun ⟨t, ht⟩ ↦
          hs (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩)
        rw [setIndicator_of_notMem hnot, zero_mul]
      rw [hsub, Finset.sum_image fun t₁ _ t₂ _ h ↦ congrFun h 0]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hmem : (![t, 0] : Fin 2 → ZMod p) ∈ {v | ∃ t' : ZMod p, v = ![t', 0]} := ⟨t, rfl⟩
      rw [setIndicator_of_mem hmem, one_mul, Fin.prod_univ_two]
      simp [mul_comm]
    rw [abelianFourierTransform_apply, sqrt_prime_sq_inv, hsum, sum_stdAddChar_zmod]
    by_cases hw0 : w 0 = 0
    · simp only [hw0, ↓reduceIte, inv_mul_cancel₀ hp_ne]
      rw [setIndicator_of_mem ((mem_planar_line_01_iff w).mpr hw0)]
    · simp only [hw0, ↓reduceIte, mul_zero]
      rw [setIndicator_of_notMem (mt (mem_planar_line_01_iff w).mp hw0)]
  have h11 :
      abelianFourierTransform (setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, t]}) =
        setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, -t]} := by
    ext w
    let img11 : Finset (Fin 2 → ZMod p) := Finset.univ.image fun t : ZMod p ↦ ![t, t]
    have hsum :
        (∑ s : Fin 2 → ZMod p,
            setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, t]} s *
              ∏ k : Fin 2, ZMod.stdAddChar (s k * w k)) =
          ∑ t : ZMod p, ZMod.stdAddChar ((w 0 + w 1) * t) := by
      have hsub :
          (∑ s : Fin 2 → ZMod p,
              setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, t]} s *
                ∏ k : Fin 2, ZMod.stdAddChar (s k * w k)) =
            ∑ s ∈ img11,
              setIndicator {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, t]} s *
                ∏ k : Fin 2, ZMod.stdAddChar (s k * w k) := by
        refine (Finset.sum_subset (Finset.subset_univ img11) fun s _ hs ↦ ?_).symm
        have hnot : s ∉ {v : Fin 2 → ZMod p | ∃ t : ZMod p, v = ![t, t]} := fun ⟨t, ht⟩ ↦
          hs (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩)
        rw [setIndicator_of_notMem hnot, zero_mul]
      rw [hsub, Finset.sum_image fun t₁ _ t₂ _ h ↦ congrFun h 0]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hmem : (![t, t] : Fin 2 → ZMod p) ∈ {v | ∃ t' : ZMod p, v = ![t', t']} := ⟨t, rfl⟩
      rw [setIndicator_of_mem hmem, one_mul, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [abelianFourierTransform_apply, sqrt_prime_sq_inv, hsum, sum_stdAddChar_zmod]
    have hw_iff : w 0 + w 1 = 0 ↔ w 1 = -w 0 := by
      rw [add_comm, add_eq_zero_iff_eq_neg]
    by_cases hw01 : w 0 + w 1 = 0
    · simp only [hw01, ↓reduceIte, inv_mul_cancel₀ hp_ne]
      rw [setIndicator_of_mem ((mem_planar_line_1neg1_iff w).mpr (hw_iff.mp hw01))]
    · simp only [hw01, ↓reduceIte, mul_zero]
      have hnotMem : w ∉ {v | ∃ t : ZMod p, v = ![t, -t]} :=
        mt (fun h ↦ hw_iff.mpr ((mem_planar_line_1neg1_iff w).mp h)) hw01
      rw [setIndicator_of_notMem hnotMem]
  rw [zpdPlanarSubgroupDiff_def, abelianFourierTransform_sub, h10, h11]

/-- Frequency support of `zpdPlanarSubgroupDiff p`:
$\mathrm{supp}(\hat x) = (\langle(0, 1)\rangle \cup \langle(1, -1)\rangle) \setminus \{0\}$. -/
theorem support_abelianFourierTransform_zpdPlanarSubgroupDiff {p : ℕ} [Fact p.Prime] :
    Function.support (abelianFourierTransform (zpdPlanarSubgroupDiff p)) =
      ({v | ∃ t : ZMod p, v = ![0, t]} ∪ {v | ∃ t : ZMod p, v = ![t, -t]}) \ {0} := by
  rw [abelianFourierTransform_zpdPlanarSubgroupDiff]
  ext v
  rw [Function.mem_support, Pi.sub_apply, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  by_cases h01 : v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![0, t]} <;>
    by_cases h1n : v ∈ {u : Fin 2 → ZMod p | ∃ t : ZMod p, u = ![t, -t]}
  · have hv0 : v = 0 := by
      have hv_0 : v 0 = 0 := (mem_planar_line_01_iff v).mp h01
      have hv_1 : v 1 = -v 0 := (mem_planar_line_1neg1_iff v).mp h1n
      exact (fin_two_eq_zero_iff v).mpr ⟨hv_0, by simp [hv_1, hv_0]⟩
    rw [setIndicator_of_mem h01, setIndicator_of_mem h1n]
    simp [hv0]
  · have hv0 : v ≠ 0 := fun hv ↦ h1n ((mem_planar_line_1neg1_iff v).mpr (by simp [hv]))
    rw [setIndicator_of_mem h01, setIndicator_of_notMem h1n]
    simp [h01, hv0]
  · have hv0 : v ≠ 0 := fun hv ↦ h01 ((mem_planar_line_01_iff v).mpr (by simp [hv]))
    rw [setIndicator_of_notMem h01, setIndicator_of_mem h1n]
    simp [h1n, hv0]
  · rw [setIndicator_of_notMem h01, setIndicator_of_notMem h1n]
    simp [h01, h1n]

/-- For every odd prime $p \neq 2$, `zpdPlanarSubgroupDiff p` has self-disjoint Fourier support on
$\mathbb{Z}_p^2$. -/
theorem hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    HasAbelianSelfDisjointSupport (zpdPlanarSubgroupDiff p) := by
  rw [hasAbelianSelfDisjointSupport_iff, support_zpdPlanarSubgroupDiff,
    support_abelianFourierTransform_zpdPlanarSubgroupDiff, Set.disjoint_left]
  intro v ⟨hv_time, hv_ne⟩ ⟨hv_freq, _⟩
  apply hv_ne
  rw [Set.mem_singleton_iff, fin_two_eq_zero_iff]
  rcases hv_time with h10 | h11 <;> rcases hv_freq with h01 | h1n
  · exact ⟨(mem_planar_line_01_iff v).mp h01, (mem_planar_line_10_iff v).mp h10⟩
  · have hv1 : v 1 = 0 := (mem_planar_line_10_iff v).mp h10
    have hv1n : v 1 = -v 0 := (mem_planar_line_1neg1_iff v).mp h1n
    exact ⟨neg_eq_zero.mp (hv1n.symm.trans hv1), hv1⟩
  · have hv0 : v 0 = 0 := (mem_planar_line_01_iff v).mp h01
    have hv01 : v 0 = v 1 := (mem_planar_line_11_iff v).mp h11
    exact ⟨hv0, hv01.symm.trans hv0⟩
  · have hv01 : v 0 = v 1 := (mem_planar_line_11_iff v).mp h11
    have hv1n : v 1 = -v 0 := (mem_planar_line_1neg1_iff v).mp h1n
    have h2v : (2 : ZMod p) * v 0 = 0 := by
      calc (2 : ZMod p) * v 0 = v 0 + v 0 := two_mul (v 0)
        _ = v 0 + (-v 0) := by rw [← hv1n, ← hv01]
        _ = 0 := add_neg_cancel (v 0)
    have hv0 : v 0 = 0 :=
      (mul_eq_zero.mp h2v).resolve_left (two_ne_zero_zmod_of_prime_ne_two hp2)
    exact ⟨hv0, hv01.symm.trans hv0⟩

/-- Sharpness at $p = 2$: `zpdPlanarSubgroupDiff 2` does not have self-disjoint Fourier support on
$\mathbb{Z}_2^2$, because $(1, 1)$ lies in both $\mathrm{supp}(x)$ and $\mathrm{supp}(\hat x)$. -/
theorem not_hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff_two :
    ¬ HasAbelianSelfDisjointSupport (zpdPlanarSubgroupDiff 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hasAbelianSelfDisjointSupport_iff, support_zpdPlanarSubgroupDiff,
    support_abelianFourierTransform_zpdPlanarSubgroupDiff, Set.disjoint_left]
  intro hdisj
  let v : Fin 2 → ZMod 2 := ![1, 1]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 0
    simp [v] at h0
  have hv_time : v ∈ ({u | ∃ t : ZMod 2, u = ![t, 0]} ∪ {u | ∃ t : ZMod 2, u = ![t, t]}) \ {0} :=
    ⟨Or.inr ⟨1, rfl⟩, hv_ne⟩
  have hv_freq :
      v ∈ ({u | ∃ t : ZMod 2, u = ![0, t]} ∪ {u | ∃ t : ZMod 2, u = ![t, -t]}) \ {0} := by
    refine ⟨Or.inr ⟨1, ?_⟩, hv_ne⟩
    ext i
    fin_cases i <;> rfl
  exact hdisj hv_time hv_freq

/-! #### Main Existence Theorem on $\mathbb{Z}_p^d$ and Finite Abelian Conjecture Bridges -/

/-- For every prime $p$ and every dimension $d \ge 2$, there exists a non-zero function
$x \colon (\mathrm{Fin}\,d \to \mathbb{Z}_p) \to \mathbb{C}$ whose support is disjoint from the
support of its abelian Fourier transform. -/
theorem exists_abelianSelfDisjointSupport_zmod_pow {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    ∃ x : (Fin d → ZMod p) → ℂ, x ≠ 0 ∧ HasAbelianSelfDisjointSupport x := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨zpdTwoVec d, zpdTwoVec_ne_zero hd, hasAbelianSelfDisjointSupport_zpdTwoVec hd⟩
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
    have hmod4 : p = 4 * (p / 4) + 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hp4 | _
    · exact ⟨zpdModFourOneVec p (p / 4) d, zpdModFourOneVec_ne_zero hd,
        hasAbelianSelfDisjointSupport_zpdModFourOneVec hp4 hd⟩
    · by_cases hd3 : 3 ≤ d
      · exact ⟨zpdThreeDimVec p d, zpdThreeDimVec_ne_zero hd3,
          hasAbelianSelfDisjointSupport_zpdThreeDimVec hd3⟩
      · have hd_eq : d = 2 := by omega
        subst hd_eq
        exact ⟨zpdPlanarSubgroupDiff p, zpdPlanarSubgroupDiff_ne_zero,
          hasAbelianSelfDisjointSupport_zpdPlanarSubgroupDiff hp2⟩

/-- Equivalence of `ZMod.AbelianDisjointFourierSupportConjectureFor n` with the normalized
`HasAbelianSelfDisjointSupport` formulation on $G = \prod_{k : \mathrm{Fin}\,d} \mathbb{Z}_{n_k}$.
-/
theorem abelianDisjointFourierSupportConjectureFor_iff_paper {d : ℕ} (n : Fin d → ℕ)
    [∀ k, NeZero (n k)] :
    ZMod.AbelianDisjointFourierSupportConjectureFor n ↔
      ((∃ x : (∀ k, ZMod (n k)) → ℂ, x ≠ 0 ∧ HasAbelianSelfDisjointSupport x) ↔
        ¬ Squarefree (∏ k : Fin d, n k)) := by
  rw [ZMod.abelianDisjointFourierSupportConjectureFor_iff]
  refine iff_congr (exists_congr fun x ↦ and_congr_right fun _ ↦ ?_) Iff.rfl
  exact hasAbelianSelfDisjointSupport_iff_prodCharSum.symm

/-- Global equivalence between `ZMod.AbelianDisjointFourierSupportConjecture` and the normalized
`HasAbelianSelfDisjointSupport` characterization across all finite products of positive-order cyclic
groups. -/
theorem abelianDisjointFourierSupportConjecture_iff_paper :
    ZMod.AbelianDisjointFourierSupportConjecture ↔
      ∀ (d : ℕ) (n : Fin d → ℕ) [∀ k, NeZero (n k)],
        ((∃ x : (∀ k, ZMod (n k)) → ℂ, x ≠ 0 ∧ HasAbelianSelfDisjointSupport x) ↔
          ¬ Squarefree (∏ k : Fin d, n k)) := by
  rw [ZMod.abelianDisjointFourierSupportConjecture_iff]
  exact forall_congr' fun d ↦ forall_congr' fun n ↦ forall_congr' fun _ ↦
    abelianDisjointFourierSupportConjectureFor_iff_paper n

/-- Unconditional validity of `ZMod.AbelianDisjointFourierSupportConjectureFor` on every elementary
abelian $p$-group $\mathbb{Z}_p^d$ with $p$ prime and $d \ge 2$ under standard Lean axioms. -/
theorem abelianDisjointFourierSupportConjectureFor_zmod_pow {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    ZMod.AbelianDisjointFourierSupportConjectureFor (fun _ : Fin d ↦ p) := by
  rw [abelianDisjointFourierSupportConjectureFor_iff_paper]
  have hp : p.Prime := Fact.out
  have hnsq : ¬ Squarefree (∏ _ : Fin d, p) := by
    rw [prod_const_zmod]
    intro hsq
    have hdvd : p * p ∣ p ^ d := by
      have hpow : p ^ 2 ∣ p ^ d := Nat.pow_dvd_pow p hd
      rwa [sq] at hpow
    exact hp.not_isUnit (hsq p hdvd)
  exact ⟨fun _ ↦ hnsq, fun _ ↦ exists_abelianSelfDisjointSupport_zmod_pow hd⟩

end Proposition3AndConjecture3

end Papers.arxiv_2608_06335
