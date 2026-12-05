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

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_15265.SpecialFunctions

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Papers.arxiv_2609_15265.CoreSumset
import Papers.arxiv_2609_15265.PolyConvexPartition
import Papers.arxiv_2609_15265.PolyInverseDeriv

/-!
# Polynomial and Quadratic Sumset Growth Beyond Exponent 3/2

This module formalizes the polynomial and quadratic super-`3/2` pure-sum growth theorems of
Michalis Kokkinos and Oliver Roche-Newton, *Growth beyond exponent 3/2 for convexity and iterated
sum sets* (`arXiv:2609.15265`, Sections 1–2), proved solely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero megatheorem axioms:

1. **Degree `m ≥ 3` polynomials (`poly_deg_ge_three_sumset_growth`)**: for every `m ≥ 3`, there
   exists `c > 0` depending only on `m` such that for every `f : Polynomial ℝ` of degree `m` and
   every finite `A : Finset ℝ`,
   $$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |13 f(A)|\}.$$
   The proof partitions `ℝ` into at most `m - 1` strictly convex or strictly concave intervals,
   extracts a large open order-connected subinterval containing a subset `A' ⊆ A` with
   `|A| ≤ 3(m - 1)|A'|`, and applies `roche_newton_pure_sum_bound_of_isOpen` with zero-count bound
   `3 m^3`.
2. **Quadratic inverse branches (`quad_inverse_branches_sumset_growth`)**: with an absolute
   constant `c > 0` independent of `a > 0`, `b`, `c₀`, every finite subset `A` of the open domain
   `(c₀ - b^2 / (4a), ∞)` satisfies
   $$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |13 f_\pm(A)|\}$$
   for both branches `quadInversePlus a b c₀` and `quadInverseMinus a b c₀`.
3. **Quadratic polynomials (`quad_poly_sumset_growth`, `sq_sumset_growth`)**: with an absolute
   constant `c > 0` independent of `a ≠ 0`, `b`, `c₀`, every finite `X : Finset ℝ` satisfies
   $$c \, |X|^{3/2 + 1/162} \le \max \{|16 g(X)|, |13 X|\}$$
   for `g(x) = a x^2 + b x + c₀`, and in particular for `x ↦ x^2`. The proof reduces to `a > 0` by
   negation invariance of sumset cardinality, splits `X` at the vertex `-b / (2a)` (discarding the
   vertex point itself if needed so `g` maps into the open branch domain), and applies
   `quad_inverse_branches_sumset_growth`.
4. **Main polynomial theorem (`poly_sumset_growth`)**: for every `m ≥ 2`, there exists `c > 0`
   depending only on `m` such that every `f : Polynomial ℝ` of degree `m` and finite `A : Finset ℝ`
   satisfy
   $$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |16 f(A)|\}.$$
5. **Intended-domain joint-satisfiability witnesses**: instantiates `poly_sumset_growth` at
   degree `2` (`X ^ 2`) and degree `3` (`X ^ 3 + X`).

## Main declarations

* `Papers.arxiv_2609_15265.poly_deg_ge_three_sumset_growth`: Theorem `\label{generalpoly}` for
  polynomials of degree `m ≥ 3`.
* `Papers.arxiv_2609_15265.poly_deg_ge_three_sumset_growth_of_coeff_ne_zero`: coefficient-form
  variant of `\label{generalpoly}` (`f.natDegree ≤ m`, `f.coeff m ≠ 0`).
* `Papers.arxiv_2609_15265.quad_inverse_branches_sumset_growth`: Lemma `\label{inversequad}` for
  both quadratic inverse branches `quadInversePlus` and `quadInverseMinus`.
* `Papers.arxiv_2609_15265.quad_poly_sumset_growth`: Corollary `\label{cor:quadpoly}` /
  `\label{quadraticpoly}` for arbitrary nondegenerate quadratics `a x^2 + b x + c₀`.
* `Papers.arxiv_2609_15265.sq_sumset_growth`: specialization of `\label{cor:quadpoly}` to
  `x ↦ x^2`.
* `Papers.arxiv_2609_15265.poly_sumset_growth`: main Theorem `\label{thm:mainpoly}` for all
  degrees `m ≥ 2`.
* `Papers.arxiv_2609_15265.poly_sumset_growth_deg_two_witness`,
  `Papers.arxiv_2609_15265.poly_sumset_growth_deg_three_witness`: concrete joint-satisfiability
  witnesses for degrees `2` and `3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`), Sections 1–2:

* Theorem `\label{thm:mainpoly}` (lines 118–123): `poly_sumset_growth`.
* Theorem `\label{generalpoly}` (lines 168–199): `poly_deg_ge_three_sumset_growth`,
  `poly_deg_ge_three_sumset_growth_of_coeff_ne_zero`.
* Lemma `\label{inversequad}` (lines 218–242): `quad_inverse_branches_sumset_growth`.
* Corollary `\label{cor:quadpoly}` / `\label{quadraticpoly}` (lines 244–256):
  `quad_poly_sumset_growth`, `sq_sumset_growth`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Finset Pointwise

namespace Papers.arxiv_2609_15265

/-! ### 1. Small-Set Fallback and Degree `m ≥ 3` Polynomials -/

private lemma rpow_growth_le_of_card_le {K : ℕ} (hK : 1 ≤ K) {c : ℝ}
    (hc : c ≤ 1 / (K : ℝ) ^ 2) {A : Finset ℝ} (hAK : #A ≤ K)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : A.Nonempty → 1 ≤ M) :
    c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤ M := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have hexp_ne : (3 : ℝ) / 2 + (1 : ℝ) / 162 ≠ 0 := by norm_num
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero]
    exact hM_nn
  · have hM1 : 1 ≤ M := hM hAne
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hAK_r : (#A : ℝ) ≤ (K : ℝ) := by exact_mod_cast hAK
    have hpow : (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤ (K : ℝ) ^ 2 := by
      calc (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
        _ ≤ (K : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hAK_r (by norm_num)
        _ ≤ (K : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
        _ = (K : ℝ) ^ 2 := by norm_num
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    calc c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
      _ ≤ (1 / (K : ℝ) ^ 2) * (K : ℝ) ^ 2 :=
          mul_le_mul hc hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hK_pos.ne')
      _ ≤ M := hM1

/-- **Polynomial super-`3/2` growth for degree `m ≥ 3`**: for every
`m ≥ 3`, there exists a constant `c > 0` depending only on `m` such that every real polynomial
`f` of degree `m` and every finite set `A : Finset ℝ` satisfy
$$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |13 f(A)|\}.$$ -/
theorem poly_deg_ge_three_sumset_growth (m : ℕ) (hm : 3 ≤ m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {f : Polynomial ℝ}, f.natDegree = m →
        ∀ A : Finset ℝ,
          c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
            (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f.eval) : ℝ) := by
  obtain ⟨c₀, hc₀, hcore⟩ := roche_newton_pure_sum_bound_of_isOpen (3 * m ^ 3)
  set K : ℕ := 3 * (m - 1)
  have hK : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  set c_small : ℝ := 1 / (K : ℝ) ^ 2
  set c_big : ℝ := c₀ / (K : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
  set c : ℝ := min c_small c_big
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun {f} hdeg A ↦ ?_⟩
  by_cases hAK : #A < K
  · refine rpow_growth_le_of_card_le hK (min_le_left _ _) hAK.le
      (le_max_of_le_left (Nat.cast_nonneg _)) fun hAne ↦ ?_
    exact le_max_of_le_left (by exact_mod_cast Finset.card_pos.2 hAne.nsmul)
  have hA_ge : 3 * (m - 1) ≤ #A := by omega
  obtain ⟨U, A', hU_open, hU_ord, hA'A, hA'U, hfU, hA_le⟩ :=
    exists_open_ordConnected_poly_subset_card_ge hdeg hm hA_ge
  have hf4 : ContDiffOn ℝ 4 f.eval U := by
    have hae : (fun x : ℝ ↦ f.aeval x) = f.eval := funext fun x ↦ by simp
    exact (hae ▸ f.contDiff_aeval (𝕜 := ℝ) 4).contDiffOn
  have hzero : ∀ ⦃d : ℝ⦄, 0 < d →
      ∑ k ∈ Finset.Icc 1 4,
        {y ∈ Real.shiftDiff f.eval d '' U.shiftDomain d |
          iteratedDeriv k
            (Function.invFunOn (Real.shiftDiff f.eval d) (U.shiftDomain d)) y = 0}.encard ≤
        ((3 * m ^ 3 : ℕ) : ℕ∞) := fun _ hd ↦
    poly_shiftDiff_invFunOn_deriv_zero_encard_le_three_mul_cube hdeg hm hU_open hfU hd
  have hbound := hcore hU_open hU_ord hf4 hfU hzero hA'U
  have hA_rpow : (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
      (K : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) *
        (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) := by
    have hle_r : (#A : ℝ) ≤ (K : ℝ) * (#A' : ℝ) := by exact_mod_cast hA_le
    rw [← Real.mul_rpow hK_pos.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (by norm_num)
  have hmax_le :
      (max #((16 : ℕ) • A') #((13 : ℕ) • A'.image f.eval) : ℝ) ≤
        (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f.eval) : ℝ) := by
    have h16 : #((16 : ℕ) • A') ≤ #((16 : ℕ) • A) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left hA'A)
    have h13 : #((13 : ℕ) • A'.image f.eval) ≤ #((13 : ℕ) • A.image f.eval) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left (Finset.image_subset_image hA'A))
    exact max_le_max (Nat.cast_le.2 h16) (Nat.cast_le.2 h13)
  have hKpow_ne : (K : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≠ 0 :=
    (Real.rpow_pos_of_pos hK_pos _).ne'
  calc c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
    _ ≤ c_big * ((K : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) *
          (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) :=
        mul_le_mul (min_le_right _ _) hA_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (by positivity)
    _ = c₀ * (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) := by
        dsimp [c_big]
        field_simp [hKpow_ne]
    _ ≤ (max #((16 : ℕ) • A') #((13 : ℕ) • A'.image f.eval) : ℝ) := hbound
    _ ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f.eval) : ℝ) := hmax_le

/-- Coefficient-form variant of `poly_deg_ge_three_sumset_growth` for polynomials `f` of degree at
most `m ≥ 3` with nonzero `m`-th coefficient `f.coeff m ≠ 0`. -/
theorem poly_deg_ge_three_sumset_growth_of_coeff_ne_zero (m : ℕ) (hm : 3 ≤ m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {f : Polynomial ℝ}, f.natDegree ≤ m → f.coeff m ≠ 0 →
        ∀ A : Finset ℝ,
          c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
            (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f.eval) : ℝ) := by
  obtain ⟨c, hc, hgen⟩ := poly_deg_ge_three_sumset_growth m hm
  exact ⟨c, hc, fun hle hcoeff A ↦
    hgen (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff) A⟩

/-! ### 2. Quadratic Inverse Branches and `\label{cor:quadpoly}` -/

/-- **Quadratic inverse-branch super-`3/2` growth**: there exists an
absolute constant `c > 0` (independent of `a`, `b`, `c₀`) such that for any `a > 0`, any
`b, c₀ : ℝ`, and any finite subset `A ⊆ quadBranchDomain a b c₀ = (c₀ - b^2 / (4a), ∞)`, both
inverse branches `quadInversePlus a b c₀` and `quadInverseMinus a b c₀` satisfy
$$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |13 f_\pm(A)|\}.$$ -/
theorem quad_inverse_branches_sumset_growth :
    ∃ c : ℝ, 0 < c ∧
      ∀ {a b c₀ : ℝ}, 0 < a →
        ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ quadBranchDomain a b c₀ →
          c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
              (max #((16 : ℕ) • A)
                #((13 : ℕ) • A.image (quadInversePlus a b c₀)) : ℝ) ∧
            c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
              (max #((16 : ℕ) • A)
                #((13 : ℕ) • A.image (quadInverseMinus a b c₀)) : ℝ) := by
  obtain ⟨c, hc, hcore⟩ := roche_newton_pure_sum_bound_of_isOpen 2
  refine ⟨c, hc, fun {a b c₀} ha {A} hA ↦ ⟨?_, ?_⟩⟩
  · exact hcore (isOpen_quadBranchDomain a b c₀) (ordConnected_quadBranchDomain a b c₀)
      (contDiffOn_four_quadInversePlus ha b c₀)
      (Or.inr (strictConcaveOn_quadInversePlus ha b c₀))
      (fun _ hd ↦ quadInversePlus_shiftDiff_invFunOn_deriv_zero_encard_le ha b c₀ hd) hA
  · exact hcore (isOpen_quadBranchDomain a b c₀) (ordConnected_quadBranchDomain a b c₀)
      (contDiffOn_four_quadInverseMinus ha b c₀)
      (Or.inl (strictConvexOn_quadInverseMinus ha b c₀))
      (fun _ hd ↦ quadInverseMinus_shiftDiff_invFunOn_deriv_zero_encard_le ha b c₀ hd) hA

private lemma quad_poly_lift_branch {c_inv a b c₀ : ℝ} (hc_inv : 0 < c_inv) (ha : 0 < a)
    {f_inv : ℝ → ℝ}
    (hbranch : ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ quadBranchDomain a b c₀ →
      c_inv * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
        (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f_inv) : ℝ))
    {S X : Finset ℝ} (hSX : S ⊆ X) (hXS : #X ≤ 4 * #S)
    (hS_ne : ∀ x ∈ S, x ≠ -b / (2 * a))
    (hf_left : ∀ x ∈ S, f_inv (a * x ^ 2 + b * x + c₀) = x) :
    (c_inv / (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) *
        (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
      (max #((16 : ℕ) • X.image (fun x ↦ a * x ^ 2 + b * x + c₀)) #((13 : ℕ) • X) : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ a * x ^ 2 + b * x + c₀
  let A : Finset ℝ := S.image g
  have hA_sub : (↑A : Set ℝ) ⊆ quadBranchDomain a b c₀ := by
    intro y hy
    simp only [A, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    rcases hy with ⟨x, hxS, rfl⟩
    exact quad_mem_quadBranchDomain_of_ne ha b c₀ (hS_ne x hxS)
  have hg_inj : Set.InjOn g S := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    calc x₁ = f_inv (g x₁) := (hf_left x₁ hx₁).symm
      _ = f_inv (g x₂) := congrArg f_inv heq
      _ = x₂ := hf_left x₂ hx₂
  have hA_card : #A = #S := Finset.card_image_of_injOn hg_inj
  have hA_img : A.image f_inv = S := by
    calc A.image f_inv
      _ = S.image (f_inv ∘ g) := Finset.image_image
      _ = S.image id := Finset.image_congr fun x hx ↦ hf_left x hx
      _ = S := Finset.image_id
  have hbound := hbranch hA_sub
  rw [hA_card, hA_img] at hbound
  have hX_rpow : (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
      (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) *
        (#S : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) := by
    have hle_r : (#X : ℝ) ≤ (4 : ℝ) * (#S : ℝ) := by exact_mod_cast hXS
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (by norm_num)
  have hmax_le :
      (max #((16 : ℕ) • A) #((13 : ℕ) • S) : ℝ) ≤
        (max #((16 : ℕ) • X.image g) #((13 : ℕ) • X) : ℝ) := by
    have h16 : #((16 : ℕ) • A) ≤ #((16 : ℕ) • X.image g) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left (Finset.image_subset_image hSX))
    have h13 : #((13 : ℕ) • S) ≤ #((13 : ℕ) • X) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left hSX)
    exact max_le_max (Nat.cast_le.2 h16) (Nat.cast_le.2 h13)
  have h4pow_pos : 0 < (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) :=
    Real.rpow_pos_of_pos (by norm_num) _
  calc (c_inv / (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) *
          (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
    _ ≤ (c_inv / (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) *
          ((4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) *
            (#S : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) :=
        mul_le_mul_of_nonneg_left hX_rpow (div_nonneg hc_inv.le h4pow_pos.le)
    _ = c_inv * (#S : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) := by
        field_simp [h4pow_pos.ne']
    _ ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • S) : ℝ) := hbound
    _ ≤ (max #((16 : ℕ) • X.image g) #((13 : ℕ) • X) : ℝ) := hmax_le

private lemma quad_poly_sumset_growth_pos {c_inv : ℝ} (hc_inv : 0 < c_inv)
    (hinv : ∀ {a b c₀ : ℝ}, 0 < a →
      ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ quadBranchDomain a b c₀ →
        c_inv * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
            (max #((16 : ℕ) • A) #((13 : ℕ) • A.image (quadInversePlus a b c₀)) : ℝ) ∧
          c_inv * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
            (max #((16 : ℕ) • A) #((13 : ℕ) • A.image (quadInverseMinus a b c₀)) : ℝ))
    {a b c₀ : ℝ} (ha : 0 < a) (X : Finset ℝ) :
    min ((1 : ℝ) / 9) (c_inv / (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) *
        (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
      (max #((16 : ℕ) • X.image (fun x ↦ a * x ^ 2 + b * x + c₀)) #((13 : ℕ) • X) : ℝ) := by
  set c_big : ℝ := c_inv / (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
  set c : ℝ := min ((1 : ℝ) / 9) c_big
  by_cases hX3 : #X ≤ 3
  · have hc_le : c ≤ 1 / ((3 : ℕ) : ℝ) ^ 2 := (min_le_left _ _).trans_eq (by norm_num)
    refine rpow_growth_le_of_card_le (K := 3) (by decide) hc_le hX3
      (le_max_of_le_left (Nat.cast_nonneg _)) fun hXne ↦ ?_
    exact le_max_of_le_right (by exact_mod_cast Finset.card_pos.2 hXne.nsmul)
  have hX4 : 4 ≤ #X := by omega
  let v : ℝ := -b / (2 * a)
  let X₁ : Finset ℝ := {x ∈ X | x ≤ v}
  let X₂ : Finset ℝ := {x ∈ X | v < x}
  have hunion : X₁ ∪ X₂ = X := by
    ext x
    simp only [X₁, X₂, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (le_or_gt x v).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
  have hsum : #X ≤ #X₁ + #X₂ := by
    rw [← hunion]
    exact Finset.card_union_le X₁ X₂
  have hmul : c * (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
      c_big * (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine hmul.trans ?_
  rcases (by omega : #X ≤ 2 * #X₁ ∨ #X ≤ 2 * #X₂) with h1 | h2
  · let S : Finset ℝ := X₁.erase v
    have hX₁_ge2 : 2 ≤ #X₁ := by omega
    have hS_card : #X₁ - 1 ≤ #S := Finset.pred_card_le_card_erase
    have hSX : S ⊆ X := (X₁.erase_subset v).trans (Finset.filter_subset _ _)
    have hXS : #X ≤ 4 * #S := by omega
    have hS_ne : ∀ x ∈ S, x ≠ v := fun x hx ↦ (Finset.mem_erase.1 hx).1
    have hf_left : ∀ x ∈ S, quadInverseMinus a b c₀ (a * x ^ 2 + b * x + c₀) = x :=
      fun x hx ↦ quadInverseMinus_quad_of_le ha b c₀
        (Finset.mem_filter.1 (Finset.erase_subset _ _ hx)).2
    exact quad_poly_lift_branch hc_inv ha (fun hA ↦ (hinv ha hA).2) hSX hXS hS_ne hf_left
  · have hSX : X₂ ⊆ X := Finset.filter_subset _ _
    have hXS : #X ≤ 4 * #X₂ := by omega
    have hX₂_ne : ∀ x ∈ X₂, x ≠ v := fun x hx ↦ (Finset.mem_filter.1 hx).2.ne'
    have hf_left : ∀ x ∈ X₂, quadInversePlus a b c₀ (a * x ^ 2 + b * x + c₀) = x :=
      fun x hx ↦ quadInversePlus_quad_of_ge ha b c₀ (Finset.mem_filter.1 hx).2.le
    exact quad_poly_lift_branch hc_inv ha (fun hA ↦ (hinv ha hA).1) hSX hXS hX₂_ne hf_left

/-- **Quadratic polynomial super-`3/2` growth** (`\label{cor:quadpoly}` /
`\label{quadraticpoly}`): there exists an absolute constant `c > 0` (independent of `a`, `b`,
`c₀`) such that for any `a ≠ 0`, `b, c₀ : ℝ`, and finite `X : Finset ℝ`,
$$c \, |X|^{3/2 + 1/162} \le \max \{|16 g(X)|, |13 X|\}$$
where `g(x) = a x^2 + b x + c₀`. -/
theorem quad_poly_sumset_growth :
    ∃ c : ℝ, 0 < c ∧
      ∀ {a b c₀ : ℝ}, a ≠ 0 →
        ∀ X : Finset ℝ,
          c * (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
            (max #((16 : ℕ) • X.image (fun x ↦ a * x ^ 2 + b * x + c₀))
              #((13 : ℕ) • X) : ℝ) := by
  obtain ⟨c_inv, hc_inv, hinv⟩ := quad_inverse_branches_sumset_growth
  set c : ℝ := min ((1 : ℝ) / 9) (c_inv / (4 : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc, fun {a b c₀} ha X ↦ ?_⟩
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hpos := quad_poly_sumset_growth_pos hc_inv hinv (a := -a) (b := -b) (c₀ := -c₀)
      (neg_pos.2 ha_neg) X
    have hfun : (fun x : ℝ ↦ (-a) * x ^ 2 + (-b) * x + (-c₀)) =
        fun x ↦ -(a * x ^ 2 + b * x + c₀) := by
      ext x
      ring
    rw [hfun, card_nsmul_image_neg] at hpos
    exact hpos
  · exact quad_poly_sumset_growth_pos hc_inv hinv ha_pos X

/-- **Squaring super-`3/2` growth** (`\label{cor:quadpoly}`, second statement): there exists an
absolute constant `c > 0` such that every finite `X : Finset ℝ` satisfies
$$c \, |X|^{3/2 + 1/162} \le \max \{|16 X^2|, |13 X|\}.$$ -/
theorem sq_sumset_growth :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : Finset ℝ,
        c * (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • X.image (fun x ↦ x ^ 2)) #((13 : ℕ) • X) : ℝ) := by
  obtain ⟨c, hc, hquad⟩ := quad_poly_sumset_growth
  refine ⟨c, hc, fun X ↦ ?_⟩
  have h := hquad (a := 1) (b := 0) (c₀ := 0) one_ne_zero X
  have hfun : (fun x : ℝ ↦ (1 : ℝ) * x ^ 2 + 0 * x + 0) = fun x ↦ x ^ 2 := by
    ext x
    ring
  rwa [hfun] at h

/-! ### 3. Main Polynomial Theorem -/

private lemma eval_eq_quad_of_natDegree_eq_two {f : Polynomial ℝ} (hdeg : f.natDegree = 2) :
    f.eval = fun x ↦ f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  ext x
  rw [f.eval_eq_sum_range' (by omega : f.natDegree < 3) x,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- **Main polynomial super-`3/2` growth theorem**: for every `m ≥ 2`,
there exists a constant `c > 0` depending only on `m` such that every real polynomial `f` of
degree `m` and every finite set `A : Finset ℝ` satisfy
$$c \, |A|^{3/2 + 1/162} \le \max \{|16 A|, |16 f(A)|\}.$$ -/
theorem poly_sumset_growth (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {f : Polynomial ℝ}, f.natDegree = m →
        ∀ A : Finset ℝ,
          c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
            (max #((16 : ℕ) • A) #((16 : ℕ) • A.image f.eval) : ℝ) := by
  rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
  · obtain ⟨c, hc, hquad⟩ := quad_poly_sumset_growth
    refine ⟨c, hc, fun {f} hdeg A ↦ ?_⟩
    have hf_ne : f ≠ 0 := by
      rintro rfl
      simp at hdeg
    have hcoeff2 : f.coeff 2 ≠ 0 := by
      rw [← hdeg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.2 hf_ne
    have h := hquad hcoeff2 (b := f.coeff 1) (c₀ := f.coeff 0) A
    rw [← eval_eq_quad_of_natDegree_eq_two hdeg] at h
    have h13_16 : #((13 : ℕ) • A) ≤ #((16 : ℕ) • A) :=
      card_nsmul_le_of_le (by decide) (by decide) A
    have hmax :
        max (#((16 : ℕ) • A.image f.eval) : ℝ) (#((13 : ℕ) • A) : ℝ) ≤
          max (#((16 : ℕ) • A) : ℝ) (#((16 : ℕ) • A.image f.eval) : ℝ) :=
      max_le (le_max_right _ _) ((Nat.cast_le.2 h13_16).trans (le_max_left _ _))
    exact h.trans hmax
  · obtain ⟨c, hc, hgen⟩ := poly_deg_ge_three_sumset_growth m hm3
    refine ⟨c, hc, fun {f} hdeg A ↦ ?_⟩
    have h := hgen hdeg A
    have h13_16 : #((13 : ℕ) • A.image f.eval) ≤ #((16 : ℕ) • A.image f.eval) :=
      card_nsmul_le_of_le (by decide) (by decide) (A.image f.eval)
    have hmax :
        max (#((16 : ℕ) • A) : ℝ) (#((13 : ℕ) • A.image f.eval) : ℝ) ≤
          max (#((16 : ℕ) • A) : ℝ) (#((16 : ℕ) • A.image f.eval) : ℝ) :=
      max_le_max le_rfl (Nat.cast_le.2 h13_16)
    exact h.trans hmax

/-! ### 4. Concrete Joint-Satisfiability Witnesses -/

/-- Joint-satisfiability witness for `poly_sumset_growth` at degree `2` (`f = X ^ 2`). -/
theorem poly_sumset_growth_deg_two_witness :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ,
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A)
            #((16 : ℕ) • A.image (Polynomial.X ^ 2 : Polynomial ℝ).eval) : ℝ) := by
  obtain ⟨c, hc, hpoly⟩ := poly_sumset_growth 2 (by decide)
  exact ⟨c, hc, fun A ↦ hpoly (Polynomial.natDegree_X_pow 2) A⟩

/-- Joint-satisfiability witness for `poly_sumset_growth` at degree `3` (`f = X ^ 3 + X`). -/
theorem poly_sumset_growth_deg_three_witness :
    ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℝ,
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A)
            #((16 : ℕ) • A.image (Polynomial.X ^ 3 + Polynomial.X : Polynomial ℝ).eval) : ℝ) := by
  obtain ⟨c, hc, hpoly⟩ := poly_sumset_growth 3 (by decide)
  have hdeg : (Polynomial.X ^ 3 + Polynomial.X : Polynomial ℝ).natDegree = 3 := by
    have hlt : (Polynomial.X : Polynomial ℝ).natDegree <
        (Polynomial.X ^ 3 : Polynomial ℝ).natDegree := by
      simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  exact ⟨c, hc, fun A ↦ hpoly hdeg A⟩

end Papers.arxiv_2609_15265
