module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.MainDecomposition
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Algebras of Elementary Abelian Cayley Graphs and Hamming Cubes

Formalizes Sections 11, 13.1 (Theorem 13.1, Figure 3), and 16 of `arXiv:2609.09222`:

1. Standard connection set $\{\pm e_1, \dots, \pm e_k\}$, Hamming weight, and character
   parametrization on $(\mathbb{Z}/p\mathbb{Z})^k$ (`elemStandardConnectionSet`,
   `hammingWeight`, `isSymmetricConnectionSet_elemStandardConnectionSet`, `elemAddChar`,
   `elemAddChar_injective`, `elemAddChar_surjective`).
2. Equation (11.1) discrepancy (`erratum_elem_eig_false_at_p_eq_two`) and sharp formulas
   for $p = 2$ and $p \ge 3$ (`charSum_elemStandardConnectionSet_of_two`,
   `charSum_elemStandardConnectionSet_of_odd`,
   `charSum_elemStandardConnectionSet_complex_eq_two_cos`).
3. Theorem 11.1, Theorem 13.1, Figure 3, and Example 11.2: `thm_elem_two`, `thm_hamming`,
   `hammingCube_eigenvalue_multiplicity`, `hammingCube_eigenvalue_multiplicity_small`,
   `thm_elem_three`, `thm_elem_five`, `example_elem_p5_k2`, `thm_elem_prime_ge_seven`.
4. Section 16: `totient_eq_two_pow_primeFactors_card_mul`,
   `totient_div_two_pow_primeFactors_card`, `companion_product_vs_sum_C5`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`):
Section 11 (Theorem 11.1, Example 11.2), Section 13.1 (Theorem 13.1, Figure 3),
and Section 16.

## Formalization notes

Equation (11.1) (`Spec_Clay.tex:824–826`) claims $\lambda_a = \sum_{i=1}^k
(\omega_p^{a_i} + \omega_p^{-a_i})$ for every prime $p$, omitting that at $p = 2$ one has
$e_i = -e_i$ (`erratum_elem_eig_false_at_p_eq_two`). The sharp formula is $k - 2\,\mathrm{wt}(a)$
for $p = 2$ (`charSum_elemStandardConnectionSet_of_two`) and $\sum_i (\omega^{a_i} +
\omega^{-a_i})$ for $p \ge 3$ (`charSum_elemStandardConnectionSet_of_odd`).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 11.1: Standard Connection Set, Hamming Weight, and Characters -/

section ElemCharacters

/-- The standard connection set $\{\pm e_1, \ldots, \pm e_k\}$ on $(\mathbb{Z}/p\mathbb{Z})^k$. -/
def elemStandardConnectionSet (p k : ℕ) : Finset (Fin k → ZMod p) :=
  let _ : DecidableEq (Fin k → ZMod p) := fun a b ↦ inferInstanceAs (Decidable (a = b))
  Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ZMod p)) ∪
    Finset.univ.image (fun i : Fin k ↦ -Pi.single i (1 : ZMod p))

/-- Definitional unfolding of `elemStandardConnectionSet`. -/
lemma elemStandardConnectionSet_def (p k : ℕ) :
    elemStandardConnectionSet p k =
      let _ : DecidableEq (Fin k → ZMod p) := fun a b ↦ inferInstanceAs (Decidable (a = b))
      Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ZMod p)) ∪
        Finset.univ.image (fun i : Fin k ↦ -Pi.single i (1 : ZMod p)) := by
  unfold elemStandardConnectionSet; rfl

/-- Membership characterization for `elemStandardConnectionSet`. -/
@[simp]
theorem mem_elemStandardConnectionSet_iff (p k : ℕ) (x : Fin k → ZMod p) :
    x ∈ elemStandardConnectionSet p k ↔
      ∃ i : Fin k, x = Pi.single i (1 : ZMod p) ∨ x = -Pi.single i (1 : ZMod p) := by
  classical
  rw [elemStandardConnectionSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  exact ⟨by rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, by simp⟩,
    by rintro ⟨i, rfl | rfl⟩ <;> [exact Or.inl ⟨i, Finset.mem_univ i, rfl⟩;
      exact Or.inr ⟨i, Finset.mem_univ i, rfl⟩]⟩

/-- The Hamming weight $\mathrm{wt}(a) = |\{i : a_i \ne 0\}|$ of $a \in
(\mathbb{Z}/p\mathbb{Z})^k$. -/
def hammingWeight {p k : ℕ} (a : Fin k → ZMod p) : ℕ :=
  (Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)).card

/-- Definitional unfolding of `hammingWeight`. -/
lemma hammingWeight_def {p k : ℕ} (a : Fin k → ZMod p) :
    hammingWeight a = (Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0)).card := by
  unfold hammingWeight; rfl

private lemma zmod_one_ne_zero_of_two_le {p : ℕ} (hp : 2 ≤ p) : (1 : ZMod p) ≠ 0 := by
  have : NeZero p := ⟨by omega⟩; have : Fact (1 < p) := ⟨hp⟩
  intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at hv; omega

/-- For $p \ge 2$, the standard connection set on $(\mathbb{Z}/p\mathbb{Z})^k$ is symmetric. -/
theorem isSymmetricConnectionSet_elemStandardConnectionSet {p k : ℕ} (hp : 2 ≤ p) :
    IsSymmetricConnectionSet (elemStandardConnectionSet p k : Set (Fin k → ZMod p)) := by
  have h10 : (1 : ZMod p) ≠ 0 := zmod_one_ne_zero_of_two_le hp
  refine ⟨?_, Set.ext fun x ↦ ?_⟩
  · intro h0; rw [Finset.mem_coe, mem_elemStandardConnectionSet_iff] at h0
    rcases h0 with ⟨i, hi | hi⟩ <;> have := congrFun hi i <;> simp [h10, h10.symm] at this
  · simp only [Set.mem_neg, Finset.mem_coe, mem_elemStandardConnectionSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, h | h⟩ <;>
        [exact ⟨i, Or.inr (by rw [← neg_neg x, h])⟩;
         exact ⟨i, Or.inl (by rw [← neg_neg x, h, neg_neg])⟩]
    · rintro ⟨i, h | h⟩ <;>
        [exact ⟨i, Or.inr (by rw [h])⟩; exact ⟨i, Or.inl (by rw [h, neg_neg])⟩]

/-- The additive character $\chi_a(b) = \prod_{i=1}^k \omega^{a_i b_i}$ on
$(\mathbb{Z}/p\mathbb{Z})^k$ associated to a $p$-th root of unity $\omega$ and frequency vector
$a$. -/
def elemAddChar {p k : ℕ} [NeZero p] {R : Type*} [CommMonoid R] (ω : R) (hω : ω ^ p = 1)
    (a : Fin k → ZMod p) : AddChar (Fin k → ZMod p) R where
  toFun b := ∏ i : Fin k, ω ^ ((a i).val * (b i).val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' b₁ b₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmod :
        ((a i).val * ((b₁ + b₂) i).val) ≡ ((a i).val * (b₁ i).val + (a i).val * (b₂ i).val)
          [MOD p] := by
      rw [Pi.add_apply, ZMod.val_add, ← mul_add]
      exact (Nat.mod_modEq _ p).mul_left (a i).val
    rw [pow_eq_pow_of_modEq hmod hω, pow_add]

/-- Evaluation of `elemAddChar`. -/
@[simp]
theorem elemAddChar_apply {p k : ℕ} [NeZero p] {R : Type*} [CommMonoid R] (ω : R)
    (hω : ω ^ p = 1) (a b : Fin k → ZMod p) :
    elemAddChar ω hω a b = ∏ i : Fin k, ω ^ ((a i).val * (b i).val) := by
  unfold elemAddChar; rfl

/-- Definitional unfolding of `elemAddChar`. -/
lemma elemAddChar_def {p k : ℕ} [NeZero p] {R : Type*} [CommMonoid R] (ω : R) (hω : ω ^ p = 1)
    (a : Fin k → ZMod p) :
    elemAddChar ω hω a =
      { toFun := fun b ↦ ∏ i : Fin k, ω ^ ((a i).val * (b i).val)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun b₁ b₂ ↦ by
          have h := (elemAddChar ω hω a).map_add_eq_mul b₁ b₂
          simp only [elemAddChar_apply] at h; exact h } := by
  unfold elemAddChar; rfl

private lemma elemAddChar_apply_single {p k : ℕ} [NeZero p] (hp : 2 ≤ p) {R : Type*}
    [CommMonoid R] (ω : R) (hω : ω ^ p = 1) (a : Fin k → ZMod p) (i : Fin k) :
    elemAddChar ω hω a (Pi.single i (1 : ZMod p)) = ω ^ (a i).val := by
  classical
  have : Fact (1 < p) := ⟨hp⟩; rw [elemAddChar_apply]
  refine (Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
    fun hi ↦ (hi (Finset.mem_univ i)).elim).trans (by simp [ZMod.val_one])

private lemma elemAddChar_apply_neg_single {p k : ℕ} [NeZero p] (hp : 2 ≤ p) {R : Type*}
    [Field R] (ω : R) (hω : ω ^ p = 1) (a : Fin k → ZMod p) (i : Fin k) :
    elemAddChar ω hω a (-Pi.single i (1 : ZMod p)) = (ω ^ (a i).val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← elemAddChar_apply_single hp ω hω a i, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

private lemma addChar_map_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]

private lemma pow_eq_one_mem_image_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} (hp : 0 < p) {ζ : R} (hζ : IsPrimitiveRoot ζ p) {z : R} (hz : z ^ p = 1) :
    ∃ j < p, ζ ^ j = z := by
  classical
  let P : R[X] := X ^ p - 1
  have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero hp 1
  let rootsImg : Finset R := (Finset.range p).image (fun j ↦ ζ ^ j)
  have hsub : rootsImg ⊆ P.roots.toFinset := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero, ← pow_mul, mul_comm j p, pow_mul, hζ.pow_eq_one, one_pow]
  have hcard_img : rootsImg.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb hab ↦ hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have heq : rootsImg = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub <| by
      rw [hcard_img]
      exact (Multiset.toFinset_card_le P.roots).trans (card_roots_X_pow_sub_C hp 1)
  have hz_mem : z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero]; exact hz
  rcases Finset.mem_image.mp (heq ▸ hz_mem) with ⟨j, hj, hzj⟩
  exact ⟨j, Finset.mem_range.mp hj, hzj⟩

/-- When $\omega$ is a primitive $p$-th root of unity, $a \mapsto \chi_a$ is injective. -/
theorem elemAddChar_injective {p k : ℕ} [NeZero p] {R : Type*} [CommMonoid R] {ω : R}
    (hωp : IsPrimitiveRoot ω p) :
    Function.Injective (elemAddChar (k := k) ω hωp.pow_eq_one) := by
  intro a b hab
  rcases eq_or_ne p 1 with rfl | hp1
  · funext i; exact Subsingleton.elim (a i) (b i)
  · have hp2 : 2 ≤ p := by have := NeZero.ne p; omega
    funext i
    have hi := DFunLike.congr_fun hab (Pi.single i (1 : ZMod p))
    rw [elemAddChar_apply_single hp2 ω hωp.pow_eq_one a i,
      elemAddChar_apply_single hp2 ω hωp.pow_eq_one b i] at hi
    exact ZMod.val_injective p (hωp.pow_inj (ZMod.val_lt (a i)) (ZMod.val_lt (b i)) hi)

/-- Over an integral domain containing a primitive $p$-th root of unity $\omega$, every additive
character on $(\mathbb{Z}/p\mathbb{Z})^k$ equals $\chi_a$ for some $a$. -/
theorem elemAddChar_surjective {p k : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R] {ω : R}
    (hωp : IsPrimitiveRoot ω p) :
    Function.Surjective (elemAddChar (k := k) ω hωp.pow_eq_one) := by
  classical
  intro χ
  have hex : ∀ i : Fin k, ∃ j < p, ω ^ j = χ (Pi.single i (1 : ZMod p)) := fun i ↦ by
    refine pow_eq_one_mem_image_isPrimitiveRoot (Nat.pos_of_ne_zero (NeZero.ne p)) hωp ?_
    rw [← AddChar.map_nsmul_eq_pow]
    have hps : p • (Pi.single i (1 : ZMod p) : Fin k → ZMod p) = 0 := by
      funext j; by_cases hj : j = i <;> simp [hj]
    rw [hps, AddChar.map_zero_eq_one]
  choose f hf_lt hf_eq using hex
  refine ⟨fun i ↦ (f i : ZMod p), ?_⟩
  ext b
  have hb : b = ∑ i : Fin k, (b i).val • (Pi.single i (1 : ZMod p) : Fin k → ZMod p) := by
    funext j; symm; rw [Finset.sum_apply]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      fun hj ↦ (hj (Finset.mem_univ j)).elim).trans (by simp)
  conv_rhs => rw [hb, addChar_map_sum_eq_prod]
  rw [elemAddChar_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddChar.map_nsmul_eq_pow, ← hf_eq i, ← pow_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt (hf_lt i)]

/-- Scoped `Fintype` instance on `AddChar (Fin k → ZMod p) ℂ`. -/
noncomputable scoped instance instFintypeAddCharElemComplex (p k : ℕ) [NeZero p] :
    Fintype (AddChar (Fin k → ZMod p) ℂ) := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / p)
  have hωp : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  exact Fintype.ofBijective (elemAddChar (k := k) ω hωp.pow_eq_one)
    ⟨elemAddChar_injective hωp, elemAddChar_surjective hωp⟩

end ElemCharacters

/-! ### Section 11.2: Source Erratum 1 and Character-Sum Formulas -/

section CharacterSumFormulas

/-- **Formalization note** (`Spec_Clay.tex:824–826`): Equation (11.1) writes
$\lambda_a = \sum_{i=1}^k (\omega_p^{a_i} + \omega_p^{-a_i})$ for every prime $p$, which fails
at $p = 2$ because $e_i = -e_i$ makes $|S| = k$ rather than $2k$. For $p = 2, k = 1, a = 0$, the
true eigenvalue is $1$, whereas the doubled sum gives $2 \ne 1$. -/
theorem erratum_elem_eig_false_at_p_eq_two :
    let a : Fin 1 → ZMod 2 := 0
    let ω : ℂ := -1
    have hω : ω ^ 2 = 1 := by norm_num
    charSum (elemStandardConnectionSet 2 1) (elemAddChar ω hω a) = 1 ∧
      (∑ i : Fin 1, (ω ^ (a i).val + (ω ^ (a i).val)⁻¹)) = 2 ∧
      charSum (elemStandardConnectionSet 2 1) (elemAddChar ω hω a) ≠
        ∑ i : Fin 1, (ω ^ (a i).val + (ω ^ (a i).val)⁻¹) := by
  intro a ω hω
  have hS : elemStandardConnectionSet 2 1 = {Pi.single 0 (1 : ZMod 2)} := by
    ext x; rw [mem_elemStandardConnectionSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨i, h⟩ ↦ ?_, fun h ↦ ⟨0, Or.inl h⟩⟩
    fin_cases i; rcases h with h | h <;> [exact h; exact h.trans (by decide)]
  have h1 : charSum (elemStandardConnectionSet 2 1) (elemAddChar ω hω a) = 1 := by
    rw [charSum_def, hS, Finset.sum_singleton, elemAddChar_apply]; simp [a]
  have h2 : (∑ i : Fin 1, (ω ^ (a i).val + (ω ^ (a i).val)⁻¹)) = 2 := by simp [a]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Sharp character-sum formula for $p = 2$: $\lambda_a = k - 2\,\mathrm{wt}(a)$ over any
commutative ring. -/
theorem charSum_elemStandardConnectionSet_of_two {R : Type*} [CommRing R] (k : ℕ)
    (a : Fin k → ZMod 2) :
    charSum (elemStandardConnectionSet 2 k) (elemAddChar (-1 : R) (by norm_num) a) =
      (k : R) - 2 * (hammingWeight a : R) := by
  classical
  have hS : elemStandardConnectionSet 2 k =
      Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ZMod 2)) := by
    ext x; rw [mem_elemStandardConnectionSet_iff, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Finset.mem_univ i, rfl⟩
      · exact ⟨i, Finset.mem_univ i, by funext j; by_cases hij : j = i <;> simp [hij]⟩
    · exact fun ⟨i, _, hi⟩ ↦ ⟨i, Or.inl hi.symm⟩
  have hinj : Function.Injective (fun i : Fin k ↦ Pi.single i (1 : ZMod 2)) := fun i j hij ↦ by
    have hi := congrFun hij i; by_contra hne; simp [hne] at hi
  rw [charSum_def, hS, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
  have hterm : ∀ i : Fin k,
      elemAddChar (-1 : R) (by norm_num) a (Pi.single i (1 : ZMod 2)) =
        (1 : R) - 2 * (if a i ≠ 0 then (1 : R) else 0) := by
    intro i; rw [elemAddChar_apply_single (by decide) (-1 : R) (by norm_num) a i]
    have hlt : (a i).val < 2 := ZMod.val_lt (a i)
    rcases (by omega : (a i).val = 0 ∨ (a i).val = 1) with hv0 | hv1
    · have ha0 : a i = 0 := (ZMod.val_eq_zero (a i)).mp hv0; simp [ha0]
    · have hne0 : a i ≠ 0 := fun h ↦ by rw [h, ZMod.val_zero] at hv1; omega
      simp [hv1, hne0]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole, hammingWeight_def]

/-- Sharp character-sum formula for $p \ge 3$: $\lambda_a = \sum_{i=1}^k (\omega^{a_i} +
\omega^{-a_i})$. -/
theorem charSum_elemStandardConnectionSet_of_odd {p k : ℕ} [NeZero p] (hp : 3 ≤ p) {R : Type*}
    [Field R] {ω : R} (hω : ω ^ p = 1) (a : Fin k → ZMod p) :
    charSum (elemStandardConnectionSet p k) (elemAddChar ω hω a) =
      ∑ i : Fin k, (ω ^ (a i).val + (ω ^ (a i).val)⁻¹) := by
  classical
  have h10 : (1 : ZMod p) ≠ 0 := zmod_one_ne_zero_of_two_le (by omega)
  have h1n1 : (1 : ZMod p) ≠ -1 := fun h ↦ by
    have hval : ((2 : ℕ) : ZMod p).val = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two,
        show (1 : ZMod p) + 1 = 1 + -1 from congrArg (1 + ·) h, add_neg_cancel, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp] at hval; omega
  have hinj1 : Function.Injective (fun i : Fin k ↦ Pi.single i (1 : ZMod p)) := fun i j hij ↦ by
    have hi := congrFun hij i; by_contra hne; simp [hne, h10] at hi
  have hinj2 : Function.Injective (fun i : Fin k ↦ -Pi.single i (1 : ZMod p)) :=
    fun _ _ hij ↦ hinj1 (neg_inj.mp hij)
  have hdisj : Disjoint (Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ZMod p)))
      (Finset.univ.image (fun i : Fin k ↦ -Pi.single i (1 : ZMod p))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
    have hi := congrFun hj i; by_cases hij : i = j
    · subst hij; simp [h1n1.symm] at hi
    · simp [hij] at hi; exact h10 hi.symm
  rw [charSum_def, elemStandardConnectionSet_def, Finset.sum_union hdisj,
    Finset.sum_image (fun i _ j _ hij ↦ hinj1 hij),
    Finset.sum_image (fun i _ j _ hij ↦ hinj2 hij), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [elemAddChar_apply_single (by omega) ω hω a i,
    elemAddChar_apply_neg_single (by omega) ω hω a i]

/-- Trigonometric form of `charSum_elemStandardConnectionSet_of_odd` over $\mathbb{C}$:
$\lambda_a = \sum_{i=1}^k 2\cos(2\pi (a_i)_{\mathbb{N}} / p)$. -/
theorem charSum_elemStandardConnectionSet_complex_eq_two_cos {p k : ℕ} [NeZero p] (hp : 3 ≤ p)
    (a : Fin k → ZMod p) :
    let ω := Complex.exp (2 * Real.pi * Complex.I / p)
    charSum (elemStandardConnectionSet p k)
        (elemAddChar ω (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one a) =
      ∑ i : Fin k, 2 * Complex.cos (2 * Real.pi * (a i).val / p) := by
  intro ω; have hω := (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).pow_eq_one
  rw [charSum_elemStandardConnectionSet_of_odd hp hω a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let θ : ℂ := ↑(2 * Real.pi * (a i).val / p)
  have hpow : ω ^ (a i).val = Complex.exp (θ * Complex.I) := by
    dsimp [ω, θ]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have hinv : (ω ^ (a i).val)⁻¹ = Complex.exp (-θ * Complex.I) := by
    rw [hpow, ← Complex.exp_neg]; ring_nf
  rw [hinv, hpow, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast [θ]; ring

end CharacterSumFormulas

/-! ### Section 11.3 & 13.1: Theorem 11.1, Theorem 13.1, Figure 3, and Example 11.2 -/

section Classification

private lemma isPrimitiveRoot_neg_one_two {R : Type*} [CommRing R] [CharZero R] :
    IsPrimitiveRoot (-1 : R) 2 := by
  refine ⟨by norm_num, fun k hk ↦ ?_⟩; by_contra hndvd
  have hk1 : (-1 : R) ^ k = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
  rw [hk1] at hk; exact two_ne_zero (by linear_combination -hk : (2 : R) = 0)

private lemma minpoly_algebraMap_rat (q : ℚ) :
    minpoly ℚ (algebraMap ℚ (AlgebraicClosure ℚ) q) = X - C q := by
  change minpoly ℚ (Algebra.ofId ℚ (AlgebraicClosure ℚ) q) = X - C q
  rw [minpoly.algHom_eq (Algebra.ofId ℚ (AlgebraicClosure ℚ))
    (RingHom.injective (algebraMap ℚ (AlgebraicClosure ℚ))) q]
  exact (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C q) (by simp)
    (Polynomial.monic_X_sub_C q)).symm

private noncomputable def quotientLinearEquivRat (q : ℚ) :
    (ℚ[X] ⧸ Ideal.span {(X - C q : ℚ[X])}) ≃ₐ[ℚ] ℚ :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Ideal.span {(X - C q : ℚ[X])}) (Polynomial.aeval q) fun f hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf; simp)
    ⟨by
      rw [injective_iff_map_eq_zero]; intro u hu
      induction u using Submodule.Quotient.induction_on with
      | H f =>
        change Polynomial.aeval q f = 0 at hu
        change Ideal.Quotient.mk (Ideal.span {(X - C q : ℚ[X])}) f = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact Polynomial.dvd_iff_isRoot.mpr
          (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
            hu),
     fun c ↦ ⟨Ideal.Quotient.mk _ (C c), by simp⟩⟩

private lemma card_cayleyEigenvalues_eq_sum_orbitPartition (K G : Type*) [Field K]
    [AddCommGroup G] [Fintype G] (S : Finset G) :
    (cayleyEigenvalues K G S).card = ∑ 𝒪 ∈ orbitPartition K G S, 𝒪.card := by
  classical
  have hbi : (orbitPartition K G S).biUnion id = cayleyEigenvalues K G S := by
    ext x; simp only [Finset.mem_biUnion, id_eq, mem_orbitPartition_iff]; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
      obtain ⟨σ, hσ⟩ := (mem_galoisOrbit_iff_exists_algEquiv K y x).mp hx
      obtain ⟨χ, hχ⟩ := (mem_cayleyEigenvalues_iff K G S y).mp hy
      rw [mem_cayleyEigenvalues_iff]; refine ⟨σ.toRingHom.toMonoidHom.compAddChar χ, ?_⟩
      rw [← hσ, ← hχ, charSum_def, charSum_def, map_sum]; rfl
    · intro hx; exact ⟨galoisOrbit K x, ⟨x, hx, rfl⟩, self_mem_galoisOrbit K x⟩
  rw [← hbi, Finset.card_biUnion (t := id)
    fun 𝒪 h𝒪 𝒪' h𝒪' hne ↦ disjoint_of_mem_orbitPartition h𝒪 h𝒪' hne]; rfl

private lemma spectralAlgebraEquivFinOfEigenvaluesInRat {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] {m : ℕ}
    (hrat : ∀ x ∈ cayleyEigenvalues ℚ G S, ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x)
    (hcard : (cayleyEigenvalues ℚ G S).card = m) :
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (Fin m → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = m ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set G)) // IsIdempotentElem e}],
        @Fintype.card _ instF = 2 ^ m) := by
  classical
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card G) := by
    rw [ringChar.eq_zero]; exact fun h ↦ Fintype.card_ne_zero (zero_dvd_iff.mp h)
  have horb_singleton : ∀ 𝒪 ∈ orbitPartition ℚ G S, ∃ x : AlgebraicClosure ℚ,
      𝒪 = {x} ∧ ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x := by
    intro 𝒪 h𝒪; obtain ⟨x, hx, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
    obtain ⟨q, hq⟩ := hrat x hx; refine ⟨x, ?_, q, hq⟩
    ext y; rw [mem_galoisOrbit_iff_exists_algEquiv, Finset.mem_singleton]
    exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ hq ▸ σ.commutes q, fun hy ↦ ⟨AlgEquiv.refl, hy.symm⟩⟩
  have hpart_card : (orbitPartition ℚ G S).card = m := by
    have hsum := card_cayleyEigenvalues_eq_sum_orbitPartition ℚ G S
    have hones : ∑ 𝒪 ∈ orbitPartition ℚ G S, 𝒪.card = ∑ _𝒪 ∈ orbitPartition ℚ G S, 1 :=
      Finset.sum_congr rfl fun 𝒪 h𝒪 ↦ by
        obtain ⟨x, hx_eq, _⟩ := horb_singleton 𝒪 h𝒪; rw [hx_eq, Finset.card_singleton]
    rw [hsum, hones, Finset.sum_const, smul_eq_mul, mul_one] at hcard; exact hcard
  have hquot_rat : ∀ 𝒪 : orbitPartition ℚ G S,
      Nonempty ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ] ℚ) := fun 𝒪 ↦ by
    obtain ⟨x, hx_eq, q, hq⟩ := horb_singleton 𝒪.1 𝒪.2
    have hmin : orbitMinpoly ℚ G S 𝒪.1 = X - C q := by
      rw [orbitMinpoly_eq_minpoly_of_mem 𝒪.2 (hx_eq ▸ Finset.mem_singleton_self x), ← hq]
      exact minpoly_algebraMap_rat q
    exact ⟨(Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin])).trans (quotientLinearEquivRat q)⟩
  have hpi_equiv : Nonempty ((∀ 𝒪 : orbitPartition ℚ G S,
      ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ] (Fin m → ℚ)) := by
    let e_fin : orbitPartition ℚ G S ≃ Fin m :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hpart_card])
    exact ⟨(AlgEquiv.piCongrRight fun 𝒪 ↦ (hquot_rat 𝒪).some).trans
      (AlgEquiv.piCongrLeft' ℚ (fun _ ↦ ℚ) e_fin)⟩
  refine ⟨⟨(spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar).trans hpi_equiv.some⟩, ?_, ?_⟩
  · rw [finrank_spectralAlgebra_eq_card_eigenvalues ℚ hS hchar, hcard]
  · intro instF; rw [card_isIdempotentElem_spectralAlgebra ℚ hS hchar, hpart_card]

private lemma thm_elem_linear_eigs {p : ℕ} [NeZero p] (hp : 2 ≤ p) {c d : ℚ} (hd : d ≠ 0) (k : ℕ)
    (hchar : ∀ χ : AddChar (Fin k → ZMod p) (AlgebraicClosure ℚ), ∃ j ≤ k,
      charSum (elemStandardConnectionSet p k) χ =
        algebraMap ℚ (AlgebraicClosure ℚ) (c * (k : ℚ) - d * (j : ℚ)))
    (hpre : ∀ j ≤ k, ∃ χ : AddChar (Fin k → ZMod p) (AlgebraicClosure ℚ),
      charSum (elemStandardConnectionSet p k) χ =
        algebraMap ℚ (AlgebraicClosure ℚ) (c * (k : ℚ) - d * (j : ℚ))) :
    let _ := Classical.decEq (AlgebraicClosure ℚ)
    let S := elemStandardConnectionSet p k
    cayleyEigenvalues ℚ (Fin k → ZMod p) S =
        (Finset.range (k + 1)).image
          (fun j : ℕ ↦ algebraMap ℚ (AlgebraicClosure ℚ) (c * (k : ℚ) - d * (j : ℚ))) ∧
      Nonempty (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod p))) ≃ₐ[ℚ]
        (Fin (k + 1) → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod p)))) = k + 1 ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod p))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 2 ^ (k + 1)) := by
  classical
  intro _ S
  have hS : IsSymmetricConnectionSet (S : Set (Fin k → ZMod p)) :=
    isSymmetricConnectionSet_elemStandardConnectionSet hp
  let iQ : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  have heig : cayleyEigenvalues ℚ (Fin k → ZMod p) S =
      (Finset.range (k + 1)).image (fun j : ℕ ↦ iQ (c * (k : ℚ) - d * (j : ℚ))) := by
    ext x; rw [mem_cayleyEigenvalues_iff, Finset.mem_image]; constructor
    · rintro ⟨χ, rfl⟩; obtain ⟨j, hj, hxj⟩ := hchar χ
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hxj.symm⟩
    · rintro ⟨j, hj, rfl⟩; exact hpre j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hrat : ∀ x ∈ cayleyEigenvalues ℚ (Fin k → ZMod p) S, ∃ q : ℚ, iQ q = x := by
    intro x hx; rw [heig, Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx
    exact ⟨c * (k : ℚ) - d * (j : ℚ), rfl⟩
  have hinj : Function.Injective (fun j : ℕ ↦ iQ (c * (k : ℚ) - d * (j : ℚ))) := fun a b hab ↦ by
    have hq : c * (k : ℚ) - d * (a : ℚ) = c * (k : ℚ) - d * (b : ℚ) := (RingHom.injective iQ) hab
    exact Nat.cast_injective (mul_left_cancel₀ hd (by linear_combination -hq))
  have hcard : (cayleyEigenvalues ℚ (Fin k → ZMod p) S).card = k + 1 := by
    rw [heig, Finset.card_image_of_injective _ hinj, Finset.card_range]
  obtain ⟨hne, hdim, hidem⟩ := spectralAlgebraEquivFinOfEigenvaluesInRat hS hrat hcard
  exact ⟨heig, hne, hdim, hidem⟩

private lemma hammingWeight_prefix_one {p k j : ℕ} (hp : 2 ≤ p) (hj : j ≤ k) :
    hammingWeight (fun i : Fin k ↦ if i.val < j then (1 : ZMod p) else 0) = j := by
  have h10 : (1 : ZMod p) ≠ 0 := zmod_one_ne_zero_of_two_le hp
  rw [hammingWeight_def]
  have hfilt : Finset.univ.filter (fun i : Fin k ↦
      (if i.val < j then (1 : ZMod p) else 0) ≠ 0) =
      Finset.univ.filter (fun i : Fin k ↦ i.val < j) := by ext i; simp [h10]
  rw [hfilt]; trans (Finset.univ : Finset (Fin j)).card
  · exact Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun ⟨m, hm⟩ _ ↦ ⟨⟨m, lt_of_lt_of_le hm hj⟩, by simp [hm], rfl⟩)
  · exact Finset.card_fin j

/-- Theorem 11.1 (i): for $p = 2$, the distinct Cayley eigenvalues of
$\mathrm{Cay}((\mathbb{Z}/2\mathbb{Z})^k, S)$ are $\{k - 2j \mid 0 \le j \le k\} \subset
\mathbb{Q}$, $\mathcal{A}_\mathbb{Q} \simeq_a[\mathbb{Q}] \mathbb{Q}^{k+1}$ of dimension
$k + 1$, with $2^{k+1}$ idempotents. -/
theorem thm_elem_two (k : ℕ) :
    let _ := Classical.decEq (AlgebraicClosure ℚ)
    let S := elemStandardConnectionSet 2 k
    cayleyEigenvalues ℚ (Fin k → ZMod 2) S =
        (Finset.range (k + 1)).image
          (fun j : ℕ ↦ algebraMap ℚ (AlgebraicClosure ℚ) ((k : ℚ) - 2 * (j : ℚ))) ∧
      Nonempty (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 2))) ≃ₐ[ℚ]
        (Fin (k + 1) → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 2)))) = k + 1 ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 2))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 2 ^ (k + 1)) := by
  classical
  simpa using thm_elem_linear_eigs (p := 2) (by decide) (c := 1) (d := 2) (by norm_num) k
    (fun χ ↦ by
      obtain ⟨a, rfl⟩ :=
        elemAddChar_surjective (isPrimitiveRoot_neg_one_two (R := AlgebraicClosure ℚ)) χ
      refine ⟨hammingWeight a, ?_, ?_⟩
      · simpa [hammingWeight_def] using
          (Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i ↦ a i ≠ 0))
      · rw [charSum_elemStandardConnectionSet_of_two k a]; simp)
    (fun j hj ↦ by
      let a : Fin k → ZMod 2 := fun t ↦ if t.val < j then 1 else 0
      refine ⟨elemAddChar (-1 : AlgebraicClosure ℚ) (by norm_num) a, ?_⟩
      rw [charSum_elemStandardConnectionSet_of_two k a, hammingWeight_prefix_one (by decide) hj]
      simp)

/-- Theorem 13.1: for every $k \ge 1$, the Hamming cube $Q_k$ satisfies
$\mathcal{A}_\mathbb{Q}(Q_k) \simeq_a[\mathbb{Q}] \mathbb{Q}^{k+1}$ and has dimension
$k + 1 \ge 2$. -/
theorem thm_hamming {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (spectralAlgebra ℚ
      (addCayley (elemStandardConnectionSet 2 k : Set (Fin k → ZMod 2))) ≃ₐ[ℚ]
        (Fin (k + 1) → ℚ)) ∧
      2 ≤ Module.finrank ℚ (spectralAlgebra ℚ
        (addCayley (elemStandardConnectionSet 2 k : Set (Fin k → ZMod 2)))) := by
  obtain ⟨_, hne, hdim, _⟩ := thm_elem_two k; exact ⟨hne, by omega⟩

/-- Figure 3 multiplicity formula: for every $0 \le j \le k$, the
eigenvalue $k - 2j$ of the Hamming cube $Q_k$ occurs with multiplicity $\binom{k}{j}$. -/
theorem hammingCube_eigenvalue_multiplicity (k j : ℕ)
    [instF : Fintype (AddChar (Fin k → ZMod 2) ℂ)] :
    ((@Finset.univ _ instF).filter (fun χ : AddChar (Fin k → ZMod 2) ℂ ↦
      charSum (elemStandardConnectionSet 2 k) χ = (k : ℂ) - 2 * (j : ℂ))).card =
      Nat.choose k j := by
  classical
  have hwt_card : (Finset.univ.filter (fun a : Fin k → ZMod 2 ↦ hammingWeight a = j)).card =
      Nat.choose k j := by
    rw [show Nat.choose k j = (Finset.powersetCard j (Finset.univ : Finset (Fin k))).card by
      rw [Finset.card_powersetCard, Finset.card_fin]]
    refine Finset.card_bij (fun a _ ↦ Finset.univ.filter (fun i : Fin k ↦ a i ≠ 0))
      (fun a ha ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp ha).2⟩)
      (fun a₁ _ a₂ _ h12 ↦ funext fun i ↦ by
        have hi := Finset.ext_iff.mp h12 i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
          have := ZMod.val_lt x
          rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
          · exact Or.inl ((ZMod.val_eq_zero x).mp h)
          · exact Or.inr (ZMod.val_injective 2 (show x.val = (1 : ZMod 2).val from h))
        rcases hz (a₁ i) with h1 | h1 <;> rcases hz (a₂ i) with h2 | h2 <;> simp_all)
      (fun s hs ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
        rw [Finset.mem_powersetCard] at hs; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hammingWeight_def, show Finset.univ.filter (fun i : Fin k ↦
          (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s by ext i; simp, hs.2],
       by ext i; simp⟩)
  have hprim : IsPrimitiveRoot (-1 : ℂ) 2 := isPrimitiveRoot_neg_one_two
  trans (Finset.univ.filter (fun a : Fin k → ZMod 2 ↦ hammingWeight a = j)).card
  · symm; refine Finset.card_bij (fun a _ ↦ elemAddChar (-1 : ℂ) (by norm_num) a)
      (fun a ha ↦ by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨@Finset.mem_univ _ instF _, by
          rw [charSum_elemStandardConnectionSet_of_two k a, ha.2]⟩)
      (fun _ _ _ _ h12 ↦ elemAddChar_injective hprim h12)
      (fun χ hχ ↦ by
        obtain ⟨a, rfl⟩ := elemAddChar_surjective hprim χ
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, rfl⟩
        have hsum := (Finset.mem_filter.mp hχ).2
        rw [charSum_elemStandardConnectionSet_of_two k a] at hsum
        have h2 : (2 : ℂ) * (hammingWeight a : ℂ) = 2 * (j : ℂ) := by linear_combination -hsum
        exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2))
  · exact hwt_card

/-- Figure 3: explicit eigenvalue multiplicities for
$Q_1, Q_2, Q_3, Q_4, Q_5$. -/
theorem hammingCube_eigenvalue_multiplicity_small :
    (∀ [instF : Fintype (AddChar (Fin 1 → ZMod 2) ℂ)],
      List.ofFn (fun j : Fin 2 ↦ ((@Finset.univ _ instF).filter (fun χ ↦
        charSum (elemStandardConnectionSet 2 1) χ = 1 - 2 * (j.val : ℂ))).card) =
      [1, 1]) ∧
    (∀ [instF : Fintype (AddChar (Fin 2 → ZMod 2) ℂ)],
      List.ofFn (fun j : Fin 3 ↦ ((@Finset.univ _ instF).filter (fun χ ↦
        charSum (elemStandardConnectionSet 2 2) χ = 2 - 2 * (j.val : ℂ))).card) =
      [1, 2, 1]) ∧
    (∀ [instF : Fintype (AddChar (Fin 3 → ZMod 2) ℂ)],
      List.ofFn (fun j : Fin 4 ↦ ((@Finset.univ _ instF).filter (fun χ ↦
        charSum (elemStandardConnectionSet 2 3) χ = 3 - 2 * (j.val : ℂ))).card) =
      [1, 3, 3, 1]) ∧
    (∀ [instF : Fintype (AddChar (Fin 4 → ZMod 2) ℂ)],
      List.ofFn (fun j : Fin 5 ↦ ((@Finset.univ _ instF).filter (fun χ ↦
        charSum (elemStandardConnectionSet 2 4) χ = 4 - 2 * (j.val : ℂ))).card) =
      [1, 4, 6, 4, 1]) ∧
    (∀ [instF : Fintype (AddChar (Fin 5 → ZMod 2) ℂ)],
      List.ofFn (fun j : Fin 6 ↦ ((@Finset.univ _ instF).filter (fun χ ↦
        charSum (elemStandardConnectionSet 2 5) χ = 5 - 2 * (j.val : ℂ))).card) =
      [1, 5, 10, 10, 5, 1]) := by
  have hrow : ∀ (k : ℕ) [instF : Fintype (AddChar (Fin k → ZMod 2) ℂ)],
      List.ofFn (fun j : Fin (k + 1) ↦ ((@Finset.univ _ instF).filter (fun χ ↦
        charSum (elemStandardConnectionSet 2 k) χ = (k : ℂ) - 2 * (j.val : ℂ))).card) =
      List.ofFn (fun j : Fin (k + 1) ↦ Nat.choose k j.val) := by
    intro k instF; congr 1; funext j
    exact hammingCube_eigenvalue_multiplicity k j.val
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro instF <;>
    [simpa using (@hrow 1 instF).trans (by decide : List.ofFn _ = [1, 1]);
      simpa using (@hrow 2 instF).trans (by decide : List.ofFn _ = [1, 2, 1]);
      simpa using (@hrow 3 instF).trans (by decide : List.ofFn _ = [1, 3, 3, 1]);
      simpa using (@hrow 4 instF).trans (by decide : List.ofFn _ = [1, 4, 6, 4, 1]);
      simpa using (@hrow 5 instF).trans (by decide : List.ofFn _ = [1, 5, 10, 10, 5, 1])]

private lemma exists_isPrimitiveRoot_algClosure (n : ℕ) (hn : 0 < n) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n _),
      Polynomial.natDegree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n (AlgebraicClosure ℚ)) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hn).mp hζ⟩

private lemma charSum_elem_three {R : Type*} [Field R] [CharZero R] (k : ℕ) {ω : R}
    (hω : IsPrimitiveRoot ω 3) (a : Fin k → ZMod 3) :
    charSum (elemStandardConnectionSet 3 k) (elemAddChar ω hω.pow_eq_one a) =
      2 * (k : R) - 3 * (hammingWeight a : R) := by
  classical
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have hr := (Polynomial.isRoot_cyclotomic_iff_charZero (by decide : 0 < 3)).mpr hω
    have hp : Polynomial.cyclotomic 3 R = X ^ 2 + X + 1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      rw [Polynomial.cyclotomic_prime R 3, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]; ring
    rw [Polynomial.IsRoot, hp] at hr; simpa [add_assoc] using hr
  have hinv1 : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω.pow_eq_one])
  have hinv2 : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hω.pow_eq_one])
  rw [charSum_elemStandardConnectionSet_of_odd (by decide) hω.pow_eq_one a]
  have hterm : ∀ i : Fin k,
      ω ^ (a i).val + (ω ^ (a i).val)⁻¹ = 2 - 3 * (if a i ≠ 0 then (1 : R) else 0) := by
    intro i; have hlt : (a i).val < 3 := ZMod.val_lt (a i)
    rcases (by omega : (a i).val = 0 ∨ (a i).val = 1 ∨ (a i).val = 2) with hv | hv | hv
    · have ha0 : a i = 0 := (ZMod.val_eq_zero (a i)).mp hv; simp [ha0]; norm_num
    · have hne0 : a i ≠ 0 := fun h ↦ by simp [h] at hv
      simp [hv, hne0, hinv1]; linear_combination hcyc
    · have hne0 : a i ≠ 0 := fun h ↦ by simp [h] at hv
      simp [hv, hne0, hinv2]; linear_combination hcyc
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, hammingWeight_def]; ring

/-- Theorem 11.1 (ii): for $p = 3$, the distinct Cayley eigenvalues of
$\mathrm{Cay}((\mathbb{Z}/3\mathbb{Z})^k, S)$ are $\{2k - 3j \mid 0 \le j \le k\} \subset
\mathbb{Q}$, and $\mathcal{A}_\mathbb{Q} \simeq_a[\mathbb{Q}] \mathbb{Q}^{k+1}$ has dimension
$k + 1$ and $2^{k+1}$ idempotents. -/
theorem thm_elem_three (k : ℕ) :
    let _ := Classical.decEq (AlgebraicClosure ℚ)
    let S := elemStandardConnectionSet 3 k
    cayleyEigenvalues ℚ (Fin k → ZMod 3) S =
        (Finset.range (k + 1)).image
          (fun j : ℕ ↦ algebraMap ℚ (AlgebraicClosure ℚ) (2 * (k : ℚ) - 3 * (j : ℚ))) ∧
      Nonempty (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 3))) ≃ₐ[ℚ]
        (Fin (k + 1) → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 3)))) = k + 1 ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (Fin k → ZMod 3))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 2 ^ (k + 1)) := by
  classical
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_algClosure 3 (by decide)
  simpa using thm_elem_linear_eigs (p := 3) (by decide) (c := 2) (d := 3) (by norm_num) k
    (fun χ ↦ by
      obtain ⟨a, rfl⟩ := elemAddChar_surjective hω χ
      refine ⟨hammingWeight a, ?_, ?_⟩
      · simpa [hammingWeight_def] using
          (Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i ↦ a i ≠ 0))
      · rw [charSum_elem_three k hω a]; simp)
    (fun j hj ↦ by
      let a : Fin k → ZMod 3 := fun t ↦ if t.val < j then 1 else 0
      refine ⟨elemAddChar ω hω.pow_eq_one a, ?_⟩
      rw [charSum_elem_three k hω a, hammingWeight_prefix_one (by decide) hj]; simp)

private lemma complex_star_eq_inv_of_pow_eq_one' {N : ℕ} [NeZero N] {z : ℂ} (hz : z ^ N = 1) :
    star z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (NeZero.ne N)).mp (by rw [← norm_pow, hz, norm_one])
  have hmul : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma charSum_elem_mem_maximalRealSubfield {p k : ℕ} [NeZero p] (hp : 2 ≤ p)
    (χ : AddChar (Fin k → ZMod p) (CyclotomicField p ℚ)) :
    charSum (elemStandardConnectionSet p k) χ ∈
      NumberField.maximalRealSubfield (CyclotomicField p ℚ) := by
  have hS := isSymmetricConnectionSet_elemStandardConnectionSet (p := p) (k := k) hp
  rw [NumberField.mem_maximalRealSubfield_iff]; intro φ
  calc star (φ (charSum (elemStandardConnectionSet p k) χ))
      = ∑ s ∈ elemStandardConnectionSet p k, star (φ (χ s)) := by
          rw [charSum_def, map_sum, star_sum]
    _ = ∑ s ∈ elemStandardConnectionSet p k, (φ (χ s))⁻¹ :=
          Finset.sum_congr rfl fun s _ ↦ complex_star_eq_inv_of_pow_eq_one' (N := p) <| by
            rw [← map_pow, ← AddChar.map_nsmul_eq_pow, show p • s = 0 by funext i; simp,
              AddChar.map_zero_eq_one, map_one]
    _ = ∑ s ∈ elemStandardConnectionSet p k, φ ((-χ) s) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [AddChar.neg_apply', map_inv₀]
    _ = φ (charSum (elemStandardConnectionSet p k) (-χ)) := by rw [charSum_def, map_sum]
    _ = φ (charSum (elemStandardConnectionSet p k) χ) := by rw [charSum_neg_eq_charSum _ hS χ]

private lemma finrank_maximalRealSubfield_cyclotomicField_prime (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) :
    Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) = (p - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    @CyclotomicField.isCyclotomicExtension p inferInstance ℚ _ _
  have hCM : NumberField.IsCMField (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p})
      ⟨p, Set.mem_singleton _, by omega⟩
  have := hCM.is_quadratic
  have hfin_top := Algebra.IsQuadraticExtension.finrank_eq_two
    (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
  have hfin_tot : Module.finrank ℚ (CyclotomicField p ℚ) = p - 1 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField p ℚ)
      (Polynomial.cyclotomic.irreducible_rat hp.pos), Nat.totient_prime hp]
  have hmul := Module.finrank_mul_finrank ℚ
    (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) (CyclotomicField p ℚ)
  rw [hfin_top, hfin_tot] at hmul; omega

/-- Theorem 11.1 (iii): for $p = 5$, every eigenvalue of
$\mathrm{Cay}((\mathbb{Z}/5\mathbb{Z})^k, S)$ lies in $\mathbb{Q}(\zeta_5)^+$ (which has
degree $2$ over $\mathbb{Q}$), and every Galois orbit minimal polynomial over $\mathbb{Q}$ has
degree $1$ or $2$. -/
theorem thm_elem_five (k : ℕ) :
    (∀ χ : AddChar (Fin k → ZMod 5) (CyclotomicField 5 ℚ),
      charSum (elemStandardConnectionSet 5 k) χ ∈
        NumberField.maximalRealSubfield (CyclotomicField 5 ℚ)) ∧
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 5 ℚ)) = 2 ∧
      (∀ 𝒪 : orbitPartition ℚ (Fin k → ZMod 5) (elemStandardConnectionSet 5 k),
        (orbitMinpoly ℚ (Fin k → ZMod 5) (elemStandardConnectionSet 5 k) 𝒪.1).natDegree = 1 ∨
          (orbitMinpoly ℚ (Fin k → ZMod 5) (elemStandardConnectionSet 5 k) 𝒪.1).natDegree =
            2) := by
  let L₅ := CyclotomicField 5 ℚ; let Kplus := NumberField.maximalRealSubfield L₅
  have hmem : ∀ χ : AddChar (Fin k → ZMod 5) L₅,
      charSum (elemStandardConnectionSet 5 k) χ ∈ Kplus :=
    fun χ ↦ charSum_elem_mem_maximalRealSubfield (by decide) χ
  have hfin : Module.finrank ℚ Kplus = 2 :=
    finrank_maximalRealSubfield_cyclotomicField_prime 5 (by decide) (by decide)
  refine ⟨hmem, hfin, fun 𝒪 ↦ ?_⟩
  obtain ⟨x, hx_eig, hx_orb⟩ := mem_orbitPartition_iff.mp 𝒪.2
  rw [orbitMinpoly_eq_minpoly_of_mem 𝒪.2 (hx_orb ▸ self_mem_galoisOrbit ℚ x)]
  obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ (Fin k → ZMod 5)
    (elemStandardConnectionSet 5 k) x).mp hx_eig
  have : IsCyclotomicExtension {5} ℚ L₅ :=
    @CyclotomicField.isCyclotomicExtension 5 inferInstance ℚ _ _
  have : FiniteDimensional ℚ L₅ := IsCyclotomicExtension.finiteDimensional {5} ℚ L₅
  have : Algebra.IsAlgebraic ℚ L₅ := Algebra.IsAlgebraic.of_finite ℚ L₅
  let φ : L₅ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ζ : L₅ := IsCyclotomicExtension.zeta 5 ℚ L₅
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ L₅
  obtain ⟨a, ha⟩ := elemAddChar_surjective (hζ.map_of_injective φ.injective) ψ
  let χ : AddChar (Fin k → ZMod 5) L₅ := elemAddChar ζ hζ.pow_eq_one a
  have hχ : φ (charSum (elemStandardConnectionSet 5 k) χ) =
      charSum (elemStandardConnectionSet 5 k) ψ := by
    rw [charSum_def, charSum_def, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← ha]; simp [χ, elemAddChar_apply, map_prod, map_pow]
  let y₀ : Kplus := ⟨charSum (elemStandardConnectionSet 5 k) χ, hmem χ⟩
  let embPlus : Kplus →ₐ[ℚ] AlgebraicClosure ℚ := φ.comp (IsScalarTower.toAlgHom ℚ Kplus L₅)
  rw [← hχ, show φ (charSum (elemStandardConnectionSet 5 k) χ) = embPlus y₀ from rfl,
    minpoly.algHom_eq embPlus embPlus.injective y₀]
  let E : IntermediateField ℚ Kplus := IntermediateField.adjoin ℚ ({y₀} : Set Kplus)
  have hy₀_int : IsIntegral ℚ y₀ := Algebra.IsIntegral.isIntegral y₀
  have hdeg_pos : 0 < (minpoly ℚ y₀).natDegree := minpoly.natDegree_pos hy₀_int
  have hdvd : (minpoly ℚ y₀).natDegree ∣ 2 := by
    rw [← IntermediateField.adjoin.finrank hy₀_int, ← hfin,
      ← Module.finrank_mul_finrank ℚ E Kplus]
    exact dvd_mul_right _ _
  have hle : (minpoly ℚ y₀).natDegree ≤ 2 := Nat.le_of_dvd (by decide) hdvd; omega

private lemma rat_sq_ne_five (r : ℚ) : r ^ 2 ≠ 5 := by
  intro h
  have hnum : (r.num : ℤ) ^ 2 = 5 * (r.den : ℤ) ^ 2 := by
    have hq : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by rw [← Rat.mul_den_eq_num, mul_pow, h]
    exact_mod_cast hq
  have hnat : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hnum
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨c, hc⟩ := hp5.dvd_of_dvd_pow ⟨r.den ^ 2, hnat⟩
  have h5_den_sq : 5 * c ^ 2 = r.den ^ 2 := mul_left_cancel₀ (by decide : 5 ≠ 0)
    (by calc 5 * (5 * c ^ 2) = (5 * c) ^ 2 := by ring
      _ = r.num.natAbs ^ 2 := by rw [hc]
      _ = 5 * r.den ^ 2 := hnat)
  have h5_dvd_gcd : 5 ∣ Nat.gcd r.num.natAbs r.den :=
    Nat.dvd_gcd ⟨c, hc⟩ (hp5.dvd_of_dvd_pow ⟨c ^ 2, h5_den_sq.symm⟩)
  rw [r.reduced] at h5_dvd_gcd; omega

private lemma irreducible_quad_five {P : ℚ[X]} (hdeg : P.natDegree = 2)
    (hsq : ∃ a b : ℚ, ∀ r : ℚ, P.eval r = 0 → (a * r + b) ^ 2 = 5) : Irreducible P := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [hdeg]
  · intro r hr; obtain ⟨a, b, hab⟩ := hsq; exact rat_sq_ne_five (a * r + b) (hab r hr)

private lemma quotient_algHom_eq_id {I : Ideal ℚ[X]} (φ : (ℚ[X] ⧸ I) →ₐ[ℚ] (ℚ[X] ⧸ I))
    (hX : φ (Ideal.Quotient.mk I X) = Ideal.Quotient.mk I X) (u : ℚ[X] ⧸ I) : φ u = u := by
  induction u using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Polynomial.induction_on' with
    | add _ _ ihp ihq => exact (map_add φ _ _).trans (congrArg₂ (· + ·) ihp ihq)
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial]
      change φ (algebraMap ℚ (ℚ[X] ⧸ I) c * (Ideal.Quotient.mk I X) ^ k) =
        algebraMap ℚ (ℚ[X] ⧸ I) c * (Ideal.Quotient.mk I X) ^ k
      rw [map_mul, AlgHom.commutes, map_pow, hX]

private noncomputable def quotientQuadLinearEquiv (P : ℚ[X]) (a b : ℚ) (ha : a ≠ 0)
    (hP : C (a ^ 2) * P = (C a * X + C b) ^ 2 - 5) :
    (ℚ[X] ⧸ Ideal.span {P}) ≃ₐ[ℚ] (ℚ[X] ⧸ Ideal.span {(X ^ 2 - 5 : ℚ[X])}) := by
  let I₁ := Ideal.span {P}; let I₂ := Ideal.span {(X ^ 2 - 5 : ℚ[X])}
  let x₁ : ℚ[X] ⧸ I₂ := Ideal.Quotient.mk I₂ ((X - C b) * C a⁻¹)
  let x₂ : ℚ[X] ⧸ I₁ := Ideal.Quotient.mk I₁ (C a * X + C b)
  have hc : C a * C a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have halg : algebraMap ℚ (ℚ[X] ⧸ I₂) a * x₁ + algebraMap ℚ (ℚ[X] ⧸ I₂) b =
      Ideal.Quotient.mk I₂ X := by
    change Ideal.Quotient.mk I₂ (C a * ((X - C b) * C a⁻¹) + C b) = Ideal.Quotient.mk I₂ X
    congr 1; calc C a * ((X - C b) * C a⁻¹) + C b = (X - C b) * (C a * C a⁻¹) + C b := by ring
      _ = X := by rw [hc]; ring
  have hx₁_zero : Polynomial.aeval x₁ P = 0 := by
    have h4 : (a ^ 2) • Polynomial.aeval x₁ P = 0 := by
      rw [Algebra.smul_def, ← Polynomial.aeval_C (x := x₁) (a ^ 2), ← map_mul, hP]
      simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        map_ofNat, halg]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    exact (smul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 ha)
  have hx₂_zero : x₂ ^ 2 - 5 = 0 := by
    change Ideal.Quotient.mk I₁ ((C a * X + C b) ^ 2 - 5) = 0
    rw [← hP, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨C (a ^ 2), mul_comm _ _⟩
  let f₁ : (ℚ[X] ⧸ I₁) →ₐ[ℚ] (ℚ[X] ⧸ I₂) :=
    Ideal.Quotient.liftₐ I₁ (Polynomial.aeval x₁) fun g hg ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg; rw [map_mul, hx₁_zero, zero_mul]
  let f₂ : (ℚ[X] ⧸ I₂) →ₐ[ℚ] (ℚ[X] ⧸ I₁) :=
    Ideal.Quotient.liftₐ I₂ (Polynomial.aeval x₂) fun g hg ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_X, hx₂_zero, zero_mul]
  have hf1X : f₁ (Ideal.Quotient.mk I₁ X) = x₁ :=
    (Ideal.Quotient.liftₐ_apply _ _ _ _).trans
      ((Ideal.Quotient.lift_mk _ _ _).trans (Polynomial.aeval_X _))
  have hf2X : f₂ (Ideal.Quotient.mk I₂ X) = x₂ :=
    (Ideal.Quotient.liftₐ_apply _ _ _ _).trans
      ((Ideal.Quotient.lift_mk _ _ _).trans (Polynomial.aeval_X _))
  refine AlgEquiv.ofAlgHom f₁ f₂ ?_ ?_
  · ext u; refine quotient_algHom_eq_id (f₁.comp f₂) ?_ u
    rw [AlgHom.coe_comp, Function.comp_apply, hf2X]
    change f₁ (algebraMap ℚ (ℚ[X] ⧸ I₁) a * Ideal.Quotient.mk I₁ X +
      algebraMap ℚ (ℚ[X] ⧸ I₁) b) = Ideal.Quotient.mk I₂ X
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hf1X, halg]
  · ext u; refine quotient_algHom_eq_id (f₂.comp f₁) ?_ u
    rw [AlgHom.coe_comp, Function.comp_apply, hf1X]
    change f₂ ((Ideal.Quotient.mk I₂ X - algebraMap ℚ (ℚ[X] ⧸ I₂) b) *
      algebraMap ℚ (ℚ[X] ⧸ I₂) a⁻¹) = Ideal.Quotient.mk I₁ X
    rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, hf2X]
    change Ideal.Quotient.mk I₁ (((C a * X + C b) - C b) * C a⁻¹) = Ideal.Quotient.mk I₁ X
    congr 1; rw [add_sub_cancel_right, mul_right_comm, hc, one_mul]

private lemma five_roots_relations {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 5) :
    let α := ζ + ζ⁻¹; let β := ζ ^ 2 + (ζ ^ 2)⁻¹
    ζ⁻¹ = ζ ^ 4 ∧ (ζ ^ 2)⁻¹ = ζ ^ 3 ∧ ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 ∧
      α + β = -1 ∧ α * β = -1 ∧ α ^ 2 + α - 1 = 0 ∧ β ^ 2 + β - 1 = 0 ∧ α ≠ β := by
  intro α β
  have hinv1 : ζ⁻¹ = ζ ^ 4 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hζ.pow_eq_one])
  have hinv2 : (ζ ^ 2)⁻¹ = ζ ^ 3 :=
    inv_eq_of_mul_eq_one_right (by calc ζ ^ 2 * ζ ^ 3 = ζ ^ 5 := by ring
      _ = 1 := hζ.pow_eq_one)
  have hcyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hr := (Polynomial.isRoot_cyclotomic_iff_charZero (by decide : 0 < 5)).mpr hζ
    have hp : Polynomial.cyclotomic 5 (AlgebraicClosure ℚ) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [Polynomial.cyclotomic_prime]; simp only [Finset.sum_range_succ]; ring
    rw [Polynomial.IsRoot, hp] at hr; simpa [add_assoc] using hr
  have hab_add : α + β = -1 := by dsimp [α, β]; rw [hinv1, hinv2]; linear_combination hcyc
  have hab_mul : α * β = -1 := by
    dsimp [α, β]; rw [hinv1, hinv2]
    calc (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3) = ζ ^ 3 + ζ ^ 4 + ζ * ζ ^ 5 + ζ ^ 2 * ζ ^ 5 := by ring
      _ = ζ ^ 3 + ζ ^ 4 + ζ + ζ ^ 2 := by rw [hζ.pow_eq_one, mul_one, mul_one]
      _ = -1 := by linear_combination hcyc
  have hα_sq : α ^ 2 + α - 1 = 0 := by linear_combination α * hab_add - hab_mul
  have hβ_sq : β ^ 2 + β - 1 = 0 := by linear_combination β * hab_add - hab_mul
  have hne : α ≠ β := fun heq ↦ by
    have h2a : 2 * α = -1 := by linear_combination hab_add + heq
    have hbad : (4 : AlgebraicClosure ℚ) * (α ^ 2 + α - 1) = (2 * α + 1) ^ 2 - 5 := by ring
    rw [hα_sq, mul_zero, h2a] at hbad; norm_num at hbad
  exact ⟨hinv1, hinv2, hcyc, hab_add, hab_mul, hα_sq, hβ_sq, hne⟩

private noncomputable def piFourAlgEquivProd {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a b c d : ι} (hs : s = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (F : ι → Type*) [∀ i, CommRing (F i)]
    [∀ i, Algebra ℚ (F i)] :
    (∀ i : s, F i.1) ≃ₐ[ℚ] ((F a × F b) × (F c × F d)) where
  toFun f :=
    ((f ⟨a, hs ▸ by simp⟩, f ⟨b, hs ▸ by simp⟩), (f ⟨c, hs ▸ by simp⟩, f ⟨d, hs ▸ by simp⟩))
  invFun p i :=
    if h1 : i.1 = a then h1 ▸ p.1.1 else if h2 : i.1 = b then h2 ▸ p.1.2
    else if h3 : i.1 = c then h3 ▸ p.2.1 else
      have h4 : i.1 = d := by have hm : i.1 ∈ ({a, b, c, d} : Finset ι) := hs ▸ i.2; simp_all
      h4 ▸ p.2.2
  left_inv f := by
    ext ⟨x, hx⟩; have hm : x ∈ ({a, b, c, d} : Finset ι) := hs ▸ hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  right_inv p := by
    rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    ext <;> simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  map_mul' _ _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  commutes' _ := by ext <;> rfl

private noncomputable def prodAlgEquivFinTwo (A : Type*) [CommRing A] [Algebra ℚ A] :
    (A × A) ≃ₐ[ℚ] (Fin 2 → A) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun f := (f 0, f 1)
  left_inv _ := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_mul' _ _ := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  commutes' _ := by ext i; fin_cases i <;> rfl

private lemma galoisOrbit_singleton_rat (q : ℚ) :
    galoisOrbit ℚ (algebraMap ℚ (AlgebraicClosure ℚ) q) =
      {algebraMap ℚ (AlgebraicClosure ℚ) q} := by
  ext y; rw [mem_galoisOrbit_iff_exists_algEquiv, Finset.mem_singleton]
  exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ σ.commutes q, fun h ↦ ⟨AlgEquiv.refl, h.symm⟩⟩

private noncomputable def quadPoly (b c : ℚ) : ℚ[X] := X ^ 2 + C b * X + C c

private lemma quadPoly_natDegree (b c : ℚ) : (quadPoly b c).natDegree = 2 := by
  have hlt : (C b * X + C c).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(natDegree_C_mul_le _ _).trans_lt (by simp), by simp⟩)
  rw [quadPoly, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma quadPoly_monic (b c : ℚ) : (quadPoly b c).Monic := by
  have hdeg : (C b * X + C c).degree < ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(Polynomial.degree_C_mul_X_le b).trans_lt (by decide),
        Polynomial.degree_C_le.trans_lt (by decide)⟩)
  dsimp only [quadPoly]; rw [add_assoc]; exact Polynomial.monic_X_pow_add hdeg

private lemma aeval_quadPoly_eq_mul {b c : ℚ} {r₁ r₂ : AlgebraicClosure ℚ}
    (hsum : r₁ + r₂ = algebraMap ℚ (AlgebraicClosure ℚ) (-b))
    (hprod : r₁ * r₂ = algebraMap ℚ (AlgebraicClosure ℚ) c) (z : AlgebraicClosure ℚ) :
    Polynomial.aeval z (quadPoly b c) = (z - r₁) * (z - r₂) := by
  simp only [quadPoly, map_add, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  have hb : algebraMap ℚ (AlgebraicClosure ℚ) b = -(r₁ + r₂) := by
    rw [← neg_neg b, map_neg, ← hsum]
  rw [hb, ← hprod]; ring

private lemma galoisOrbit_pair_of_sum_prod [DecidableEq (AlgebraicClosure ℚ)]
    (b c : ℚ) (r₁ r₂ : AlgebraicClosure ℚ) (hirr : Irreducible (quadPoly b c))
    (hsum : r₁ + r₂ = algebraMap ℚ (AlgebraicClosure ℚ) (-b))
    (hprod : r₁ * r₂ = algebraMap ℚ (AlgebraicClosure ℚ) c) :
    galoisOrbit ℚ r₁ = {r₁, r₂} ∧ galoisOrbit ℚ r₂ = {r₁, r₂} ∧
      minpoly ℚ r₁ = quadPoly b c ∧ minpoly ℚ r₂ = quadPoly b c := by
  have hr1 : Polynomial.aeval r₁ (quadPoly b c) = 0 := by
    rw [aeval_quadPoly_eq_mul hsum hprod, sub_self, zero_mul]
  have hr2 : Polynomial.aeval r₂ (quadPoly b c) = 0 := by
    rw [aeval_quadPoly_eq_mul hsum hprod, sub_self, mul_zero]
  have hm1 : minpoly ℚ r₁ = quadPoly b c :=
    (minpoly.eq_of_irreducible_of_monic hirr hr1 (quadPoly_monic b c)).symm
  have hm2 : minpoly ℚ r₂ = quadPoly b c :=
    (minpoly.eq_of_irreducible_of_monic hirr hr2 (quadPoly_monic b c)).symm
  have horb1 : galoisOrbit ℚ r₁ = {r₁, r₂} := by
    ext z; rw [mem_galoisOrbit_iff_minpoly_eq, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz0 : (z - r₁) * (z - r₂) = 0 := by
        rw [← aeval_quadPoly_eq_mul hsum hprod, ← hm1, ← hz]; exact minpoly.aeval ℚ z
      exact (mul_eq_zero.mp hz0).imp sub_eq_zero.mp sub_eq_zero.mp
    · rcases hz with rfl | rfl
      · exact rfl
      · exact hm2.trans hm1.symm
  have horb2 : galoisOrbit ℚ r₂ = {r₁, r₂} :=
    (galoisOrbit_eq_of_mem (x := r₁) (y := r₂) (by rw [horb1]; simp)).trans horb1
  exact ⟨horb1, horb2, hm1, hm2⟩

/-- Example 11.2: for $p = 5$ and $k = 2$,
$\mathcal{A}_\mathbb{Q}(\mathrm{Cay}((\mathbb{Z}/5\mathbb{Z})^2, S)) \simeq_a[\mathbb{Q}]
\mathbb{Q}^2 \times (\mathbb{Q}[X]/(X^2 - 5))^2$, of dimension $6$ and $16$ idempotents. -/
theorem example_elem_p5_k2 :
    let S := elemStandardConnectionSet 5 2
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set (Fin 2 → ZMod 5))) ≃ₐ[ℚ]
        ((Fin 2 → ℚ) × (Fin 2 → (ℚ[X] ⧸ Ideal.span {(X ^ 2 - 5 : ℚ[X])})))) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (Fin 2 → ZMod 5)))) = 6 ∧
      (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (Fin 2 → ZMod 5))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 16) := by
  classical
  intro S
  have hS : IsSymmetricConnectionSet (S : Set (Fin 2 → ZMod 5)) :=
    isSymmetricConnectionSet_elemStandardConnectionSet (by decide)
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card (Fin 2 → ZMod 5)) := by
    rw [ringChar.eq_zero, Fintype.card_fun, Fintype.card_fin, ZMod.card]; decide
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure 5 (by decide)
  obtain ⟨hinv1, hinv2, _, hab_add, hab_mul, _, _, hαβ_ne⟩ := five_roots_relations hζ
  let α : AlgebraicClosure ℚ := ζ + ζ⁻¹; let β : AlgebraicClosure ℚ := ζ ^ 2 + (ζ ^ 2)⁻¹
  let iQ : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  have hterm : ∀ x : ZMod 5, ζ ^ x.val + (ζ ^ x.val)⁻¹ = 2 ∨
      ζ ^ x.val + (ζ ^ x.val)⁻¹ = α ∨ ζ ^ x.val + (ζ ^ x.val)⁻¹ = β := by
    intro x; have hlt := ZMod.val_lt x
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) with
        hv | hv | hv | hv | hv
    · left; simp [hv]; norm_num
    · right; left; simp [α, hv]
    · right; right; simp [β, hv]
    · right; right; rw [hv, ← hinv2, inv_inv, add_comm]
    · right; left; rw [hv, ← hinv1, inv_inv, add_comm]
  have heig : cayleyEigenvalues ℚ (Fin 2 → ZMod 5) S =
      {iQ 4, iQ (-1), 2 + α, 2 + β, 2 * α, 2 * β} := by
    ext y; rw [mem_cayleyEigenvalues_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨χ, rfl⟩; obtain ⟨a, rfl⟩ := elemAddChar_surjective hζ χ
      rw [charSum_elemStandardConnectionSet_of_odd (by decide) hζ.pow_eq_one a, Fin.sum_univ_two]
      rcases hterm (a 0) with h0 | h0 | h0 <;> rcases hterm (a 1) with h1 | h1 | h1 <;>
        rw [h0, h1] <;> first
        | (left; simp [iQ]; norm_num; done)
        | (right; left; simp only [iQ, map_neg, map_one]
           first | exact hab_add | (rw [add_comm]; exact hab_add))
        | (right; right; left; ring; done) | (right; right; right; left; ring; done)
        | (right; right; right; right; left; ring; done)
        | (right; right; right; right; right; ring)
    · let mk : ZMod 5 → ZMod 5 → AddChar (Fin 2 → ZMod 5) (AlgebraicClosure ℚ) :=
        fun x₀ x₁ ↦ elemAddChar ζ hζ.pow_eq_one (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
      have hmk : ∀ x₀ x₁ : ZMod 5,
          charSum S (mk x₀ x₁) = (ζ ^ x₀.val + (ζ ^ x₀.val)⁻¹) +
            (ζ ^ x₁.val + (ζ ^ x₁.val)⁻¹) := fun x₀ x₁ ↦ by
        rw [charSum_elemStandardConnectionSet_of_odd (by decide) hζ.pow_eq_one, Fin.sum_univ_two]
        rfl
      rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨mk 0 0, by rw [hmk, show (0 : ZMod 5).val = 0 from rfl]; simp [iQ]; norm_num⟩
      · exact ⟨mk 1 2, by rw [hmk, show (1 : ZMod 5).val = 1 from rfl,
          show (2 : ZMod 5).val = 2 from rfl, pow_one]; simpa [iQ, α, β] using hab_add⟩
      · exact ⟨mk 0 1, by rw [hmk, show (0 : ZMod 5).val = 0 from rfl,
          show (1 : ZMod 5).val = 1 from rfl, pow_zero, inv_one, pow_one]; ring⟩
      · exact ⟨mk 0 2, by rw [hmk, show (0 : ZMod 5).val = 0 from rfl,
          show (2 : ZMod 5).val = 2 from rfl, pow_zero, inv_one]; ring⟩
      · exact ⟨mk 1 1, by rw [hmk, show (1 : ZMod 5).val = 1 from rfl, pow_one]; ring⟩
      · exact ⟨mk 2 2, by rw [hmk, show (2 : ZMod 5).val = 2 from rfl]; ring⟩
  let P₃ := quadPoly (-3) 1; let P₄ := quadPoly 2 (-4)
  have hP₃_irr : Irreducible P₃ := irreducible_quad_five (quadPoly_natDegree (-3) 1)
    ⟨2, -3, fun r hr ↦ by simp [P₃, quadPoly] at hr; linear_combination 4 * hr⟩
  have hP₄_irr : Irreducible P₄ := irreducible_quad_five (quadPoly_natDegree 2 (-4))
    ⟨1, 1, fun r hr ↦ by simp [P₄, quadPoly] at hr; linear_combination hr⟩
  have horb1 : galoisOrbit ℚ (iQ 4) = {iQ 4} := galoisOrbit_singleton_rat 4
  have horb2 : galoisOrbit ℚ (iQ (-1)) = {iQ (-1)} := galoisOrbit_singleton_rat (-1)
  obtain ⟨horb3, horb3b, hmP₃, _⟩ := galoisOrbit_pair_of_sum_prod (-3) 1 (2 + α) (2 + β) hP₃_irr
    (by simp only [neg_neg, map_ofNat]; linear_combination hab_add)
    (by simp only [map_one]; linear_combination 2 * hab_add + hab_mul)
  obtain ⟨horb4, horb4b, hmP₄, _⟩ := galoisOrbit_pair_of_sum_prod 2 (-4) (2 * α) (2 * β) hP₄_irr
    (by simp only [map_neg, map_ofNat]; linear_combination 2 * hab_add)
    (by simp only [map_neg, map_ofNat]; linear_combination 4 * hab_mul)
  let 𝒪₁ : Finset (AlgebraicClosure ℚ) := {iQ 4}
  let 𝒪₂ : Finset (AlgebraicClosure ℚ) := {iQ (-1)}
  let 𝒪₃ : Finset (AlgebraicClosure ℚ) := {2 + α, 2 + β}
  let 𝒪₄ : Finset (AlgebraicClosure ℚ) := {2 * α, 2 * β}
  have hpart : orbitPartition ℚ (Fin 2 → ZMod 5) S = {𝒪₁, 𝒪₂, 𝒪₃, 𝒪₄} := by
    ext 𝒪; rw [mem_orbitPartition_iff, heig]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
        [exact Or.inl horb1; exact Or.inr (Or.inl horb2); exact Or.inr (Or.inr (Or.inl horb3));
         exact Or.inr (Or.inr (Or.inl horb3b)); exact Or.inr (Or.inr (Or.inr horb4));
         exact Or.inr (Or.inr (Or.inr horb4b))]
    · rintro (rfl | rfl | rfl | rfl) <;>
        [exact ⟨iQ 4, Or.inl rfl, horb1⟩; exact ⟨iQ (-1), Or.inr (Or.inl rfl), horb2⟩;
         exact ⟨2 + α, Or.inr (Or.inr (Or.inl rfl)), horb3⟩;
         exact ⟨2 * α, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), horb4⟩]
  have hm1 : orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪₁ = X - C 4 := by
    rw [orbitMinpoly_eq_minpoly_of_mem (hpart ▸ by simp [𝒪₁]) (Finset.mem_singleton_self _)]
    exact minpoly_algebraMap_rat 4
  have hm2 : orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪₂ = X - C (-1) := by
    rw [orbitMinpoly_eq_minpoly_of_mem (hpart ▸ by simp [𝒪₂]) (Finset.mem_singleton_self _)]
    exact minpoly_algebraMap_rat (-1)
  have hm3 : orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪₃ = P₃ := by
    rw [orbitMinpoly_eq_minpoly_of_mem (hpart ▸ by simp [𝒪₃]) (Finset.mem_insert_self _ _)]
    exact hmP₃
  have hm4 : orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪₄ = P₄ := by
    rw [orbitMinpoly_eq_minpoly_of_mem (hpart ▸ by simp [𝒪₄]) (Finset.mem_insert_self _ _)]
    exact hmP₄
  have hc3 : 𝒪₃.card = 2 := Finset.card_pair (fun h ↦ hαβ_ne (add_left_cancel h))
  have hc4 : 𝒪₄.card = 2 := Finset.card_pair (fun h ↦ hαβ_ne (mul_left_cancel₀ (by norm_num) h))
  have hcne : ∀ {A B : Finset (AlgebraicClosure ℚ)}, A.card = 1 → B.card = 2 → A ≠ B :=
    fun hA hB h ↦ by rw [h, hB] at hA; omega
  have hne12 : 𝒪₁ ≠ 𝒪₂ := fun h ↦ by
    have hc := congrArg (fun 𝒪 ↦ (orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪).eval 0) h
    rw [hm1, hm2] at hc; simp at hc; norm_num at hc
  have hne13 : 𝒪₁ ≠ 𝒪₃ := hcne (Finset.card_singleton _) hc3
  have hne14 : 𝒪₁ ≠ 𝒪₄ := hcne (Finset.card_singleton _) hc4
  have hne23 : 𝒪₂ ≠ 𝒪₃ := hcne (Finset.card_singleton _) hc3
  have hne24 : 𝒪₂ ≠ 𝒪₄ := hcne (Finset.card_singleton _) hc4
  have hne34 : 𝒪₃ ≠ 𝒪₄ := fun h ↦ by
    have hc := congrArg (fun 𝒪 ↦ (orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪).eval 0) h
    rw [hm3, hm4] at hc; simp [P₃, P₄, quadPoly] at hc; norm_num at hc
  let eSplit := piFourAlgEquivProd hpart hne12 hne13 hne14 hne23 hne24 hne34
    (fun 𝒪 ↦ ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (Fin 2 → ZMod 5) S 𝒪})
  let sp (f : ℚ[X]) : Ideal ℚ[X] := Ideal.span {f}
  let e1 := (Ideal.quotientEquivAlgOfEq ℚ (congrArg sp hm1)).trans (quotientLinearEquivRat 4)
  let e2 := (Ideal.quotientEquivAlgOfEq ℚ (congrArg sp hm2)).trans (quotientLinearEquivRat (-1))
  let e3 := (Ideal.quotientEquivAlgOfEq ℚ (congrArg sp hm3)).trans
    (quotientQuadLinearEquiv P₃ 2 (-3) (by norm_num) (by simp [P₃, quadPoly, C_ofNat]; ring))
  let e4 := (Ideal.quotientEquivAlgOfEq ℚ (congrArg sp hm4)).trans
    (quotientQuadLinearEquiv P₄ 1 1 (by norm_num) (by simp [P₄, quadPoly, C_ofNat]; ring))
  let eProd := AlgEquiv.prodCongr ((AlgEquiv.prodCongr e1 e2).trans (prodAlgEquivFinTwo ℚ))
    ((AlgEquiv.prodCongr e3 e4).trans
      (prodAlgEquivFinTwo (ℚ[X] ⧸ Ideal.span {(X ^ 2 - 5 : ℚ[X])})))
  refine ⟨⟨(spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar).trans (eSplit.trans eProd)⟩, ?_, ?_⟩
  · rw [finrank_spectralAlgebra_eq_card_eigenvalues ℚ hS hchar,
      card_cayleyEigenvalues_eq_sum_orbitPartition, hpart,
      Finset.sum_insert (by simp [hne12, hne13, hne14]),
      Finset.sum_insert (by simp [hne23, hne24]), Finset.sum_pair hne34, hc3, hc4]
    simp [𝒪₁, 𝒪₂]
  · intro instF
    rw [card_isIdempotentElem_spectralAlgebra ℚ hS hchar, hpart,
      Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Finset.card_insert_of_notMem (by simp [hne23, hne24]),
      Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]; norm_num

/-- Theorem 11.1 (iv): for prime $p \ge 7$ and $k \ge 1$, every character sum
of $\mathrm{Cay}((\mathbb{Z}/p\mathbb{Z})^k, S)$ lies in $\mathbb{Q}(\zeta_p)^+$, which has
degree $(p-1)/2 \ge 3$ over $\mathbb{Q}$, and there exists a Galois orbit whose Wedderburn
summand is isomorphic to $\mathbb{Q}(\zeta_p)^+$ and has degree $> 2$. -/
theorem thm_elem_prime_ge_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let S := elemStandardConnectionSet p k
    let Kplus := NumberField.maximalRealSubfield (CyclotomicField p ℚ)
    (∀ χ : AddChar (Fin k → ZMod p) (CyclotomicField p ℚ), charSum S χ ∈ Kplus) ∧
      Module.finrank ℚ Kplus = (p - 1) / 2 ∧
      3 ≤ (p - 1) / 2 ∧
      ∃ 𝒪 : orbitPartition ℚ (Fin k → ZMod p) S,
        Nonempty ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (Fin k → ZMod p) S 𝒪.1}) ≃ₐ[ℚ] Kplus) ∧
        2 < Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (Fin k → ZMod p) S 𝒪.1}) := by
  classical
  intro _ S Kplus
  have : Fact (1 < p) := ⟨by omega⟩
  have hp2 : 2 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  have hmem : ∀ χ : AddChar (Fin k → ZMod p) (CyclotomicField p ℚ), charSum S χ ∈ Kplus :=
    fun χ ↦ charSum_elem_mem_maximalRealSubfield hp2 χ
  have hfin : Module.finrank ℚ Kplus = (p - 1) / 2 :=
    finrank_maximalRealSubfield_cyclotomicField_prime p hp hp3
  refine ⟨hmem, hfin, by omega, ?_⟩
  let L := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ L :=
    @CyclotomicField.isCyclotomicExtension p inferInstance ℚ _ _
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  let ζ : L := IsCyclotomicExtension.zeta p ℚ L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  let i₀ : Fin k := ⟨0, hk⟩; let a : Fin k → ZMod p := Pi.single i₀ (1 : ZMod p)
  let χ : AddChar (Fin k → ZMod p) L := elemAddChar ζ hζ.pow_eq_one a
  let ev : L := charSum S χ
  have hev_eq : ev = (ζ + ζ⁻¹) + algebraMap ℚ L (2 * ((k : ℚ) - 1)) := by
    dsimp [ev, S, χ]
    rw [charSum_elemStandardConnectionSet_of_odd hp3 hζ.pow_eq_one a,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have ha0 : a i₀ = 1 := by dsimp [a]; rw [Pi.single_eq_same]
    have hconst : ∀ i ∈ Finset.univ.erase i₀, ζ ^ (a i).val + (ζ ^ (a i).val)⁻¹ = (2 : L) :=
      fun i hi ↦ by simp only [a, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, ZMod.val_zero,
        pow_zero, inv_one]; norm_num
    rw [ha0, ZMod.val_one, pow_one, Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub hk]
    simp only [map_mul, map_ofNat, map_sub, map_natCast, map_one]; ring
  let ev₀ : Kplus := ⟨ev, hmem χ⟩
  let E : IntermediateField ℚ Kplus := IntermediateField.adjoin ℚ ({ev₀} : Set Kplus)
  let E' : IntermediateField ℚ L := E.map (IsScalarTower.toAlgHom ℚ Kplus L)
  have hzsum_mem_E' : ζ + ζ⁻¹ ∈ E' := by
    have hev_E' : ev ∈ E' := ⟨ev₀, IntermediateField.subset_adjoin ℚ ({ev₀} : Set Kplus) rfl, rfl⟩
    rw [show ζ + ζ⁻¹ = ev - algebraMap ℚ L (2 * ((k : ℚ) - 1)) by rw [hev_eq]; ring]
    exact sub_mem hev_E' (E'.algebraMap_mem _)
  let zsum : E' := ⟨ζ + ζ⁻¹, hzsum_mem_E'⟩
  have hE'_top : IntermediateField.adjoin E' ({ζ} : Set L) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have h_top : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    have hle : Algebra.adjoin ℚ ({ζ} : Set L) ≤
        (IntermediateField.adjoin E' ({ζ} : Set L)).toSubalgebra.restrictScalars ℚ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin E' ({ζ} : Set L) rfl))
    exact hle (h_top ▸ trivial)
  have hfin_E'L : Module.finrank E' L ≤ 2 := by
    let Q : E'[X] := X ^ 2 - C zsum * X + 1
    have hQ_deg : Q.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans <| by
      simpa only [natDegree_one] using max_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (Nat.zero_le 2)
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun f : E'[X] ↦ f.coeff 2) h0; dsimp only [Q] at hc
      rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_one] at hc; simp at hc
    have hQ_eval : Polynomial.aeval ζ Q = 0 := by
      simp only [Q, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        map_one]
      change ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 0
      have hz0 := hζ.ne_zero hp.ne_zero; field_simp; ring
    rw [← IntermediateField.finrank_top', ← hE'_top,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E' ζ hQ_eval) hQ_ne0).trans hQ_deg
  have hfin_E_eq : Module.finrank ℚ E = Module.finrank ℚ Kplus := by
    have hCM : NumberField.IsCMField L :=
      IsCyclotomicExtension.Rat.isCMField L (S := {p}) ⟨p, Set.mem_singleton _, by omega⟩
    have := hCM.is_quadratic
    have hKL := Algebra.IsQuadraticExtension.finrank_eq_two Kplus L
    have hEE' : Module.finrank ℚ E = Module.finrank ℚ E' :=
      (IntermediateField.equivMap E (IsScalarTower.toAlgHom ℚ Kplus L)).toLinearEquiv.finrank_eq
    have hL1 := hKL ▸ Module.finrank_mul_finrank ℚ Kplus L
    have hL2 := Module.finrank_mul_finrank ℚ E' L
    have hle1 : Module.finrank ℚ E ≤ Module.finrank ℚ Kplus :=
      Submodule.finrank_le E.toSubmodule
    have hle2 : Module.finrank ℚ Kplus ≤ Module.finrank ℚ E' := by nlinarith
    omega
  have hE_top : E = ⊤ := by
    have hsub : E.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hfin_E_eq)
    exact IntermediateField.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ show x ∈ E.toSubmodule from
      hsub ▸ trivial⟩
  have hequiv_Kplus : Nonempty ((ℚ[X] ⧸ Ideal.span {minpoly ℚ ev₀}) ≃ₐ[ℚ] Kplus) := by
    have : FiniteDimensional ℚ Kplus := Module.Finite.of_injective
      (IsScalarTower.toAlgHom ℚ Kplus L).toLinearMap (IsScalarTower.toAlgHom ℚ Kplus L).injective
    have : Algebra.IsAlgebraic ℚ Kplus := Algebra.IsAlgebraic.of_finite ℚ Kplus
    refine ⟨AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ (Ideal.span {minpoly ℚ ev₀}) (Polynomial.aeval ev₀) fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf; rw [map_mul, minpoly.aeval, zero_mul])
      ⟨by rw [injective_iff_map_eq_zero]; intro u hu
          induction u using Submodule.Quotient.induction_on with
          | H f =>
            change Polynomial.aeval ev₀ f = 0 at hu
            change Ideal.Quotient.mk (Ideal.span {minpoly ℚ ev₀}) f = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact minpoly.dvd ℚ ev₀ hu,
       fun x ↦ by
          have hxA : x ∈ Algebra.adjoin ℚ ({ev₀} : Set Kplus) := by
            rw [← IntermediateField.adjoin_toSubalgebra]; exact show x ∈ E from hE_top ▸ trivial
          obtain ⟨f, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ ev₀ ▸ hxA
          exact ⟨Ideal.Quotient.mk _ f, rfl⟩⟩⟩
  let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ψ : AddChar (Fin k → ZMod p) (AlgebraicClosure ℚ) := φ.toMonoidHom.compAddChar χ
  let y : AlgebraicClosure ℚ := charSum S ψ
  have hy_eig : y ∈ cayleyEigenvalues ℚ (Fin k → ZMod p) S :=
    (mem_cayleyEigenvalues_iff ℚ (Fin k → ZMod p) S y).mpr ⟨ψ, rfl⟩
  let embPlus : Kplus →ₐ[ℚ] AlgebraicClosure ℚ := φ.comp (IsScalarTower.toAlgHom ℚ Kplus L)
  have hemb : embPlus ev₀ = y := by
    change φ (charSum S χ) = charSum S ψ; rw [charSum_def, charSum_def, map_sum]; rfl
  let 𝒪 : orbitPartition ℚ (Fin k → ZMod p) S :=
    ⟨galoisOrbit ℚ y, mem_orbitPartition_iff.mpr ⟨y, hy_eig, rfl⟩⟩
  have hmin_eq : orbitMinpoly ℚ (Fin k → ZMod p) S 𝒪.1 = minpoly ℚ ev₀ := by
    rw [orbitMinpoly_eq_minpoly_of_mem 𝒪.2 (self_mem_galoisOrbit ℚ y), ← hemb,
      minpoly.algHom_eq embPlus embPlus.injective ev₀]
  let e_quot := (Ideal.quotientEquivAlgOfEq ℚ
    (congrArg (fun f : ℚ[X] ↦ Ideal.span {f}) hmin_eq)).trans hequiv_Kplus.some
  refine ⟨𝒪, ⟨e_quot⟩, ?_⟩; rw [e_quot.toLinearEquiv.finrank_eq, hfin]; omega

end Classification

/-! ### Section 16: Companion Paper Quotient and Product vs. Sum Comparison -/

section CompanionPaper

/-- Section 16: for a positive odd squarefree integer $n$,
$\varphi(n) = 2^{\omega(n)} \prod_{p \mid n} (p - 1)/2$. -/
theorem totient_eq_two_pow_primeFactors_card_mul {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hsq : Squarefree n) :
    n.totient = 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) / 2 := by
  rw [Nat.totient_eq_prod_factorization hn.ne', Finsupp.prod, Nat.support_factorization]
  have hterm : ∀ p ∈ n.primeFactors,
      p ^ (n.factorization p - 1) * (p - 1) = 2 * ((p - 1) / 2) := fun p hp ↦ by
    have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp_le1 := hsq.natFactorization_le_one p
    have hp_ne0 : n.factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    have hp_eq1 : n.factorization p = 1 := by omega
    obtain ⟨m, hm⟩ := hp_odd
    rw [hp_eq1, Nat.sub_self, pow_zero, one_mul]; omega
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

/-- Section 16: quotient form $\varphi(n) / 2^{\omega(n)} =
\prod_{p \mid n} (p - 1)/2$ for positive odd squarefree $n$. -/
theorem totient_div_two_pow_primeFactors_card {n : ℕ} (hn : 0 < n) (hodd : Odd n)
    (hsq : Squarefree n) :
    n.totient / 2 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, (p - 1) / 2 := by
  rw [totient_eq_two_pow_primeFactors_card_mul hn hodd hsq, Nat.mul_div_right _ (by positivity)]

/-- Section 16: on $C_5 = \mathrm{Cay}(\mathbb{Z}/5\mathbb{Z},
\{1, -1\})$, $\mathcal{A}_\mathbb{Q}(C_5) \simeq_a[\mathbb{Q}] \mathbb{Q} \times
\mathbb{Q}[X]/(X^2 + X - 1)$ has dimension $\sum_{\mathcal{O}} [L_{\mathcal{O}} : \mathbb{Q}] =
1 + 2 = 3$, whereas $\prod_{\mathcal{O}} [L_{\mathcal{O}} : \mathbb{Q}] = 1 \cdot 2 = 2 \ne 3$. -/
theorem companion_product_vs_sum_C5 :
    let S : Finset (ZMod 5) := {(1 : ZMod 5), -1}
    ∑ 𝒪 ∈ orbitPartition ℚ (ZMod 5) S, (orbitMinpoly ℚ (ZMod 5) S 𝒪).natDegree = 3 ∧
      ∏ 𝒪 ∈ orbitPartition ℚ (ZMod 5) S, (orbitMinpoly ℚ (ZMod 5) S 𝒪).natDegree = 2 ∧
      ∏ 𝒪 ∈ orbitPartition ℚ (ZMod 5) S, (orbitMinpoly ℚ (ZMod 5) S 𝒪).natDegree ≠
        Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 5)))) := by
  intro S
  have h1ne : (1 : ZMod 5) ≠ -1 := by decide
  have hS : IsSymmetricConnectionSet (S : Set (ZMod 5)) := by
    refine ⟨by decide, Set.ext fun x ↦ ?_⟩
    simp only [S, Set.mem_neg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact (by decide : ∀ y : ZMod 5, (-y = 1 ∨ -y = -1) ↔ (y = 1 ∨ y = -1)) x
  classical
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card (ZMod 5)) := by
    rw [ringChar.eq_zero, ZMod.card]; decide
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure 5 (by decide)
  obtain ⟨hinv1, hinv2, _, hab_add, hab_mul, _, _, hαβ_ne⟩ := five_roots_relations hζ
  let α : AlgebraicClosure ℚ := ζ + ζ⁻¹; let β : AlgebraicClosure ℚ := ζ ^ 2 + (ζ ^ 2)⁻¹
  let iQ : ℚ →+* AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  have hroots5 : ∀ z : AlgebraicClosure ℚ, z ^ 5 = 1 →
      z = 1 ∨ z = ζ ∨ z = ζ ^ 2 ∨ z = ζ ^ 3 ∨ z = ζ ^ 4 := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := pow_eq_one_mem_image_isPrimitiveRoot (by decide) hζ hz
    interval_cases j <;> simp
  have hneg1 : ∀ χ : AddChar (ZMod 5) (AlgebraicClosure ℚ), χ (-1) = (χ 1)⁻¹ := fun χ ↦
    eq_inv_of_mul_eq_one_right
      (by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])
  have heig : cayleyEigenvalues ℚ (ZMod 5) S = {iQ 2, α, β} := by
    ext y; rw [mem_cayleyEigenvalues_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨χ, rfl⟩; rw [charSum_def, Finset.sum_pair h1ne, hneg1 χ]
      have hpow5 : (χ 1) ^ 5 = 1 := by simpa [ZMod.card] using addChar_apply_pow_card_eq_one χ 1
      rcases hroots5 (χ 1) hpow5 with h | h | h | h | h
      · left; rw [h]; simp [iQ]; norm_num
      · right; left; rw [h]
      · right; right; rw [h]
      · right; right; rw [h, ← hinv2, inv_inv, add_comm]
      · right; left; rw [h, ← hinv1, inv_inv, add_comm]
    · have mk_char : ∀ j : ℕ, ∃ χ : AddChar (ZMod 5) (AlgebraicClosure ℚ), χ 1 = ζ ^ j := fun j ↦
        ⟨{ toFun := fun x ↦ (ζ ^ j) ^ x.val, map_zero_eq_one' := by simp
           map_add_eq_mul' := fun a b ↦ by
             have h5 : (ζ ^ j) ^ 5 = 1 := by
               rw [← pow_mul, mul_comm j 5, pow_mul, hζ.pow_eq_one, one_pow]
             rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 5) h5, pow_add] },
         by simp [show (1 : ZMod 5).val = 1 from rfl]⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨0, by rw [charSum_zero_eq_card, Finset.card_pair h1ne]; simp [iQ]⟩
      · obtain ⟨χ, hχ1⟩ := mk_char 1
        exact ⟨χ, by rw [charSum_def, Finset.sum_pair h1ne, hneg1 χ, hχ1, pow_one]⟩
      · obtain ⟨χ, hχ1⟩ := mk_char 2
        exact ⟨χ, by rw [charSum_def, Finset.sum_pair h1ne, hneg1 χ, hχ1]⟩
  let P₅ := quadPoly 1 (-1)
  have hP₅_irr : Irreducible P₅ := irreducible_quad_five (quadPoly_natDegree 1 (-1))
    ⟨2, 1, fun r hr ↦ by simp [P₅, quadPoly] at hr; linear_combination 4 * hr⟩
  have horb1 : galoisOrbit ℚ (iQ 2) = {iQ 2} := galoisOrbit_singleton_rat 2
  obtain ⟨horb2, horb2b, _, _⟩ := galoisOrbit_pair_of_sum_prod 1 (-1) α β hP₅_irr
    (by simp only [map_neg, map_one]; exact hab_add)
    (by simp only [map_neg, map_one]; exact hab_mul)
  let 𝒪₁ : Finset (AlgebraicClosure ℚ) := {iQ 2}
  let 𝒪₂ : Finset (AlgebraicClosure ℚ) := {α, β}
  have hpart : orbitPartition ℚ (ZMod 5) S = {𝒪₁, 𝒪₂} := by
    ext 𝒪; rw [mem_orbitPartition_iff, heig]; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;>
        [exact Or.inl horb1; exact Or.inr horb2; exact Or.inr horb2b]
    · rintro (rfl | rfl) <;>
        [exact ⟨iQ 2, Or.inl rfl, horb1⟩; exact ⟨α, Or.inr (Or.inl rfl), horb2⟩]
  have hne12 : 𝒪₁ ≠ 𝒪₂ := fun h ↦ by
    have hc := congrArg Finset.card h; rw [Finset.card_singleton, Finset.card_pair hαβ_ne] at hc
    omega
  have hd1 : (orbitMinpoly ℚ (ZMod 5) S 𝒪₁).natDegree = 1 := by
    rw [natDegree_orbitMinpoly_eq_card hchar (hpart ▸ by simp [𝒪₁]), Finset.card_singleton]
  have hd2 : (orbitMinpoly ℚ (ZMod 5) S 𝒪₂).natDegree = 2 := by
    rw [natDegree_orbitMinpoly_eq_card hchar (hpart ▸ by simp [𝒪₂]), Finset.card_pair hαβ_ne]
  have hsum : ∑ 𝒪 ∈ orbitPartition ℚ (ZMod 5) S, (orbitMinpoly ℚ (ZMod 5) S 𝒪).natDegree = 3 := by
    rw [hpart, Finset.sum_pair hne12, hd1, hd2]
  have hprod : ∏ 𝒪 ∈ orbitPartition ℚ (ZMod 5) S, (orbitMinpoly ℚ (ZMod 5) S 𝒪).natDegree =
      2 := by rw [hpart, Finset.prod_pair hne12, hd1, hd2]; norm_num
  have hdim : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 5)))) = 3 := by
    rw [finrank_spectralAlgebra_eq_card_eigenvalues ℚ hS hchar,
      card_cayleyEigenvalues_eq_sum_orbitPartition, hpart, Finset.sum_pair hne12,
      Finset.card_singleton, Finset.card_pair hαβ_ne]
  exact ⟨hsum, hprod, by rw [hprod, hdim]; decide⟩

end CompanionPaper

end Papers.arxiv_2609_09222
