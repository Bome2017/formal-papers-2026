module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23595.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh–Fourier Analysis on the Hypercube

Walsh–Fourier analysis on $\Omega = 2^{[n]}$ (`Finset (Fin n)`) for Peter Keevash's paper
*On Kahn's flow conjecture* (`arXiv:2609.23595`). All proofs use only standard Lean axioms.

## Main results
- Expectation and covariance linearity, symmetries, indicator and coordinate expectations.
- Characters `chi`, orthogonality, `fourier_inversion`, `plancherel`, `parseval`, `hadamardMatrix`.
- Monomial expansion `monomial_expansion`, `fourierCoeff_monomial`, antipodal/Boolean identities.
- Conditional expectation `condExpectOn`, junta Fourier characterization, and flip-energy lemmas.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators Matrix

variable {n : ℕ}

private lemma two_pow_pos (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
private lemma two_pow_ne_zero (m : ℕ) : (2 : ℝ) ^ m ≠ 0 := ne_of_gt (two_pow_pos m)

/-! ### Expectation and Covariance Linearity -/

/-- The uniform expectation of a constant function equals that constant. -/
lemma expect_const (c : ℝ) : expect (fun _ : Finset (Fin n) => c) = c := by
  rw [expect_def, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; exact mul_div_cancel_left₀ c (two_pow_ne_zero n)

/-- The uniform expectation of the zero function is zero. -/
@[simp] lemma expect_zero : expect (fun _ : Finset (Fin n) => (0 : ℝ)) = 0 := expect_const 0
/-- Uniform expectation is additive. -/
lemma expect_add (f g : Finset (Fin n) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  simp only [expect_def, Finset.sum_add_distrib, add_div]
/-- Uniform expectation preserves subtraction. -/
lemma expect_sub (f g : Finset (Fin n) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp only [expect_def, Finset.sum_sub_distrib, sub_div]
/-- Uniform expectation preserves negation. -/
lemma expect_neg (f : Finset (Fin n) → ℝ) : expect (fun x => -f x) = -expect f := by
  simp only [expect_def, Finset.sum_neg_distrib, neg_div]
/-- Uniform expectation pulls out scalar factors. -/
lemma expect_smul (c : ℝ) (f : Finset (Fin n) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  simp only [expect_def, ← Finset.mul_sum, mul_div_assoc]
/-- Uniform expectation commutes with finite sums. -/
lemma expect_sum {ι : Type*} (s : Finset ι) (F : ι → Finset (Fin n) → ℝ) :
    expect (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, expect (F i) := by
  simp only [expect_def, Finset.sum_div]; rw [Finset.sum_comm]
/-- A pointwise nonnegative function has nonnegative uniform expectation. -/
lemma expect_nonneg {f : Finset (Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expect f := by
  rw [expect_def]; exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (le_of_lt (two_pow_pos n))
/-- Uniform expectation is monotone with respect to pointwise order. -/
lemma expect_mono {f g : Finset (Fin n) → ℝ} (h : ∀ x, f x ≤ g x) : expect f ≤ expect g := by
  rw [expect_def, expect_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (le_of_lt (two_pow_pos n))
/-- Uniform expectation is invariant under any bijection of the hypercube. -/
lemma expect_comp_equiv (e : Finset (Fin n) ≃ Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    expect (fun x => f (e x)) = expect f := by
  simp only [expect_def]; congr 1; exact Equiv.sum_comp e f
/-- Uniform expectation is invariant under taking complements. -/
lemma expect_comp_compl (f : Finset (Fin n) → ℝ) : expect (fun x => f xᶜ) = expect f :=
  expect_comp_equiv (Function.Involutive.toPerm compl compl_compl) f
/-- Uniform expectation is invariant under symmetric difference with a fixed set. -/
lemma expect_comp_symmDiff (T : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    expect (fun x => f (symmDiff x T)) = expect f :=
  expect_comp_equiv (Function.Involutive.toPerm (fun x => symmDiff x T)
    (fun x => symmDiff_symmDiff_cancel_right T x)) f

/-- The uniform expectation of an indicator function equals the normalized cardinality. -/
lemma expect_indicator (A : Finset (Finset (Fin n))) :
    expect (indicator A) = (A.card : ℝ) / (2 : ℝ) ^ n := by simp [expect_def, indicator_apply]

/-- Each coordinate indicator has uniform expectation $1/2$. -/
lemma expect_coordIndicator (i : Fin n) : expect (coordIndicator i) = 1 / 2 := by
  have h2 := expect_add (coordIndicator i) (fun x => coordIndicator i (symmDiff x {i}))
  rw [expect_comp_symmDiff, show (fun x : Finset (Fin n) =>
      coordIndicator i x + coordIndicator i (symmDiff x {i})) = fun _ => (1 : ℝ) from
    funext fun x => by by_cases hi : i ∈ x <;> simp [coordIndicator_apply, Finset.mem_symmDiff, hi],
    expect_const] at h2
  linarith

/-- Uniform covariance is symmetric. -/
lemma cov_comm (f g : Finset (Fin n) → ℝ) : cov f g = cov g f := by simp only [cov_def, mul_comm]
/-- Uniform covariance is additive in its first argument. -/
lemma cov_add_left (f₁ f₂ g : Finset (Fin n) → ℝ) :
    cov (fun x => f₁ x + f₂ x) g = cov f₁ g + cov f₂ g := by
  simp only [cov_def, add_mul, expect_add]; ring
/-- Uniform covariance is additive in its second argument. -/
lemma cov_add_right (f g₁ g₂ : Finset (Fin n) → ℝ) :
    cov f (fun x => g₁ x + g₂ x) = cov f g₁ + cov f g₂ := by
  rw [cov_comm, cov_add_left, cov_comm, cov_comm g₂]
/-- Uniform covariance pulls out scalars in its first argument. -/
lemma cov_smul_left (c : ℝ) (f g : Finset (Fin n) → ℝ) :
    cov (fun x => c * f x) g = c * cov f g := by simp only [cov_def, mul_assoc, expect_smul]; ring
/-- Uniform covariance pulls out scalars in its second argument. -/
lemma cov_smul_right (c : ℝ) (f g : Finset (Fin n) → ℝ) :
    cov f (fun x => c * g x) = c * cov f g := by rw [cov_comm, cov_smul_left, cov_comm]
/-- Adding a constant to the first argument does not change covariance. -/
lemma cov_add_const_left (c : ℝ) (f g : Finset (Fin n) → ℝ) :
    cov (fun x => f x + c) g = cov f g := by
  rw [cov_add_left]; simp only [cov_def, expect_smul, expect_const]; ring
/-- Adding a constant to the second argument does not change covariance. -/
lemma cov_add_const_right (c : ℝ) (f g : Finset (Fin n) → ℝ) :
    cov f (fun x => g x + c) = cov f g := by rw [cov_comm, cov_add_const_left, cov_comm]

/-- Explicit cardinality formula for the covariance of two family indicators. -/
lemma cov_indicator (F G : Finset (Finset (Fin n))) :
    cov (indicator F) (indicator G) =
      ((F ∩ G).card : ℝ) / (2 : ℝ) ^ n -
        ((F.card : ℝ) / (2 : ℝ) ^ n) * ((G.card : ℝ) / (2 : ℝ) ^ n) := by
  rw [cov_def, expect_indicator, expect_indicator,
    show (fun x => indicator F x * indicator G x) = indicator (F ∩ G) from funext fun x => by
      by_cases hF : x ∈ F <;> by_cases hG : x ∈ G <;> simp [indicator_apply, hF, hG],
    expect_indicator]

/-! ### Walsh–Fourier Characters, Inversion, Plancherel, and Parseval -/

/-- The Walsh–Fourier character is symmetric in its two set arguments. -/
lemma chi_comm (S x : Finset (Fin n)) : chi S x = chi x S := by simp [chi_apply, Finset.inter_comm]
/-- The character indexed by the empty set is identically $1$. -/
lemma chi_empty_left (x : Finset (Fin n)) : chi ∅ x = 1 := by simp [chi_apply]
/-- Every character evaluates to $1$ at the empty set. -/
lemma chi_empty_right (S : Finset (Fin n)) : chi S ∅ = 1 := by simp [chi_apply]
/-- Every Walsh–Fourier character squares to $1$. -/
lemma chi_mul_self (S x : Finset (Fin n)) : chi S x * chi S x = 1 := by
  simp [chi_apply, ← pow_add, ← two_mul, pow_mul]
/-- The square of a Walsh–Fourier character is $1$. -/
lemma chi_sq (S x : Finset (Fin n)) : chi S x ^ 2 = 1 := by rw [sq, chi_mul_self]

private lemma card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have hU : (symmDiff A B).card = (A \ B).card + (B \ A).card :=
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  omega

/-- Characters are multiplicative with respect to symmetric difference in the index. -/
lemma chi_symmDiff_left (S T x : Finset (Fin n)) : chi (symmDiff S T) x = chi S x * chi T x := by
  simp only [chi_apply, ← pow_add]
  have hinter : symmDiff S T ∩ x = symmDiff (S ∩ x) (T ∩ x) := by
    ext i; simp [Finset.mem_symmDiff]; tauto
  rw [hinter, ← card_symmDiff_add_two_mul_inter (S ∩ x) (T ∩ x), pow_add, pow_mul]; norm_num

/-- Characters are multiplicative with respect to symmetric difference in the input. -/
lemma chi_symmDiff_right (S x y : Finset (Fin n)) : chi S (symmDiff x y) = chi S x * chi S y := by
  rw [chi_comm, chi_symmDiff_left, chi_comm x, chi_comm y]

/-- Evaluating a character at the complement multiplies it by $(-1)^{|S|}$. -/
lemma chi_compl_right (S x : Finset (Fin n)) : chi S xᶜ = (-1 : ℝ) ^ S.card * chi S x := by
  have hcard : (S ∩ xᶜ).card + (S ∩ x).card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).2) (Finset.mem_inter.mp h2).2
  rw [chi_apply, chi_apply, ← hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Multiplying $\chi_T$ by the top character $\chi_{[n]}$ yields $\chi_{\overline{T}}$. -/
lemma chi_univ_mul (T x : Finset (Fin n)) : chi Finset.univ x * chi T x = chi Tᶜ x := by
  rw [← chi_symmDiff_left]; congr 1; ext i; simp [Finset.mem_symmDiff]

/-- The uniform expectation of $\chi_S$ is $1$ if $S = \emptyset$ and $0$ otherwise. -/
lemma expect_chi (S : Finset (Fin n)) : expect (chi S) = if S = ∅ then 1 else 0 := by
  split_ifs with hS
  · subst hS; rw [show chi (∅ : Finset (Fin n)) = fun _ => 1 from funext chi_empty_left,
      expect_const]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg : chi S {i} = -1 := by rw [chi_apply, Finset.inter_singleton_of_mem hi]; simp
    have heq := expect_comp_symmDiff {i} (chi S)
    rw [show (fun x => chi S (symmDiff x {i})) = fun x => chi S {i} * chi S x from
      funext fun x => by rw [chi_symmDiff_right, mul_comm], expect_smul, hneg] at heq
    linarith

/-- Orthogonality of Walsh–Fourier characters under uniform expectation. -/
lemma expect_chi_mul_chi (S T : Finset (Fin n)) :
    expect (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  rw [show (fun x => chi S x * chi T x) = chi (symmDiff S T) from
      funext fun x => (chi_symmDiff_left S T x).symm, expect_chi]
  simp [show (symmDiff S T = ∅) ↔ S = T by rw [← Finset.bot_eq_empty, symmDiff_eq_bot]]

/-- Walsh–Fourier inversion formula on the discrete hypercube. -/
lemma fourier_inversion (f : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  have h1 : ∑ S : Finset (Fin n), fourierCoeff f S * chi S x =
      expect (fun y => f y * ∑ S : Finset (Fin n), chi S y * chi S x) := by
    simp only [fourierCoeff_def, expect_def, Finset.sum_div, Finset.sum_mul, div_mul_eq_mul_div]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ y : Finset (Fin n),
      ∑ S : Finset (Fin n), chi S y * chi S x = if y = x then (2 : ℝ) ^ n else 0 := fun y => by
    have hsum : (∑ S : Finset (Fin n), chi S y * chi S x) / (2 : ℝ) ^ n =
        if y = x then 1 else 0 := by
      simpa only [expect_def, chi_comm y, chi_comm x] using expect_chi_mul_chi y x
    have hmul := congrArg (· * (2 : ℝ) ^ n) hsum
    rw [div_mul_cancel₀ _ (two_pow_ne_zero n)] at hmul
    simpa [ite_mul] using hmul
  rw [h1]; simp only [h2, mul_ite, mul_zero, expect_def, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact (mul_div_cancel_right₀ (f x) (two_pow_ne_zero n)).symm

/-- Plancherel's identity on the discrete hypercube. -/
lemma plancherel (f g : Finset (Fin n) → ℝ) :
    expect (fun x => f x * g x) = ∑ S : Finset (Fin n), fourierCoeff f S * fourierCoeff g S := by
  rw [show (fun x => f x * g x) =
      fun x => ∑ S : Finset (Fin n), fourierCoeff f S * (g x * chi S x) from funext fun x => by
    conv_lhs => rw [fourier_inversion f x]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, expect_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [expect_smul, ← fourierCoeff_def]

/-- Parseval's identity on the discrete hypercube. -/
lemma parseval (f : Finset (Fin n) → ℝ) :
    expect (fun x => f x ^ 2) = ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
  simpa only [sq] using plancherel f f

/-- The empty-set Fourier coefficient equals the uniform expectation. -/
@[simp] lemma fourierCoeff_empty (f : Finset (Fin n) → ℝ) : fourierCoeff f ∅ = expect f := by
  simp [fourierCoeff_def]
/-- Fourier coefficients are additive. -/
lemma fourierCoeff_add (f g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  simp only [fourierCoeff_def, add_mul, expect_add]
/-- Fourier coefficients preserve subtraction. -/
lemma fourierCoeff_sub (f g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x - g x) S = fourierCoeff f S - fourierCoeff g S := by
  simp only [fourierCoeff_def, sub_mul, expect_sub]
/-- Fourier coefficients are homogeneous. -/
lemma fourierCoeff_smul (c : ℝ) (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  simp only [fourierCoeff_def, mul_assoc, expect_smul]
/-- The Fourier coefficients of a character $\chi_S$ form a Kronecker delta at $S$. -/
lemma fourierCoeff_chi (S T : Finset (Fin n)) :
    fourierCoeff (chi S) T = if S = T then 1 else 0 := by rw [fourierCoeff_def, expect_chi_mul_chi]
/-- Multiplying by $\chi_{[n]}$ complements the Fourier index. -/
lemma fourierCoeff_mul_chi_univ (φ : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (fun x => chi Finset.univ x * φ x) T = fourierCoeff φ Tᶜ := by
  simp only [fourierCoeff_def]; congr 1; ext x; rw [← chi_univ_mul]; ring

/-! ### Walsh–Hadamard Matrix -/

/-- The Walsh–Hadamard matrix is symmetric. -/
lemma hadamardMatrix_transpose (m : ℕ) : (hadamardMatrix m)ᵀ = hadamardMatrix m := by
  ext x S; rw [Matrix.transpose_apply, hadamardMatrix_apply, hadamardMatrix_apply, chi_comm]

/-- The Walsh–Hadamard matrix is an involution: $H^2 = I$. -/
lemma hadamardMatrix_mul_self (m : ℕ) : hadamardMatrix m * hadamardMatrix m = 1 := by
  ext x y; simp only [Matrix.mul_apply, hadamardMatrix_apply, Matrix.one_apply]
  have hsq : (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * (Real.sqrt ((2 : ℝ) ^ m))⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (two_pow_pos m))]
  have hfac : ∀ S : Finset (Fin m),
      (Real.sqrt ((2 : ℝ) ^ m))⁻¹ * chi S x * ((Real.sqrt ((2 : ℝ) ^ m))⁻¹ * chi y S) =
        ((2 : ℝ) ^ m)⁻¹ * (chi x S * chi y S) := fun S => by rw [chi_comm S x, ← hsq]; ring
  simp_rw [hfac, ← Finset.mul_sum, ← div_eq_inv_mul]
  simpa only [expect_def] using expect_chi_mul_chi x y

/-- $H H^{\mathsf{T}} = I$ for the Walsh–Hadamard matrix. -/
lemma hadamardMatrix_mul_transpose (m : ℕ) : hadamardMatrix m * (hadamardMatrix m)ᵀ = 1 := by
  rw [hadamardMatrix_transpose, hadamardMatrix_mul_self]
/-- $H^{\mathsf{T}} H = I$ for the Walsh–Hadamard matrix. -/
lemma hadamardMatrix_transpose_mul (m : ℕ) : (hadamardMatrix m)ᵀ * hadamardMatrix m = 1 := by
  rw [hadamardMatrix_transpose, hadamardMatrix_mul_self]

/-! ### Monomial Fourier Expansion -/

private lemma prod_chi_singleton (T x : Finset (Fin n)) : ∏ i ∈ T, chi {i} x = chi T x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, ← chi_symmDiff_left]; congr 1; ext j
    by_cases hja : j = a <;> simp [Finset.mem_symmDiff, hja, ha]

/-- Walsh–Fourier expansion of the monomial $M_S(x) = 1_{\{S \subseteq x\}}$. -/
lemma monomial_expansion (S x : Finset (Fin n)) :
    monomial S x =
      (2 : ℝ) ^ (-(S.card : ℤ)) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * chi T x := by
  have hprod1 : ∏ i ∈ S, (1 - chi {i} x) = (2 : ℝ) ^ S.card * monomial S x := by
    have hterm : ∀ i : Fin n, 1 - chi {i} x = if i ∈ x then 2 else 0 := fun i => by
      by_cases hi : i ∈ x
      · rw [chi_apply, Finset.inter_comm, Finset.inter_singleton_of_mem hi]; simp [hi]; norm_num
      · rw [chi_apply, Finset.disjoint_iff_inter_eq_empty.mp
          (Finset.disjoint_singleton_left.mpr hi)]; simp [hi]
    simp_rw [hterm]
    by_cases hSx : S ⊆ x
    · rw [show ∏ i ∈ S, (if i ∈ x then (2 : ℝ) else 0) = ∏ _i ∈ S, (2 : ℝ) from
        Finset.prod_congr rfl fun i hi => by simp [hSx hi]]
      simp [monomial_apply, hSx]
    · obtain ⟨i, hiS, hix⟩ := Finset.not_subset.mp hSx
      rw [Finset.prod_eq_zero hiS (by simp [hix])]; simp [monomial_apply, hSx]
  have hprod2 : ∏ i ∈ S, (1 - chi {i} x) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * chi T x := by
    rw [show ∏ i ∈ S, (1 - chi {i} x) = ∏ i ∈ S, ((-chi {i} x) + 1) from
      Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_add]
    exact Finset.sum_congr rfl fun T _ => by
      simp only [Finset.prod_const_one, mul_one, Finset.prod_neg, prod_chi_singleton]
  rw [← hprod2, hprod1, ← mul_assoc, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (two_pow_ne_zero S.card), one_mul]

/-- Explicit Fourier coefficients of the monomial $M_S$. -/
lemma fourierCoeff_monomial (S T : Finset (Fin n)) :
    fourierCoeff (monomial S) T =
      if T ⊆ S then (2 : ℝ) ^ (-(S.card : ℤ)) * (-1 : ℝ) ^ T.card else 0 := by
  have h : fourierCoeff (monomial S) T = (2 : ℝ) ^ (-(S.card : ℤ)) *
      ∑ R ∈ S.powerset, (-1 : ℝ) ^ R.card * fourierCoeff (chi R) T := by
    rw [fourierCoeff_def, show (fun x => monomial S x * chi T x) =
      fun x => (2 : ℝ) ^ (-(S.card : ℤ)) *
        ∑ R ∈ S.powerset, ((-1 : ℝ) ^ R.card * (chi R x * chi T x)) from funext fun x => by
      rw [monomial_expansion S x, mul_assoc, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring, expect_smul, expect_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [expect_smul, fourierCoeff_def]
  rw [h]; simp_rw [fourierCoeff_chi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_powerset]
  split_ifs <;> ring

/-! ### Boolean and Antipodal Functions -/

/-- A Boolean function equals the indicator of its support family. -/
lemma IsBoolValued.eq_indicator_supportFamily {f : Finset (Fin n) → ℝ} (hf : IsBoolValued f) :
    f = indicator (supportFamily f) := funext fun x => by
  rcases isBoolValued_iff.mp hf x with h | h <;> simp [indicator_apply, mem_supportFamily, h]

/-- A Boolean function is monotone iff its support family is an upper set. -/
lemma IsBoolValued.monotone_iff_isUpperSet_supportFamily {f : Finset (Fin n) → ℝ}
    (hf : IsBoolValued f) :
    Monotone f ↔ IsUpperSet (supportFamily f : Set (Finset (Fin n))) := by
  have hfb := isBoolValued_iff.mp hf
  refine ⟨fun hmono x y hxy hx => ?_, fun hup x y hxy => ?_⟩
  · simp only [Finset.mem_coe, mem_supportFamily] at hx ⊢
    have : (1 : ℝ) ≤ f y := hx ▸ hmono hxy
    rcases hfb y with h | h <;> linarith
  · rcases hfb x with h | h
    · rcases hfb y with hy | hy <;> linarith
    · have hy := hup hxy (show x ∈ (supportFamily f : Set _) by simp [mem_supportFamily, h])
      simp only [Finset.mem_coe, mem_supportFamily] at hy; linarith

/-- A Boolean function is antipodal iff its support family is self-dual. -/
lemma IsBoolValued.isBoolAntipodal_iff_dualFamily_eq {g : Finset (Fin n) → ℝ}
    (hg : IsBoolValued g) :
    IsBoolAntipodal g ↔ dualFamily (supportFamily g) = supportFamily g := by
  have hgb := isBoolValued_iff.mp hg
  simp only [isBoolAntipodal_iff, Finset.ext_iff, mem_dualFamily, mem_supportFamily]
  constructor <;> intro h x <;> have hx := h x <;>
    rcases hgb x with h0 | h0 <;> rcases hgb xᶜ with hc | hc <;> simp_all

/-- No Boolean antipodal function exists on the $0$-dimensional hypercube. -/
lemma IsBoolAntipodal.n_pos {g : Finset (Fin n) → ℝ} (hg : IsBoolValued g)
    (hant : IsBoolAntipodal g) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  have h1 := isBoolAntipodal_iff.mp hant ∅
  rw [show (∅ : Finset (Fin 0))ᶜ = ∅ from by ext i; exact Fin.elim0 i] at h1
  rcases isBoolValued_iff.mp hg ∅ with h0 | h0 <;> linarith

/-- Every Boolean antipodal function has uniform expectation $1/2$. -/
lemma IsBoolAntipodal.expect_eq_half {g : Finset (Fin n) → ℝ} (hant : IsBoolAntipodal g) :
    expect g = 1 / 2 := by
  have h2 := expect_add g (fun x => g xᶜ)
  rw [expect_comp_compl, show (fun x => g x + g xᶜ) = fun _ => (1 : ℝ) from
    funext (isBoolAntipodal_iff.mp hant), expect_const] at h2; linarith

/-- The support family of a Boolean antipodal function has cardinality $2^{n-1}$. -/
lemma IsBoolAntipodal.card_supportFamily {g : Finset (Fin n) → ℝ} (hg : IsBoolValued g)
    (hant : IsBoolAntipodal g) : 2 * (supportFamily g).card = 2 ^ n := by
  have hexp : ((supportFamily g).card : ℝ) / (2 : ℝ) ^ n = 1 / 2 := by
    rw [← expect_indicator, ← hg.eq_indicator_supportFamily]; exact hant.expect_eq_half
  have hreal : (2 : ℝ) * ((supportFamily g).card : ℝ) = (2 : ℝ) ^ n := by
    have := two_pow_ne_zero n; field_simp at hexp; linarith
  exact_mod_cast hreal

/-- For Boolean antipodal $g$, the non-empty Fourier weights sum to $1/4$. -/
lemma IsBoolAntipodal.sum_nonempty_fourierCoeff_sq {g : Finset (Fin n) → ℝ} (hg : IsBoolValued g)
    (hant : IsBoolAntipodal g) :
    ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))), fourierCoeff g T ^ 2 = 1 / 4 := by
  have hpars : ∑ T : Finset (Fin n), fourierCoeff g T ^ 2 = 1 / 2 := by
    rw [← parseval, show (fun x => g x ^ 2) = g from funext fun x => by
      rcases isBoolValued_iff.mp hg x with h | h <;> simp [h], hant.expect_eq_half]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n))), fourierCoeff_empty,
    hant.expect_eq_half, show Finset.univ.erase (∅ : Finset (Fin n)) =
      Finset.univ.filter (· ≠ (∅ : Finset (Fin n))) from by ext T; simp [Finset.mem_erase]] at hpars
  linarith

/-- Decomposition $h(x) = h_+(x) - h_+(\overline{x})$ of an antipodal function. -/
lemma IsAntipodal.eq_posPart_sub_compl {h : Finset (Fin n) → ℝ} (hh : IsAntipodal h)
    (x : Finset (Fin n)) : h x = posPart h x - posPart h xᶜ := by
  rw [posPart_apply, posPart_apply, isAntipodal_iff.mp hh x]
  rcases le_total (h x) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
  · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring

/-- Fourier coefficients of an antipodal function in terms of its positive part. -/
lemma IsAntipodal.fourierCoeff_eq {h : Finset (Fin n) → ℝ} (hh : IsAntipodal h)
    (T : Finset (Fin n)) :
    fourierCoeff h T = (1 - (-1 : ℝ) ^ T.card) * fourierCoeff (posPart h) T := by
  conv_lhs => rw [show h = fun x => posPart h x - posPart h xᶜ from funext hh.eq_posPart_sub_compl]
  rw [fourierCoeff_sub, show fourierCoeff (fun x => posPart h xᶜ) T =
      (-1 : ℝ) ^ T.card * fourierCoeff (posPart h) T by
    rw [fourierCoeff_def, ← expect_comp_compl (fun x => posPart h xᶜ * chi T x),
      show (fun x => posPart h xᶜᶜ * chi T xᶜ) =
        fun x => (-1 : ℝ) ^ T.card * (posPart h x * chi T x) from funext fun x => by
        rw [compl_compl, chi_compl_right]; ring, expect_smul, fourierCoeff_def]]
  ring

/-- Every antipodal function has zero mean (empty Fourier coefficient). -/
lemma IsAntipodal.fourierCoeff_empty {h : Finset (Fin n) → ℝ} (hh : IsAntipodal h) :
    fourierCoeff h ∅ = 0 := by rw [hh.fourierCoeff_eq ∅]; norm_num

/-- For antipodal $h$, $\mathbb{E}[h^2] = 2 \mathbb{E}[h_+^2]$. -/
lemma IsAntipodal.expect_sq_eq_two_mul_expect_posPart_sq {h : Finset (Fin n) → ℝ}
    (hh : IsAntipodal h) :
    expect (fun x => h x ^ 2) = 2 * expect (fun x => posPart h x ^ 2) := by
  rw [show (fun x => h x ^ 2) = fun x => posPart h x ^ 2 + posPart h xᶜ ^ 2 from funext fun x => by
    rw [posPart_apply, posPart_apply, isAntipodal_iff.mp hh x]
    rcases le_total (h x) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring,
    expect_add, expect_comp_compl (fun x => posPart h x ^ 2)]; ring

/-- For antipodal $h$, the non-empty Fourier weights sum to $\mathbb{E}[h^2]$. -/
lemma IsAntipodal.sum_nonempty_fourierCoeff_sq {h : Finset (Fin n) → ℝ} (hh : IsAntipodal h) :
    ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))), fourierCoeff h T ^ 2 =
      expect (fun x => h x ^ 2) := by
  rw [parseval, ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n))),
    hh.fourierCoeff_empty, show Finset.univ.erase (∅ : Finset (Fin n)) =
      Finset.univ.filter (· ≠ (∅ : Finset (Fin n))) from by ext T; simp [Finset.mem_erase]]; ring

/-! ### Conditional Expectation and Juntas -/

private lemma inter_union_sdiff_eq (z J : Finset (Fin n)) : (z ∩ J) ∪ (z \ J) = z := by
  ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma sum_fiber_eq_powerset (J x : Finset (Fin n)) (φ : Finset (Fin n) → ℝ) :
    ∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J), φ z =
      ∑ w ∈ Jᶜ.powerset, φ ((x ∩ J) ∪ w) := by
  refine Finset.sum_nbij' (fun z => z \ J) (fun w => (x ∩ J) ∪ w)
    (fun z _ => Finset.mem_powerset.mpr fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
    (fun w hw => by
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      ext i; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hJ⟩ => ⟨h.elim And.left fun h' => (Finset.mem_compl.mp (hw h') hJ).elim, hJ⟩,
        fun ⟨hx, hJ⟩ => ⟨Or.inl ⟨hx, hJ⟩, hJ⟩⟩)
    (fun z hz => by rw [← (Finset.mem_filter.mp hz).2, inter_union_sdiff_eq])
    (fun w hw => by
      rw [Finset.mem_powerset] at hw; ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun ⟨h, hn⟩ => h.elim (fun ⟨_, hJ⟩ => (hn hJ).elim) id,
        fun hiw => ⟨Or.inr hiw, Finset.mem_compl.mp (hw hiw)⟩⟩)
    (fun z hz => by congr 1; rw [← (Finset.mem_filter.mp hz).2, inter_union_sdiff_eq])

private lemma card_fiber_eq (J x : Finset (Fin n)) :
    (Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J)).card = 2 ^ (n - J.card) := by
  have h := sum_fiber_eq_powerset J x (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Finset.card_compl,
    Fintype.card_fin] at h
  exact_mod_cast h

private lemma condExpectOn_chi (J T x : Finset (Fin n)) :
    condExpectOn J (chi T) x = if T ⊆ J then chi T x else 0 := by
  rw [condExpectOn_def]
  split_ifs with hTJ
  · rw [show (∑ z ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J), chi T z) =
        ∑ _z ∈ Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J), chi T x from
      Finset.sum_congr rfl fun z hz => by
        simp only [chi_apply]; congr 2
        rw [← Finset.inter_eq_left.mpr hTJ, Finset.inter_assoc, Finset.inter_comm J z,
          (Finset.mem_filter.mp hz).2, Finset.inter_comm x J, ← Finset.inter_assoc],
      Finset.sum_const, card_fiber_eq, nsmul_eq_mul]
    push_cast; exact mul_div_cancel_left₀ (chi T x) (two_pow_ne_zero (n - J.card))
  · obtain ⟨i, hiT, hiJ⟩ := Finset.not_subset.mp hTJ
    set F := Finset.univ.filter (fun z : Finset (Fin n) => z ∩ J = x ∩ J)
    have hmem : ∀ z ∈ F, symmDiff z {i} ∈ F := fun z hz => by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [← hz]; ext j; by_cases hji : j = i <;> simp [Finset.mem_symmDiff, hji, hiJ]
    have hneg : chi T {i} = -1 := by rw [chi_apply, Finset.inter_singleton_of_mem hiT]; simp
    have hbij : ∑ z ∈ F, chi T z = ∑ z ∈ F, chi T (symmDiff z {i}) :=
      Finset.sum_bij (fun z _ => symmDiff z {i}) hmem
        (fun _ _ _ _ h => by simpa using congrArg (fun s => symmDiff s {i}) h)
        (fun z hz => ⟨symmDiff z {i}, hmem z hz, by simp⟩) (fun _ _ => by simp)
    rw [show ∑ z ∈ F, chi T (symmDiff z {i}) = ∑ z ∈ F, (-chi T z) from
      Finset.sum_congr rfl fun z _ => by rw [chi_symmDiff_right, hneg]; ring,
      Finset.sum_neg_distrib] at hbij
    rw [show ∑ z ∈ F, chi T z = 0 by linarith, zero_div]

/-- Conditional expectation onto $J$ projects onto Fourier characters supported in $J$. -/
lemma condExpectOn_eq_fourier_sum (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (x : Finset (Fin n)) :
    condExpectOn J g x = ∑ T ∈ J.powerset, fourierCoeff g T * chi T x := by
  have h1 : condExpectOn J g x =
      ∑ T : Finset (Fin n), fourierCoeff g T * condExpectOn J (chi T) x := by
    rw [condExpectOn_def]; simp_rw [fourier_inversion g]; rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_div_assoc, condExpectOn_def]
  rw [h1]; simp_rw [condExpectOn_chi, mul_ite, mul_zero, ← Finset.sum_filter]
  congr 1; ext T; simp [Finset.mem_powerset]

/-- The $L^2$ distance to the conditional expectation on $J$ is the Fourier tail outside $J$. -/
lemma expect_sq_sub_condExpectOn (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    expect (fun x => (g x - condExpectOn J g x) ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T => ¬ T ⊆ J), fourierCoeff g T ^ 2 := by
  have hfc : ∀ T : Finset (Fin n),
      fourierCoeff (condExpectOn J g) T = if T ⊆ J then fourierCoeff g T else 0 := fun T => by
    rw [fourierCoeff_def, show (fun x => condExpectOn J g x * chi T x) =
        fun x => ∑ R ∈ J.powerset, fourierCoeff g R * (chi R x * chi T x) from funext fun x => by
      rw [condExpectOn_eq_fourier_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring, expect_sum,
      show (∑ R ∈ J.powerset, expect (fun x => fourierCoeff g R * (chi R x * chi T x))) =
        ∑ R ∈ J.powerset, if R = T then fourierCoeff g R else 0 from
          Finset.sum_congr rfl fun R _ => by
            rw [expect_smul, expect_chi_mul_chi]; split_ifs <;> ring, Finset.sum_ite_eq']
    simp only [Finset.mem_powerset]
  rw [parseval]
  simp_rw [show ∀ T, fourierCoeff (fun x => g x - condExpectOn J g x) T ^ 2 =
    if ¬ T ⊆ J then fourierCoeff g T ^ 2 else 0 from fun T => by
      rw [fourierCoeff_sub, hfc]; split_ifs <;> ring, ← Finset.sum_filter]

/-- Conditional expectation onto $J$ is always a $J$-junta. -/
lemma condExpectOn_isJunta (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    IsJunta J (condExpectOn J g) :=
  isJunta_iff.mpr fun _ _ hxy => by simp only [condExpectOn_def, hxy]

/-- A function is a $J$-junta iff its Fourier coefficients outside subsets of $J$ vanish. -/
lemma isJunta_iff_fourierCoeff_eq_zero (J : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    IsJunta J g ↔ ∀ T, ¬ T ⊆ J → fourierCoeff g T = 0 := by
  refine ⟨fun hJ => ?_, fun hzero => ?_⟩
  · have heq : ∀ x, condExpectOn J g x = g x := fun x => by
      rw [condExpectOn_def, Finset.sum_congr rfl fun z hz =>
          isJunta_iff.mp hJ z x (Finset.mem_filter.mp hz).2,
        Finset.sum_const, card_fiber_eq, nsmul_eq_mul]
      push_cast; exact mul_div_cancel_left₀ (g x) (two_pow_ne_zero (n - J.card))
    have hzero : ∑ T ∈ Finset.univ.filter (fun T => ¬ T ⊆ J), fourierCoeff g T ^ 2 = 0 := by
      rw [← expect_sq_sub_condExpectOn J g]; simp [heq]
    exact fun T hT => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hzero T (by simp [hT]))
  · rw [show g = condExpectOn J g from funext fun x => by
      rw [fourier_inversion g x, condExpectOn_eq_fourier_sum]; symm
      exact Finset.sum_subset (Finset.subset_univ _) fun T _ hT => by
        rw [hzero T (by simpa [Finset.mem_powerset] using hT), zero_mul]]
    exact condExpectOn_isJunta J g

/-- Conditional expectation preserves monotonicity. -/
lemma condExpectOn_mono {J : Finset (Fin n)} {g : Finset (Fin n) → ℝ} (hg : Monotone g) :
    Monotone (condExpectOn J g) := fun _ _ hxy => by
  rw [condExpectOn_def, condExpectOn_def, sum_fiber_eq_powerset, sum_fiber_eq_powerset]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    hg (Finset.union_subset_union_left (Finset.inter_subset_inter_right hxy)))
    (le_of_lt (two_pow_pos (n - J.card)))

/-! ### Flip Energy Monotonicity, Fourier Formula, and Influence Identities -/

private lemma pair_symmDiff_insert {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T)
    (x : Finset (Fin n)) (p : ℕ) (f : Finset (Fin n) → ℝ) :
    let y := x.erase j
    (|f x - f (symmDiff x T)| ^ p +
      |f (symmDiff x {j}) - f (symmDiff (symmDiff x {j}) T)| ^ p =
        |f y - f (symmDiff y T)| ^ p + |f (insert j y) - f (insert j (symmDiff y T))| ^ p) ∧
    (|f x - f (symmDiff x (insert j T))| ^ p +
      |f (symmDiff x {j}) - f (symmDiff (symmDiff x {j}) (insert j T))| ^ p =
        |f y - f (insert j (symmDiff y T))| ^ p + |f (insert j y) - f (symmDiff y T)| ^ p) := by
  intro y; have hjy : j ∉ y := Finset.notMem_erase j x
  have h1 : symmDiff (insert j y) T = insert j (symmDiff y T) := by
    ext k; by_cases h : k = j <;> simp [Finset.mem_symmDiff, h, hj, hjy]
  have h2 : symmDiff y (insert j T) = insert j (symmDiff y T) := by
    ext k; by_cases h : k = j <;> simp [Finset.mem_symmDiff, h, hj, hjy]
  have h3 : symmDiff (insert j y) (insert j T) = symmDiff y T := by
    ext k; by_cases h : k = j <;> simp [Finset.mem_symmDiff, h, hj, hjy]
  by_cases hxj : j ∈ x
  · have hx : x = insert j y := (Finset.insert_erase hxj).symm
    have hxf : symmDiff x {j} = y := by
      ext k; by_cases h : k = j <;> simp [Finset.mem_symmDiff, y, h, hxj]
    exact ⟨by rw [hxf, hx, h1, add_comm], by rw [hxf, hx, h3, h2, add_comm]⟩
  · have hx : x = y := (Finset.erase_eq_of_notMem hxj).symm
    have hxf : symmDiff x {j} = insert j y := by
      ext k; by_cases h : k = j <;> simp [Finset.mem_symmDiff, y, h, hxj]
    exact ⟨by rw [hxf, hx, h1], by rw [hxf, hx, h2, h3]⟩

private lemma two_mul_flipEnergy_pair (p : ℕ) (S : Finset (Fin n)) (j : Fin n)
    (f : Finset (Fin n) → ℝ) :
    2 * flipEnergy p S f = expect (fun x => |f x - f (symmDiff x S)| ^ p +
      |f (symmDiff x {j}) - f (symmDiff (symmDiff x {j}) S)| ^ p) := by
  rw [expect_add, expect_comp_symmDiff {j} (fun x => |f x - f (symmDiff x S)| ^ p),
    flipEnergy_def]; ring

/-- Inserting a coordinate outside $T$ does not decrease the $L^1$ flip energy of monotone $f$. -/
lemma flipEnergy_insert_ge_one {f : Finset (Fin n) → ℝ} (hf : Monotone f)
    {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T) :
    flipEnergy 1 T f ≤ flipEnergy 1 (insert j T) f := by
  suffices 2 * flipEnergy 1 T f ≤ 2 * flipEnergy 1 (insert j T) f by linarith
  rw [two_mul_flipEnergy_pair 1 T j f, two_mul_flipEnergy_pair 1 (insert j T) j f]
  refine expect_mono fun x => ?_
  obtain ⟨hA, hB⟩ := pair_symmDiff_insert hj x 1 f
  rw [hA, hB]; simp only [pow_one]
  set a := f (x.erase j); set b := f (insert j (x.erase j))
  set c := f (symmDiff (x.erase j) T); set d := f (insert j (symmDiff (x.erase j) T))
  have hab : a ≤ b := hf (Finset.subset_insert _ _)
  have hcd : c ≤ d := hf (Finset.subset_insert _ _)
  rcases abs_cases (a - c) with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases (b - d) with ⟨_, _⟩ | ⟨_, _⟩
    <;> rcases abs_cases (a - d) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (b - c) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Inserting a coordinate outside $T$ does not decrease the $L^2$ flip energy of monotone $f$. -/
lemma flipEnergy_insert_ge_two {f : Finset (Fin n) → ℝ} (hf : Monotone f)
    {T : Finset (Fin n)} {j : Fin n} (hj : j ∉ T) :
    flipEnergy 2 T f ≤ flipEnergy 2 (insert j T) f := by
  suffices 2 * flipEnergy 2 T f ≤ 2 * flipEnergy 2 (insert j T) f by linarith
  rw [two_mul_flipEnergy_pair 2 T j f, two_mul_flipEnergy_pair 2 (insert j T) j f]
  refine expect_mono fun x => ?_
  obtain ⟨hA, hB⟩ := pair_symmDiff_insert hj x 2 f
  rw [hA, hB]; simp only [sq_abs]
  have hab : 0 ≤ f (insert j (x.erase j)) - f (x.erase j) :=
    sub_nonneg.mpr (hf (Finset.subset_insert _ _))
  have hcd : 0 ≤ f (insert j (symmDiff (x.erase j) T)) - f (symmDiff (x.erase j) T) :=
    sub_nonneg.mpr (hf (Finset.subset_insert _ _))
  nlinarith

private lemma flipEnergy_mono_subset {f : Finset (Fin n) → ℝ} (hf : Monotone f)
    {p : ℕ} (hp : p = 1 ∨ p = 2) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    flipEnergy p S f ≤ flipEnergy p T f := by
  have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
  rw [← Finset.union_sdiff_of_subset hST]; generalize T \ S = U at hdisj
  induction U using Finset.induction_on with
  | empty => simp
  | @insert j U hjU ih =>
    have hjSU : j ∉ S ∪ U := by
      simp [Finset.disjoint_right.mp hdisj (Finset.mem_insert_self j U), hjU]
    rw [Finset.union_insert]
    refine (ih (Disjoint.mono_right (Finset.subset_insert j U) hdisj)).trans ?_
    rcases hp with rfl | rfl
    · exact flipEnergy_insert_ge_one hf hjSU
    · exact flipEnergy_insert_ge_two hf hjSU

/-- For monotone $f$ and $p \in \{1, 2\}$, flipping $T$ dominates flipping any singleton in $T$. -/
lemma flipEnergy_ge_singleton {f : Finset (Fin n) → ℝ} (hf : Monotone f)
    {p : ℕ} (hp : p = 1 ∨ p = 2) {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    flipEnergy p {i} f ≤ flipEnergy p T f :=
  flipEnergy_mono_subset hf hp (Finset.singleton_subset_iff.mpr hi)

/-- For monotone $f$, $p \in \{1, 2\}$, and nonempty $T$,
$\mathcal{E}_T^{(p)}(f) \ge \max_{i \in T} \mathcal{E}_{\{i\}}^{(p)}(f)$. -/
lemma flipEnergy_ge_max {f : Finset (Fin n) → ℝ} (hf : Monotone f)
    {p : ℕ} (hp : p = 1 ∨ p = 2) {T : Finset (Fin n)} (hT : T.Nonempty) :
    T.sup' hT (fun i => flipEnergy p {i} f) ≤ flipEnergy p T f :=
  Finset.sup'_le hT _ fun _ hi => flipEnergy_ge_singleton hf hp hi

/-- Fourier formula $\mathcal{E}_T^{(2)}(f) = 4 \sum_{|S \cap T|\text{ odd}} \widehat{f}(S)^2$. -/
lemma flipEnergy_two_eq_four_mul_sum_odd (f : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    flipEnergy 2 T f =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => Odd (S ∩ T).card),
        fourierCoeff f S ^ 2 := by
  have hfc : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => f x - f (symmDiff x T)) S = (1 - chi S T) * fourierCoeff f S := by
    intro S; rw [fourierCoeff_sub, show fourierCoeff (fun x => f (symmDiff x T)) S =
        chi S T * fourierCoeff f S by
      rw [fourierCoeff_def, ← expect_comp_symmDiff T (fun x => f (symmDiff x T) * chi S x),
        show (fun x => f (symmDiff (symmDiff x T) T) * chi S (symmDiff x T)) =
          fun x => chi S T * (f x * chi S x) from funext fun x => by
          rw [symmDiff_symmDiff_cancel_right, chi_symmDiff_right]; ring,
        expect_smul, fourierCoeff_def]]; ring
  rw [flipEnergy_def]; simp_rw [sq_abs]; rw [parseval, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hfc S, chi_apply]
  split_ifs with hodd
  · rw [Odd.neg_one_pow hodd]; ring
  · rw [Nat.not_odd_iff_even] at hodd; rw [Even.neg_one_pow hodd]; ring

/-- For monotone $f$, $\mathrm{Cov}(f, x_i) = \frac{1}{4}\mathcal{E}_{\{i\}}^{(1)}(f)$. -/
lemma cov_coordIndicator {f : Finset (Fin n) → ℝ} (hf : Monotone f) (i : Fin n) :
    cov f (coordIndicator i) = (1 / 4 : ℝ) * flipEnergy 1 {i} f := by
  have hcov : cov f (coordIndicator i) =
      (1 / 2 : ℝ) * expect (fun x => f x * (2 * coordIndicator i x - 1)) := by
    rw [cov_def, expect_coordIndicator,
      show (fun x => f x * (2 * coordIndicator i x - 1)) =
        fun x => 2 * (f x * coordIndicator i x) - f x from funext fun _ => by ring,
      expect_sub, expect_smul]; ring
  have hpair : 2 * expect (fun x => f x * (2 * coordIndicator i x - 1)) = flipEnergy 1 {i} f := by
    rw [show 2 * expect (fun x => f x * (2 * coordIndicator i x - 1)) =
        expect (fun x => f x * (2 * coordIndicator i x - 1) +
          f (symmDiff x {i}) * (2 * coordIndicator i (symmDiff x {i}) - 1)) by
      rw [expect_add, expect_comp_symmDiff {i} (fun x => f x * (2 * coordIndicator i x - 1))]; ring,
      flipEnergy_def]
    congr 1; ext x; simp only [pow_one]
    by_cases hi : i ∈ x
    · have hsub : symmDiff x {i} ⊆ x := fun k hk =>
        (Finset.mem_symmDiff.mp hk).elim And.left fun h => (Finset.mem_singleton.mp h.1) ▸ hi
      simp only [coordIndicator_apply, Finset.mem_symmDiff, Finset.mem_singleton, hi,
        not_true_eq_false, and_false, or_self, ↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr (hf hsub))]; ring
    · have hsub : x ⊆ symmDiff x {i} := fun k hkx =>
        Finset.mem_symmDiff.mpr (Or.inl ⟨hkx, fun h => hi (Finset.mem_singleton.mp h ▸ hkx)⟩)
      simp only [coordIndicator_apply, Finset.mem_symmDiff, Finset.mem_singleton, hi,
        false_and, true_and, not_false_eq_true, or_true, ↓reduceIte]
      rw [abs_of_nonpos (sub_nonpos.mpr (hf hsub))]; ring
  linarith

/-- For Boolean $f$, both $L^1$ and $L^2$ singleton flip energies equal the influence. -/
lemma flipEnergy_singleton_eq_inf {f : Finset (Fin n) → ℝ} (hb : IsBoolValued f) (i : Fin n) :
    flipEnergy 1 {i} f = inf f i ∧ flipEnergy 2 {i} f = inf f i := by
  classical
  have hpt : ∀ p ∈ ({1, 2} : Finset ℕ), ∀ x : Finset (Fin n),
      |f x - f (symmDiff x {i})| ^ p =
        if f x ≠ f (symmDiff x {i}) then (1 : ℝ) else 0 := fun p hp x => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases isBoolValued_iff.mp hb x with h1 | h1 <;>
      rcases isBoolValued_iff.mp hb (symmDiff x {i}) with h2 | h2 <;>
      rcases hp with rfl | rfl <;> simp [h1, h2]
  exact ⟨by rw [flipEnergy_def, inf_def, expect_def]; simp_rw [hpt 1 (by simp), Finset.sum_boole],
    by rw [flipEnergy_def, inf_def, expect_def]; simp_rw [hpt 2 (by simp), Finset.sum_boole]⟩

/-- For Boolean $f$, $\mathcal{E}_T^{(2)}(f)$ counts pairs crossing $\{f = 1\}$ along $T$. -/
lemma flipEnergy_two_bool (f : Finset (Fin n) → ℝ) (hb : IsBoolValued f) (T : Finset (Fin n)) :
    flipEnergy 2 T f =
      2 * ((Finset.univ.filter fun x =>
        x ∈ supportFamily f ∧ symmDiff x T ∉ supportFamily f).card : ℝ) / (2 : ℝ) ^ n := by
  let P : Finset (Fin n) → Prop := fun x => x ∈ supportFamily f ∧ symmDiff x T ∉ supportFamily f
  have hpt : ∀ x : Finset (Fin n), |f x - f (symmDiff x T)| ^ 2 =
      (if P x then (1 : ℝ) else 0) + (if P (symmDiff x T) then (1 : ℝ) else 0) := fun x => by
    simp only [P, symmDiff_symmDiff_cancel_right, mem_supportFamily]
    rcases isBoolValued_iff.mp hb x with h1 | h1 <;>
      rcases isBoolValued_iff.mp hb (symmDiff x T) with h2 | h2 <;> simp [h1, h2]
  rw [flipEnergy_def]; simp_rw [hpt]
  rw [expect_add, expect_comp_symmDiff T (fun x => if P x then (1 : ℝ) else 0),
    expect_def, Finset.sum_boole]; ring

end Papers.arxiv_2609_23595

end
end
