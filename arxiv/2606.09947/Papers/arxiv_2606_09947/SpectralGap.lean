module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Disjoint Bell
   measurements enable near-projective GHZ certification", arXiv:2606.09947,
   https://arxiv.org/abs/2606.09947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09947.BellMatching
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GHZ-Basis Diagonalization, Spectral Gap, and Sample Complexity

This module formalizes Section 5 (Lemmas `lem:ghz-basis-eigen` and `lem:cut-prob`, Theorem
`thm:spectral-gap`, and Corollary `cor:sample-complexity`) of Hyunho Cha and Jungwoo Lee,
*Disjoint Bell measurements enable near-projective GHZ certification* (`arXiv:2606.09947`).

## Main definitions

* `Papers.arxiv_2606_09947.bitCompl`, `Papers.arxiv_2606_09947.IsGHZRepSet`,
  `Papers.arxiv_2606_09947.canonicalGHZReps`: bitwise complement and complement-pair
  representatives `R` (Section 5).
* `Papers.arxiv_2606_09947.ghzBasisKet`, `Papers.arxiv_2606_09947.ghzOrthonormalBasis`:
  the `2^n` GHZ-basis vectors `|a, τ⟩ = (|a⟩ + τ |ā⟩) / √2` (Section 5, Lemma
  `lem:ghz-basis-eigen`).
* `Papers.arxiv_2606_09947.bitSupport`, `Papers.arxiv_2606_09947.bitWeight`,
  `Papers.arxiv_2606_09947.bmEigenvalue`: cut support `A(a)`, Hamming weight `wt(a)`, and
  eigenvalues `λ(a, τ)` of `Ω_BM` (Section 5, Lemma `lem:cut-prob`).
* `Papers.arxiv_2606_09947.betaBM`, `Papers.arxiv_2606_09947.nuBM`,
  `Papers.arxiv_2606_09947.bmSampleComplexity`: second eigenvalue `β_BM(n)`, spectral gap
  `ν_BM(n)`, and certified copy count `N_BM(n, ε, δ)` (Theorem `thm:spectral-gap`, Corollary
  `cor:sample-complexity`).

## Main results

* `Papers.arxiv_2606_09947.orthonormal_ghzBasisKet`,
  `Papers.arxiv_2606_09947.pauliXAll_mulVec_ghzBasisKet`,
  `Papers.arxiv_2606_09947.pauliZZ_mulVec_ghzBasisKet`: Lemma `lem:ghz-basis-eigen`.
* `Papers.arxiv_2606_09947.piQ_mulVec_ghzBasisKet`,
  `Papers.arxiv_2606_09947.omegaBM_mulVec_ghzBasisKet`: Lemma `lem:cut-prob`.
* `Papers.arxiv_2606_09947.bmCert_spectral_gap`: Theorem `thm:spectral-gap`.
* `Papers.arxiv_2606_09947.bmCert_certified_sample_complexity`: Corollary `cor:sample-complexity`.
-/

public section

namespace Papers.arxiv_2606_09947

open Matrix Finset Cslib.Quantum Cslib.BitString QuasiPerfectMatching
open scoped InnerProductSpace

section GHZBasis

/-- Bitwise complement `ā = a ⊕ 1^n` of an `n`-bit string `a` (Section 5). -/
def bitCompl {n : ℕ} (a : Fin n → Bool) : Fin n → Bool :=
  a + allOne n

/-- Coordinate evaluation `(ā)_i = ¬a_i`. -/
@[simp]
theorem bitCompl_apply {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    bitCompl a i = !a i := by
  rw [bitCompl, Pi.add_apply, allOne_apply]
  change (a i ^^ true) = !a i
  cases a i <;> rfl

/-- Bitwise complement is an involution: `ā̄ = a`. -/
@[simp]
theorem bitCompl_bitCompl {n : ℕ} (a : Fin n → Bool) : bitCompl (bitCompl a) = a := by
  ext i; simp

/-- For `n ≥ 1`, no bit string equals its complement. -/
theorem bitCompl_ne_self {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Bool) : bitCompl a ≠ a := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp only [bitCompl_apply] at h0
  cases hval : a ⟨0, hn⟩ <;> simp [hval] at h0

/-- Complement of `0^n` is `1^n`. -/
@[simp]
theorem bitCompl_allZero (n : ℕ) : bitCompl (allZero n) = allOne n := by
  ext i; simp

/-- Complement of `1^n` is `0^n`. -/
@[simp]
theorem bitCompl_allOne (n : ℕ) : bitCompl (allOne n) = allZero n := by
  ext i; simp

/-- A subset `R ⊆ {0, 1}^n` is a GHZ representative set if it chooses exactly one representative
from every complement pair `{a, ā}` (Section 5). -/
def IsGHZRepSet {n : ℕ} (R : Finset (Fin n → Bool)) : Prop :=
  (∀ a ∈ R, bitCompl a ∉ R) ∧ ∀ a : Fin n → Bool, a ∈ R ∨ bitCompl a ∈ R

/-- Canonical representative set `{a : Fin n → Bool | a 0 = false}` for `n ≥ 1`, which contains
`0^n` (Section 5). -/
def canonicalGHZReps {n : ℕ} (hn : 1 ≤ n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun a : Fin n → Bool ↦ a ⟨0, hn⟩ = false

/-- `canonicalGHZReps hn` is a valid GHZ representative set. -/
theorem isGHZRepSet_canonicalGHZReps {n : ℕ} (hn : 1 ≤ n) :
    IsGHZRepSet (canonicalGHZReps hn) := by
  refine ⟨fun a ha hca ↦ ?_, fun a ↦ ?_⟩
  · simp only [canonicalGHZReps, Finset.mem_filter, Finset.mem_univ, true_and,
      bitCompl_apply] at ha hca
    rw [ha] at hca
    simp at hca
  · simp only [canonicalGHZReps, Finset.mem_filter, Finset.mem_univ, true_and, bitCompl_apply]
    cases a ⟨0, hn⟩ <;> simp

/-- `0^n` lies in `canonicalGHZReps hn`. -/
theorem allZero_mem_canonicalGHZReps {n : ℕ} (hn : 1 ≤ n) :
    allZero n ∈ canonicalGHZReps hn := by
  simp [canonicalGHZReps]

/-- Every GHZ representative set has cardinality `2^(n - 1)` (written `2 * R.card = 2^n`). -/
theorem two_mul_card_ghzRepSet {n : ℕ} {R : Finset (Fin n → Bool)} (hR : IsGHZRepSet R) :
    2 * R.card = 2 ^ n := by
  have hdisj : Disjoint R (R.image bitCompl) := by
    rw [Finset.disjoint_left]
    intro a ha hca
    rw [Finset.mem_image] at hca
    rcases hca with ⟨b, hb, rfl⟩
    exact hR.1 b hb ha
  have hunion : R ∪ R.image bitCompl = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases hR.2 a with ha | hca
    · exact Or.inl ha
    · exact Or.inr ⟨bitCompl a, hca, bitCompl_bitCompl a⟩
  have hcard_img : (R.image bitCompl).card = R.card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa using congrArg bitCompl h
  have htot : (R ∪ R.image bitCompl).card = 2 ^ n := by
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj, hcard_img] at htot
  omega

/-- GHZ-basis vector `|a, τ⟩ = (|a⟩ + signVal τ • |ā⟩) / √2`, where `false ↔ +1` and
`true ↔ -1` (Section 5). -/
noncomputable def ghzBasisKet {n : ℕ} (a : Fin n → Bool) (τ : Bool) :
    EuclideanSpace ℂ (Fin n → Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket a + (signVal τ : ℂ) • ket (bitCompl a))

/-- The target GHZ state equals `|0^n, +⟩` (Section 5). -/
theorem ghzBasisKet_allZero_false (n : ℕ) :
    ghzBasisKet (allZero n) false = ghzState n := by
  apply WithLp.ofLp_injective 2
  ext x
  simp [ghzBasisKet, ghzState_apply, ket_apply, signVal_false, mul_add]

/-- Unit norm of every GHZ-basis vector `|a, τ⟩` for `n ≥ 1`. -/
theorem norm_ghzBasisKet {n : ℕ} (hn : 1 ≤ n) (a : Fin n → Bool) (τ : Bool) :
    ‖ghzBasisKet a τ‖ = 1 := by
  have hne : a ≠ bitCompl a := (bitCompl_ne_self hn a).symm
  have horth : ⟪ket a, (signVal τ : ℂ) • ket (bitCompl a)⟫_ℂ = 0 := by
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
    have h0 : (ket (bitCompl a)).ofLp ⬝ᵥ star (ket a).ofLp = 0 := by
      simp only [dotProduct, ket_apply, Pi.star_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = a
      · subst hx; simp [hne]
      · simp [hx]
    rw [h0, mul_zero]
  have hsq : ‖ghzBasisKet a τ‖ ^ 2 = 1 := by
    rw [ghzBasisKet, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul, norm_ket, norm_ket]
    norm_num
  nlinarith [norm_nonneg (ghzBasisKet a τ)]

/-- Inner product between two GHZ-basis vectors. -/
theorem inner_ghzBasisKet {n : ℕ} {a b : Fin n → Bool}
    (hneq : a ≠ bitCompl b) (τ σ : Bool) :
    ⟪ghzBasisKet a τ, ghzBasisKet b σ⟫_ℂ = if a = b ∧ τ = σ then 1 else 0 := by
  have hket : ∀ x y : Fin n → Bool, ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, ket_apply, Pi.star_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    · intro z _ hzx; simp [hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hca_ne_b : bitCompl a ≠ b := fun h ↦ hneq (by rw [← h, bitCompl_bitCompl])
  have hcab_iff : (bitCompl a = bitCompl b) ↔ (a = b) :=
    ⟨fun h ↦ by simpa using congrArg bitCompl h, fun h ↦ congrArg bitCompl h⟩
  simp only [ghzBasisKet, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    hket, hneq, hca_ne_b, hcab_iff, ↓reduceIte, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, true_and, mul_one]
    have hsqrt : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    cases τ <;> cases σ <;>
      simp only [signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg,
        one_mul, neg_mul, mul_neg, neg_neg, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      ring_nf <;>
      simp [sq, hsqrt]
  · simp [hab]

/-- **Lemma 5 (`lem:ghz-basis-eigen`, part 1 — Orthonormality)**:
For any representative set `R`, the `2^n` vectors `|a, τ⟩` (`a ∈ R`, `τ ∈ {+1, -1}`) are
orthonormal. -/
theorem orthonormal_ghzBasisKet {n : ℕ} {R : Finset (Fin n → Bool)}
    (hR : IsGHZRepSet R) :
    Orthonormal ℂ (fun p : {a // a ∈ R} × Bool ↦ ghzBasisKet p.1.1 p.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨a, ha⟩, τ⟩ ⟨⟨b, hb⟩, σ⟩
  have hneq : a ≠ bitCompl b := fun h ↦ hR.1 b hb (h ▸ ha)
  rw [inner_ghzBasisKet hneq τ σ]
  have hiff : (a = b ∧ τ = σ) ↔ ((⟨⟨a, ha⟩, τ⟩ : {a // a ∈ R} × Bool) = ⟨⟨b, hb⟩, σ⟩) := by
    simp [Prod.ext_iff, Subtype.ext_iff]
  simp only [hiff]

/-- **Lemma 5 (`lem:ghz-basis-eigen`, part 1 — Orthonormal basis)**:
The vectors `|a, τ⟩` form an `OrthonormalBasis` of `EuclideanSpace ℂ (Fin n → Bool)`. -/
noncomputable def ghzOrthonormalBasis {n : ℕ} {R : Finset (Fin n → Bool)}
    (hR : IsGHZRepSet R) :
    OrthonormalBasis ({a // a ∈ R} × Bool) ℂ (EuclideanSpace ℂ (Fin n → Bool)) :=
  have : Nonempty ({a // a ∈ R} × Bool) := by
    rcases hR.2 (allZero n) with h0 | h1
    · exact ⟨(⟨allZero n, h0⟩, false)⟩
    · exact ⟨(⟨bitCompl (allZero n), h1⟩, false)⟩
  let hv := orthonormal_ghzBasisKet hR
  let b := basisOfOrthonormalOfCardEqFinrank hv (by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm, two_mul_card_ghzRepSet hR])
  b.toOrthonormalBasis (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

/-- Evaluation of `ghzOrthonormalBasis` at `(a, τ)`. -/
@[simp]
theorem ghzOrthonormalBasis_apply {n : ℕ} {R : Finset (Fin n → Bool)}
    (hR : IsGHZRepSet R) (p : {a // a ∈ R} × Bool) :
    ghzOrthonormalBasis hR p = ghzBasisKet p.1.1 p.2 := by
  have : Nonempty ({a // a ∈ R} × Bool) := by
    rcases hR.2 (allZero n) with h0 | h1
    · exact ⟨(⟨allZero n, h0⟩, false)⟩
    · exact ⟨(⟨bitCompl (allZero n), h1⟩, false)⟩
  unfold ghzOrthonormalBasis
  dsimp only
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- **Lemma 5 (`lem:ghz-basis-eigen`, part 2 — `X^{⊗ n}` eigenvalue)**:
`X^{⊗ n} |a, τ⟩ = τ |a, τ⟩`. -/
theorem pauliXAll_mulVec_ghzBasisKet {n : ℕ} (a : Fin n → Bool) (τ : Bool) :
    pauliXAll n *ᵥ (ghzBasisKet a τ).ofLp = (signVal τ : ℂ) • (ghzBasisKet a τ).ofLp := by
  have h1 : a + allOne n = bitCompl a := rfl
  have h2 : bitCompl a + allOne n = a := bitCompl_bitCompl a
  have hsq : (signVal τ : ℂ) * (signVal τ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one]
  simp only [ghzBasisKet, WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, pauliXAll_mulVec_ket, h1, h2]
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((ket (bitCompl a)).ofLp x + (signVal τ : ℂ) * (ket a).ofLp x)
      = (signVal τ : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((signVal τ : ℂ) * (ket (bitCompl a)).ofLp x + (ket a).ofLp x)) := by
        have : (signVal τ : ℂ) * (signVal τ : ℂ) = 1 := hsq
        linear_combination ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ket (bitCompl a)).ofLp x) * this.symm
    _ = (signVal τ : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((ket a).ofLp x + (signVal τ : ℂ) * (ket (bitCompl a)).ofLp x)) := by ring

/-- **Lemma 5 (`lem:ghz-basis-eigen`, part 3 — `Z_i Z_j` eigenvalue)**:
For every pair `{i, j}`, `Z_i Z_j |a, τ⟩ = (-1)^{a_i ⊕ a_j} |a, τ⟩`. -/
theorem pauliZZ_mulVec_ghzBasisKet {n : ℕ} (i j : Fin n) (a : Fin n → Bool) (τ : Bool) :
    pauliZZ i j *ᵥ (ghzBasisKet a τ).ofLp =
      (signVal (a i ^^ a j) : ℂ) • (ghzBasisKet a τ).ofLp := by
  have hcompl_xor : (bitCompl a i ^^ bitCompl a j) = (a i ^^ a j) := by
    simp only [bitCompl_apply]
    cases a i <;> cases a j <;> rfl
  simp only [ghzBasisKet, WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, pauliZZ_mulVec_ket, hcompl_xor]
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Action of `pauliZOn e` on `|a, τ⟩` for a pair `e = {i, j}` (`i ≠ j`). -/
theorem pauliZOn_pair_mulVec_ghzBasisKet {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a : Fin n → Bool) (τ : Bool) :
    pauliZOn ({i, j} : Finset (Fin n)) *ᵥ (ghzBasisKet a τ).ofLp =
      (signVal (a i ^^ a j) : ℂ) • (ghzBasisKet a τ).ofLp := by
  rw [pauliZOn_pair_eq_pauliZZ hij]
  exact pauliZZ_mulVec_ghzBasisKet i j a τ

end GHZBasis

section EigenvaluesAndSpectralGap

/-- Support `A(a) = {i ∈ [n] : a_i = 1}` of a bit string `a` (Section 5). -/
def bitSupport {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ a i = true

/-- Membership in `bitSupport a`. -/
@[simp]
theorem mem_bitSupport_iff {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    i ∈ bitSupport a ↔ a i = true := by
  simp [bitSupport]

/-- Hamming weight `wt(a) = |A(a)|` of a bit string `a` (Section 5). -/
def bitWeight {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (bitSupport a).card

/-- Action of `P_X` on `|a, τ⟩`: `|a, +⟩` for `τ = false` (`+1`), `0` for `τ = true` (`-1`). -/
theorem projX_mulVec_ghzBasisKet {n : ℕ} (a : Fin n → Bool) (τ : Bool) :
    projX n *ᵥ (ghzBasisKet a τ).ofLp =
      if τ = false then (ghzBasisKet a τ).ofLp else 0 := by
  rw [projX_mulVec, pauliXAll_mulVec_ghzBasisKet]
  cases τ
  · simp only [signVal_false, Complex.ofReal_one, one_smul, ↓reduceIte, ← two_smul ℂ, smul_smul]
    norm_num
  · simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      add_neg_cancel, smul_zero, Bool.true_eq_false, ↓reduceIte]

/-- Action of `P^Z_e` on `|a, τ⟩` for a pair `e = {i, j}` (`i ≠ j`). -/
theorem projZ_pair_mulVec_ghzBasisKet {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a : Fin n → Bool) (τ : Bool) :
    projZ ({i, j} : Finset (Fin n)) *ᵥ (ghzBasisKet a τ).ofLp =
      if a i = a j then (ghzBasisKet a τ).ofLp else 0 := by
  rw [projZ_mulVec, pauliZOn_pair_mulVec_ghzBasisKet hij]
  by_cases h : a i = a j
  · simp only [h, Bool.xor_self, signVal_false, Complex.ofReal_one, one_smul, ↓reduceIte,
      ← two_smul ℂ, smul_smul]
    norm_num
  · have hxor : (a i ^^ a j) = true := by
      cases hi : a i <;> cases hj : a j <;> simp_all
    simp only [hxor, signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
      add_neg_cancel, smul_zero, h, ↓reduceIte]

/-- Action of `Π_Q` on `|a, τ⟩`: equals `|a, τ⟩` iff `τ = +1` and `Q` avoids the cut `A(a)`,
and `0` otherwise (Section 5, proof of Lemma `lem:cut-prob`). -/
theorem piQ_mulVec_ghzBasisKet {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (a : Fin n → Bool) (τ : Bool) :
    piQ Q *ᵥ (ghzBasisKet a τ).ofLp =
      if τ = false ∧ Q.avoidsCut (bitSupport a) then (ghzBasisKet a τ).ofLp else 0 := by
  rw [piQ_mulVec]
  -- Evaluate the product of `P^Z_e` over `e ∈ Q.pairs` on `|a, τ⟩`.
  have hZ : Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) *ᵥ
      (ghzBasisKet a τ).ofLp =
      if Q.avoidsCut (bitSupport a) then (ghzBasisKet a τ).ofLp else 0 := by
    have hprod_sub : ∀ s : Finset (Finset (Fin n)), (∀ e ∈ s, e ∈ Q.pairs) →
        s.noncommProd projZ (pairwise_commute_projZ s) *ᵥ (ghzBasisKet a τ).ofLp =
        if ∀ e ∈ s, ∀ i ∈ e, ∀ j ∈ e, a i = a j then (ghzBasisKet a τ).ofLp else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp [Finset.noncommProd_empty]
      | @insert e s he ih =>
        intro hsub
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ he, ← Matrix.mulVec_mulVec,
          ih fun f hf ↦ hsub f (Finset.mem_insert_of_mem hf)]
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp
          (Q.card_eq_two_of_mem_pairs (hsub e (Finset.mem_insert_self e s)))
        have hpair_iff : (∀ x ∈ ({i, j} : Finset (Fin n)), ∀ y ∈ ({i, j} : Finset (Fin n)),
            a x = a y) ↔ a i = a j := by
          constructor
          · intro h; exact h i (Finset.mem_insert_self _ _) j
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · intro h x hx y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact h
            · exact h.symm
            · rfl
        split_ifs with hs hall hall
        · rw [projZ_pair_mulVec_ghzBasisKet hij]
          simp [hpair_iff.mp (hall _ (Finset.mem_insert_self _ _))]
        · rw [projZ_pair_mulVec_ghzBasisKet hij]
          have hne : a i ≠ a j := fun heq ↦ hall fun f hf ↦ by
            rcases Finset.mem_insert.mp hf with rfl | hfs
            · exact hpair_iff.mpr heq
            · exact hs f hfs
          simp [hne]
        · exact absurd (fun f hfs ↦ hall f (Finset.mem_insert_of_mem hfs)) hs
        · exact Matrix.mulVec_zero _
    rw [hprod_sub Q.pairs (fun _ h ↦ h)]
    have hiff := Q.avoidsCut_iff_pair_eq a
    change (if ∀ e ∈ Q.pairs, ∀ i ∈ e, ∀ j ∈ e, a i = a j then _ else _) =
      if Q.avoidsCut (Finset.univ.filter fun i ↦ a i = true) then _ else _
    simp [hiff]
  rw [hZ]
  by_cases hcut : Q.avoidsCut (bitSupport a)
  · simp only [hcut, and_true, ↓reduceIte, projX_mulVec_ghzBasisKet]
  · simp [hcut]

/-- Eigenvalue `λ(a, τ)` of `Ω_BM` on `|a, τ⟩`: cut-avoidance probability for `τ = +1` (`false`),
and `0` for `τ = -1` (`true`) (Section 5, Lemma `lem:cut-prob`). -/
noncomputable def bmEigenvalue (n : ℕ) (a : Fin n → Bool) (τ : Bool) : ℝ :=
  if τ = false then cutAvoidProb n (bitSupport a) else 0

/-- **Lemma 6 (`lem:cut-prob`, Eigenvalue as a cut-avoidance probability)**:
For every bit string `a` and sign `τ ∈ {+1, -1}`, `Ω_BM |a, τ⟩ = λ(a, τ) |a, τ⟩`. -/
theorem omegaBM_mulVec_ghzBasisKet {n : ℕ} (a : Fin n → Bool) (τ : Bool) :
    omegaBM n *ᵥ (ghzBasisKet a τ).ofLp =
      (bmEigenvalue n a τ : ℂ) • (ghzBasisKet a τ).ofLp := by
  rw [omegaBM_eq_avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [piQ_mulVec_ghzBasisKet]
  by_cases hτ : τ = false
  · subst hτ
    have hsum : (∑ Q : QuasiPerfectMatching (Fin n),
        if false = false ∧ Q.avoidsCut (bitSupport a) then (ghzBasisKet a false).ofLp else 0) =
        (((Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦
            Q.avoidsCut (bitSupport a)).card : ℂ)) • (ghzBasisKet a false).ofLp := by
      simp only [true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ext x
      simp
    rw [hsum, smul_smul]
    congr 1
    simp only [bmEigenvalue, ↓reduceIte]
    have hcard_ne : (Fintype.card (QuasiPerfectMatching (Fin n)) : ℂ) ≠ 0 := by
      exact_mod_cast (card_quasiPerfectMatching_pos n).ne'
    have hmul : (cutAvoidProb n (bitSupport a) : ℂ) *
        (Fintype.card (QuasiPerfectMatching (Fin n)) : ℂ) =
        ((Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦
          Q.avoidsCut (bitSupport a)).card : ℂ) := by
      exact_mod_cast cutAvoidProb_mul_card n (bitSupport a)
    rw [← hmul, mul_comm (cutAvoidProb n (bitSupport a) : ℂ), ← mul_assoc,
      inv_mul_cancel₀ hcard_ne, one_mul]
  · simp [bmEigenvalue, hτ]

/-- Second eigenvalue formula `β_BM(n)` of BM-Cert: `1 / (n - 1)` for even `n`, `1 / n` for odd `n`
(Theorem `thm:spectral-gap`). -/
noncomputable def betaBM (n : ℕ) : ℝ :=
  if Even n then 1 / ((n : ℝ) - 1) else 1 / (n : ℝ)

/-- Spectral gap formula `ν_BM(n) = 1 - β_BM(n)` of BM-Cert (Algorithm 1, Theorem
`thm:spectral-gap`). -/
noncomputable def nuBM (n : ℕ) : ℝ :=
  1 - betaBM n

/-- Certified sample complexity `N_BM(n, ε, δ)` of BM-Cert (Algorithm 1, Corollary
`cor:sample-complexity`). -/
noncomputable def bmSampleComplexity (n : ℕ) (ε δ : ℝ) : ℕ :=
  sampleComplexityBound (nuBM n) ε δ

/-- Formula for `β_BM(n)` when `n` is even. -/
theorem betaBM_of_even {n : ℕ} (h : Even n) : betaBM n = 1 / ((n : ℝ) - 1) := by
  simp [betaBM, h]

/-- Formula for `β_BM(n)` when `n` is odd. -/
theorem betaBM_of_odd {n : ℕ} (h : Odd n) : betaBM n = 1 / (n : ℝ) := by
  simp [betaBM, Nat.not_even_iff_odd.mpr h]

/-- Complementary relation `ν_BM(n) + β_BM(n) = 1`. -/
theorem nuBM_add_betaBM (n : ℕ) : nuBM n + betaBM n = 1 := by
  unfold nuBM; ring

/-- Formula for `ν_BM(n)` when `n` is even: `(n - 2) / (n - 1)`. -/
theorem nuBM_of_even {n : ℕ} (h : Even n) : nuBM n = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
  have hne : (n : ℝ) - 1 ≠ 0 := by
    rcases h with ⟨m, hm⟩
    have hn1 : n ≠ 1 := by omega
    intro h0
    have : (n : ℝ) = 1 := by linarith
    exact hn1 (by exact_mod_cast this)
  rw [nuBM, betaBM_of_even h]
  field_simp [hne]
  ring

/-- Formula for `ν_BM(n)` when `n` is odd: `(n - 1) / n`. -/
theorem nuBM_of_odd {n : ℕ} (h : Odd n) : nuBM n = ((n : ℝ) - 1) / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := by
    rcases h with ⟨m, hm⟩
    have hn0 : n ≠ 0 := by omega
    exact_mod_cast hn0
  rw [nuBM, betaBM_of_odd h]
  field_simp [hne]

/-- Lower bound `ln(1 / δ) / (-ln(1 - ν_BM(n) ε)) ≤ N_BM(n, ε, δ)`. -/
theorem le_bmSampleComplexity_cast (n : ℕ) (ε δ : ℝ) :
    Real.log (1 / δ) / (-Real.log (1 - nuBM n * ε)) ≤ (bmSampleComplexity n ε δ : ℝ) :=
  le_sampleComplexityBound_cast (nuBM n) ε δ

/-- Upper bound `N_BM(n, ε, δ) < ln(1 / δ) / (-ln(1 - ν_BM(n) ε)) + 1`. -/
theorem bmSampleComplexity_cast_lt {n : ℕ} {ε δ : ℝ}
    (hnn : 0 ≤ Real.log (1 / δ) / (-Real.log (1 - nuBM n * ε))) :
    (bmSampleComplexity n ε δ : ℝ) < Real.log (1 / δ) / (-Real.log (1 - nuBM n * ε)) + 1 :=
  sampleComplexityBound_cast_lt hnn

/-- Positivity of `β_BM(n)` for `n ≥ 3`. -/
theorem betaBM_pos {n : ℕ} (hn : 3 ≤ n) : 0 < betaBM n := by
  unfold betaBM
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (n : ℝ) := by linarith
  split_ifs <;> positivity

/-- For `n ≥ 3`, `ν_BM(n) ≥ 2 / 3 > 0`. -/
theorem two_thirds_le_nuBM {n : ℕ} (hn : 3 ≤ n) : (2 : ℝ) / 3 ≤ nuBM n := by
  unfold nuBM betaBM
  split_ifs with heven
  · have hn4 : 4 ≤ n := by
      rcases heven with ⟨m, hm⟩
      omega
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hle : 1 / ((n : ℝ) - 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3r
    linarith

/-- For `n ≥ 3`, `0 < ν_BM(n) < 1`. -/
theorem nuBM_pos {n : ℕ} (hn : 3 ≤ n) : 0 < nuBM n := by
  linarith [two_thirds_le_nuBM hn]

/-- For `n ≥ 3`, `ν_BM(n) < 1`. -/
theorem nuBM_lt_one {n : ℕ} (hn : 3 ≤ n) : nuBM n < 1 := by
  unfold nuBM
  linarith [betaBM_pos hn]

/-- **Theorem 1 (`thm:spectral-gap`, second eigenvalue)**:
For `n ≥ 3`, `secondEigenvalue (ghzState n) (omegaBM n) = betaBM n`. -/
theorem bmCert_secondEigenvalue {n : ℕ} (hn : 3 ≤ n) :
    secondEigenvalue (ghzState n) (omegaBM n) = betaBM n := by
  have hn1 : 1 ≤ n := by omega
  let R := canonicalGHZReps hn1
  have hR : IsGHZRepSet R := isGHZRepSet_canonicalGHZReps hn1
  let b := ghzOrthonormalBasis hR
  let k₀ : {a // a ∈ R} × Bool := (⟨allZero n, allZero_mem_canonicalGHZReps hn1⟩, false)
  have hψ0 : b k₀ = ghzState n := by
    simp [b, k₀, ghzBasisKet_allZero_false]
  let μ : {a // a ∈ R} × Bool → ℝ := fun p ↦ bmEigenvalue n p.1.1 p.2
  have heig : ∀ p, omegaBM n *ᵥ (b p).ofLp = (μ p : ℂ) • (b p).ofLp := fun p ↦ by
    simpa [b, μ] using omegaBM_mulVec_ghzBasisKet p.1.1 p.2
  have hμ_nn : ∀ p, p ≠ k₀ → 0 ≤ μ p := fun p _ ↦ by
    unfold μ bmEigenvalue
    split_ifs
    · exact cutAvoidProb_nonneg n _
    · exact le_rfl
  have hβ_nn : 0 ≤ betaBM n := (betaBM_pos hn).le
  have hμ_le : ∀ p, p ≠ k₀ → μ p ≤ betaBM n := by
    rintro ⟨⟨a, ha⟩, τ⟩ hpne
    unfold μ bmEigenvalue
    by_cases hτ : τ = false
    · subst hτ
      simp only [↓reduceIte]
      have ha_ne0 : a ≠ allZero n := by
        intro h0
        apply hpne
        exact Prod.ext (Subtype.ext h0) rfl
      have hcard_pos : 1 ≤ (bitSupport a).card := by
        rw [Finset.one_le_card]
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply ha_ne0
        ext i
        have hnot : i ∉ bitSupport a := by rw [hempty]; exact Finset.notMem_empty i
        simp only [bitSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        cases hai : a i
        · simp
        · exact absurd hai hnot
      have h0_not : (⟨0, hn1⟩ : Fin n) ∉ bitSupport a := by
        simp only [R, canonicalGHZReps, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp [bitSupport, ha]
      have hcard_lt : (bitSupport a).card ≤ n - 1 := by
        have hsub : bitSupport a ⊆ Finset.univ.erase ⟨0, hn1⟩ :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ _, h0_not⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      unfold betaBM
      rcases Nat.even_or_odd n with heven | hodd
      · simp only [heven, ↓reduceIte]
        have hn4 : 4 ≤ n := by rcases heven with ⟨m, hm⟩; omega
        rw [cutAvoidProb_even heven (bitSupport a)]
        exact evenCutProb_le heven hn4 hcard_pos hcard_lt
      · have hne : ¬Even n := Nat.not_even_iff_odd.mpr hodd
        simp only [hne, ↓reduceIte]
        rw [cutAvoidProb_odd hodd (bitSupport a)]
        exact oddCutProb_le hodd hn hcard_pos hcard_lt
    · simp only [hτ]
      exact hβ_nn
  have hattain : ∃ p₁, p₁ ≠ k₀ ∧ μ p₁ = betaBM n := by
    unfold betaBM
    rcases Nat.even_or_odd n with heven | hodd
    · simp only [heven, ↓reduceIte]
      have hn4 : 4 ≤ n := by rcases heven with ⟨m, hm⟩; omega
      let a : Fin n → Bool := fun i ↦ decide (i.1 = 1 ∨ i.1 = 2)
      have haR : a ∈ R := by
        simp [R, canonicalGHZReps, a]
      have hne : (⟨a, haR⟩, false) ≠ k₀ := by
        intro h
        have ha0 : a = allZero n := congrArg (fun p : {x // x ∈ R} × Bool ↦ p.1.1) h
        have h1 := congrFun ha0 ⟨1, by omega⟩
        simp [a] at h1
      refine ⟨(⟨a, haR⟩, false), hne, ?_⟩
      simp only [μ, bmEigenvalue, ↓reduceIte]
      rw [cutAvoidProb_even heven (bitSupport a)]
      have hcard2 : (bitSupport a).card = 2 := by
        have heq : bitSupport a = {⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext ⟨i, hi⟩
          simp [bitSupport, a, Fin.ext_iff]
        rw [heq, Finset.card_pair]
        intro h
        have : (1 : ℕ) = 2 := congrArg Fin.val h
        omega
      rw [hcard2]
      exact evenCutProb_two heven hn4
    · have hne_ev : ¬Even n := Nat.not_even_iff_odd.mpr hodd
      simp only [hne_ev, ↓reduceIte]
      let a : Fin n → Bool := fun i ↦ decide (i.1 = 1)
      have haR : a ∈ R := by
        simp [R, canonicalGHZReps, a]
      have hne : (⟨a, haR⟩, false) ≠ k₀ := by
        intro h
        have ha0 : a = allZero n := congrArg (fun p : {x // x ∈ R} × Bool ↦ p.1.1) h
        have h1 := congrFun ha0 ⟨1, by omega⟩
        simp [a] at h1
      refine ⟨(⟨a, haR⟩, false), hne, ?_⟩
      simp only [μ, bmEigenvalue, ↓reduceIte]
      rw [cutAvoidProb_odd hodd (bitSupport a)]
      have hcard1 : (bitSupport a).card = 1 := by
        have heq : bitSupport a = {⟨1, by omega⟩} := by
          ext ⟨i, hi⟩
          simp [bitSupport, a, Fin.ext_iff]
        rw [heq, Finset.card_singleton]
      rw [hcard1]
      exact oddCutProb_one hodd hn
  exact secondEigenvalue_eq_of_orthonormalBasis b k₀ hψ0 μ heig hμ_nn hβ_nn hμ_le hattain

/-- **Theorem 1 (`thm:spectral-gap`, spectral gap)**:
For `n ≥ 3`, `spectralGap (ghzState n) (omegaBM n) = nuBM n`. -/
theorem bmCert_spectralGap {n : ℕ} (hn : 3 ≤ n) :
    spectralGap (ghzState n) (omegaBM n) = nuBM n := by
  have hsum := spectralGap_add_secondEigenvalue (ghzState n) (omegaBM n)
  rw [bmCert_secondEigenvalue hn] at hsum
  unfold nuBM
  linarith

/-- **Theorem 1 (`thm:spectral-gap`, BM-Cert spectral gap)**:
For `n ≥ 3`, the BM-Cert verification operator `Ω_BM` has perfect completeness for `|G_n⟩`,
second eigenvalue `β_BM(n)`, and spectral gap `ν_BM(n) = 1 - β_BM(n)`. -/
theorem bmCert_spectral_gap {n : ℕ} (hn : 3 ≤ n) :
    HasPerfectCompleteness (omegaBM n) (ghzState n) ∧
      secondEigenvalue (ghzState n) (omegaBM n) = betaBM n ∧
      spectralGap (ghzState n) (omegaBM n) = nuBM n :=
  ⟨hasPerfectCompleteness_omegaBM n, bmCert_secondEigenvalue hn, bmCert_spectralGap hn⟩

/-- **Corollary 1 (`cor:sample-complexity`, Certified sample complexity)**:
For `n ≥ 3` and `ε, δ ∈ (0, 1)`, running BM-Cert for `N = N_BM(n, ε, δ)` independent rounds
(accepting iff all rounds pass) guarantees:
1. Soundness: if the average infidelity with `|G_n⟩` is at least `ε`, the acceptance probability
   is at most `δ`.
2. Completeness: if every tested copy is `|G_n⟩⟨G_n|`, the acceptance probability equals `1`. -/
theorem bmCert_certified_sample_complexity {n : ℕ} (hn : 3 ≤ n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ (ρ : Fin (bmSampleComplexity n ε δ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (∀ j, IsDensityMatrix (ρ j)) →
      ε ≤ (∑ j, pureInfidelity (ghzState n) (ρ j)) / (bmSampleComplexity n ε δ : ℝ) →
      ∏ j, passProb (omegaBM n) (ρ j) ≤ δ) ∧
    (∏ _j : Fin (bmSampleComplexity n ε δ),
      passProb (omegaBM n) (pureState (ghzState n)) = 1) := by
  have hn1 : 1 ≤ n := by omega
  have hnorm : ‖ghzState n‖ = 1 := norm_ghzState hn1
  have hgap : spectralGap (ghzState n) (omegaBM n) = nuBM n := bmCert_spectralGap hn
  refine ⟨fun ρ hρ havg ↦ ?_, ?_⟩
  · have hν0 : 0 < spectralGap (ghzState n) (omegaBM n) := hgap ▸ nuBM_pos hn
    have hN : sampleComplexityBound (spectralGap (ghzState n) (omegaBM n)) ε δ ≤
        bmSampleComplexity n ε δ := by
      rw [hgap]; exact le_rfl
    exact many_copy_certification_bound hnorm (isTestEffect_omegaBM n)
      (hasPerfectCompleteness_omegaBM n) hν0 hε0 hε1 hδ0 hδ1 hN ρ hρ havg
  · have hpass1 : passProb (omegaBM n) (pureState (ghzState n)) = 1 :=
      (hasPerfectCompleteness_iff_passProb_pureState_eq_one
        (isTestEffect_omegaBM n) hnorm).mp (hasPerfectCompleteness_omegaBM n)
    simp [hpass1]

end EigenvaluesAndSpectralGap

end Papers.arxiv_2606_09947
