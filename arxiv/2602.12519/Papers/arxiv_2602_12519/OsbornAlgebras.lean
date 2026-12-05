module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Papers.arxiv_2602_12519.Defs

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Concrete Xu and Osborn Simple Novikov Algebras and Absence of $\frac{1}{2}$-Derivations

This module formalizes the concrete simple Novikov algebra models of Section 4.2 of Jiarou Jin and
Yanyong Hong, *Transposed Novikov-Poisson algebras* (`arXiv:2602.12519v1`):

1. **Xu's finite-dimensional prime-power family**: `xuSimpleNovikovMul k q a b` on `Fin q → k`,
   with direct coordinate proofs that every $\frac{1}{2}$-derivation is scalar and every compatible
   transposed Novikov-Poisson commutative product vanishes for `2 ≤ q`.
2. **Osborn's infinite-dimensional group-graded simple Novikov algebras** (`J = {0}`, `Δ ≠ ⊥`):
   `OsbornGroupNovikov k Δ b` on `Δ →₀ k`, equipped with `LeftNovikovRing` and
   `LeftNovikovAlgebra k` instances, proofs of infinite dimensionality, simplicity, scalar
   $\frac{1}{2}$-derivations, and vanishing transposed Novikov-Poisson products.
3. **Osborn's infinite-dimensional polynomial-graded simple Novikov algebras** (`J = ℕ`, arbitrary
   `Δ : AddSubgroup k` covering both `Δ = ⊥` and `Δ ≠ ⊥`): `OsbornPolyNovikov k Δ b` on
   `(Δ × ℕ) →₀ k`, equipped with `LeftNovikovRing` and `LeftNovikovAlgebra k` instances, proofs of
   infinite dimensionality, simplicity, scalar $\frac{1}{2}$-derivations, and vanishing transposed
   Novikov-Poisson products.

## Main declarations

- `Papers.arxiv_2602_12519.xuSimpleNovikovMul`,
  `Papers.arxiv_2602_12519.isTrivialHalfDerivation_xuSimpleNovikovMul`,
  `Papers.arxiv_2602_12519.not_isNontrivialHalfDerivation_xuSimpleNovikovMul_pow`,
  `Papers.arxiv_2602_12519.dot_eq_zero_xuSimpleNovikovMul`.
- `Papers.arxiv_2602_12519.OsbornGroupNovikov`,
  `Papers.arxiv_2602_12519.OsbornGroupNovikov.not_finiteDimensional`,
  `Papers.arxiv_2602_12519.OsbornGroupNovikov.isSimple`,
  `Papers.arxiv_2602_12519.isTrivialHalfDerivation_osbornGroupNovikov`,
  `Papers.arxiv_2602_12519.dot_eq_zero_osbornGroupNovikov`.
- `Papers.arxiv_2602_12519.OsbornPolyNovikov`,
  `Papers.arxiv_2602_12519.OsbornPolyNovikov.not_finiteDimensional`,
  `Papers.arxiv_2602_12519.OsbornPolyNovikov.isSimple`,
  `Papers.arxiv_2602_12519.isTrivialHalfDerivation_osbornPolyNovikov`,
  `Papers.arxiv_2602_12519.dot_eq_zero_osbornPolyNovikov`.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`, Section 4.2: Xu family Eq. (25)
  (`\label{eq-simple-Nov}`, L1684–1687), Theorem 4.11 (`\label{finitesimplethm}`, L1689–1722),
  Corollary 4.12 (L1725–1731), Osborn family Eq. (26) (`\label{infintefomula}`, L1740–1743),
  Theorem 4.13 (`\label{infinitesimplethm}`, L1748–1836), Corollary 4.14 (L1838–1844).

## Formalization Notes

- **Corollary 4.14 (`arXiv:2602.12519v1`, line 1839)**: The LaTeX source writes
  `Eq. (\ref{eq-simple-Nov})` (Xu's finite-dimensional characteristic-`p` family) in place of
  `Eq. (\ref{infintefomula})` (Osborn's infinite-dimensional characteristic-zero family analyzed in
  Theorem 4.13). Both `dot_eq_zero_osbornGroupNovikov` and `dot_eq_zero_osbornPolyNovikov`
  formalize the intended statement on `Eq. (\ref{infintefomula})`.
-/

public section

namespace Papers.arxiv_2602_12519

/-! ### 1. Shared bilinear vanishings and Xu's prime-power algebra -/

section SharedAndXuAlgebra

private lemma dot_eq_zero_of_two_linIndep_and_scalar {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] {e₁ e₂ : V}
    (hli : ∀ c₁ c₂ : k, c₁ • e₁ + c₂ • e₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    {dot : V →ₗ[k] V →ₗ[k] V} (hcomm : ∀ x y : V, dot x y = dot y x)
    (hscalar : ∀ z : V, ∃ α : k, ∀ x : V, dot z x = α • x) : dot = 0 := by
  choose α hα using hscalar
  have he12 : α e₂ • e₁ + (-α e₁) • e₂ = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, ← hα e₂ e₁, ← hα e₁ e₂, hcomm e₂ e₁, sub_self]
  have hαe₁ : α e₁ = 0 := neg_eq_zero.mp (hli (α e₂) (-α e₁) he12).2
  refine LinearMap.ext fun z ↦ LinearMap.ext fun x ↦ ?_
  have hz : α z • e₁ + (0 : k) • e₂ = 0 := by
    rw [zero_smul, add_zero, ← hα z e₁, hcomm z e₁, hα e₁ z, hαe₁, zero_smul]
  rw [hα z x, (hli (α z) 0 hz).1, zero_smul, LinearMap.zero_apply, LinearMap.zero_apply]

private lemma dot_eq_zero_of_all_halfDeriv_trivial {k A : Type*} [CommRing k]
    [NonUnitalNonAssocRing A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] {e₁ e₂ : A}
    (hli : ∀ c₁ c₂ : k, c₁ • e₁ + c₂ • e₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (htriv : ∀ φ : A →ₗ[k] A, IsHalfDerivation φ → IsTrivialHalfDerivation φ)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    dot = 0 := by
  refine dot_eq_zero_of_two_linIndep_and_scalar hli h.commAssoc.comm fun z ↦ ?_
  have hhd : IsHalfDerivation (dot z) :=
    isHalfDerivation_iff.mpr fun x y ↦ h.two_nsmul_dot_circ x y z
  obtain ⟨α, hα⟩ := isTrivialHalfDerivation_iff.mp (htriv (dot z) hhd)
  exact ⟨α, fun x ↦ LinearMap.congr_fun hα x⟩

private lemma pi_eq_sum_single {k : Type*} [CommRing k] {q : ℕ} (x : Fin q → k) :
    x = ∑ u : Fin q, x u • Pi.single u (1 : k) := by
  classical
  ext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w] <;> simp +contextual

private def xuBasisMul {k : Type*} [CommRing k] {q : ℕ} (a b : k) (u v : Fin q) : Fin q → k :=
  let last : Fin q := ⟨q - 1, Nat.sub_lt (Nat.zero_lt_of_lt u.isLt) Nat.one_pos⟩
  if v.val = 0 then (if u.val = 0 then a • Pi.single last 1 else 0)
  else
    (if hlt : u.val + v.val - 1 < q then
      (Nat.choose (u.val + v.val - 1) (v.val - 1) : k) •
        Pi.single (⟨u.val + v.val - 1, hlt⟩ : Fin q) 1
    else 0) + if u.val = 0 ∧ v.val = 1 then b • Pi.single last 1 else 0

/-- Explicit `k`-bilinear multiplication on `Fin q → k` defining Xu's finite-dimensional simple
Novikov algebra family with parameters `a, b : k` (indexing `{-1, 0, ..., q - 2}` by `Fin q` via
`u ↦ u - 1`). -/
def xuSimpleNovikovMul (k : Type*) [CommRing k] (q : ℕ) (a b : k) :
    (Fin q → k) →ₗ[k] (Fin q → k) →ₗ[k] (Fin q → k) :=
  LinearMap.mk₂ k
    (fun x y ↦ ∑ u : Fin q, ∑ v : Fin q, (x u * y v) • xuBasisMul a b u v)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_smul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_smul, Finset.smul_sum])

private lemma xuMul_left_single {k : Type*} [CommRing k] {q : ℕ} (a b : k) (u : Fin q)
    (y : Fin q → k) :
    xuSimpleNovikovMul k q a b (Pi.single u 1) y = ∑ v : Fin q, y v • xuBasisMul a b u v := by
  classical
  simp only [xuSimpleNovikovMul, LinearMap.mk₂_apply]; rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hu']
  · simp

private lemma xuMul_right_single {k : Type*} [CommRing k] {q : ℕ} (a b : k) (x : Fin q → k)
    (v : Fin q) :
    xuSimpleNovikovMul k q a b x (Pi.single v 1) = ∑ u : Fin q, x u • xuBasisMul a b u v := by
  classical
  simp only [xuSimpleNovikovMul, LinearMap.mk₂_apply]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single v] <;> simp +contextual [Pi.single_eq_of_ne]

private lemma xuSimpleNovikovMul_right_one {k : Type*} [CommRing k] {q : ℕ} (hq : 2 ≤ q)
    (a b : k) (x : Fin q → k) :
    xuSimpleNovikovMul k q a b x (Pi.single ⟨1, by omega⟩ 1) =
      x + (x ⟨0, by omega⟩ * b) • Pi.single ⟨q - 1, by omega⟩ 1 := by
  classical
  rw [xuMul_right_single]; ext w
  have hb_eval : ∀ u : Fin q, xuBasisMul a b u ⟨1, by omega⟩ w =
      (Pi.single u 1 : Fin q → k) w +
        (if u.val = 0 then b • (Pi.single ⟨q - 1, by omega⟩ 1 : Fin q → k) else 0) w := fun u ↦ by
    simp only [xuBasisMul, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, Nat.add_sub_cancel,
      Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_smul, and_true, Pi.add_apply,
      u.isLt, ↓reduceDIte]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb_eval, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single w] <;> simp +contextual
  · rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [mul_assoc]
    · intro u _ hu; simp [show u.val ≠ 0 from fun h0 ↦ hu (Fin.ext h0)]
    · simp

private lemma xuSimpleNovikovMul_single_one_of_ne_zero {k : Type*} [CommRing k] {q : ℕ}
    (hq : 2 ≤ q) (a b : k) {u : Fin q} (hu : u ≠ ⟨0, by omega⟩) :
    xuSimpleNovikovMul k q a b (Pi.single u 1) (Pi.single ⟨1, by omega⟩ 1) = Pi.single u 1 := by
  rw [xuSimpleNovikovMul_right_one hq, Pi.single_eq_of_ne (Ne.symm hu), zero_mul, zero_smul,
    add_zero]

private lemma xuSimpleNovikovMul_left_last {k : Type*} [CommRing k] {q : ℕ} (hq : 2 ≤ q)
    (a b : k) (y : Fin q → k) :
    xuSimpleNovikovMul k q a b (Pi.single ⟨q - 1, by omega⟩ 1) y =
      y ⟨1, by omega⟩ • Pi.single ⟨q - 1, by omega⟩ 1 := by
  classical
  have hlast0 : ¬ (q - 1 = 0) := by omega
  rw [xuMul_left_single, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp only [xuBasisMul, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, hlast0, false_and, add_zero,
      Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_smul]
    split_ifs with hlt
    · rfl
    · omega
  · intro v _ hv; by_cases hv0 : v.val = 0
    · simp [xuBasisMul, hv0, hlast0]
    · have hv1 : v.val ≠ 1 := fun h1 ↦ hv (Fin.ext h1)
      simp [xuBasisMul, hv0, show ¬ (q - 1 + v.val - 1 < q) by omega, hlast0]
  · simp

private lemma xuSimpleNovikovMul_left_one {k : Type*} [CommRing k] {q : ℕ} (hq : 2 ≤ q)
    (a b : k) (y : Fin q → k) :
    xuSimpleNovikovMul k q a b (Pi.single ⟨1, by omega⟩ 1) y = fun w ↦ (w.val : k) * y w := by
  classical
  rw [xuMul_left_single]; ext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · by_cases hw0 : w.val = 0
    · simp [xuBasisMul, hw0]
    · have hch : Nat.choose w.val (w.val - 1) = w.val := by
        rcases w with ⟨_ | m, hm⟩
        · exact absurd rfl hw0
        · simp [Nat.choose_succ_self_right]
      simp only [xuBasisMul, hw0, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide,
        false_and, add_zero, show 1 + w.val - 1 = w.val by omega]
      split_ifs with hlt
      · simp [hch, mul_comm]
      · exact absurd w.isLt hlt
  · intro v _ hv; by_cases hv0 : v.val = 0
    · simp [xuBasisMul, hv0]
    · simp only [xuBasisMul, hv0, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide,
        false_and, add_zero, show 1 + v.val - 1 = v.val by omega]
      split_ifs with hlt
      · simp [Pi.single_eq_of_ne (show w ≠ ⟨v.val, hlt⟩ from
          fun heq ↦ hv (Fin.ext (congrArg Fin.val heq.symm)))]
      · simp
  · simp

private lemma xuSimpleNovikovMul_right_zero {k : Type*} [CommRing k] {q : ℕ} (hq : 2 ≤ q)
    (a b : k) (x : Fin q → k) :
    xuSimpleNovikovMul k q a b x (Pi.single ⟨0, by omega⟩ 1) =
      (x ⟨0, by omega⟩ * a) • Pi.single ⟨q - 1, by omega⟩ 1 := by
  classical
  rw [xuMul_right_single, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [xuBasisMul, smul_smul]
  · intro u _ hu; simp [xuBasisMul, show u.val ≠ 0 from fun h0 ↦ hu (Fin.ext h0)]
  · simp

private lemma xuSimpleNovikovMul_left_zero_apply_lt {k : Type*} [CommRing k] {q : ℕ}
    (a b : k) (y : Fin q → k) {m : Fin q} (hm : m.val + 1 < q) :
    xuSimpleNovikovMul k q a b (Pi.single ⟨0, Nat.zero_lt_of_lt hm⟩ 1) y m = y ⟨m.val + 1, hm⟩ := by
  classical
  rw [xuMul_left_single]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hm_ne_last : ∀ hlt : q - 1 < q, m ≠ ⟨q - 1, hlt⟩ := fun _ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  rw [Finset.sum_eq_single ⟨m.val + 1, hm⟩]
  · simp only [xuBasisMul, show ¬ (m.val + 1 = 0) by omega, ↓reduceIte,
      Nat.zero_add, Nat.add_sub_cancel, true_and, Pi.add_apply]
    split_ifs with hlt
    · simp [Nat.choose_self, Pi.single_eq_of_ne (hm_ne_last _)]
    · simp [Nat.choose_self]
    · exact absurd m.isLt hlt
    · exact absurd m.isLt hlt
  · intro v _ hv; by_cases hv0 : v.val = 0
    · simp [xuBasisMul, hv0, Pi.single_eq_of_ne (hm_ne_last _)]
    · simp only [xuBasisMul, hv0, ↓reduceIte, Nat.zero_add, true_and, Pi.add_apply]
      have hne_sub : ∀ hlt : v.val - 1 < q, m ≠ ⟨v.val - 1, hlt⟩ := fun _ heq ↦ by
        apply hv; ext; have hval := congrArg Fin.val heq; dsimp at hval ⊢; omega
      split_ifs with hlt
      · simp [Pi.single_eq_of_ne (hne_sub _), Pi.single_eq_of_ne (hm_ne_last _)]
      · simp [Pi.single_eq_of_ne (hne_sub _)]
      · omega
      · omega
  · simp

/-- Direct coordinate proof on Xu's explicit algebra `xuSimpleNovikovMul k q a b`: for every
`2 ≤ q` (in particular `q = p ^ n` for any prime `p > 2` and `n ≥ 1`), every
$\frac{1}{2}$-derivation of `LinearMap.BilinAlg (xuSimpleNovikovMul k q a b)` is scalar. -/
theorem isTrivialHalfDerivation_xuSimpleNovikovMul {k : Type*} [CommRing k] {q : ℕ}
    (hq : 2 ≤ q) (a b : k)
    {φ : LinearMap.BilinAlg (xuSimpleNovikovMul k q a b) →ₗ[k]
      LinearMap.BilinAlg (xuSimpleNovikovMul k q a b)}
    (hφ : IsHalfDerivation φ) : IsTrivialHalfDerivation φ := by
  classical
  let ψ : (Fin q → k) →ₗ[k] (Fin q → k) :=
    (LinearMap.ofBilinAlg (xuSimpleNovikovMul k q a b)).toLinearMap ∘ₗ φ ∘ₗ
      (LinearMap.toBilinAlg (xuSimpleNovikovMul k q a b)).toLinearMap
  have hψ : ∀ x y : Fin q → k, (2 : k) • ψ (xuSimpleNovikovMul k q a b x y) =
      xuSimpleNovikovMul k q a b (ψ x) y + xuSimpleNovikovMul k q a b x (ψ y) :=
    fun x y ↦ congrArg LinearMap.BilinAlg.val (isHalfDerivation_iff_two_smul.mp hφ ⟨x⟩ ⟨y⟩)
  have h0_ne_last : (⟨0, by omega⟩ : Fin q) ≠ ⟨q - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have h0_ne_1 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hsolve_u : ∀ (u : Fin q) (c : k), u ≠ ⟨0, by omega⟩ →
      (2 : k) • ψ (Pi.single u 1) =
        (ψ (Pi.single u 1) + (ψ (Pi.single u 1) ⟨0, by omega⟩ * b) •
          Pi.single ⟨q - 1, by omega⟩ 1) + c • Pi.single u 1 →
      ψ (Pi.single u 1) = c • Pi.single u 1 := fun u c hu0 heq ↦ by
    have hu_0 : ψ (Pi.single u 1) ⟨0, by omega⟩ = 0 := by
      have hc := congrFun heq ⟨0, by omega⟩
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_of_ne h0_ne_last,
        Pi.single_eq_of_ne (Ne.symm hu0), mul_zero, add_zero, two_mul] at hc
      linear_combination hc
    ext w; have hc := congrFun heq w; rw [hu_0] at hc
    simp only [zero_mul, zero_smul, add_zero, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      two_mul] at hc ⊢
    linear_combination hc
  have hψ_last : ψ (Pi.single ⟨q - 1, by omega⟩ 1) =
      ψ (Pi.single ⟨1, by omega⟩ 1) ⟨1, by omega⟩ • Pi.single ⟨q - 1, by omega⟩ 1 := by
    have h1 := hψ (Pi.single ⟨q - 1, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)
    rw [xuSimpleNovikovMul_single_one_of_ne_zero hq a b h0_ne_last.symm,
      xuSimpleNovikovMul_right_one hq, xuSimpleNovikovMul_left_last hq] at h1
    exact hsolve_u _ _ h0_ne_last.symm h1
  have h1_0 : ψ (Pi.single ⟨1, by omega⟩ 1) ⟨0, by omega⟩ = 0 := by
    have h2 := hψ (Pi.single ⟨1, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)
    rw [xuSimpleNovikovMul_single_one_of_ne_zero hq a b h0_ne_1.symm,
      xuSimpleNovikovMul_right_one hq, xuSimpleNovikovMul_left_one hq] at h2
    have hc := congrFun h2 ⟨0, by omega⟩
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_of_ne h0_ne_last,
      mul_zero, add_zero, Nat.cast_zero, zero_mul, two_mul] at hc
    linear_combination hc
  have hψ_0 : ψ (Pi.single ⟨0, by omega⟩ 1) =
      ψ (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩ • Pi.single ⟨0, by omega⟩ 1 := by
    have h3 := hψ (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1)
    have he_0_0 : xuSimpleNovikovMul k q a b (Pi.single ⟨0, by omega⟩ 1)
        (Pi.single ⟨0, by omega⟩ 1) = a • Pi.single ⟨q - 1, by omega⟩ 1 := by
      rw [xuSimpleNovikovMul_right_zero hq]; simp
    rw [he_0_0, map_smul, hψ_last, xuSimpleNovikovMul_right_zero hq] at h3
    ext w; by_cases hw : w = ⟨0, by omega⟩
    · subst hw; simp
    · have hw_pos : 0 < w.val := Nat.pos_of_ne_zero fun h0 ↦ hw (Fin.ext h0)
      let m : Fin q := ⟨w.val - 1, by omega⟩
      have hm : m.val + 1 < q := by dsimp [m]; omega
      have hc := congrFun h3 m
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        Pi.single_eq_of_ne (show m ≠ ⟨q - 1, by omega⟩ from
          fun h ↦ by have hv := congrArg Fin.val h; dsimp [m] at hv; omega),
        mul_zero, zero_add] at hc
      rw [xuSimpleNovikovMul_left_zero_apply_lt a b _ hm,
        show (⟨m.val + 1, hm⟩ : Fin q) = w from Fin.ext (by dsimp [m]; omega)] at hc
      rw [← hc, Pi.smul_apply, Pi.single_eq_of_ne hw, smul_zero]
  have hstep4 := hψ (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ 1)
  have he_0_1 : xuSimpleNovikovMul k q a b (Pi.single ⟨0, by omega⟩ 1)
      (Pi.single ⟨1, by omega⟩ 1) = Pi.single ⟨0, by omega⟩ 1 + b • Pi.single ⟨q - 1, by omega⟩ 1 :=
    by rw [xuSimpleNovikovMul_right_one hq]; simp
  rw [he_0_1, map_add, map_smul, hψ_0, hψ_last, map_smul, LinearMap.smul_apply, he_0_1] at hstep4
  have h00_eq_11 : ψ (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩ =
      ψ (Pi.single ⟨1, by omega⟩ 1) ⟨1, by omega⟩ := by
    have hc := congrFun hstep4 ⟨0, by omega⟩
    have hm0 : (⟨0, by omega⟩ : Fin q).val + 1 < q := by dsimp; omega
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h0_ne_last, mul_one, mul_zero, add_zero] at hc
    rw [xuSimpleNovikovMul_left_zero_apply_lt a b _ hm0] at hc; linear_combination hc
  have hψ_1 : ψ (Pi.single ⟨1, by omega⟩ 1) =
      ψ (Pi.single ⟨1, by omega⟩ 1) ⟨1, by omega⟩ • Pi.single ⟨1, by omega⟩ 1 := by
    ext w; by_cases hw0 : w = ⟨0, by omega⟩
    · subst hw0; simp [h1_0]
    · by_cases hw1 : w = ⟨1, by omega⟩
      · subst hw1; simp
      · have hw_gt1 : 1 < w.val := by
          have : w.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
          have : w.val ≠ 1 := fun h ↦ hw1 (Fin.ext h); omega
        let m : Fin q := ⟨w.val - 1, by omega⟩
        have hm : m.val + 1 < q := by dsimp [m]; omega
        have hc := congrFun hstep4 m
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Pi.single_eq_of_ne (show m ≠ ⟨0, by omega⟩ from
            fun h ↦ by have hv := congrArg Fin.val h; dsimp [m] at hv; omega),
          Pi.single_eq_of_ne (show m ≠ ⟨q - 1, by omega⟩ from
            fun h ↦ by have hv := congrArg Fin.val h; dsimp [m] at hv; omega),
          mul_zero, add_zero, zero_add] at hc
        rw [xuSimpleNovikovMul_left_zero_apply_lt a b _ hm,
          show (⟨m.val + 1, hm⟩ : Fin q) = w from Fin.ext (by dsimp [m]; omega)] at hc
        rw [← hc, Pi.smul_apply, Pi.single_eq_of_ne hw1, smul_zero]
  let c := ψ (Pi.single ⟨1, by omega⟩ 1) ⟨1, by omega⟩
  have hψ_all : ∀ u : Fin q, ψ (Pi.single u 1) = c • Pi.single u 1 := fun u ↦ by
    by_cases hu0 : u = ⟨0, by omega⟩
    · rw [hu0, hψ_0, h00_eq_11]
    · have h5 := hψ (Pi.single u 1) (Pi.single ⟨1, by omega⟩ 1)
      rw [xuSimpleNovikovMul_single_one_of_ne_zero hq a b hu0, hψ_1, map_smul,
        xuSimpleNovikovMul_single_one_of_ne_zero hq a b hu0, xuSimpleNovikovMul_right_one hq] at h5
      exact hsolve_u u c hu0 h5
  refine isTrivialHalfDerivation_iff.mpr ⟨c, LinearMap.ext fun x ↦ ?_⟩
  apply (LinearMap.ofBilinAlg (xuSimpleNovikovMul k q a b)).injective
  change ψ x.val = c • x.val; conv_lhs => rw [pi_eq_sum_single x.val]
  rw [map_sum]; simp only [map_smul, hψ_all]
  ext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w] <;> simp +contextual [mul_comm]

/-- Prime-power specialization of Xu's explicit algebra: for any `p > 2` and `n ≥ 1`,
`LinearMap.BilinAlg (xuSimpleNovikovMul k (p ^ n) a b)` has no nontrivial
$\frac{1}{2}$-derivations. -/
theorem not_isNontrivialHalfDerivation_xuSimpleNovikovMul_pow {k : Type*} [CommRing k] {p n : ℕ}
    (hp : 2 < p) (hn : 1 ≤ n) (a b : k)
    (φ : LinearMap.BilinAlg (xuSimpleNovikovMul k (p ^ n) a b) →ₗ[k]
      LinearMap.BilinAlg (xuSimpleNovikovMul k (p ^ n) a b)) :
    ¬ IsNontrivialHalfDerivation φ := by
  rw [isNontrivialHalfDerivation_iff]
  refine fun ⟨hφ, hnt⟩ ↦ hnt (isTrivialHalfDerivation_xuSimpleNovikovMul ?_ a b hφ)
  exact le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ p) 1) (Nat.pow_le_pow_right (by omega) hn)

/-- Direct coordinate proof on `xuSimpleNovikovMul k q a b`: for `2 ≤ q`, every compatible
transposed Novikov-Poisson commutative associative multiplication `dot` vanishes (`dot = 0`). -/
theorem dot_eq_zero_xuSimpleNovikovMul {k : Type*} [CommRing k] {q : ℕ} (hq : 2 ≤ q) (a b : k)
    {dot : (Fin q → k) →ₗ[k] (Fin q → k) →ₗ[k] (Fin q → k)}
    (h : IsTransposedNovikovPoisson dot (xuSimpleNovikovMul k q a b)) : dot = 0 := by
  let mul := xuSimpleNovikovMul k q a b
  have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  refine dot_eq_zero_of_two_linIndep_and_scalar
    (e₁ := Pi.single ⟨0, by omega⟩ 1) (e₂ := Pi.single ⟨1, by omega⟩ 1) (fun c₁ c₂ hc ↦ ?_)
    h.commAssoc.comm fun z ↦ ?_
  · have h1 := congrFun hc ⟨0, by omega⟩; have h2 := congrFun hc ⟨1, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2
    exact ⟨h1, h2⟩
  · let φ : LinearMap.BilinAlg mul →ₗ[k] LinearMap.BilinAlg mul :=
      (LinearMap.toBilinAlg mul).toLinearMap ∘ₗ dot z ∘ₗ (LinearMap.ofBilinAlg mul).toLinearMap
    have hφ : IsHalfDerivation φ := isHalfDerivation_iff.mpr fun x y ↦
      LinearMap.BilinAlg.ext <| by
        change 2 • dot z (mul x.val y.val) = mul (dot z x.val) y.val + mul x.val (dot z y.val)
        exact h.two_nsmul_dot_circ x.val y.val z
    obtain ⟨α, hα⟩ := isTrivialHalfDerivation_iff.mp
      (isTrivialHalfDerivation_xuSimpleNovikovMul hq a b hφ)
    exact ⟨α, fun x ↦ congrArg LinearMap.BilinAlg.val (LinearMap.congr_fun hα ⟨x⟩)⟩

end SharedAndXuAlgebra

/-! ### 2. Osborn's group-graded infinite-dimensional simple Novikov algebras (`J = {0}`) -/

section FinsuppBilinHelpers

private noncomputable def finsuppBilin {k X : Type*} [CommRing k]
    (m : X → X → (X →₀ k)) : (X →₀ k) →ₗ[k] (X →₀ k) →ₗ[k] (X →₀ k) :=
  Finsupp.llift ((X →₀ k) →ₗ[k] (X →₀ k)) k k X fun u ↦ Finsupp.llift (X →₀ k) k k X (m u)

private lemma finsuppBilin_single_one {k X : Type*} [CommRing k]
    (m : X → X → (X →₀ k)) (u v : X) :
    finsuppBilin m (Finsupp.single u 1) (Finsupp.single v 1) = m u v := by
  have h1 : finsuppBilin m (Finsupp.single u 1) = Finsupp.llift (X →₀ k) k k X (m u) :=
    congrFun ((Finsupp.llift _ k k X).symm_apply_apply _) u
  rw [h1]; exact congrFun ((Finsupp.llift (X →₀ k) k k X).symm_apply_apply (m u)) v

private lemma finsupp_lhom_ext_one {k X N : Type*} [CommRing k] [AddCommGroup N] [Module k N]
    {f g : (X →₀ k) →ₗ[k] N}
    (h : ∀ u : X, f (Finsupp.single u 1) = g (Finsupp.single u 1)) : f = g :=
  (Finsupp.llift N k k X).symm.injective (funext h)

private def bilinAssocTrilin {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (B : M →ₗ[k] M →ₗ[k] M) : M →ₗ[k] M →ₗ[k] M →ₗ[k] M :=
  LinearMap.mk₂ k (fun u v ↦ B (B u v) - B u ∘ₗ B v)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp only [map_add, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp only [map_add, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub])

private def bilinRightMulTrilin {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (B : M →ₗ[k] M →ₗ[k] M) : M →ₗ[k] M →ₗ[k] M →ₗ[k] M :=
  LinearMap.mk₂ k (fun u v ↦ B (B u v))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

private def bilinRightMulFlipTrilin {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (B : M →ₗ[k] M →ₗ[k] M) : M →ₗ[k] M →ₗ[k] M →ₗ[k] M :=
  LinearMap.mk₂ k (fun u v ↦ (B.comp (B u)).flip v)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

private lemma finsuppBilin_assoc_symm {k X : Type*} [CommRing k] {m : X → X → (X →₀ k)}
    (hbasis : ∀ u v w : X,
      bilinAssocTrilin (finsuppBilin m) (Finsupp.single u 1) (Finsupp.single v 1)
          (Finsupp.single w 1) =
        bilinAssocTrilin (finsuppBilin m) (Finsupp.single v 1) (Finsupp.single u 1)
          (Finsupp.single w 1))
    (x y z : X →₀ k) :
    finsuppBilin m (finsuppBilin m x y) z - finsuppBilin m x (finsuppBilin m y z) =
      finsuppBilin m (finsuppBilin m y x) z - finsuppBilin m y (finsuppBilin m x z) := by
  have hL : bilinAssocTrilin (finsuppBilin m) = (bilinAssocTrilin (finsuppBilin m)).flip :=
    finsupp_lhom_ext_one fun u ↦ finsupp_lhom_ext_one fun v ↦ finsupp_lhom_ext_one fun w ↦
      hbasis u v w
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hL x) y) z

private lemma finsuppBilin_mul_right_comm {k X : Type*} [CommRing k] {m : X → X → (X →₀ k)}
    (hbasis : ∀ u v w : X,
      bilinRightMulTrilin (finsuppBilin m) (Finsupp.single u 1) (Finsupp.single v 1)
          (Finsupp.single w 1) =
        bilinRightMulFlipTrilin (finsuppBilin m) (Finsupp.single u 1) (Finsupp.single v 1)
          (Finsupp.single w 1))
    (x y z : X →₀ k) :
    finsuppBilin m (finsuppBilin m x y) z = finsuppBilin m (finsuppBilin m x z) y := by
  have hR : bilinRightMulTrilin (finsuppBilin m) = bilinRightMulFlipTrilin (finsuppBilin m) :=
    finsupp_lhom_ext_one fun u ↦ finsupp_lhom_ext_one fun v ↦ finsupp_lhom_ext_one fun w ↦
      hbasis u v w
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hR x) y) z

private lemma exists_ne_zero_of_addSubgroup_ne_bot {G : Type*} [AddGroup G]
    {Δ : AddSubgroup G} (hΔ : Δ ≠ ⊥) : ∃ δ : Δ, δ ≠ 0 := by
  by_contra hall; push Not at hall
  exact hΔ (eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (hall ⟨x, hx⟩))

private lemma not_finiteDimensional_of_nat_linIndep {k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] (v : ℕ → M) (hli : LinearIndependent k v) : ¬ FiniteDimensional k M := fun _ ↦ by
  let n := Module.finrank k M
  have hle := (hli.comp Fin.val (Fin.val_injective (n := n + 1))).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

end FinsuppBilinHelpers

section OsbornGroupNovikov

private noncomputable def osbornGroupMul (k : Type*) [CommRing k] (Δ : AddSubgroup k) (b : k) :
    (Δ →₀ k) →ₗ[k] (Δ →₀ k) →ₗ[k] (Δ →₀ k) :=
  finsuppBilin fun α β ↦ ((β : k) + b) • Finsupp.single (α + β) 1

/-- Osborn's infinite-dimensional group-graded Novikov algebra on `Δ →₀ k` with basis
multiplication `x_α * x_β = ((β : k) + b) • x_{α + β}` for `Δ ≤ k` and `b : k`. -/
@[ext]
structure OsbornGroupNovikov (k : Type*) [CommRing k] (Δ : AddSubgroup k) (b : k) where
  /-- Underlying finitely supported formal linear combination in `Δ →₀ k`. -/
  val : Δ →₀ k

namespace OsbornGroupNovikov

noncomputable section RingAndAlgebra

variable {k : Type*} [CommRing k] {Δ : AddSubgroup k} {b : k}

instance instZero : Zero (OsbornGroupNovikov k Δ b) := ⟨⟨0⟩⟩
instance instInhabited : Inhabited (OsbornGroupNovikov k Δ b) := ⟨0⟩
instance instAdd : Add (OsbornGroupNovikov k Δ b) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (OsbornGroupNovikov k Δ b) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (OsbornGroupNovikov k Δ b) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMul {S : Type*} [SMul S (Δ →₀ k)] : SMul S (OsbornGroupNovikov k Δ b) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩
instance instMul : Mul (OsbornGroupNovikov k Δ b) :=
  ⟨fun x y ↦ ⟨Finsupp.llift ((Δ →₀ k) →ₗ[k] (Δ →₀ k)) k k Δ
    (fun α ↦ Finsupp.llift (Δ →₀ k) k k Δ fun β ↦ ((β : k) + b) • Finsupp.single (α + β) 1)
    x.val y.val⟩⟩

@[simp] theorem zero_val : (0 : OsbornGroupNovikov k Δ b).val = 0 := by rfl
@[simp] theorem add_val (x y : OsbornGroupNovikov k Δ b) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : OsbornGroupNovikov k Δ b) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : OsbornGroupNovikov k Δ b) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val {S : Type*} [SMul S (Δ →₀ k)] (s : S) (x : OsbornGroupNovikov k Δ b) :
    (s • x).val = s • x.val := by rfl
private lemma mul_val (x y : OsbornGroupNovikov k Δ b) :
    (x * y).val = osbornGroupMul k Δ b x.val y.val := rfl

instance instAddCommGroup : AddCommGroup (OsbornGroupNovikov k Δ b) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ OsbornGroupNovikov.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module k (OsbornGroupNovikov k Δ b) :=
  Function.Injective.module k ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ OsbornGroupNovikov.ext) (fun _ _ ↦ rfl)
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (OsbornGroupNovikov k Δ b) where
  __ := instAddCommGroup
  mul := (· * ·)
  left_distrib _ _ _ := by apply OsbornGroupNovikov.ext; simp [mul_val]
  right_distrib _ _ _ := by apply OsbornGroupNovikov.ext; simp [mul_val]
  zero_mul _ := by apply OsbornGroupNovikov.ext; simp [mul_val]
  mul_zero _ := by apply OsbornGroupNovikov.ext; simp [mul_val]
instance instIsScalarTower :
    IsScalarTower k (OsbornGroupNovikov k Δ b) (OsbornGroupNovikov k Δ b) :=
  ⟨fun _ _ _ ↦ by apply OsbornGroupNovikov.ext; simp [mul_val]⟩
instance instSMulCommClass :
    SMulCommClass k (OsbornGroupNovikov k Δ b) (OsbornGroupNovikov k Δ b) :=
  ⟨fun _ _ _ ↦ by apply OsbornGroupNovikov.ext; simp [mul_val]⟩

/-- Canonical `k`-linear equivalence between `OsbornGroupNovikov k Δ b` and `Δ →₀ k`. -/
def equivFinsupp : OsbornGroupNovikov k Δ b ≃ₗ[k] (Δ →₀ k) :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Standard basis element `x_α` of `OsbornGroupNovikov k Δ b` for `α : Δ`. -/
def basis (α : Δ) : OsbornGroupNovikov k Δ b := ⟨Finsupp.single α 1⟩
/-- Coordinate functional extracting the coefficient of `basis α`. -/
def coeff (α : Δ) : OsbornGroupNovikov k Δ b →ₗ[k] k :=
  (Finsupp.lapply α).comp equivFinsupp.toLinearMap
@[simp] theorem coeff_apply (α : Δ) (x : OsbornGroupNovikov k Δ b) : coeff α x = x.val α := by rfl
theorem coeff_basis (μ α : Δ) :
    coeff (k := k) (b := b) μ (basis α) = Finsupp.single α (1 : k) μ := by rfl
@[simp] theorem basis_mul_basis (α β : Δ) :
    basis (k := k) (b := b) α * basis β = ((β : k) + b) • basis (α + β) := by
  apply OsbornGroupNovikov.ext; exact finsuppBilin_single_one _ α β

private lemma lhom_ext_basis {N : Type*} [AddCommGroup N] [Module k N]
    {f g : OsbornGroupNovikov k Δ b →ₗ[k] N} (h : ∀ α : Δ, f (basis α) = g (basis α)) : f = g :=
  LinearMap.ext fun x ↦ LinearMap.congr_fun
    (finsupp_lhom_ext_one (f := f.comp equivFinsupp.symm.toLinearMap)
      (g := g.comp equivFinsupp.symm.toLinearMap) h) x.val

instance instLeftNovikovRing : LeftNovikovRing (OsbornGroupNovikov k Δ b) where
  __ := instNonUnitalNonAssocRing
  assoc_symm' x y z := by
    apply OsbornGroupNovikov.ext
    refine finsuppBilin_assoc_symm (fun α β γ ↦ ?_) x.val y.val z.val
    change (associator (basis (k := k) (b := b) α) (basis β) (basis γ)).val =
      (associator (basis (k := k) (b := b) β) (basis α) (basis γ)).val
    refine congrArg OsbornGroupNovikov.val ?_
    simp only [associator_apply, basis_mul_basis, smul_mul_assoc, mul_smul_comm, ← sub_smul,
      smul_smul, AddSubgroup.coe_add,
      show α + (β + γ) = α + β + γ from (add_assoc α β γ).symm,
      show β + (α + γ) = β + α + γ from (add_assoc β α γ).symm, add_comm β α]
    congr 1; ring
  mul_right_comm' x y z := by
    apply OsbornGroupNovikov.ext
    refine finsuppBilin_mul_right_comm (fun α β γ ↦ ?_) x.val y.val z.val
    change (basis (k := k) (b := b) α * basis β * basis γ).val =
      (basis (k := k) (b := b) α * basis γ * basis β).val
    refine congrArg OsbornGroupNovikov.val ?_
    simp only [basis_mul_basis, smul_mul_assoc, smul_smul, add_right_comm α β γ]
    congr 1; ring

instance instLeftNovikovAlgebra : LeftNovikovAlgebra k (OsbornGroupNovikov k Δ b) where
  __ := instModule
  __ := instIsScalarTower
  __ := instSMulCommClass

private lemma coeff_basis_mul (μ α : Δ) (y : OsbornGroupNovikov k Δ b) :
    coeff μ (basis α * y) = (((μ - α : Δ) : k) + b) * coeff (μ - α) y := by
  classical
  refine LinearMap.congr_fun (f := (coeff μ).comp (LinearMap.mulLeft k (basis α)))
    (g := (((μ - α : Δ) : k) + b) • coeff (μ - α)) (lhom_ext_basis fun β ↦ ?_) y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul,
    basis_mul_basis, map_smul, coeff_basis, Finsupp.single_apply]
  by_cases hβ : β = μ - α
  · subst hβ; simp [add_sub_cancel]
  · simp [hβ, show α + β ≠ μ from fun h ↦ hβ (eq_sub_of_add_eq' h)]

private lemma coeff_mul_basis (μ β : Δ) (x : OsbornGroupNovikov k Δ b) :
    coeff μ (x * basis β) = ((β : k) + b) * coeff (μ - β) x := by
  classical
  refine LinearMap.congr_fun (f := (coeff μ).comp (LinearMap.mulRight k (basis β)))
    (g := ((β : k) + b) • coeff (μ - β)) (lhom_ext_basis fun α ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul,
    basis_mul_basis, map_smul, coeff_basis, Finsupp.single_apply]
  by_cases hα : α = μ - β
  · subst hα; simp [sub_add_cancel]
  · simp [hα, show α + β ≠ μ from fun h ↦ hα (eq_sub_of_add_eq h)]

end RingAndAlgebra

section FieldCharZero

variable {k : Type*} [Field k] [CharZero k] {Δ : AddSubgroup k}

/-- Whenever `Δ ≠ ⊥` over a characteristic-zero field, `OsbornGroupNovikov k Δ b` is
infinite-dimensional. -/
theorem not_finiteDimensional (hΔ : Δ ≠ ⊥) (b : k) :
    ¬ FiniteDimensional k (OsbornGroupNovikov k Δ b) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_ne_zero_of_addSubgroup_ne_bot hΔ
  have hδ_coe : (δ : k) ≠ 0 := fun hc ↦ hδ (Subtype.ext hc)
  refine not_finiteDimensional_of_nat_linIndep (fun n : ℕ ↦ basis (n • δ))
    (linearIndependent_iff'.mpr fun s c hsum i hi ↦ ?_)
  have hc := congrArg (coeff (i • δ)) hsum
  simp only [map_sum, map_smul, map_zero, smul_eq_mul, coeff_basis] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    simp only [Finsupp.single_apply, show ¬ (j • δ = i • δ) from fun heq ↦ hj <|
      Nat.cast_injective <| mul_right_cancel₀ hδ_coe
        (by simpa [nsmul_eq_mul] using congrArg Subtype.val heq), ↓reduceIte, mul_zero]
  · exact fun hni ↦ absurd hi hni

/-- Whenever `Δ ≠ ⊥` over a characteristic-zero field, `OsbornGroupNovikov k Δ b` is a simple
nonassociative `k`-algebra for every scalar `b : k`. -/
theorem isSimple (hΔ : Δ ≠ ⊥) (b : k) : NonAssocAlgebra.IsSimple k (OsbornGroupNovikov k Δ b) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_ne_zero_of_addSubgroup_ne_bot hΔ
  have hδ_coe : (δ : k) ≠ 0 := fun hc ↦ hδ (Subtype.ext hc)
  rw [NonAssocAlgebra.isSimple_iff]
  refine ⟨?_, fun I hI ↦ ?_⟩
  · by_cases hb0 : b = 0
    · refine ⟨(basis 0 : OsbornGroupNovikov k Δ b), basis δ, fun h0 ↦ hδ_coe ?_⟩
      rw [basis_mul_basis] at h0; simpa [hb0, basis] using congrArg (coeff (b := b) δ) h0
    · refine ⟨(basis 0 : OsbornGroupNovikov k Δ b), basis 0, fun h0 ↦ hb0 ?_⟩
      rw [basis_mul_basis] at h0; simpa [basis] using congrArg (coeff (b := b) 0) h0
  · by_cases hIbot : I = ⊥
    · exact Or.inl hIbot
    · right
      obtain ⟨y₀, hy₀I, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
      have hex_basis : ∃ α : Δ, basis α ∈ I := by
        suffices ∀ n : ℕ, ∀ y ∈ I, y ≠ 0 → y.val.support.card = n → ∃ α : Δ, basis α ∈ I from
          this y₀.val.support.card y₀ hy₀I hy₀_ne rfl
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro y hyI hy_ne hcard
          obtain ⟨α₁, hα₁⟩ :=
            Finsupp.support_nonempty_iff.mpr fun h0 ↦ hy_ne (OsbornGroupNovikov.ext h0)
          by_cases hsub : y.val.support ⊆ {α₁}
          · have hy_eq : y = coeff α₁ y • basis α₁ := by
              ext μ; by_cases hμ : μ = α₁
              · subst μ; simp [basis]
              · simp [basis, Finsupp.notMem_support_iff.mp
                  (fun hm ↦ hμ (Finset.mem_singleton.mp (hsub hm))),
                  show ¬ (α₁ = μ) from fun h ↦ hμ h.symm]
            have hyI' : y ∈ I := hyI; rw [hy_eq] at hyI'
            have hsmul := I.smul_mem (coeff α₁ y)⁻¹ hyI'
            have hne : coeff α₁ y ≠ 0 := Finsupp.mem_support_iff.mp hα₁
            exact ⟨α₁, by rwa [inv_smul_smul₀ hne] at hsmul⟩
          · obtain ⟨α₂, hα₂, hα₂_ne1⟩ := Finset.not_subset.mp hsub
            rw [Finset.mem_singleton] at hα₂_ne1
            let y' : OsbornGroupNovikov k Δ b := basis 0 * y - ((α₂ : k) + b) • y
            have hcoeff_y' : ∀ μ : Δ, coeff μ y' = ((μ : k) - (α₂ : k)) * coeff μ y := fun μ ↦ by
              simp only [y', map_sub, map_smul, coeff_basis_mul, sub_zero, smul_eq_mul]; ring
            have hy'_ne : y' ≠ 0 := fun h0 ↦ by
              have hc := congrArg (coeff α₁) h0
              rw [hcoeff_y', map_zero, mul_eq_zero] at hc
              exact hc.elim (fun hd ↦ hα₂_ne1 (Subtype.ext (sub_eq_zero.mp hd).symm))
                (Finsupp.mem_support_iff.mp hα₁)
            have hssub : y'.val.support ⊂ y.val.support :=
              (Finset.ssubset_iff_of_subset fun μ hμ ↦ by
                rw [Finsupp.mem_support_iff] at hμ ⊢
                exact fun hy0 ↦ hμ (by
                  change coeff μ y' = 0; rw [hcoeff_y', coeff_apply, hy0, mul_zero])).mpr
                ⟨α₂, hα₂, by
                  rw [Finsupp.mem_support_iff, not_not]
                  change coeff α₂ y' = 0; rw [hcoeff_y', sub_self, zero_mul]⟩
            exact ih _ (hcard ▸ Finset.card_lt_card hssub) y'
              (I.sub_mem (hI.1 (basis 0) y hyI) (I.smul_mem _ hyI)) hy'_ne rfl
      obtain ⟨α₀, hα₀⟩ := hex_basis
      have hall_basis : ∀ γ : Δ, basis γ ∈ I := fun γ ↦ by
        let β : Δ := γ - α₀
        have hsum : α₀ + β = γ := add_sub_cancel α₀ γ
        by_cases hβb : (β : k) + b ≠ 0
        · have hmul := hI.2 (basis α₀) hα₀ (basis β)
          rw [basis_mul_basis, hsum] at hmul
          have hsm := I.smul_mem ((β : k) + b)⁻¹ hmul
          rwa [inv_smul_smul₀ hβb] at hsm
        · push Not at hβb
          let η : Δ := if (δ : k) + b = 0 then δ + δ else δ
          have hη_coe : (η : k) ≠ 0 := by
            dsimp only [η]; split_ifs
            · rw [AddSubgroup.coe_add, ← two_mul]; exact mul_ne_zero two_ne_zero hδ_coe
            · exact hδ_coe
          have hη_b : (η : k) + b ≠ 0 := by
            dsimp only [η]; split_ifs with h0
            · rw [AddSubgroup.coe_add]; exact fun h2 ↦ hδ_coe (by linear_combination h2 - h0)
            · exact h0
          have hsub_b : ((β - η : Δ) : k) + b ≠ 0 := by
            rw [AddSubgroup.coe_sub, sub_add_eq_add_sub, hβb, zero_sub, neg_ne_zero]; exact hη_coe
          have h1 : basis (γ - η) ∈ I := by
            have hmul := hI.2 (basis α₀) hα₀ (basis (β - η))
            rw [basis_mul_basis, show α₀ + (β - η) = γ - η by rw [← add_sub_assoc, hsum]] at hmul
            have hsm := I.smul_mem (((β - η : Δ) : k) + b)⁻¹ hmul
            rwa [inv_smul_smul₀ hsub_b] at hsm
          have hmul2 := hI.2 (basis (γ - η)) h1 (basis η)
          rw [basis_mul_basis, sub_add_cancel] at hmul2
          have hsm := I.smul_mem ((η : k) + b)⁻¹ hmul2
          rwa [inv_smul_smul₀ hη_b] at hsm
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x = equivFinsupp.symm (x.val.sum Finsupp.single) :=
        congrArg equivFinsupp.symm (Finsupp.sum_single x.val).symm
      rw [hx, Finsupp.sum, map_sum]
      refine Submodule.sum_mem I fun γ _ ↦ ?_
      rw [← Finsupp.smul_single_one γ (x.val γ), map_smul]
      exact I.smul_mem _ (hall_basis γ)

end FieldCharZero

end OsbornGroupNovikov

/-- Every $\frac{1}{2}$-derivation of `OsbornGroupNovikov k Δ b` over a characteristic-zero field
is trivial (scalar). -/
theorem isTrivialHalfDerivation_osbornGroupNovikov {k : Type*} [Field k] [CharZero k]
    (Δ : AddSubgroup k) (b : k)
    {φ : OsbornGroupNovikov k Δ b →ₗ[k] OsbornGroupNovikov k Δ b} (hφ : IsHalfDerivation φ) :
    IsTrivialHalfDerivation φ := by
  classical
  open OsbornGroupNovikov in
  have h2φ := isHalfDerivation_iff_two_smul.mp hφ
  let c₀ : k := coeff 0 (φ (basis 0))
  have hφ0 : φ (basis 0) = c₀ • basis 0 := by
    have h00 := h2φ (basis 0) (basis 0)
    rw [basis_mul_basis, add_zero, AddSubgroup.coe_zero, zero_add, map_smul, smul_smul] at h00
    ext μ; have hc := congrArg (coeff μ) h00
    rw [map_smul, map_add, OsbornGroupNovikov.coeff_mul_basis, OsbornGroupNovikov.coeff_basis_mul,
      sub_zero, AddSubgroup.coe_zero, zero_add, smul_eq_mul] at hc
    by_cases hμ : μ = 0
    · subst μ; simp [c₀, basis]
    · have h0 : coeff μ (φ (basis 0)) = 0 :=
        (mul_eq_zero.mp (by linear_combination -hc : (μ : k) * coeff μ (φ (basis 0)) = 0)
          |>.resolve_left (fun h0 ↦ hμ (Subtype.ext h0)))
      simpa [basis, Finsupp.single_apply, show ¬ (0 = μ) from fun h ↦ hμ h.symm] using h0
  by_cases hb : b ≠ 0
  · refine isTrivialHalfDerivation_iff.mpr ⟨c₀, OsbornGroupNovikov.lhom_ext_basis fun α ↦ ?_⟩
    have hα0 := h2φ (basis α) (basis 0)
    rw [basis_mul_basis, add_zero, AddSubgroup.coe_zero, zero_add, map_smul, smul_smul, hφ0,
      mul_smul_comm, basis_mul_basis, add_zero, AddSubgroup.coe_zero, zero_add, smul_smul] at hα0
    ext μ; have hc := congrArg (coeff μ) hα0
    rw [map_smul, map_add, OsbornGroupNovikov.coeff_mul_basis, sub_zero, AddSubgroup.coe_zero,
      zero_add, map_smul, smul_eq_mul, smul_eq_mul] at hc
    simpa [LinearMap.smul_apply, LinearMap.id_apply] using sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hc : b * (coeff μ (φ (basis α)) - c₀ * coeff μ (basis α)) = 0))
      |>.resolve_left hb)
  · push Not at hb; subst hb
    let d : Δ → k := fun α ↦ coeff (α + α) (φ (basis α))
    have h2_ne_self : ∀ {ξ : Δ}, (ξ : k) ≠ 0 → ξ + ξ ≠ ξ := fun hξ heq ↦ hξ <| by
      have hv := congrArg Subtype.val heq; rw [AddSubgroup.coe_add] at hv; linear_combination hv
    have hφ_form : ∀ α : Δ, α ≠ 0 → φ (basis α) = c₀ • basis α + d α • basis (α + α) :=
      fun α hα ↦ by
        have hα_coe : (α : k) ≠ 0 := fun h0 ↦ hα (Subtype.ext h0)
        have h0α := h2φ (basis 0) (basis α)
        rw [basis_mul_basis, zero_add, add_zero, map_smul, smul_smul, hφ0, smul_mul_assoc,
          basis_mul_basis, zero_add, add_zero, smul_smul] at h0α
        ext μ; have hc := congrArg (coeff μ) h0α
        rw [map_smul, map_add, map_smul, OsbornGroupNovikov.coeff_basis_mul, sub_zero, add_zero,
          smul_eq_mul, smul_eq_mul] at hc
        by_cases hμ1 : μ = α
        · subst μ
          rw [coeff_basis, Finsupp.single_eq_same, mul_one] at hc
          have h1 : (α : k) * (coeff α (φ (basis α)) - c₀) = 0 := by linear_combination hc
          have hcα : (φ (basis α)).val α = c₀ :=
            sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα_coe)
          rw [hcα]
          simp only [add_val, smul_val, basis, Finsupp.coe_add, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
            show ¬ (α + α = α) from h2_ne_self hα_coe, ↓reduceIte, mul_one, mul_zero, add_zero]
        · by_cases hμ2 : μ = α + α
          · subst μ
            simp only [add_val, smul_val, basis, d, coeff_apply, Finsupp.coe_add, Finsupp.coe_smul,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
              show ¬ (α = α + α) from (h2_ne_self hα_coe).symm, ↓reduceIte, mul_zero, zero_add,
              mul_one]
          · simp only [coeff_basis, Finsupp.single_apply,
              show ¬ (α = μ) from fun h ↦ hμ1 h.symm, ↓reduceIte, mul_zero, zero_add] at hc
            have hdiff_ne : 2 * (α : k) - (μ : k) ≠ 0 := fun h0 ↦ hμ2 <| Subtype.ext <| by
              rw [AddSubgroup.coe_add]; linear_combination -h0
            have h0 : (φ (basis α)).val μ = 0 := (mul_eq_zero.mp
              (by linear_combination hc : (2 * (α : k) - (μ : k)) * coeff μ (φ (basis α)) = 0)
              |>.resolve_left hdiff_ne)
            rw [h0]
            simp only [add_val, smul_val, basis, Finsupp.coe_add, Finsupp.coe_smul,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
              show ¬ (α = μ) from fun h ↦ hμ1 h.symm,
              show ¬ (α + α = μ) from fun h ↦ hμ2 h.symm, ↓reduceIte, mul_zero, add_zero]
    have hd_zero : ∀ γ : Δ, γ ≠ 0 → d γ = 0 := fun γ hγ ↦ by
      have hγ_coe : (γ : k) ≠ 0 := fun h0 ↦ hγ (Subtype.ext h0)
      let α : Δ := -γ; let β : Δ := γ + γ
      have hβ : β ≠ 0 := fun h0 ↦ hγ_coe <| by
        have hv := congrArg Subtype.val h0
        simp only [β, AddSubgroup.coe_add, AddSubgroup.coe_zero] at hv; linear_combination hv / 2
      have hsum : α + β = γ := neg_add_cancel_left γ γ
      have hab := h2φ (basis α) (basis β)
      rw [basis_mul_basis, add_zero, hsum, map_smul, smul_smul, hφ_form γ hγ,
        hφ_form α (neg_ne_zero.mpr hγ), hφ_form β hβ] at hab
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, basis_mul_basis, add_zero,
        smul_add, smul_smul, hsum] at hab
      have hne2 : (α + α) + β ≠ γ + γ := fun heq ↦ hγ_coe <| by
        have hv := congrArg Subtype.val heq
        simp only [α, β, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hv; linear_combination -hv / 2
      have hne3 : α + (β + β) ≠ γ + γ := fun heq ↦ hγ_coe <| by
        have hv := congrArg Subtype.val heq
        simp only [α, β, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hv; linear_combination hv
      have hc := congrArg (coeff (γ + γ)) hab
      simp only [map_add, map_smul, smul_eq_mul, coeff_basis, Finsupp.single_apply,
        show ¬ (γ = γ + γ) from (h2_ne_self hγ_coe).symm,
        show ¬ (α + α + β = γ + γ) from hne2,
        show ¬ (α + (β + β) = γ + γ) from hne3, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one,
        β, AddSubgroup.coe_add] at hc
      exact (mul_eq_zero.mp (by linear_combination hc :
        ((4 : k) * (γ : k)) * d γ = 0)).resolve_left (mul_ne_zero (by norm_num) hγ_coe)
    refine isTrivialHalfDerivation_iff.mpr ⟨c₀, OsbornGroupNovikov.lhom_ext_basis fun α ↦ ?_⟩
    by_cases hα : α = 0
    · subst hα; simpa using hφ0
    · rw [hφ_form α hα, hd_zero α hα, zero_smul, add_zero]; rfl

/-- There are no nontrivial $\frac{1}{2}$-derivations on `OsbornGroupNovikov k Δ b` over a
characteristic-zero field. -/
theorem not_isNontrivialHalfDerivation_osbornGroupNovikov {k : Type*} [Field k] [CharZero k]
    (Δ : AddSubgroup k) (b : k) (φ : OsbornGroupNovikov k Δ b →ₗ[k] OsbornGroupNovikov k Δ b) :
    ¬ IsNontrivialHalfDerivation φ := by
  rw [isNontrivialHalfDerivation_iff]
  exact fun ⟨hφ, hnt⟩ ↦ hnt (isTrivialHalfDerivation_osbornGroupNovikov Δ b hφ)

/-- There are no nontrivial transposed Novikov-Poisson structures on `OsbornGroupNovikov k Δ b`
(`Δ ≠ ⊥`, characteristic zero): every compatible `dot` vanishes. -/
theorem dot_eq_zero_osbornGroupNovikov {k : Type*} [Field k] [CharZero k]
    {Δ : AddSubgroup k} (hΔ : Δ ≠ ⊥) (b : k)
    {dot : OsbornGroupNovikov k Δ b →ₗ[k] OsbornGroupNovikov k Δ b →ₗ[k] OsbornGroupNovikov k Δ b}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul k (OsbornGroupNovikov k Δ b))) :
    dot = 0 := by
  classical
  open OsbornGroupNovikov in
  obtain ⟨δ, hδ⟩ := exists_ne_zero_of_addSubgroup_ne_bot hΔ
  refine dot_eq_zero_of_all_halfDeriv_trivial (e₁ := basis 0) (e₂ := basis δ) (fun c₁ c₂ hc ↦ ?_)
    (fun _ hφ ↦ isTrivialHalfDerivation_osbornGroupNovikov Δ b hφ) h
  have h1 := congrArg (coeff 0) hc; have h2 := congrArg (coeff δ) hc
  simp only [map_add, map_smul, map_zero, smul_eq_mul, coeff_basis, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hδ, Finsupp.single_eq_of_ne hδ.symm, mul_one, mul_zero,
    add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- Every transposed Novikov-Poisson algebra structure on `OsbornGroupNovikov k Δ b` (`Δ ≠ ⊥`,
characteristic zero) is trivial. -/
theorem isTrivialTransposedNovikovPoisson_osbornGroupNovikov {k : Type*} [Field k] [CharZero k]
    {Δ : AddSubgroup k} (hΔ : Δ ≠ ⊥) (b : k)
    {dot : OsbornGroupNovikov k Δ b →ₗ[k] OsbornGroupNovikov k Δ b →ₗ[k] OsbornGroupNovikov k Δ b}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul k (OsbornGroupNovikov k Δ b))) :
    IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k (OsbornGroupNovikov k Δ b)) :=
  isTrivialTransposedNovikovPoisson_iff.mpr (Or.inl (dot_eq_zero_osbornGroupNovikov hΔ b h))

end OsbornGroupNovikov

/-! ### 3. Osborn's polynomial-graded infinite-dimensional simple Novikov algebras (`J = ℕ`,
Eq. (26), Theorem 4.13, Corollary 4.14) -/

section OsbornPolyNovikov

private noncomputable def osbornPolyMul (k : Type*) [CommRing k] (Δ : AddSubgroup k) (b : k) :
    ((Δ × ℕ) →₀ k) →ₗ[k] ((Δ × ℕ) →₀ k) →ₗ[k] ((Δ × ℕ) →₀ k) :=
  finsuppBilin fun p q ↦
    ((q.1 : k) + b) • Finsupp.single (p.1 + q.1, p.2 + q.2) 1 +
      (q.2 : k) • Finsupp.single (p.1 + q.1, p.2 + q.2 - 1) 1

/-- Osborn's infinite-dimensional polynomial-graded Novikov algebra on `(Δ × ℕ) →₀ k` with basis
multiplication `x_{α, i} * x_{β, j} = ((β : k) + b) • x_{α + β, i + j} + j • x_{α + β, i + j - 1}`
for an arbitrary additive subgroup `Δ ≤ k` (including `Δ = ⊥`) and scalar `b : k`. -/
@[ext]
structure OsbornPolyNovikov (k : Type*) [CommRing k] (Δ : AddSubgroup k) (b : k) where
  /-- Underlying finitely supported formal linear combination in `(Δ × ℕ) →₀ k`. -/
  val : (Δ × ℕ) →₀ k

namespace OsbornPolyNovikov

noncomputable section RingAndAlgebra

variable {k : Type*} [CommRing k] {Δ : AddSubgroup k} {b : k}

instance instZero : Zero (OsbornPolyNovikov k Δ b) := ⟨⟨0⟩⟩
instance instInhabited : Inhabited (OsbornPolyNovikov k Δ b) := ⟨0⟩
instance instAdd : Add (OsbornPolyNovikov k Δ b) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (OsbornPolyNovikov k Δ b) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (OsbornPolyNovikov k Δ b) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMul {S : Type*} [SMul S ((Δ × ℕ) →₀ k)] : SMul S (OsbornPolyNovikov k Δ b) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩
instance instMul : Mul (OsbornPolyNovikov k Δ b) :=
  ⟨fun x y ↦ ⟨Finsupp.llift (((Δ × ℕ) →₀ k) →ₗ[k] ((Δ × ℕ) →₀ k)) k k (Δ × ℕ)
    (fun p ↦ Finsupp.llift ((Δ × ℕ) →₀ k) k k (Δ × ℕ) fun q ↦
      ((q.1 : k) + b) • Finsupp.single (p.1 + q.1, p.2 + q.2) 1 +
        (q.2 : k) • Finsupp.single (p.1 + q.1, p.2 + q.2 - 1) 1)
    x.val y.val⟩⟩

@[simp] theorem zero_val : (0 : OsbornPolyNovikov k Δ b).val = 0 := by rfl
@[simp] theorem add_val (x y : OsbornPolyNovikov k Δ b) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : OsbornPolyNovikov k Δ b) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : OsbornPolyNovikov k Δ b) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val {S : Type*} [SMul S ((Δ × ℕ) →₀ k)] (s : S)
    (x : OsbornPolyNovikov k Δ b) : (s • x).val = s • x.val := by rfl
private lemma mul_val (x y : OsbornPolyNovikov k Δ b) :
    (x * y).val = osbornPolyMul k Δ b x.val y.val := rfl

instance instAddCommGroup : AddCommGroup (OsbornPolyNovikov k Δ b) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ OsbornPolyNovikov.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module k (OsbornPolyNovikov k Δ b) :=
  Function.Injective.module k ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ OsbornPolyNovikov.ext) (fun _ _ ↦ rfl)
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (OsbornPolyNovikov k Δ b) where
  __ := instAddCommGroup
  mul := (· * ·)
  left_distrib _ _ _ := by apply OsbornPolyNovikov.ext; simp [mul_val]
  right_distrib _ _ _ := by apply OsbornPolyNovikov.ext; simp [mul_val]
  zero_mul _ := by apply OsbornPolyNovikov.ext; simp [mul_val]
  mul_zero _ := by apply OsbornPolyNovikov.ext; simp [mul_val]

instance instIsScalarTower :
    IsScalarTower k (OsbornPolyNovikov k Δ b) (OsbornPolyNovikov k Δ b) where
  smul_assoc _ _ _ := by apply OsbornPolyNovikov.ext; simp [mul_val]

instance instSMulCommClass :
    SMulCommClass k (OsbornPolyNovikov k Δ b) (OsbornPolyNovikov k Δ b) where
  smul_comm _ _ _ := by apply OsbornPolyNovikov.ext; simp [mul_val]

/-- Canonical `k`-linear equivalence between `OsbornPolyNovikov k Δ b` and `(Δ × ℕ) →₀ k`. -/
def equivFinsupp : OsbornPolyNovikov k Δ b ≃ₗ[k] ((Δ × ℕ) →₀ k) :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Standard basis element `x_{α, i}` of `OsbornPolyNovikov k Δ b` for `α : Δ` and `i : ℕ`. -/
def basis (α : Δ) (i : ℕ) : OsbornPolyNovikov k Δ b := ⟨Finsupp.single (α, i) 1⟩
/-- Coordinate functional extracting the coefficient of `basis α i`. -/
def coeff (α : Δ) (i : ℕ) : OsbornPolyNovikov k Δ b →ₗ[k] k :=
  (Finsupp.lapply (α, i)).comp equivFinsupp.toLinearMap
@[simp] theorem coeff_apply (α : Δ) (i : ℕ) (x : OsbornPolyNovikov k Δ b) :
    coeff α i x = x.val (α, i) := by rfl
theorem coeff_basis (μ α : Δ) (l i : ℕ) :
    coeff (k := k) (b := b) μ l (basis α i) = Finsupp.single (α, i) (1 : k) (μ, l) := by rfl
private lemma basis_mul_basis_all (α β : Δ) (i j : ℕ) :
    basis (k := k) (b := b) α i * basis β j =
      ((β : k) + b) • basis (α + β) (i + j) + (j : k) • basis (α + β) (i + j - 1) := by
  apply OsbornPolyNovikov.ext; exact finsuppBilin_single_one _ (α, i) (β, j)
@[simp] theorem basis_mul_basis_zero (α β : Δ) (i : ℕ) :
    basis (k := k) (b := b) α i * basis β 0 = ((β : k) + b) • basis (α + β) i := by
  simp [basis_mul_basis_all]
@[simp] theorem basis_mul_basis_succ (α β : Δ) (i j : ℕ) :
    basis (k := k) (b := b) α i * basis β (j + 1) =
      ((β : k) + b) • basis (α + β) (i + j + 1) + ((j + 1 : ℕ) : k) • basis (α + β) (i + j) := by
  rw [basis_mul_basis_all, ← Nat.add_assoc, Nat.add_sub_cancel]

private lemma lhom_ext_basis {N : Type*} [AddCommGroup N] [Module k N]
    {f g : OsbornPolyNovikov k Δ b →ₗ[k] N}
    (h : ∀ (α : Δ) (i : ℕ), f (basis α i) = g (basis α i)) : f = g :=
  LinearMap.ext fun x ↦ LinearMap.congr_fun
    (finsupp_lhom_ext_one (f := f.comp equivFinsupp.symm.toLinearMap)
      (g := g.comp equivFinsupp.symm.toLinearMap) fun p ↦ h p.1 p.2) x.val

private lemma associator_basis_explicit (α β γ : Δ) (i j m : ℕ) :
    associator (basis (k := k) (b := b) α i) (basis β j) (basis γ m) =
      match m with
      | 0 => (-((γ : k) * ((γ : k) + b))) • basis (α + β + γ) (i + j)
      | 1 => (-((γ : k) * ((γ : k) + b))) • basis (α + β + γ) (i + j + 1) +
          (-(2 * (γ : k) + b)) • basis (α + β + γ) (i + j)
      | m' + 2 => (-((γ : k) * ((γ : k) + b))) • basis (α + β + γ) (i + j + m' + 1 + 1) +
          (-(((m' + 2 : ℕ) : k) * (2 * (γ : k) + b))) • basis (α + β + γ) (i + j + m' + 1) +
          (-(((m' + 2 : ℕ) : k) * ((m' + 1 : ℕ) : k))) • basis (α + β + γ) (i + j + m') := by
  ext p
  simp only [associator_apply, basis_mul_basis_all, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_smul, ← add_assoc α β γ, AddSubgroup.coe_add]
  cases m with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, zero_mul, zero_smul, sub_val, add_val, smul_val,
      Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  | succ m₁ =>
    cases m₁ with
    | zero =>
      cases j with
      | zero =>
        repeat rw [add_zero]; repeat rw [Nat.sub_self]; repeat rw [Nat.add_sub_cancel]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_smul, add_zero, sub_val, add_val,
          smul_val, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      | succ j' =>
        repeat rw [← Nat.add_assoc]; repeat rw [Nat.add_sub_cancel]
        simp only [Nat.cast_add, Nat.cast_one, sub_val, add_val, smul_val, Finsupp.coe_sub,
          Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
    | succ m' =>
      dsimp only
      cases j with
      | zero =>
        repeat rw [zero_add]; repeat rw [add_zero]
        repeat rw [← Nat.add_assoc]; repeat rw [Nat.add_sub_cancel]
        simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, zero_mul, zero_smul,
          add_zero, sub_val, add_val, smul_val, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      | succ j' =>
        repeat rw [← Nat.add_assoc]; repeat rw [Nat.add_sub_cancel]
        repeat rw [Nat.add_right_comm _ 1 m']
        simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, sub_val, add_val, smul_val,
          Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; ring

instance instLeftNovikovRing : LeftNovikovRing (OsbornPolyNovikov k Δ b) where
  __ := instNonUnitalNonAssocRing
  assoc_symm' x y z := by
    apply OsbornPolyNovikov.ext
    refine finsuppBilin_assoc_symm (fun p q r ↦ ?_) x.val y.val z.val
    change (associator (basis (k := k) (b := b) p.1 p.2) (basis q.1 q.2) (basis r.1 r.2)).val =
      (associator (basis (k := k) (b := b) q.1 q.2) (basis p.1 p.2) (basis r.1 r.2)).val
    refine congrArg OsbornPolyNovikov.val ?_
    rw [associator_basis_explicit, associator_basis_explicit, add_comm p.1 q.1, add_comm p.2 q.2]
  mul_right_comm' x y z := by
    apply OsbornPolyNovikov.ext
    refine finsuppBilin_mul_right_comm (fun ⟨α, i⟩ ⟨β, j⟩ ⟨γ, m⟩ ↦ ?_) x.val y.val z.val
    change (basis (k := k) (b := b) α i * basis β j * basis γ m).val =
      (basis (k := k) (b := b) α i * basis γ m * basis β j).val
    refine congrArg OsbornPolyNovikov.val ?_
    have hgrp : α + β + γ = α + γ + β := add_right_comm α β γ
    rcases j with _ | j' <;> rcases m with _ | m'
    · simp only [basis_mul_basis_zero, smul_mul_assoc, smul_smul, hgrp]; congr 1; ring
    · ext p; simp only [basis_mul_basis_zero, basis_mul_basis_succ, smul_mul_assoc, add_mul,
        smul_add, smul_smul, hgrp, add_val, smul_val, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · ext p; simp only [basis_mul_basis_zero, basis_mul_basis_succ, smul_mul_assoc, add_mul,
        smul_add, smul_smul, hgrp, add_val, smul_val, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · ext p
      simp only [basis_mul_basis_succ, add_mul, smul_mul_assoc, smul_add, smul_smul, hgrp]
      repeat rw [Nat.add_right_comm _ 1 m']; repeat rw [Nat.add_right_comm _ 1 j']
      repeat rw [Nat.add_right_comm i j' m']
      simp only [add_val, smul_val, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring

instance instLeftNovikovAlgebra : LeftNovikovAlgebra k (OsbornPolyNovikov k Δ b) where
  __ := instModule
  __ := instIsScalarTower
  __ := instSMulCommClass

private lemma mul_basis_zero_zero (x : OsbornPolyNovikov k Δ b) :
    x * basis 0 0 = b • x := by
  rw [← LinearMap.mulRight_apply k (basis 0 0) x,
    lhom_ext_basis (f := LinearMap.mulRight k (basis 0 0)) (g := b • LinearMap.id)
      fun _ _ ↦ by simp,
    LinearMap.smul_apply, LinearMap.id_apply]

private lemma mul_basis_zero_one_of_zero (x : OsbornPolyNovikov k Δ 0) :
    x * basis 0 1 = x := by
  rw [← LinearMap.mulRight_apply k (basis 0 1) x,
    lhom_ext_basis (f := LinearMap.mulRight k (basis 0 1)) (g := LinearMap.id) fun _ _ ↦ by simp,
    LinearMap.id_apply]

private lemma coeff_basis_zero_zero_mul (μ : Δ) (l : ℕ) (y : OsbornPolyNovikov k Δ b) :
    coeff μ l (basis 0 0 * y) =
      ((μ : k) + b) * coeff μ l y + ((l + 1 : ℕ) : k) * coeff μ (l + 1) y := by
  classical
  refine LinearMap.congr_fun (f := (coeff μ l).comp (LinearMap.mulLeft k (basis 0 0)))
    (g := ((μ : k) + b) • coeff μ l + ((l + 1 : ℕ) : k) • coeff μ (l + 1))
    (lhom_ext_basis fun β j ↦ ?_) y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, basis_mul_basis_all, zero_add, map_add, map_smul,
    coeff_basis, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hβ : β = μ
  · subst hβ; rcases j with _ | j'
    · by_cases hl : 0 = l
      · subst hl; simp
      · simp [hl]
    · by_cases h1 : j' + 1 = l
      · subst h1; simp
      · by_cases h2 : j' = l
        · subst h2; simp
        · simp [h1, h2]
  · simp [hβ]

private lemma coeff_basis_zero_one_mul_zero (μ : Δ) (y : OsbornPolyNovikov k Δ 0) :
    coeff μ 0 (basis 0 1 * y) = 0 := by
  classical
  refine LinearMap.congr_fun (f := (coeff μ 0).comp (LinearMap.mulLeft k (basis 0 1))) (g := 0)
    (lhom_ext_basis fun β j ↦ ?_) y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply,
    basis_mul_basis_all, zero_add, add_zero, Nat.add_sub_cancel_left, map_add, map_smul,
    smul_eq_mul, coeff_basis, Finsupp.single_apply, Prod.mk.injEq, show ¬ (1 + j = 0) by omega,
    and_false, ite_false, mul_zero]
  split_ifs with h <;> simp [h]

private lemma coeff_basis_zero_one_mul_succ (μ : Δ) (m : ℕ) (y : OsbornPolyNovikov k Δ 0) :
    coeff μ (m + 1) (basis 0 1 * y) =
      (μ : k) * coeff μ m y + ((m + 1 : ℕ) : k) * coeff μ (m + 1) y := by
  classical
  refine LinearMap.congr_fun (f := (coeff μ (m + 1)).comp (LinearMap.mulLeft k (basis 0 1)))
    (g := (μ : k) • coeff μ m + ((m + 1 : ℕ) : k) • coeff μ (m + 1))
    (lhom_ext_basis fun β j ↦ ?_) y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, basis_mul_basis_all, zero_add, add_zero,
    Nat.add_sub_cancel_left, map_add, map_smul, coeff_basis, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hβ : β = μ
  · subst hβ; by_cases h1 : j = m
    · subst h1; simp [show 1 + j = j + 1 by omega]
    · by_cases h2 : j = m + 1
      · subst h2; simp
      · simp [h1, h2, show ¬ (1 + j = m + 1) by omega]
  · simp [hβ]

private def shiftOp (c : k) (y : OsbornPolyNovikov k Δ b) : OsbornPolyNovikov k Δ b :=
  basis 0 0 * y - c • y

end RingAndAlgebra

section FieldProperties

private lemma exists_max_nat_of_bdd {P : ℕ → Prop} :
    ∀ (B : ℕ) {i : ℕ}, i ≤ B → P i → (∀ l, B < l → ¬ P l) → ∃ j, P j ∧ ∀ l, j < l → ¬ P l
  | 0, i, hi, hPi, hB => ⟨i, hPi, fun l hl ↦ hB l (by omega)⟩
  | B + 1, i, hi, hPi, hB => by
    by_cases htop : P (B + 1)
    · exact ⟨B + 1, htop, hB⟩
    · have : i ≠ B + 1 := fun heq ↦ htop (heq ▸ hPi)
      refine exists_max_nat_of_bdd B (by omega) hPi fun l hl ↦ ?_
      by_cases hle : l = B + 1
      · rwa [hle]
      · exact hB l (by omega)

/-- Over any field `k`, `OsbornPolyNovikov k Δ b` is infinite-dimensional for every additive
subgroup `Δ` and scalar `b : k`. -/
theorem not_finiteDimensional {k : Type*} [Field k] (Δ : AddSubgroup k) (b : k) :
    ¬ FiniteDimensional k (OsbornPolyNovikov k Δ b) := by
  classical
  refine not_finiteDimensional_of_nat_linIndep (fun n : ℕ ↦ basis 0 n)
    (linearIndependent_iff'.mpr fun s c hsum i hi ↦ ?_)
  have hc := congrArg (coeff 0 i) hsum
  simp only [map_sum, map_smul, map_zero, smul_eq_mul, coeff_basis] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    simp only [Finsupp.single_apply, Prod.mk.injEq, true_and, hj, ↓reduceIte, mul_zero]
  · exact fun hni ↦ absurd hi hni

/-- Over a characteristic-zero field `k`, `OsbornPolyNovikov k Δ b` is a simple nonassociative
`k`-algebra for every additive subgroup `Δ ≤ k` and scalar `b : k`. -/
theorem isSimple {k : Type*} [Field k] [CharZero k] (Δ : AddSubgroup k) (b : k) :
    NonAssocAlgebra.IsSimple k (OsbornPolyNovikov k Δ b) := by
  classical
  rw [NonAssocAlgebra.isSimple_iff]
  refine ⟨⟨(basis 0 0 : OsbornPolyNovikov k Δ b), basis 0 1, fun h0 ↦ one_ne_zero (α := k) <| by
    rw [basis_mul_basis_succ] at h0
    simpa [basis, Finsupp.single_apply] using congrArg (coeff (b := b) 0 0) h0⟩, fun I hI ↦ ?_⟩
  by_cases hIbot : I = ⊥
  · exact Or.inl hIbot
  · right
    have hD_mem : ∀ (c : k) (n : ℕ) {y : OsbornPolyNovikov k Δ b},
        y ∈ I → (shiftOp c)^[n] y ∈ I := fun c n ↦ by
      induction n with
      | zero => intro y hy; exact hy
      | succ n ih =>
        intro y hy; rw [Function.iterate_succ_apply]
        exact ih (I.sub_mem (hI.1 (basis 0 0) y hy) (I.smul_mem c hy))
    have hD_coeff : ∀ (c : k) (μ : Δ) (l : ℕ) (y : OsbornPolyNovikov k Δ b),
        coeff μ l (shiftOp c y) =
          ((μ : k) + b - c) * coeff μ l y + ((l + 1 : ℕ) : k) * coeff μ (l + 1) y :=
      fun c μ l y ↦ by
        simp only [shiftOp, map_sub, map_smul, coeff_basis_zero_zero_mul, smul_eq_mul]; ring
    have hD_same_pow : ∀ (β : Δ) (n l : ℕ) (y : OsbornPolyNovikov k Δ b),
        coeff β l ((shiftOp ((β : k) + b))^[n] y) =
          (∏ r ∈ Finset.range n, ((l + 1 + r : ℕ) : k)) * coeff β (l + n) y := fun β n ↦ by
      induction n with
      | zero => intro l y; simp
      | succ n ih =>
        intro l y
        rw [Function.iterate_succ_apply, ih, hD_coeff, sub_self, zero_mul, zero_add,
          Finset.prod_range_succ, show l + n + 1 = l + (n + 1) by omega,
          show ((l + (n + 1) : ℕ) : k) = ((l + 1 + n : ℕ) : k) by congr 1; omega]; ring
    have hD_vanish_from : ∀ (c : k) (μ : Δ) (d n : ℕ) (y : OsbornPolyNovikov k Δ b),
        (∀ l, d ≤ l → coeff μ l y = 0) → ∀ l, d ≤ l → coeff μ l ((shiftOp c)^[n] y) = 0 :=
      fun c μ d n ↦ by
        induction n with
        | zero => intro y hy l hl; exact hy l hl
        | succ n ih =>
          intro y hy l hl
          rw [Function.iterate_succ_apply', hD_coeff, ih y hy l hl,
            ih y hy (l + 1) (by omega), mul_zero, mul_zero, add_zero]
    have hD_top_pow : ∀ (c : k) (μ : Δ) (d n : ℕ) (y : OsbornPolyNovikov k Δ b),
        (∀ l, d < l → coeff μ l y = 0) →
        coeff μ d ((shiftOp c)^[n] y) = ((μ : k) + b - c) ^ n * coeff μ d y := fun c μ d n ↦ by
      induction n with
      | zero => intro y _; simp
      | succ n ih =>
        intro y hy
        rw [Function.iterate_succ_apply', hD_coeff,
          hD_vanish_from c μ (d + 1) n y (fun l hl ↦ hy l (by omega)) (d + 1) le_rfl,
          mul_zero, add_zero, ih y hy, pow_succ']; ring
    have hmax_deg : ∀ (y : OsbornPolyNovikov k Δ b) (α : Δ),
        (∃ i, (α, i) ∈ y.val.support) →
        ∃ j, (α, j) ∈ y.val.support ∧ ∀ l, j < l → coeff α l y = 0 := fun y α ⟨i, hi⟩ ↦ by
      obtain ⟨j, hpj, hmax⟩ :=
        exists_max_nat_of_bdd (P := fun j ↦ (α, j) ∈ y.val.support)
          (y.val.support.sup Prod.snd) (Finset.le_sup (f := Prod.snd) hi) hi
          (fun l hl hmem ↦ absurd (Finset.le_sup (f := Prod.snd) hmem) (by omega))
      exact ⟨j, hpj, fun l hl ↦ Finsupp.notMem_support_iff.mp (hmax l hl)⟩
    obtain ⟨y₀, hy₀I, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
    let freqSet (y : OsbornPolyNovikov k Δ b) : Finset Δ := y.val.support.image Prod.fst
    have hex_single_freq : ∃ (α : Δ) (y : OsbornPolyNovikov k Δ b),
        y ∈ I ∧ y ≠ 0 ∧ freqSet y ⊆ {α} := by
      suffices ∀ m : ℕ, ∀ y ∈ I, y ≠ 0 → (freqSet y).card = m →
          ∃ (α : Δ) (z : OsbornPolyNovikov k Δ b), z ∈ I ∧ z ≠ 0 ∧ freqSet z ⊆ {α} from
        this (freqSet y₀).card y₀ hy₀I hy₀_ne rfl
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro y hyI hy_ne hcard
        obtain ⟨⟨α₁, i₁⟩, hp₁⟩ :=
          Finsupp.support_nonempty_iff.mpr fun h0 ↦ hy_ne (OsbornPolyNovikov.ext h0)
        by_cases hsub : freqSet y ⊆ {α₁}
        · exact ⟨α₁, y, hyI, hy_ne, hsub⟩
        · obtain ⟨α₂, hα₂, hα₂_ne1⟩ := Finset.not_subset.mp hsub
          rw [Finset.mem_singleton] at hα₂_ne1
          let M := y.val.support.sup Prod.snd + 1
          have hbound : ∀ (μ : Δ) (l : ℕ), M ≤ l → coeff μ l y = 0 := fun μ l hl ↦ by
            by_contra hnz
            have hle : l ≤ y.val.support.sup Prod.snd :=
              Finset.le_sup (f := Prod.snd) (Finsupp.mem_support_iff.mpr hnz)
            omega
          let y' := (shiftOp ((α₂ : k) + b))^[M] y
          obtain ⟨j₁, hp_d1, hd₁_above⟩ := hmax_deg y α₁ ⟨i₁, hp₁⟩
          have hy'_ne : y' ≠ 0 := fun h0 ↦ by
            have hc := congrArg (coeff α₁ j₁) h0
            rw [map_zero] at hc
            change coeff α₁ j₁ ((shiftOp ((α₂ : k) + b))^[M] y) = 0 at hc
            rw [hD_top_pow _ α₁ j₁ M y hd₁_above] at hc
            have hdiff : (α₁ : k) + b - ((α₂ : k) + b) ≠ 0 := by
              rw [add_sub_add_right_eq_sub, sub_ne_zero]
              exact fun heq ↦ hα₂_ne1 (Subtype.ext heq).symm
            exact (mul_eq_zero.mp hc).elim (pow_ne_zero M hdiff) (Finsupp.mem_support_iff.mp hp_d1)
          have hssub : freqSet y' ⊂ freqSet y := by
            refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨α₂, hα₂, ?_⟩
            · intro μ hμ
              rcases Finset.mem_image.mp hμ with ⟨⟨μ', l⟩, hml, hμ'⟩
              rw [show μ' = μ from hμ'] at hml
              by_contra hnot
              exact (Finsupp.mem_support_iff.mp hml) (hD_vanish_from _ μ 0 M y (fun r _ ↦ by
                by_contra hnz
                exact hnot (Finset.mem_image_of_mem Prod.fst
                  (Finsupp.mem_support_iff.mpr hnz))) l (Nat.zero_le l))
            · intro hmem2
              rcases Finset.mem_image.mp hmem2 with ⟨⟨μ', l⟩, hml, hμ'⟩
              rw [show μ' = α₂ from hμ'] at hml
              apply Finsupp.mem_support_iff.mp hml
              change coeff α₂ l ((shiftOp ((α₂ : k) + b))^[M] y) = 0
              rw [hD_same_pow, hbound α₂ (l + M) (by omega), mul_zero]
          exact ih _ (hcard ▸ Finset.card_lt_card hssub) y' (hD_mem _ M hyI) hy'_ne rfl
    obtain ⟨α₀, y₁, hy₁I, hy₁_ne, hfreq₁⟩ := hex_single_freq
    have hy₁_other : ∀ (μ : Δ) (l : ℕ), μ ≠ α₀ → coeff μ l y₁ = 0 := fun μ l hμ ↦ by
      by_contra hnz
      exact hμ (Finset.mem_singleton.mp
        (hfreq₁ (Finset.mem_image_of_mem Prod.fst (Finsupp.mem_support_iff.mpr hnz))))
    obtain ⟨⟨μ₀, i₀⟩, hp_init⟩ :=
      Finsupp.support_nonempty_iff.mpr fun h0 ↦ hy₁_ne (OsbornPolyNovikov.ext h0)
    have hμ₀ : μ₀ = α₀ := by
      by_contra hne; exact (Finsupp.mem_support_iff.mp hp_init) (hy₁_other μ₀ i₀ hne)
    rw [hμ₀] at hp_init
    obtain ⟨j₀, hp₀, habove₀⟩ := hmax_deg y₁ α₀ ⟨i₀, hp_init⟩
    let z₀ := (shiftOp ((α₀ : k) + b))^[j₀] y₁
    have hz₀_eq : z₀ = coeff α₀ 0 z₀ • basis α₀ 0 := by
      ext ⟨μ, l⟩; by_cases hμ : μ = α₀
      · subst μ; by_cases hl : l = 0
        · subst l; simp [basis]
        · have h0 : coeff α₀ l z₀ = 0 := by
            change coeff α₀ l ((shiftOp ((α₀ : k) + b))^[j₀] y₁) = 0
            rw [hD_same_pow, habove₀ (l + j₀) (by omega), mul_zero]
          simpa [basis, Finsupp.single_apply, show ¬ (0 = l) from fun h ↦ hl h.symm] using h0
      · simpa [basis, Finsupp.single_apply, show ¬ (α₀ = μ) from fun h ↦ hμ h.symm] using
          hD_vanish_from _ μ 0 j₀ y₁ (fun r _ ↦ hy₁_other μ r hμ) l (Nat.zero_le l)
    have hz₀_c_ne : coeff α₀ 0 z₀ ≠ 0 := by
      change coeff α₀ 0 ((shiftOp ((α₀ : k) + b))^[j₀] y₁) ≠ 0
      rw [hD_same_pow, zero_add, zero_add, coeff_apply]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (by omega))
        (Finsupp.mem_support_iff.mp hp₀)
    have hz₀_mem : z₀ ∈ I := hD_mem _ j₀ hy₁I
    rw [hz₀_eq] at hz₀_mem
    have hα0_mem : basis α₀ 0 ∈ I := by
      have hsm := I.smul_mem (coeff α₀ 0 z₀)⁻¹ hz₀_mem
      rwa [inv_smul_smul₀ hz₀_c_ne] at hsm
    have h00_mem : basis 0 0 ∈ I := by
      by_cases hnb : ((-α₀ : Δ) : k) + b = 0
      · have hm1 : basis α₀ 0 * basis (-α₀) 2 ∈ I := hI.2 _ hα0_mem _
        rw [basis_mul_basis_succ, add_neg_cancel, hnb, zero_smul, zero_add, zero_add] at hm1
        have h01 : basis 0 1 ∈ I := by
          have hsm := I.smul_mem (2 : k)⁻¹ hm1
          rwa [Nat.cast_add, Nat.cast_one, one_add_one_eq_two,
            inv_smul_smul₀ (two_ne_zero : (2 : k) ≠ 0)] at hsm
        simpa [shiftOp] using hD_mem b 1 h01
      · have hm2 : shiftOp b (basis α₀ 0 * basis (-α₀) 1) ∈ I := hD_mem b 1 (hI.2 _ hα0_mem _)
        rw [basis_mul_basis_succ, add_neg_cancel] at hm2; repeat rw [zero_add] at hm2
        have hd_eval : shiftOp (Δ := Δ) (b := b) b
            ((((-α₀ : Δ) : k) + b) • basis 0 1 + ((1 : ℕ) : k) • basis 0 0) =
            (((-α₀ : Δ) : k) + b) • basis 0 0 := by
          simp only [shiftOp, mul_add, mul_smul_comm, basis_mul_basis_succ, basis_mul_basis_zero,
            AddSubgroup.coe_zero, zero_add, Nat.cast_one, one_smul, smul_add, smul_smul]
          ext p; simp only [sub_val, add_val, smul_val, Finsupp.coe_sub, Finsupp.coe_add,
            Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hd_eval] at hm2
        have hsm := I.smul_mem (((-α₀ : Δ) : k) + b)⁻¹ hm2
        rwa [inv_smul_smul₀ hnb] at hsm
    have hall_basis : ∀ (γ : Δ) (m : ℕ), basis γ m ∈ I := fun γ ↦ by
      by_cases hγb : (γ : k) + b = 0
      · intro m
        have hm : basis 0 0 * basis γ (m + 1) ∈ I := hI.2 _ h00_mem _
        rw [basis_mul_basis_succ, zero_add, zero_add, hγb, zero_smul, zero_add] at hm
        have hsm := I.smul_mem ((m + 1 : ℕ) : k)⁻¹ hm
        rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))] at hsm
      · intro m
        induction m with
        | zero =>
          have hm : basis 0 0 * basis γ 0 ∈ I := hI.2 _ h00_mem _
          rw [basis_mul_basis_zero, zero_add] at hm
          have hsm := I.smul_mem ((γ : k) + b)⁻¹ hm; rwa [inv_smul_smul₀ hγb] at hsm
        | succ m ihm =>
          have hm : basis 0 0 * basis γ (m + 1) ∈ I := hI.2 _ h00_mem _
          rw [basis_mul_basis_succ, zero_add, zero_add] at hm
          have hsub : ((γ : k) + b) • basis γ (m + 1) ∈ I := by
            convert I.sub_mem hm (I.smul_mem ((m + 1 : ℕ) : k) ihm) using 1; abel
          have hsm := I.smul_mem ((γ : k) + b)⁻¹ hsub; rwa [inv_smul_smul₀ hγb] at hsm
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x = equivFinsupp.symm (x.val.sum Finsupp.single) :=
      congrArg equivFinsupp.symm (Finsupp.sum_single x.val).symm
    rw [hx, Finsupp.sum, map_sum]
    refine Submodule.sum_mem I fun p _ ↦ ?_
    rw [← Finsupp.smul_single_one p (x.val p), map_smul]
    exact I.smul_mem _ (hall_basis p.1 p.2)

end FieldProperties

private lemma vanish_of_shift_recurrence {k : Type*} [Field k] [CharZero k]
    {Δ : AddSubgroup k} {b : k} (z : OsbornPolyNovikov k Δ b) (s : ℕ)
    (hrec : ∀ (μ : Δ) (m : ℕ),
      ((m + 1 : ℕ) : k) * coeff μ (m + s + 1) z = -(μ : k) * coeff μ (m + s) z) :
    (∀ m : ℕ, coeff 0 (m + s + 1) z = 0) ∧
      (∀ (μ : Δ), μ ≠ 0 → ∀ m : ℕ, coeff μ (m + s) z = 0) := by
  refine ⟨fun m ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hr := hrec 0 m; simp only [AddSubgroup.coe_zero, neg_zero, zero_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · have hμ_coe : (μ : k) ≠ 0 := fun hc ↦ hμ (Subtype.ext hc)
    have hbase : coeff μ s z = 0 := by
      by_contra hnz
      have hall : ∀ m : ℕ, coeff μ (m + s) z ≠ 0 := fun m ↦ by
        induction m with
        | zero => simpa using hnz
        | succ m ih =>
          intro h0; have hr := hrec μ m
          rw [show m + s + 1 = m + 1 + s by omega, h0, mul_zero] at hr
          exact (mul_eq_zero.mp hr.symm).elim (neg_ne_zero.mpr hμ_coe) ih
      let L := z.val.support.sup Prod.snd + 1
      refine hall L (Finsupp.notMem_support_iff.mp fun hmem ↦ ?_)
      have hle : L + s ≤ z.val.support.sup Prod.snd := Finset.le_sup (f := Prod.snd) hmem
      omega
    intro m; induction m with
    | zero => simpa using hbase
    | succ m ih =>
      have hr := hrec μ m; rw [ih, mul_zero, show m + s + 1 = m + 1 + s by omega] at hr
      exact (mul_eq_zero.mp hr).resolve_left (Nat.cast_ne_zero.mpr (by omega))

end OsbornPolyNovikov

/-- Every $\frac{1}{2}$-derivation of `OsbornPolyNovikov k Δ b` over a characteristic-zero field
is trivial (scalar), uniformly for all additive subgroups `Δ` (both `Δ = ⊥` and `Δ ≠ ⊥`) and all
scalars `b : k`. -/
theorem isTrivialHalfDerivation_osbornPolyNovikov {k : Type*} [Field k] [CharZero k]
    (Δ : AddSubgroup k) (b : k)
    {φ : OsbornPolyNovikov k Δ b →ₗ[k] OsbornPolyNovikov k Δ b} (hφ : IsHalfDerivation φ) :
    IsTrivialHalfDerivation φ := by
  classical
  open OsbornPolyNovikov in
  have h2φ := isHalfDerivation_iff_two_smul.mp hφ
  let c₀₀ : k := coeff 0 0 (φ (basis 0 0))
  have hφ00 : φ (basis 0 0) = c₀₀ • basis 0 0 := by
    have h0 := h2φ (basis 0 0) (basis 0 0)
    rw [OsbornPolyNovikov.mul_basis_zero_zero, OsbornPolyNovikov.mul_basis_zero_zero,
      map_smul, two_smul] at h0
    have heq : basis 0 0 * φ (basis 0 0) = b • φ (basis 0 0) := add_left_cancel h0.symm
    obtain ⟨h0_succ, hμ_ne⟩ :=
      OsbornPolyNovikov.vanish_of_shift_recurrence (φ (basis 0 0)) 0 fun μ m ↦ by
        have hc := congrArg (coeff μ m) heq
        rw [OsbornPolyNovikov.coeff_basis_zero_zero_mul, map_smul, smul_eq_mul] at hc
        simp only [Nat.add_zero]; linear_combination hc
    ext ⟨μ, l⟩; by_cases hμ : μ = 0
    · subst hμ; rcases l with _ | l'
      · simp [c₀₀, basis]
      · simpa [basis, Finsupp.single_apply] using h0_succ l'
    · simpa [basis, Finsupp.single_apply, show ¬ (0 = μ) from fun h ↦ hμ h.symm] using
        hμ_ne μ hμ l
  by_cases hb : b ≠ 0
  · refine isTrivialHalfDerivation_iff.mpr ⟨c₀₀, OsbornPolyNovikov.lhom_ext_basis fun α i ↦ ?_⟩
    have hαi := h2φ (basis α i) (basis 0 0)
    rw [OsbornPolyNovikov.mul_basis_zero_zero, OsbornPolyNovikov.mul_basis_zero_zero, hφ00,
      map_smul, two_smul, mul_smul_comm, OsbornPolyNovikov.mul_basis_zero_zero, smul_smul] at hαi
    have hsub : b • φ (basis α i) = b • (c₀₀ • basis α i) := by
      rw [smul_smul, mul_comm b c₀₀]; exact add_left_cancel hαi
    simpa [inv_smul_smul₀ hb] using congrArg (b⁻¹ • ·) hsub
  · push Not at hb; subst hb
    let c₀₁ : k := coeff 0 1 (φ (basis 0 1))
    have hφ01 : φ (basis 0 1) = c₀₁ • basis 0 1 := by
      have h11 := h2φ (basis 0 1) (basis 0 1)
      rw [OsbornPolyNovikov.mul_basis_zero_one_of_zero,
        OsbornPolyNovikov.mul_basis_zero_one_of_zero, two_smul] at h11
      have heq : basis 0 1 * φ (basis 0 1) = φ (basis 0 1) := add_left_cancel h11.symm
      have hl0 : ∀ μ : Δ, coeff μ 0 (φ (basis 0 1)) = 0 := fun μ ↦ by
        have hc := congrArg (coeff μ 0) heq
        rw [OsbornPolyNovikov.coeff_basis_zero_one_mul_zero] at hc; exact hc.symm
      obtain ⟨h0_ge2, hμ_ne⟩ :=
        OsbornPolyNovikov.vanish_of_shift_recurrence (φ (basis 0 1)) 1 fun μ m ↦ by
          have hc := congrArg (coeff μ (m + 1 + 1)) heq
          rw [OsbornPolyNovikov.coeff_basis_zero_one_mul_succ, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
      ext ⟨μ, l⟩; by_cases hμ : μ = 0
      · subst hμ; rcases l with _ | _ | m'
        · simpa [basis, Finsupp.single_apply] using hl0 0
        · simp [c₀₁, basis]
        · simpa [basis, Finsupp.single_apply] using h0_ge2 m'
      · rcases l with _ | m'
        · simpa [basis, Finsupp.single_apply, show ¬ (0 = μ) from fun h ↦ hμ h.symm] using hl0 μ
        · simpa [basis, Finsupp.single_apply, show ¬ (0 = μ) from fun h ↦ hμ h.symm] using
            hμ_ne μ hμ m'
    refine isTrivialHalfDerivation_iff.mpr ⟨c₀₁, OsbornPolyNovikov.lhom_ext_basis fun α i ↦ ?_⟩
    have hαi := h2φ (basis α i) (basis 0 1)
    rw [OsbornPolyNovikov.mul_basis_zero_one_of_zero, OsbornPolyNovikov.mul_basis_zero_one_of_zero,
      hφ01, mul_smul_comm, OsbornPolyNovikov.mul_basis_zero_one_of_zero, two_smul] at hαi
    exact add_left_cancel hαi

/-- There are no nontrivial $\frac{1}{2}$-derivations on `OsbornPolyNovikov k Δ b` over a
characteristic-zero field. -/
theorem not_isNontrivialHalfDerivation_osbornPolyNovikov {k : Type*} [Field k] [CharZero k]
    (Δ : AddSubgroup k) (b : k) (φ : OsbornPolyNovikov k Δ b →ₗ[k] OsbornPolyNovikov k Δ b) :
    ¬ IsNontrivialHalfDerivation φ := by
  rw [isNontrivialHalfDerivation_iff]
  exact fun ⟨hφ, hnt⟩ ↦ hnt (isTrivialHalfDerivation_osbornPolyNovikov Δ b hφ)

/-- There are no nontrivial transposed Novikov-Poisson structures on `OsbornPolyNovikov k Δ b`
over a characteristic-zero field: every compatible `dot` vanishes. -/
theorem dot_eq_zero_osbornPolyNovikov {k : Type*} [Field k] [CharZero k]
    (Δ : AddSubgroup k) (b : k)
    {dot : OsbornPolyNovikov k Δ b →ₗ[k] OsbornPolyNovikov k Δ b →ₗ[k] OsbornPolyNovikov k Δ b}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul k (OsbornPolyNovikov k Δ b))) :
    dot = 0 := by
  classical
  open OsbornPolyNovikov in
  refine dot_eq_zero_of_all_halfDeriv_trivial (e₁ := basis 0 0) (e₂ := basis 0 1)
    (fun c₁ c₂ hc ↦ ⟨by simpa [basis, Finsupp.single_apply] using congrArg (coeff 0 0) hc,
      by simpa [basis, Finsupp.single_apply] using congrArg (coeff 0 1) hc⟩)
    (fun _ hφ ↦ isTrivialHalfDerivation_osbornPolyNovikov Δ b hφ) h

/-- Every transposed Novikov-Poisson algebra structure on `OsbornPolyNovikov k Δ b` over a
characteristic-zero field is trivial. -/
theorem isTrivialTransposedNovikovPoisson_osbornPolyNovikov {k : Type*} [Field k] [CharZero k]
    (Δ : AddSubgroup k) (b : k)
    {dot : OsbornPolyNovikov k Δ b →ₗ[k] OsbornPolyNovikov k Δ b →ₗ[k] OsbornPolyNovikov k Δ b}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul k (OsbornPolyNovikov k Δ b))) :
    IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k (OsbornPolyNovikov k Δ b)) :=
  isTrivialTransposedNovikovPoisson_iff.mpr (Or.inl (dot_eq_zero_osbornPolyNovikov Δ b h))

end OsbornPolyNovikov

end Papers.arxiv_2602_12519
