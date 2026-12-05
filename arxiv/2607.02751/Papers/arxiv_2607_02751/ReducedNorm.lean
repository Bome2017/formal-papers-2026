module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.SkewPoly
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Norms and Monic Central Bounds in Cyclic Skew Polynomial Rings

This module develops the reduced norm `Norm(g) ∈ F[X]` (via the left multiplication matrix `M_g`
on the right `L[x^m]`-basis `{1, x, …, x^{m-1}}`) and the monic central bound `monicBound g ∈ F[X]`
for a cyclic skew polynomial ring `L[x; σ]` (`IsCyclicFixed F σ m`).

## Main definitions

* `Papers.arxiv_2607_02751.centralPolyL`: the commutative subring embedding `L[X] →+* L[x; σ]`.
* `Papers.arxiv_2607_02751.rightBasisCoeff`: right `L[x^m]`-basis coordinates of `g`.
* `Papers.arxiv_2607_02751.reducedNormMatrix`: the `m × m` left-multiplication matrix `M_g`.
* `Papers.arxiv_2607_02751.reducedNorm`: `det(M_g) ∈ F[X]`.
* `Papers.arxiv_2607_02751.commMonicAssociate`: monic associate in `F[X]`.
* `Papers.arxiv_2607_02751.monicBound`: the unique monic central left multiple of minimal
  degree in `x^m`.

## Main results

* `Papers.arxiv_2607_02751.reducedNorm_mul`, `natDegree_reducedNorm`,
  `exists_mul_eq_centralEmbed_reducedNorm`.
* `Papers.arxiv_2607_02751.irreducible_of_irreducible_monicAssociate_reducedNorm`
  (general Proposition 4.3).
* `Papers.arxiv_2607_02751.exists_unique_monicBound`,
  `monicBound_dvd_of_central_isRightDvd`, `monicBound_eq_of_factor_of_irreducible_bound`,
  `not_X_dvd_monicBound_of_not_isRightDvd_X`.
-/

public noncomputable section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial

section ReducedNormAndBounds

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The commutative embedding `L[X] →+* L[x; σ]` sending `X ↦ x^m`. -/
def centralPolyL (σ : L ≃ₐ[F] L) (m : ℕ) (h : IsCyclicFixed F σ m) : L[X] →+* SkewRing σ :=
  Polynomial.eval₂RingHom'
    (OreExtension.CRingHom (k := F) (σ := (σ : L →ₐ[F] L)) (δ := 0))
    ((OreExtension.X : SkewRing σ) ^ m) fun a => by
      rw [Commute, SemiconjBy, OreExtension.CRingHom_eq_C, X_pow_mul_C, h.pow_eq_one,
        AlgEquiv.one_apply]

@[simp]
theorem centralPolyL_C {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (a : L) :
    centralPolyL σ m h (Polynomial.C a) = OreExtension.C a := by
  simp [centralPolyL]

@[simp]
theorem centralPolyL_X {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) :
    centralPolyL σ m h Polynomial.X = (OreExtension.X : SkewRing σ) ^ m := by
  simp [centralPolyL]

theorem centralPolyL_monomial {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (k : ℕ) (a : L) :
    centralPolyL σ m h (Polynomial.monomial k a) =
      OreExtension.C a * (OreExtension.X : SkewRing σ) ^ (m * k) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, centralPolyL_C, centralPolyL_X,
    ← pow_mul]

theorem centralPolyL_map_algebraMap {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (p : F[X]) :
    centralPolyL σ m h (p.map (algebraMap F L)) = centralEmbed σ m p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, map_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.map_monomial, centralPolyL_monomial, centralEmbed_monomial]

/-- Right-basis `L[x^m]`-coordinate of `g ∈ L[x; σ]` along `x^i`:
`g = ∑ i : Fin m, x^i * centralPolyL (rightBasisCoeff g i)`. -/
def rightBasisCoeff {σ : L ≃ₐ[F] L} {m : ℕ} (_h : IsCyclicFixed F σ m)
    (g : SkewRing σ) (i : Fin m) : L[X] :=
  ∑ q ∈ Finset.range (degX g + 1),
    Polynomial.monomial q ((σ⁻¹ ^ (q * m + i.val)) (OreExtension.coeff g (q * m + i.val)))

theorem coeff_rightBasisCoeff {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g : SkewRing σ) (i : Fin m) (q : ℕ) :
    (rightBasisCoeff h g i).coeff q =
      (σ⁻¹ ^ (q * m + i.val)) (OreExtension.coeff g (q * m + i.val)) := by
  simp only [rightBasisCoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hq : q < degX g + 1
  · rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hjq; simp [hjq]
    · intro h'; exact absurd (Finset.mem_range.mpr hq) h'
  · rw [Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_range] at hj
      simp [show j ≠ q by omega]]
    have hlt : degX g < q * m + i.val := by
      have := h.pos
      nlinarith
    rw [coeff_eq_zero_of_degX_lt hlt, map_zero]

/-- Reconstruction of `g` from its right `L[x^m]`-basis coordinates. -/
theorem sum_X_pow_mul_centralPolyL_rightBasisCoeff {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) (g : SkewRing σ) :
    ∑ i : Fin m, (OreExtension.X : SkewRing σ) ^ i.val *
      centralPolyL σ m h (rightBasisCoeff h g i) = g := by
  ext n
  rw [OreExtension.finsetSum_coeff]
  have hm := h.pos
  have hr : n % m < m := Nat.mod_lt n hm
  let i₀ : Fin m := ⟨n % m, hr⟩
  rw [Finset.sum_eq_single i₀]
  · have hterm (p : L[X]) (j : ℕ) :
        OreExtension.coeff ((OreExtension.X : SkewRing σ) ^ j * centralPolyL σ m h p) n =
          if j ≤ n ∧ m ∣ (n - j) then (σ ^ j) (p.coeff ((n - j) / m)) else 0 := by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, mul_add, OreExtension.coeff_add, Polynomial.coeff_add, hp₁, hp₂]
        split_ifs <;> simp
      | monomial q a =>
        rw [centralPolyL_monomial, ← mul_assoc, X_pow_mul_C, mul_assoc, ← pow_add,
          OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
          Polynomial.coeff_monomial]
        by_cases hcond : j ≤ n ∧ m ∣ (n - j)
        · simp only [hcond]
          rcases hcond.2 with ⟨q', hq'⟩
          rw [hq', Nat.mul_div_cancel_left q' hm]
          by_cases hqq' : q = q'
          · subst hqq'
            have hnj : j + m * q = n := by omega
            simp [hnj]
          · have hne : j + m * q ≠ n := by
              intro heq
              have : m * q = m * q' := by omega
              exact hqq' (Nat.eq_of_mul_eq_mul_left hm this)
            simp [hne, hqq']
        · simp only [hcond, ↓reduceIte]
          have hne : j + m * q ≠ n := by
            intro heq
            exact hcond ⟨by omega, ⟨q, by omega⟩⟩
          simp [hne]
    rw [hterm]
    have hcond : i₀.val ≤ n ∧ m ∣ (n - i₀.val) :=
      ⟨Nat.mod_le n m, ⟨n / m, by dsimp [i₀]; have := Nat.div_add_mod n m; omega⟩⟩
    simp only [hcond]
    have hdiv : (n - i₀.val) / m = n / m := by
      have := Nat.div_add_mod n m
      have hsub : n - i₀.val = m * (n / m) := by dsimp [i₀]; omega
      rw [hsub, Nat.mul_div_cancel_left _ hm]
    rw [hdiv, coeff_rightBasisCoeff]
    have hnm : n / m * m + i₀.val = n := by
      dsimp [i₀]; have := Nat.div_add_mod n m; linarith
    rw [hnm]
    have hpow : (σ⁻¹ ^ (n / m * m)) = 1 := by
      rw [mul_comm, pow_mul, inv_pow, h.pow_eq_one, inv_one, one_pow]
    have h1 : σ⁻¹ ^ n = σ⁻¹ ^ (n / m * m + i₀.val) := by rw [hnm]
    rw [h1, pow_add, hpow, one_mul]
    change ((σ ^ i₀.val) * (σ⁻¹ ^ i₀.val)) (OreExtension.coeff g n) = _
    rw [inv_pow, mul_inv_cancel, AlgEquiv.one_apply]
  · intro j _ hji
    have hterm (p : L[X]) :
        OreExtension.coeff
          ((OreExtension.X : SkewRing σ) ^ j.val * centralPolyL σ m h p) n = 0 := by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, mul_add, hp₁, hp₂]
      | monomial q a =>
        rw [centralPolyL_monomial, ← mul_assoc, X_pow_mul_C, mul_assoc, ← pow_add,
          OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
        have hne : j.val + m * q ≠ n := by
          intro heq
          apply hji
          apply Fin.ext
          dsimp [i₀]
          rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        simp [hne]
    exact hterm _
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Uniqueness of the right `L[x^m]`-basis coordinates. -/
theorem rightBasisCoeff_unique {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (c : Fin m → L[X]) (i : Fin m) :
    rightBasisCoeff h (∑ j : Fin m, (OreExtension.X : SkewRing σ) ^ j.val *
      centralPolyL σ m h (c j)) i = c i := by
  ext q
  rw [coeff_rightBasisCoeff, OreExtension.finsetSum_coeff]
  have hm := h.pos
  have hterm (j : Fin m) (p : L[X]) :
      OreExtension.coeff ((OreExtension.X : SkewRing σ) ^ j.val * centralPolyL σ m h p)
          (q * m + i.val) =
        if j = i then (σ ^ i.val) (p.coeff q) else 0 := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, mul_add, OreExtension.coeff_add, Polynomial.coeff_add, hp₁, hp₂]
      split_ifs <;> simp
    | monomial k a =>
      rw [centralPolyL_monomial, ← mul_assoc, X_pow_mul_C, mul_assoc, ← pow_add,
        OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
        Polynomial.coeff_monomial]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        by_cases hkq : k = q
        · subst hkq
          have heq : j.val + m * k = k * m + j.val := by ring
          simp [heq]
        · have hne : j.val + m * k ≠ q * m + j.val := by
            intro heq
            have : m * k = m * q := by linarith
            exact hkq (Nat.eq_of_mul_eq_mul_left hm this)
          simp [hne, hkq]
      · simp only [hji, ↓reduceIte]
        have hne : j.val + m * k ≠ q * m + i.val := by
          intro heq
          apply hji
          apply Fin.ext
          have hmod := congrArg (· % m) heq
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt] at hmod
          exact hmod
        simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hpow : (σ⁻¹ ^ (q * m)) = 1 := by
    rw [mul_comm, pow_mul, inv_pow, h.pow_eq_one, inv_one, one_pow]
  rw [pow_add, hpow, one_mul]
  change ((σ⁻¹ ^ i.val) * (σ ^ i.val)) ((c i).coeff q) = _
  rw [inv_pow, inv_mul_cancel, AlgEquiv.one_apply]

/-- Right multiplication by `centralPolyL p` scales right basis coordinates by `p`. -/
theorem rightBasisCoeff_mul_centralPolyL {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g : SkewRing σ) (p : L[X]) (i : Fin m) :
    rightBasisCoeff h (g * centralPolyL σ m h p) i = rightBasisCoeff h g i * p := by
  have hrec : g * centralPolyL σ m h p =
      ∑ j : Fin m, (OreExtension.X : SkewRing σ) ^ j.val *
        centralPolyL σ m h (rightBasisCoeff h g j * p) := by
    conv_lhs => rw [← sum_X_pow_mul_centralPolyL_rightBasisCoeff h g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, map_mul]
  rw [hrec, rightBasisCoeff_unique]

theorem rightBasisCoeff_add {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g₁ g₂ : SkewRing σ) (i : Fin m) :
    rightBasisCoeff h (g₁ + g₂) i = rightBasisCoeff h g₁ i + rightBasisCoeff h g₂ i := by
  ext q
  simp [coeff_rightBasisCoeff]

/-- The `m × m` matrix `M_g` of left multiplication by `g` on the right `L[x^m]`-basis
`{1, x, …, x^{m-1}}`. -/
def reducedNormMatrix {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g : SkewRing σ) : Matrix (Fin m) (Fin m) L[X] :=
  Matrix.of fun i k => rightBasisCoeff h (g * (OreExtension.X : SkewRing σ) ^ k.val) i

/-- `g * r` has right-basis coordinates `M_g *ᵥ coords(r)`. -/
theorem rightBasisCoeff_mul {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g r : SkewRing σ) (i : Fin m) :
    rightBasisCoeff h (g * r) i =
      ∑ k : Fin m, reducedNormMatrix h g i k * rightBasisCoeff h r k := by
  conv_lhs => rw [← sum_X_pow_mul_centralPolyL_rightBasisCoeff h r]
  rw [Finset.mul_sum]
  have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → SkewRing σ),
      rightBasisCoeff h (∑ k ∈ s, f k) i = ∑ k ∈ s, rightBasisCoeff h (f k) i := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty =>
      ext q; simp [coeff_rightBasisCoeff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, rightBasisCoeff_add, ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, rightBasisCoeff_mul_centralPolyL]
  rfl

/-- `g ↦ M_g` is multiplicative. -/
theorem reducedNormMatrix_mul {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g₁ g₂ : SkewRing σ) :
    reducedNormMatrix h (g₁ * g₂) = reducedNormMatrix h g₁ * reducedNormMatrix h g₂ := by
  apply Matrix.ext
  intro i k
  simp only [reducedNormMatrix, Matrix.of_apply, Matrix.mul_apply, mul_assoc]
  exact rightBasisCoeff_mul h g₁ (g₂ * OreExtension.X ^ k.val) i

theorem reducedNormMatrix_one {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) :
    reducedNormMatrix h (1 : SkewRing σ) = 1 := by
  apply Matrix.ext
  intro i k
  simp only [reducedNormMatrix, Matrix.of_apply, one_mul, Matrix.one_apply]
  have hXk : (OreExtension.X : SkewRing σ) ^ k.val =
      ∑ j : Fin m, (OreExtension.X : SkewRing σ) ^ j.val *
        centralPolyL σ m h (if j = k then 1 else 0) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hXk]
  rw [rightBasisCoeff_unique]

/-- Cyclic shift matrix `P` encoding right multiplication by `X` combined with `σ⁻¹`. -/
private def shiftMat {K : Type*} [Field K] (m : ℕ) : Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i k =>
    if i.val = k.val + 1 then 1
    else if i.val = 0 ∧ k.val + 1 = m then Polynomial.X
    else 0

/-- Right multiplication by `X` on `centralPolyL p` twists coefficients by `σ⁻¹`. -/
private theorem centralPolyL_mul_X {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (p : L[X]) :
    centralPolyL σ m h p * (OreExtension.X : SkewRing σ) =
      OreExtension.X * centralPolyL σ m h (p.map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.map_monomial, centralPolyL_monomial, centralPolyL_monomial]
    have hcomm : (OreExtension.X : SkewRing σ) ^ (m * k) * OreExtension.X =
        OreExtension.X * OreExtension.X ^ (m * k) := by
      rw [← pow_succ, ← pow_succ']
    have h1 : OreExtension.C (σ := (σ : L →ₐ[F] L)) (δ := 0) a * OreExtension.X =
        OreExtension.X * OreExtension.C (σ⁻¹ a) := by
      simp
    rw [mul_assoc, hcomm, ← mul_assoc, h1, mul_assoc]
    rfl

/-- Intertwining identity `M_g * P = P * σ⁻¹(M_g)`. -/
private theorem reducedNormMatrix_mul_shiftMat {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g : SkewRing σ) :
    reducedNormMatrix h g * shiftMat (K := L) m =
      shiftMat (K := L) m *
        (reducedNormMatrix h g).map (Polynomial.map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L)) := by
  have hm := h.pos
  apply Matrix.ext
  intro i k
  have hlhs : (reducedNormMatrix h g * shiftMat (K := L) m) i k =
      rightBasisCoeff h (g * (OreExtension.X : SkewRing σ) ^ k.val * OreExtension.X) i := by
    rw [Matrix.mul_apply]
    by_cases hk : k.val + 1 < m
    · let k' : Fin m := ⟨k.val + 1, hk⟩
      rw [Finset.sum_eq_single k']
      · simp only [shiftMat, Matrix.of_apply, k', ↓reduceIte, mul_one,
          reducedNormMatrix, mul_assoc, ← pow_succ]
      · intro j _ hjk'
        have h1 : j.val ≠ k.val + 1 := fun heq => hjk' (Fin.ext heq)
        have h2 : ¬ (j.val = 0 ∧ k.val + 1 = m) := by omega
        simp [shiftMat, h1, h2]
      · intro hk'; exact absurd (Finset.mem_univ k') hk'
    · have hkm : k.val + 1 = m := by omega
      let z : Fin m := ⟨0, hm⟩
      rw [Finset.sum_eq_single z]
      · have h1 : (0 : ℕ) ≠ m := by omega
        simp only [shiftMat, Matrix.of_apply, z, hkm, h1, ↓reduceIte, and_self,
          reducedNormMatrix, pow_zero, mul_one]
        rw [mul_assoc, ← pow_succ, hkm, ← centralPolyL_X (h := h),
          rightBasisCoeff_mul_centralPolyL]
      · intro j _ hjz
        have h1 : j.val ≠ k.val + 1 := by omega
        have h2 : ¬ (j.val = 0 ∧ k.val + 1 = m) := fun ⟨h0, _⟩ => hjz (Fin.ext h0)
        simp [shiftMat, h1, h2]
      · intro hz; exact absurd (Finset.mem_univ z) hz
  have hrhs : (shiftMat (K := L) m *
      (reducedNormMatrix h g).map (Polynomial.map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L))) i k =
      rightBasisCoeff h (g * (OreExtension.X : SkewRing σ) ^ k.val * OreExtension.X) i := by
    have hdecomp : g * (OreExtension.X : SkewRing σ) ^ k.val * OreExtension.X =
        ∑ j : Fin m, (OreExtension.X : SkewRing σ) ^ j.val * centralPolyL σ m h
          ((shiftMat (K := L) m * (reducedNormMatrix h g).map
            (Polynomial.map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L))) j k) := by
      conv_lhs =>
        rw [← sum_X_pow_mul_centralPolyL_rightBasisCoeff h
          (g * (OreExtension.X : SkewRing σ) ^ k.val)]
      rw [Finset.sum_mul]
      have hterm : ∀ r : Fin m,
          (OreExtension.X : SkewRing σ) ^ r.val *
            centralPolyL σ m h (rightBasisCoeff h (g * OreExtension.X ^ k.val) r) *
            OreExtension.X =
          ∑ j : Fin m, (OreExtension.X : SkewRing σ) ^ j.val *
            centralPolyL σ m h (shiftMat (K := L) m j r *
              (rightBasisCoeff h (g * OreExtension.X ^ k.val) r).map
                ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L)) := by
        intro r
        rw [mul_assoc, centralPolyL_mul_X h, ← mul_assoc, ← pow_succ]
        by_cases hr : r.val + 1 < m
        · let r' : Fin m := ⟨r.val + 1, hr⟩
          rw [Finset.sum_eq_single r']
          · simp [shiftMat, r']
          · intro j _ hjr'
            have h1 : j.val ≠ r.val + 1 := fun heq => hjr' (Fin.ext heq)
            have h2 : ¬ (j.val = 0 ∧ r.val + 1 = m) := by omega
            simp [shiftMat, h1, h2]
          · intro hr'; exact absurd (Finset.mem_univ r') hr'
        · have hrm : r.val + 1 = m := by omega
          let z : Fin m := ⟨0, hm⟩
          rw [Finset.sum_eq_single z]
          · have h1 : (0 : ℕ) ≠ m := by omega
            simp only [shiftMat, Matrix.of_apply, z, hrm, h1, ↓reduceIte, and_self,
              pow_zero, one_mul, map_mul, centralPolyL_X]
          · intro j _ hjz
            have h1 : j.val ≠ r.val + 1 := by omega
            have h2 : ¬ (j.val = 0 ∧ r.val + 1 = m) := fun ⟨h0, _⟩ => hjz (Fin.ext h0)
            simp [shiftMat, h1, h2]
          · intro hz; exact absurd (Finset.mem_univ z) hz
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
      rfl
    rw [hdecomp, rightBasisCoeff_unique]
  exact hlhs.trans hrhs.symm

/-- `det (shiftMat m) ≠ 0` in `K[X]` (it equals `± X`). -/
private theorem det_shiftMat_ne_zero {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    (shiftMat (K := K) m).det ≠ 0 := by
  rw [Matrix.det_apply]
  let τ : Equiv.Perm (Fin m) :=
    { toFun := fun k => ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun k => by
        apply Fin.ext
        dsimp only
        by_cases hk : k.val + 1 < m
        · rw [Nat.mod_eq_of_lt hk]
          have : k.val + 1 + m - 1 = k.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        · have hkm : k.val + 1 = m := by omega
          rw [hkm, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        by_cases hi : i.val = 0
        · have hlt : m - 1 < m := by omega
          have hadd : m - 1 + 1 = m := by omega
          rw [hi, zero_add, Nat.mod_eq_of_lt hlt, hadd, Nat.mod_self]
        · have hsub : i.val + m - 1 = (i.val - 1) + m := by omega
          have hlt : i.val - 1 < m := by omega
          have hadd : i.val - 1 + 1 = i.val := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, hadd, Nat.mod_eq_of_lt i.isLt] }
  have hsingle : ∀ ρ : Equiv.Perm (Fin m), ρ ≠ τ →
      Equiv.Perm.sign ρ • ∏ k : Fin m, shiftMat (K := K) m (ρ k) k = 0 := by
    intro ρ hne
    have hex : ∃ k : Fin m, ρ k ≠ τ k := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    rcases hex with ⟨k, hk⟩
    have h0 : shiftMat (K := K) m (ρ k) k = 0 := by
      simp only [shiftMat, Matrix.of_apply]
      have h1 : (ρ k).val ≠ k.val + 1 := by
        intro heq
        apply hk; apply Fin.ext; dsimp [τ]
        rw [heq, Nat.mod_eq_of_lt (heq ▸ (ρ k).isLt)]
      have h2 : ¬ ((ρ k).val = 0 ∧ k.val + 1 = m) := by
        rintro ⟨h0, hkm⟩
        apply hk; apply Fin.ext; dsimp [τ]
        rw [h0, hkm, Nat.mod_self]
      simp [h1, h2]
    have hp0 : ∏ j : Fin m, shiftMat (K := K) m (ρ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    rw [hp0, smul_zero]
  rw [Finset.sum_eq_single τ (fun ρ _ hne => hsingle ρ hne)
    (fun h => absurd (Finset.mem_univ τ) h)]
  have hprod : ∏ k : Fin m, shiftMat (K := K) m (τ k) k = Polynomial.X := by
    let last : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.prod_eq_single last]
    · simp only [shiftMat, Matrix.of_apply, τ, last]
      have hlast : m - 1 + 1 = m := by omega
      have hne : (0 : ℕ) ≠ m := by omega
      simp [hlast, hne]
    · intro k _ hkl
      have hk : k.val + 1 < m := by
        have : k.val ≠ m - 1 := fun heq => hkl (Fin.ext heq)
        omega
      simp [shiftMat, τ, Nat.mod_eq_of_lt hk]
    · intro h; exact absurd (Finset.mem_univ last) h
  rw [hprod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
    simp [h1, Polynomial.X_ne_zero]

/-- The determinant of `M_g` has all coefficients in `F`, hence lifts from `F[X]`. -/
theorem exists_reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (g : SkewRing σ) :
    ∃ p : F[X], p.map (algebraMap F L) = (reducedNormMatrix h g).det := by
  have hint := congrArg Matrix.det (reducedNormMatrix_mul_shiftMat h g)
  have hmap : ((reducedNormMatrix h g).map
      (Polynomial.map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L))).det =
      ((reducedNormMatrix h g).det).map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L) := by
    have h1 := RingHom.map_det (Polynomial.mapRingHom ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L))
      (reducedNormMatrix h g)
    simpa [Polynomial.coe_mapRingHom] using h1.symm
  rw [Matrix.det_mul, Matrix.det_mul, hmap] at hint
  have hcomm : (reducedNormMatrix h g).det * (shiftMat (K := L) m).det =
      (shiftMat (K := L) m).det * (reducedNormMatrix h g).det := mul_comm _ _
  rw [hcomm] at hint
  have hfix : ((reducedNormMatrix h g).det).map ((σ⁻¹ : L ≃ₐ[F] L) : L →+* L) =
      (reducedNormMatrix h g).det :=
    (mul_left_cancel₀ (det_shiftMat_ne_zero h.pos) hint).symm
  have hcoeff : ∀ k, ((reducedNormMatrix h g).det).coeff k ∈ Set.range (algebraMap F L) := by
    intro k
    rw [← h.inv_fixed_eq]
    have := congrArg (fun p => p.coeff k) hfix
    simpa [Polynomial.coeff_map] using this
  classical
  let d := (reducedNormMatrix h g).det
  let p : F[X] := ∑ k ∈ Finset.range (d.natDegree + 1),
    Polynomial.monomial k (hcoeff k).choose
  refine ⟨p, ?_⟩
  ext k
  rw [Polynomial.coeff_map]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k < d.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp [(hcoeff k).choose_spec]
    · intro j _ hjk; simp [hjk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_range] at hj
      simp [show j ≠ k by omega], map_zero]
    have hlt : (reducedNormMatrix h g).det.natDegree < k := by dsimp [d] at hk; omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

/-- The reduced norm `Norm(g) ∈ F[X]` of a skew polynomial `g ∈ L[x; σ]`, defined as the
determinant of left multiplication by `g` on the right `L[x^m]`-basis `{1, x, …, x^{m-1}}`. -/
def reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (g : SkewRing σ) : F[X] :=
  (exists_reducedNorm h g).choose

theorem map_reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (g : SkewRing σ) :
    (reducedNorm h g).map (algebraMap F L) = (reducedNormMatrix h g).det :=
  (exists_reducedNorm h g).choose_spec

theorem reducedNorm_mul {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g₁ g₂ : SkewRing σ) :
    reducedNorm h (g₁ * g₂) = reducedNorm h g₁ * reducedNorm h g₂ := by
  apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  rw [Polynomial.map_mul, map_reducedNorm, map_reducedNorm, map_reducedNorm,
    reducedNormMatrix_mul, Matrix.det_mul]

theorem reducedNorm_one {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) :
    reducedNorm h (1 : SkewRing σ) = 1 := by
  apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
  rw [Polynomial.map_one, map_reducedNorm, reducedNormMatrix_one, Matrix.det_one]

/-- `centralEmbed (reducedNorm g)` is a central left (and right) multiple of `g`. -/
theorem exists_mul_eq_centralEmbed_reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) (g : SkewRing σ) :
    ∃ u : SkewRing σ, u * g = centralEmbed σ m (reducedNorm h g) := by
  by_cases hg : g = 0
  · subst hg
    refine ⟨0, ?_⟩
    have h0 : reducedNorm h (0 : SkewRing σ) = 0 := by
      apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
      rw [Polynomial.map_zero, map_reducedNorm]
      have hM0 : reducedNormMatrix h (0 : SkewRing σ) = 0 := by
        apply Matrix.ext; intro i k; ext q
        simp [reducedNormMatrix, coeff_rightBasisCoeff]
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.pos
      rw [hM0, Matrix.det_zero]
    simp [h0]
  · let z : Fin m := ⟨0, h.pos⟩
    let u : SkewRing σ :=
      ∑ i : Fin m, (OreExtension.X : SkewRing σ) ^ i.val *
        centralPolyL σ m h ((reducedNormMatrix h g).adjugate i z)
    have hgu : g * u = centralEmbed σ m (reducedNorm h g) := by
      rw [← sum_X_pow_mul_centralPolyL_rightBasisCoeff h (g * u), ← centralPolyL_map_algebraMap h,
        map_reducedNorm]
      have hcoord : ∀ i : Fin m, rightBasisCoeff h (g * u) i =
          if i = z then (reducedNormMatrix h g).det else 0 := by
        intro i
        rw [rightBasisCoeff_mul]
        have hu_coord : ∀ k : Fin m, rightBasisCoeff h u k =
            (reducedNormMatrix h g).adjugate k z := fun k => rightBasisCoeff_unique h _ k
        simp_rw [hu_coord]
        have hmul := congrArg (fun M => M i z) (Matrix.mul_adjugate (reducedNormMatrix h g))
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hmul
      simp_rw [hcoord]
      rw [Finset.sum_eq_single z]
      · simp [z]
      · intro i _ hiz; simp [hiz]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    refine ⟨u, ?_⟩
    have hcent := Subring.mem_center_iff.mp (centralEmbed_mem_center h (reducedNorm h g)) g
    have h1 : g * (u * g) = g * centralEmbed σ m (reducedNorm h g) := by
      rw [← mul_assoc, hgu, hcent]
    have := skewRing_isDomain σ
    exact mul_left_cancel₀ hg h1

private theorem natDegree_reducedNormMatrix_le {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) (g : SkewRing σ) (i k : Fin m) :
    ∀ q : ℕ, (reducedNormMatrix h g i k).coeff q ≠ 0 →
      q * m + i.val ≤ degX g + k.val := by
  intro q hne
  simp only [reducedNormMatrix, Matrix.of_apply, coeff_rightBasisCoeff] at hne
  have hcoeff_ne :
      OreExtension.coeff (g * (OreExtension.X : SkewRing σ) ^ k.val) (q * m + i.val) ≠ 0 := by
    intro h0; exact hne (by rw [h0, map_zero])
  have hle := le_degX_of_coeff_ne_zero hcoeff_ne
  have hdeg : degX (g * (OreExtension.X : SkewRing σ) ^ k.val) ≤ degX g + k.val := by
    refine (degX_mul_le g (OreExtension.X ^ k.val)).trans ?_
    rw [degX_X_pow]
  exact hle.trans hdeg

/-- For every nonzero `g ∈ L[x; σ]`, `deg_X(Norm(g)) = deg_x(g)`. -/
theorem natDegree_reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) :
    (reducedNorm h g).natDegree = degX g := by
  have hm := h.pos
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective, map_reducedNorm,
    Matrix.det_apply]
  let n := degX g
  let M : Matrix (Fin m) (Fin m) L[X] := reducedNormMatrix h g
  let τ : Equiv.Perm (Fin m) :=
    { toFun := fun k => ⟨(n + k.val) % m, Nat.mod_lt _ hm⟩
      invFun := fun i => ⟨(i.val + m - n % m) % m, Nat.mod_lt _ hm⟩
      left_inv := fun k => by
        apply Fin.ext
        dsimp only
        have hlt : n % m < m := Nat.mod_lt n hm
        have h1 : (n + k.val) % m + m - n % m = (n + k.val) % m + (m - n % m) := by omega
        rw [h1]
        have h2 : ((n + k.val) % m + (m - n % m)) % m =
            (n + k.val + (m - n % m)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2]
        have h3 : n + k.val + (m - n % m) = k.val + (n / m + 1) * m := by
          calc n + k.val + (m - n % m)
              = (m * (n / m) + n % m) + k.val + (m - n % m) := by rw [Nat.div_add_mod]
            _ = k.val + (n / m + 1) * m := by
                rw [add_mul, one_mul, mul_comm (n / m) m]; omega
        rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hlt : n % m < m := Nat.mod_lt n hm
        have h1 : (n + (i.val + m - n % m) % m) % m =
            (n + (i.val + m - n % m)) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : n + (i.val + m - n % m) = i.val + (n / m + 1) * m := by
          calc n + (i.val + m - n % m)
              = (m * (n / m) + n % m) + (i.val + m - n % m) := by rw [Nat.div_add_mod]
            _ = i.val + (n / m + 1) * m := by
                rw [add_mul, one_mul, mul_comm (n / m) m]; omega
        rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt] }
  have hterm_deg : ∀ ρ : Equiv.Perm (Fin m),
      (∏ k : Fin m, M (ρ k) k).natDegree ≤ n ∧
      (ρ ≠ τ → (∏ k : Fin m, M (ρ k) k).coeff n = 0) := by
    intro ρ
    by_cases hzero : ∃ k : Fin m, M (ρ k) k = 0
    · rcases hzero with ⟨k, hk⟩
      have hp0 : ∏ j : Fin m, M (ρ j) j = 0 :=
        Finset.prod_eq_zero (i := k) (Finset.mem_univ k) hk
      rw [hp0]
      simp
    · push Not at hzero
      have hdeg_each : ∀ k : Fin m,
          (M (ρ k) k).natDegree * m + (ρ k).val ≤ n + k.val := fun k =>
        natDegree_reducedNormMatrix_le h g (ρ k) k _ (Polynomial.leadingCoeff_ne_zero.mpr (hzero k))
      have hsum_id : ∑ k : Fin m, (ρ k).val = ∑ k : Fin m, k.val :=
        Equiv.sum_comp ρ (fun x : Fin m => x.val)
      have hsum_le : (∑ k : Fin m, (M (ρ k) k).natDegree) * m + ∑ k : Fin m, (ρ k).val ≤
          m * n + ∑ k : Fin m, k.val := by
        calc (∑ k : Fin m, (M (ρ k) k).natDegree) * m + ∑ k : Fin m, (ρ k).val
            = ∑ k : Fin m, ((M (ρ k) k).natDegree * m + (ρ k).val) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ ≤ ∑ k : Fin m, (n + k.val) := Finset.sum_le_sum fun k _ => hdeg_each k
          _ = m * n + ∑ k : Fin m, k.val := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      have hprod_le : (∏ k : Fin m, M (ρ k) k).natDegree ≤ ∑ k : Fin m, (M (ρ k) k).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have hsum_le_n : ∑ k : Fin m, (M (ρ k) k).natDegree ≤ n := by nlinarith
      refine ⟨hprod_le.trans hsum_le_n, fun hne => ?_⟩
      have hstrict_exists : ∃ k : Fin m, (M (ρ k) k).natDegree * m + (ρ k).val < n + k.val := by
        have hex : ∃ k : Fin m, ρ k ≠ τ k := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        rcases hex with ⟨k, hk⟩
        refine ⟨k, lt_of_le_of_ne (hdeg_each k) fun heq => hk (Fin.ext ?_)⟩
        dsimp [τ]
        have hmod := congrArg (· % m) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ρ k).isLt] at hmod
        exact hmod
      rcases hstrict_exists with ⟨k₀, hk₀⟩
      have hsum_lt : (∑ k : Fin m, (M (ρ k) k).natDegree) * m + ∑ k : Fin m, (ρ k).val <
          m * n + ∑ k : Fin m, k.val := by
        calc (∑ k : Fin m, (M (ρ k) k).natDegree) * m + ∑ k : Fin m, (ρ k).val
            = ∑ k : Fin m, ((M (ρ k) k).natDegree * m + (ρ k).val) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ < ∑ k : Fin m, (n + k.val) :=
              Finset.sum_lt_sum (fun k _ => hdeg_each k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
          _ = m * n + ∑ k : Fin m, k.val := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
      have hlt_n : (∏ k : Fin m, M (ρ k) k).natDegree < n := by
        have : ∑ k : Fin m, (M (ρ k) k).natDegree < n := by nlinarith
        exact hprod_le.trans_lt this
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_n
  have hτ_each : ∀ k : Fin m,
      (M (τ k) k).natDegree = (n + k.val) / m ∧ M (τ k) k ≠ 0 := by
    intro k
    let qk := (n + k.val) / m
    have hqkm : qk * m + (τ k).val = n + k.val := by
      dsimp [qk, τ]
      have := Nat.div_add_mod (n + k.val) m
      linarith
    have hcoeff_ne : (M (τ k) k).coeff qk ≠ 0 := by
      simp only [M, reducedNormMatrix, Matrix.of_apply, coeff_rightBasisCoeff, hqkm]
      have htop : OreExtension.coeff (g * (OreExtension.X : SkewRing σ) ^ k.val) (n + k.val) =
          lcX g := by
        have := coeff_mul_degX_add_degX g ((OreExtension.X : SkewRing σ) ^ k.val)
        rw [degX_X_pow, lcX_X_pow, map_one, mul_one] at this
        exact this
      rw [htop]
      exact (map_ne_zero_iff (σ⁻¹ ^ (n + k.val)) (σ⁻¹ ^ (n + k.val)).injective).mpr
        (lcX_eq_zero.not.mpr hg)
    have hne : M (τ k) k ≠ 0 := fun h0 => hcoeff_ne (by simp [h0])
    have hle : (M (τ k) k).natDegree ≤ qk := by
      have h1 := natDegree_reducedNormMatrix_le h g (τ k) k _
        (Polynomial.leadingCoeff_ne_zero.mpr hne)
      nlinarith
    have hge : qk ≤ (M (τ k) k).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    exact ⟨le_antisymm hle hge, hne⟩
  have hsum_τ : ∑ k : Fin m, (M (τ k) k).natDegree = n := by
    have hsum_id : ∑ k : Fin m, (τ k).val = ∑ k : Fin m, k.val :=
      Equiv.sum_comp τ (fun x : Fin m => x.val)
    have h1 : (∑ k : Fin m, (M (τ k) k).natDegree) * m +
        ∑ k : Fin m, (τ k).val = m * n + ∑ k : Fin m, k.val := by
      calc (∑ k : Fin m, (M (τ k) k).natDegree) * m +
            ∑ k : Fin m, (τ k).val
          = ∑ k : Fin m, ((M (τ k) k).natDegree * m + (τ k).val) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = ∑ k : Fin m, (n + k.val) := Finset.sum_congr rfl fun k _ => by
            rw [(hτ_each k).1]
            dsimp [τ]
            have := Nat.div_add_mod (n + k.val) m
            linarith
        _ = m * n + ∑ k : Fin m, k.val := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
    nlinarith
  have hτ_deg : (∏ k : Fin m, M (τ k) k).natDegree = n := by
    rw [Polynomial.natDegree_prod _ _ (fun k _ => (hτ_each k).2), hsum_τ]
  have hτ_ne : (∏ k : Fin m, M (τ k) k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (hτ_each k).2
  apply le_antisymm
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ρ _ => ?_
    change ((Equiv.Perm.sign ρ : ℤ) • ∏ k : Fin m, M (ρ k) k).natDegree ≤ n
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1
    · rw [h1, Units.val_one, one_zsmul]; exact (hterm_deg ρ).1
    · rw [h1, Units.val_neg, Units.val_one, neg_smul, one_zsmul, Polynomial.natDegree_neg]
      exact (hterm_deg ρ).1
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single τ]
    · change ((Equiv.Perm.sign τ : ℤ) • ∏ k : Fin m, M (τ k) k).coeff n ≠ 0
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
      · rw [h1, Units.val_one, one_zsmul, ← hτ_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hτ_ne
      · rw [h1, Units.val_neg, Units.val_one, neg_smul, one_zsmul, Polynomial.coeff_neg,
          ← hτ_deg, neg_ne_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr hτ_ne
    · intro ρ _ hne
      change ((Equiv.Perm.sign ρ : ℤ) • ∏ k : Fin m, M (ρ k) k).coeff n = 0
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1
      · rw [h1, Units.val_one, one_zsmul]; exact (hterm_deg ρ).2 hne
      · rw [h1, Units.val_neg, Units.val_one, neg_smul, one_zsmul, Polynomial.coeff_neg,
          (hterm_deg ρ).2 hne, neg_zero]
    · intro h'; exact absurd (Finset.mem_univ τ) h'

theorem reducedNorm_ne_zero {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) : reducedNorm h g ≠ 0 := by
  by_cases hd : degX g = 0
  · have hu : IsUnit g := isUnit_iff_degX_eq_zero.mpr ⟨hg, hd⟩
    rcases hu with ⟨u, rfl⟩
    intro h0
    have := congrArg (reducedNorm h) u.mul_inv
    rw [reducedNorm_mul, h0, zero_mul, reducedNorm_one] at this
    exact zero_ne_one this
  · intro h0
    have := natDegree_reducedNorm h hg
    rw [h0, Polynomial.natDegree_zero] at this
    exact hd this.symm

/-- Monic associate of a nonzero commutative polynomial in `F[X]`. -/
def commMonicAssociate (p : F[X]) : F[X] :=
  Polynomial.C p.leadingCoeff⁻¹ * p

theorem commMonicAssociate_monic {p : F[X]} (hp : p ≠ 0) :
    (commMonicAssociate p).Monic := by
  rw [commMonicAssociate, Polynomial.Monic, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)]

theorem associated_commMonicAssociate {p : F[X]} (hp : p ≠ 0) :
    Associated p (commMonicAssociate p) := by
  have hu : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)))
  exact ⟨hu.unit, by rw [commMonicAssociate, mul_comm]; rfl⟩

/-- General Proposition 4.3 (norm irreducibility prefilter): if `g` is monic and the monic
associate of `Norm(g)` is irreducible in `F[X]`, then `g` is irreducible in `L[x; σ]`. -/
theorem irreducible_of_irreducible_monicAssociate_reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) {g : SkewRing σ} (hg : IsMonic g)
    (hirr : Irreducible (commMonicAssociate (reducedNorm h g))) :
    Irreducible g := by
  have hNne : reducedNorm h g ≠ 0 := reducedNorm_ne_zero h hg.ne_zero
  have hNirr : Irreducible (reducedNorm h g) :=
    (associated_commMonicAssociate hNne).irreducible_iff.mpr hirr
  have hdeg_pos : 0 < degX g := by
    rw [← natDegree_reducedNorm h hg.ne_zero]
    by_contra h0
    have hzd : (reducedNorm h g).natDegree = 0 := by omega
    exact hNirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hNne, hzd]; rfl))
  rw [irreducible_iff_no_proper_rightDvd]
  refine ⟨hdeg_pos, fun d hd_dvd => ?_⟩
  rcases isRightDvd_iff.mp hd_dvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hq; exact hg.ne_zero hq
  have hd0 : d ≠ 0 := by intro hz; rw [hz, mul_zero] at hq; exact hg.ne_zero hq
  have hNmul : reducedNorm h g = reducedNorm h q * reducedNorm h d := by
    rw [hq, reducedNorm_mul]
  rcases hNirr.isUnit_or_isUnit hNmul with hqu | hdu
  · right
    have hqdeg : (reducedNorm h q).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
    rw [natDegree_reducedNorm h hq0] at hqdeg
    rw [hq, degX_mul hq0 hd0, hqdeg, zero_add]
  · left
    have hddeg : (reducedNorm h d).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hdu
    rwa [natDegree_reducedNorm h hd0] at hddeg

/-! ### Monic bounds -/

/-- Existence and uniqueness of the monic bound of a nonzero skew polynomial `g ∈ L[x; σ]`. -/
theorem exists_unique_monicBound {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) :
    ∃! φ : F[X], φ.Monic ∧ IsRightDvd g (centralEmbed σ m φ) ∧
      ∀ ψ : F[X], IsRightDvd g (centralEmbed σ m ψ) → φ ∣ ψ := by
  classical
  let J : Ideal F[X] :=
    { carrier := { ψ | IsRightDvd g (centralEmbed σ m ψ) }
      add_mem' := fun {a b} ha hb => by
        change IsRightDvd g (centralEmbed σ m (a + b))
        rw [map_add]
        exact isRightDvd_add ha hb
      zero_mem' := by
        change IsRightDvd g (centralEmbed σ m 0); rw [map_zero]; exact isRightDvd_zero g
      smul_mem' := fun c {x} hx => by
        change IsRightDvd g (centralEmbed σ m (c * x))
        rw [map_mul]
        rcases isRightDvd_iff.mp hx with ⟨q, hq⟩
        exact isRightDvd_iff.mpr ⟨centralEmbed σ m c * q, by rw [mul_assoc, ← hq]⟩ }
  have hJne : J ≠ ⊥ := by
    intro hbot
    have hmem : reducedNorm h g ∈ J := by
      rcases exists_mul_eq_centralEmbed_reducedNorm h g with ⟨u, hu⟩
      exact isRightDvd_iff.mpr ⟨u, hu.symm⟩
    rw [hbot] at hmem
    exact reducedNorm_ne_zero h hg hmem
  have hgen0 : Submodule.IsPrincipal.generator J ≠ 0 := by
    intro hz
    apply hJne
    rw [← Submodule.IsPrincipal.span_singleton_generator J, hz]
    simp
  let φ := commMonicAssociate (Submodule.IsPrincipal.generator J)
  have hφM : φ.Monic := commMonicAssociate_monic hgen0
  have hφ_span : J = Ideal.span {φ} := by
    rw [← Submodule.IsPrincipal.span_singleton_generator J]
    exact Ideal.span_singleton_eq_span_singleton.mpr (associated_commMonicAssociate hgen0)
  have hφ_mem : φ ∈ J := by rw [hφ_span]; exact Ideal.subset_span (Set.mem_singleton φ)
  refine ⟨φ, ⟨hφM, hφ_mem, ?_⟩, ?_⟩
  · intro ψ hψ
    have hmem : ψ ∈ Ideal.span {φ} := by rw [← hφ_span]; exact hψ
    exact Ideal.mem_span_singleton.mp hmem
  · rintro φ' ⟨hφ'M, hφ'dvd, hφ'min⟩
    have hd1 : φ ∣ φ' := by
      have : φ' ∈ Ideal.span {φ} := by rw [← hφ_span]; exact hφ'dvd
      exact Ideal.mem_span_singleton.mp this
    have hd2 : φ' ∣ φ := hφ'min φ hφ_mem
    exact Polynomial.eq_of_monic_of_associated hφ'M hφM (associated_of_dvd_dvd hd2 hd1)

/-- The monic bound `φ ∈ F[X]` of a skew polynomial `g ∈ L[x; σ]` (defined as `0` for `g = 0`). -/
def monicBound {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (g : SkewRing σ) : F[X] := by
  classical
  exact if hg : g = 0 then 0 else (exists_unique_monicBound h hg).choose

theorem monicBound_monic {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) : (monicBound h g).Monic := by
  classical
  simp only [monicBound, hg, ↓reduceDIte]
  exact (exists_unique_monicBound h hg).choose_spec.1.1

theorem monicBound_ne_zero {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) : monicBound h g ≠ 0 :=
  (monicBound_monic h hg).ne_zero

theorem monicBound_isRightDvd {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (g : SkewRing σ) : IsRightDvd g (centralEmbed σ m (monicBound h g)) := by
  classical
  by_cases hg : g = 0
  · simp [monicBound, hg, isRightDvd_zero]
  · simp only [monicBound, hg, ↓reduceDIte]
    exact (exists_unique_monicBound h hg).choose_spec.1.2.1

theorem monicBound_dvd_of_central_isRightDvd {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) {ψ : F[X]} (hψ : IsRightDvd g (centralEmbed σ m ψ)) :
    monicBound h g ∣ ψ := by
  classical
  simp only [monicBound, hg, ↓reduceDIte]
  exact (exists_unique_monicBound h hg).choose_spec.1.2.2 ψ hψ

theorem monicBound_dvd_reducedNorm {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) :
    monicBound h g ∣ reducedNorm h g := by
  rcases exists_mul_eq_centralEmbed_reducedNorm h g with ⟨u, hu⟩
  exact monicBound_dvd_of_central_isRightDvd h hg (isRightDvd_iff.mpr ⟨u, hu.symm⟩)

theorem monicBound_eq_of_monic_of_minimal {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) {φ : F[X]} (hφM : φ.Monic)
    (hφdvd : IsRightDvd g (centralEmbed σ m φ))
    (hφmin : ∀ ψ : F[X], IsRightDvd g (centralEmbed σ m ψ) → φ ∣ ψ) :
    monicBound h g = φ := by
  classical
  simp only [monicBound, hg, ↓reduceDIte]
  exact ((exists_unique_monicBound h hg).choose_spec.2 φ ⟨hφM, hφdvd, hφmin⟩).symm

/-- `monicBound g = 1` iff `g` is a nonzero constant. -/
theorem monicBound_eq_one_iff {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} (hg : g ≠ 0) :
    monicBound h g = 1 ↔ degX g = 0 := by
  constructor
  · intro h1
    have hmul := monicBound_isRightDvd h g
    rw [h1, map_one] at hmul
    rcases isRightDvd_iff.mp hmul with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hq; exact one_ne_zero hq
    have hd : 0 = degX q + degX g := by
      rw [← degX_one (σ := σ), hq, degX_mul hq0 hg]
    omega
  · intro h0
    have hd1 : monicBound h g ∣ 1 := by
      apply monicBound_dvd_of_central_isRightDvd h hg
      rw [map_one]
      exact isRightDvd_of_isUnit (isUnit_iff_degX_eq_zero.mpr ⟨hg, h0⟩) 1
    exact Polynomial.eq_of_monic_of_associated (monicBound_monic h hg) Polynomial.monic_one
      (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hd1))

/-- Any central left multiple of `a * d * b` (with `b ≠ 0`) is also a central left multiple
of `d`. -/
theorem central_isRightDvd_of_factor {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {a d b : SkewRing σ} (hb : b ≠ 0) {ψ : F[X]}
    (hψ : IsRightDvd (a * d * b) (centralEmbed σ m ψ)) :
    IsRightDvd d (centralEmbed σ m ψ) := by
  rcases isRightDvd_iff.mp hψ with ⟨u, hu⟩
  have hcent := Subring.mem_center_iff.mp (centralEmbed_mem_center h ψ) b
  have h1 : (b * u * a * d) * b = centralEmbed σ m ψ * b := by
    calc (b * u * a * d) * b = b * (u * (a * d * b)) := by simp [mul_assoc]
      _ = b * centralEmbed σ m ψ := by rw [← hu]
      _ = centralEmbed σ m ψ * b := hcent
  have := skewRing_isDomain σ
  exact isRightDvd_iff.mpr ⟨b * u * a, (mul_right_cancel₀ hb h1).symm⟩

/-- Every nonzero factor (left, middle, or right) of `g` has monic bound dividing `monicBound g`. -/
theorem monicBound_dvd_of_factor {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g a d b : SkewRing σ} (hg : g ≠ 0) (heq : g = a * d * b) :
    monicBound h d ∣ monicBound h g := by
  have hd : d ≠ 0 := by intro hz; rw [hz, mul_zero, zero_mul] at heq; exact hg heq
  have hb : b ≠ 0 := by intro hz; rw [hz, mul_zero] at heq; exact hg heq
  have hψ : IsRightDvd (a * d * b) (centralEmbed σ m (monicBound h g)) := by
    rw [← heq]; exact monicBound_isRightDvd h g
  exact monicBound_dvd_of_central_isRightDvd h hd (central_isRightDvd_of_factor h hb hψ)

/-- If `g` has irreducible monic bound `π`, then every nonconstant factor `d` of `g`
also has monic bound `π`. -/
theorem monicBound_eq_of_factor_of_irreducible_bound {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) {g a d b : SkewRing σ} {π : F[X]}
    (hg : g ≠ 0) (hπ : monicBound h g = π) (hirr : Irreducible π)
    (heq : g = a * d * b) (hd_pos : 0 < degX d) :
    monicBound h d = π := by
  have hd0 : d ≠ 0 := by intro hz; rw [hz, degX_zero] at hd_pos; omega
  have hdvd : monicBound h d ∣ π := hπ ▸ monicBound_dvd_of_factor h hg heq
  have hnu : ¬ IsUnit (monicBound h d) := by
    intro hu
    have h1 := Polynomial.eq_of_monic_of_associated (monicBound_monic h hd0) Polynomial.monic_one
      (associated_one_iff_isUnit.mpr hu)
    have := (monicBound_eq_one_iff h hd0).mp h1
    omega
  rcases hdvd with ⟨q, hq⟩
  rcases hirr.isUnit_or_isUnit hq with hd' | hqu
  · exact absurd hd' hnu
  · have hassoc : Associated (monicBound h d) π := ⟨hqu.unit, by rw [hq]; rfl⟩
    exact Polynomial.eq_of_monic_of_associated (monicBound_monic h hd0)
      (hπ ▸ monicBound_monic h hg) hassoc

/-- Constant coefficient of a product of skew polynomials is the product of constant
coefficients. -/
theorem coeff_mul_zero {σ : L ≃ₐ[F] L} (w g : SkewRing σ) :
    OreExtension.coeff (w * g) 0 = OreExtension.coeff w 0 * OreExtension.coeff g 0 := by
  induction w using OreExtension.induction_on with
  | zero => simp
  | add n a p _ _ ihp =>
    rw [add_mul, OreExtension.coeff_add, OreExtension.coeff_add, add_mul, ihp,
      ← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul]
    cases n with
    | zero => simp
    | succ n =>
      rw [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
      simp [pow_succ', mul_assoc, OreExtension.coeff_X_mul_zero, SigmaDerivation.coe_zero]

/-- If `X` does not right-divide `g`, then `X` (i.e. `χ = x^m`) does not divide `monicBound g`. -/
theorem not_X_dvd_monicBound_of_not_isRightDvd_X {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) {g : SkewRing σ} (hg : g ≠ 0)
    (hX : ¬ IsRightDvd (OreExtension.X : SkewRing σ) g) :
    ¬ (Polynomial.X ∣ monicBound h g) := by
  rintro ⟨ψ, hψ⟩
  have hmul := monicBound_isRightDvd h g
  rw [hψ, map_mul, centralEmbed_X] at hmul
  rcases isRightDvd_iff.mp hmul with ⟨w, hw⟩
  have hg0 : OreExtension.coeff g 0 ≠ 0 :=
    fun h0 => hX ((isRightDvd_X_iff g).mpr h0)
  have hcancel : ∀ k : ℕ, ∀ w : SkewRing σ,
      (OreExtension.X : SkewRing σ) ^ k * centralEmbed σ m ψ = w * g →
      ∃ w' : SkewRing σ, centralEmbed σ m ψ = w' * g := by
    intro k
    induction k with
    | zero => intro w hw; exact ⟨w, by simpa using hw⟩
    | succ k ih =>
      intro w hw
      have hXwg : IsRightDvd (OreExtension.X : SkewRing σ) (w * g) := by
        rw [← hw, pow_succ', mul_assoc]
        rcases X_mul_eq_mul_X ((OreExtension.X : SkewRing σ) ^ k * centralEmbed σ m ψ) with
          ⟨q, hq⟩
        exact isRightDvd_iff.mpr ⟨q, hq⟩
      have h0 : OreExtension.coeff (w * g) 0 = 0 := (isRightDvd_X_iff _).mp hXwg
      rw [coeff_mul_zero] at h0
      have hw0 : OreExtension.coeff w 0 = 0 := (mul_eq_zero.mp h0).resolve_right hg0
      rcases isRightDvd_iff.mp ((isRightDvd_X_iff w).mpr hw0) with ⟨w₁, hw₁⟩
      rcases mul_X_eq_X_mul w₁ with ⟨w₂, hw₂⟩
      rw [hw₁, hw₂, pow_succ', mul_assoc, mul_assoc] at hw
      have := skewRing_isDomain σ
      exact ih w₂ (mul_left_cancel₀ isMonic_X.ne_zero hw)
  rcases hcancel m w hw with ⟨w', hw'⟩
  have hdvd : monicBound h g ∣ ψ :=
    monicBound_dvd_of_central_isRightDvd h hg (isRightDvd_iff.mpr ⟨w', hw'⟩)
  have hψne : ψ ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hψ; exact monicBound_ne_zero h hg hψ
  have hle : (monicBound h g).natDegree ≤ ψ.natDegree := Polynomial.natDegree_le_of_dvd hdvd hψne
  have hdeg : (monicBound h g).natDegree = ψ.natDegree + 1 := by
    rw [hψ, Polynomial.natDegree_mul Polynomial.X_ne_zero hψne, Polynomial.natDegree_X, add_comm]
  omega

/-- Every nonzero skew polynomial with irreducible monic bound `π` has positive `x`-degree. -/
theorem degX_pos_of_irreducible_monicBound {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) {g : SkewRing σ} {π : F[X]}
    (hg : g ≠ 0) (hπ : monicBound h g = π) (hirr : Irreducible π) :
    0 < degX g := by
  by_contra h0
  have hzd : degX g = 0 := by omega
  have h1 := (monicBound_eq_one_iff h hg).mpr hzd
  rw [hπ] at h1
  exact hirr.not_isUnit (h1 ▸ isUnit_one)

end ReducedNormAndBounds

end Papers.arxiv_2607_02751
