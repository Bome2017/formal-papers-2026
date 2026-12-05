module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Resultant Polynomials and Irreducibility for Rational `ℓ_p` (`p > 1`)

Polynomial elimination infrastructure supporting Claim 6 (`main.tex:480-493`) of Didin and Voronov
(2026), *"The chromatic number of Euclidean space with dense color classes"* (`arXiv:2607.19946`)
for rational exponents `p = a / b > 1` with `Nat.Coprime a b`:

1. **Shift-matrix resultant `shiftPoly` and affine substitution `shiftedPairPoly`**:
   defines the `b × b` multiplication matrix for `(c - t₁)^b - V^a` modulo `t₁^b - U^a` and
   substitutes `U = σ₀(X - y₀)`, `V = σ₁(Z - y₁)` (`σ₀, σ₁ ∈ {1, -1}`), proving root vanishing
   when `|p₀ - y₀|^{a/b} + |p₁ - y₁|^{a/b} = c`.
2. **Monicity and subleading coefficient**: proves `C (C u₀) * shiftedPairPoly`
   (`u₀ = (-1)^b σ₁^(ab)`) is monic of `Z`-degree `a * b` with `Z^(a*b-1)` coefficient
   `-a * b * y₁`.
3. **Vandermonde factorization, Eisenstein criterion, and Gauss's Lemma**: factors `shiftPoly` over
   `ℂ[α][β]` after `(U, V) = (α^b, β^b)`, proves each factor irreducible via Eisenstein after
   shifting `α ↦ α + α₀`, deduces irreducibility of `shiftPoly` via the `(ω^u, ω^v)` Galois
   orbit and `Nat.Coprime a b`, and transfers irreducibility to `(RatFunc K)[Z]` for any
   `[Field K]` embedding into `ℂ`.

## Main declarations

- `Papers.arxiv_2607_19946.shiftPoly`
- `Papers.arxiv_2607_19946.shiftedPairPoly`
- `Papers.arxiv_2607_19946.shiftedPairPoly_eval_eq_zero`
- `Papers.arxiv_2607_19946.shiftedPairPoly_monic_natDegree_nextCoeff`
- `Papers.arxiv_2607_19946.shiftedPairPoly_irreducible_ratFunc`

## Source correspondence

- `main.tex:480-493` (Claim 6, `p = a/b > 1` polynomial irreducibility).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open Polynomial
open scoped Matrix Polynomial

section ShiftPolyDefs

/-- Coefficients `d_k` of `(c - t₁)^b - V^a` reduced modulo `t₁^b - U^a`, as elements of
`(R[X])[X]` where the inner `Polynomial.X` represents `U` and the outer `Polynomial.X` represents
`V`. -/
noncomputable def shiftCoeff {R : Type*} [CommRing R] (c : R) (a b k : ℕ) : (R[X])[X] :=
  if k = 0 then
    Polynomial.C (Polynomial.C (c ^ b) + (-1 : R[X]) ^ b * Polynomial.X ^ a) - Polynomial.X ^ a
  else
    Polynomial.C (Polynomial.C ((-1 : R) ^ k * (b.choose k : R) * c ^ (b - k)))

/-- The `b × b` multiplication matrix for `∑ k < b, shiftCoeff c a b k * t₁^k` on the basis
`1, t₁, ..., t₁^(b-1)` modulo `t₁^b = U^a`. -/
noncomputable def shiftMat {R : Type*} [CommRing R] (c : R) (a b : ℕ) :
    Matrix (Fin b) (Fin b) (R[X])[X] :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then shiftCoeff c a b (j.1 - i.1)
    else Polynomial.C (Polynomial.X ^ a) * shiftCoeff c a b (b + j.1 - i.1)

/-- The resultant polynomial `shiftPoly c a b : (R[X])[X]` eliminating `t₁` from `t₁^b = U^a`
and `(c - t₁)^b = V^a`. -/
noncomputable def shiftPoly {R : Type*} [CommRing R] (c : R) (a b : ℕ) : (R[X])[X] :=
  (shiftMat c a b).det

/-- Inner polynomial substitution `U ↦ σ₀ * (X - y₀)` in `R[X]`. -/
noncomputable def substInnerHom {R : Type*} [CommRing R] (y₀ σ₀ : R) : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C σ₀ * (Polynomial.X - Polynomial.C y₀))

/-- Bivariate affine substitution `(U, V) ↦ (σ₀ * (X - y₀), σ₁ * (Z - y₁))` on `(R[X])[X]`. -/
noncomputable def pairSubstHom {R : Type*} [CommRing R] (y₀ y₁ σ₀ σ₁ : R) :
    (R[X])[X] →+* (R[X])[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (substInnerHom y₀ σ₀))
    (Polynomial.C (Polynomial.C σ₁) * (Polynomial.X - Polynomial.C (Polynomial.C y₁)))

/-- The transformed resultant polynomial `shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b : (R[X])[X]` in
`(X, Z)`. -/
noncomputable def shiftedPairPoly {R : Type*} [CommRing R]
    (c y₀ y₁ σ₀ σ₁ : R) (a b : ℕ) : (R[X])[X] :=
  pairSubstHom y₀ y₁ σ₀ σ₁ (shiftPoly c a b)

private lemma map_shiftCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : R) (a b k : ℕ) :
    Polynomial.mapRingHom (Polynomial.mapRingHom f) (shiftCoeff c a b k) =
      shiftCoeff (f c) a b k := by
  dsimp only [shiftCoeff]
  split_ifs with hk
  · simp [Polynomial.coe_mapRingHom]
  · simp [Polynomial.coe_mapRingHom]

/-- Mapping coefficients via `f : R →+* S` commutes with `shiftPoly`. -/
theorem map_shiftPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : R) (a b : ℕ) :
    Polynomial.mapRingHom (Polynomial.mapRingHom f) (shiftPoly c a b) = shiftPoly (f c) a b := by
  let Φ := Polynomial.mapRingHom (Polynomial.mapRingHom f)
  dsimp only [shiftPoly]
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  change Φ (shiftMat c a b i j) = shiftMat (f c) a b i j
  dsimp only [shiftMat, Matrix.of_apply]
  split_ifs
  · exact map_shiftCoeff f c a b (j.1 - i.1)
  · rw [map_mul, ← map_shiftCoeff f c a b (b + j.1 - i.1)]
    simp [Φ, Polynomial.coe_mapRingHom]

/-- Mapping coefficients via `f : R →+* S` commutes with `shiftedPairPoly`. -/
theorem map_shiftedPairPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c y₀ y₁ σ₀ σ₁ : R) (a b : ℕ) :
    Polynomial.mapRingHom (Polynomial.mapRingHom f) (shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b) =
      shiftedPairPoly (f c) (f y₀) (f y₁) (f σ₀) (f σ₁) a b := by
  let Φ := Polynomial.mapRingHom (Polynomial.mapRingHom f)
  have hcomp : Φ.comp (pairSubstHom y₀ y₁ σ₀ σ₁) =
      (pairSubstHom (f y₀) (f y₁) (f σ₀) (f σ₁)).comp Φ := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · refine Polynomial.ringHom_ext ?_ ?_
      · intro r
        simp [Φ, pairSubstHom, substInnerHom, Polynomial.coe_mapRingHom,
          Polynomial.coe_eval₂RingHom]
      · simp [Φ, pairSubstHom, substInnerHom, Polynomial.coe_mapRingHom,
          Polynomial.coe_eval₂RingHom]
    · simp [Φ, pairSubstHom, Polynomial.coe_mapRingHom, Polynomial.coe_eval₂RingHom]
  have heq : Φ (pairSubstHom y₀ y₁ σ₀ σ₁ (shiftPoly c a b)) =
      pairSubstHom (f y₀) (f y₁) (f σ₀) (f σ₁) (Φ (shiftPoly c a b)) :=
    congrArg (fun h ↦ h (shiftPoly c a b)) hcomp
  change Φ (shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b) = _
  rw [shiftedPairPoly, heq, map_shiftPoly]
  rfl

private lemma eval_real_shiftPoly_eq_zero {c u₀ v₀ t₁ t₂ : ℝ} {a b : ℕ} (hb : 1 ≤ b)
    (ht₁ : t₁ ^ b = u₀ ^ a) (ht₂ : t₂ ^ b = v₀ ^ a) (hc : t₁ + t₂ = c) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (RingHom.id ℝ) u₀) v₀ (shiftPoly c a b) = 0 := by
  let ev : (ℝ[X])[X] →+* ℝ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (RingHom.id ℝ) u₀) v₀
  change ev (shiftPoly c a b) = 0
  let A : Matrix (Fin b) (Fin b) ℝ := ev.mapMatrix (shiftMat c a b)
  have hdet_eq : ev (shiftPoly c a b) = A.det := by
    dsimp only [shiftPoly, A]
    exact RingHom.map_det ev (shiftMat c a b)
  rw [hdet_eq]
  let w : Fin b → ℝ := fun j ↦ t₁ ^ j.1
  have haw : A *ᵥ w = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, RingHom.mapMatrix_apply,
      Matrix.map_apply, shiftMat, Matrix.of_apply, w]
    have hsplit : ∑ j : Fin b,
        ev (if i.1 ≤ j.1 then shiftCoeff c a b (j.1 - i.1)
          else Polynomial.C (Polynomial.X ^ a) * shiftCoeff c a b (b + j.1 - i.1)) *
          t₁ ^ j.1 =
        t₁ ^ i.1 * ∑ k : Fin b, ev (shiftCoeff c a b k.1) * t₁ ^ k.1 := by
      have heq_term : ∀ j : Fin b,
          ev (if i.1 ≤ j.1 then shiftCoeff c a b (j.1 - i.1)
            else Polynomial.C (Polynomial.X ^ a) * shiftCoeff c a b (b + j.1 - i.1)) *
            t₁ ^ j.1 =
          t₁ ^ i.1 * (ev (shiftCoeff c a b (if i.1 ≤ j.1 then j.1 - i.1 else b + j.1 - i.1)) *
            t₁ ^ (if i.1 ≤ j.1 then j.1 - i.1 else b + j.1 - i.1)) := by
        intro j
        split_ifs with h
        · have hpj : t₁ ^ j.1 = t₁ ^ i.1 * t₁ ^ (j.1 - i.1) := by
            rw [← pow_add, Nat.add_sub_of_le h]
          rw [hpj]
          ring
        · have hlt : j.1 < i.1 := Nat.lt_of_not_ge h
          have hev_u : ev (Polynomial.C (Polynomial.X ^ a)) = u₀ ^ a := by
            dsimp only [ev]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_pow,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          rw [map_mul, hev_u, ← ht₁]
          have hj : i.1 + (b + j.1 - i.1) = b + j.1 := by omega
          calc t₁ ^ b * ev (shiftCoeff c a b (b + j.1 - i.1)) * t₁ ^ j.1
              = ev (shiftCoeff c a b (b + j.1 - i.1)) * t₁ ^ (b + j.1) := by
                rw [pow_add]; ring
            _ = ev (shiftCoeff c a b (b + j.1 - i.1)) * t₁ ^ (i.1 + (b + j.1 - i.1)) := by
                rw [hj]
            _ = t₁ ^ i.1 * (ev (shiftCoeff c a b (b + j.1 - i.1)) * t₁ ^ (b + j.1 - i.1)) := by
                rw [pow_add]; ring
      simp_rw [heq_term, ← Finset.mul_sum]
      congr 1
      let idx : Fin b → Fin b := fun j ↦
        ⟨if i.1 ≤ j.1 then j.1 - i.1 else b + j.1 - i.1, by split_ifs <;> omega⟩
      have hidx_inj : Function.Injective idx := by
        intro j₁ j₂ h
        have hv := congrArg Fin.val h
        dsimp only [idx] at hv
        split_ifs at hv <;> exact Fin.ext (by omega)
      have hidx_bij : Function.Bijective idx :=
        (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩
      refine Finset.sum_bijective idx hidx_bij (fun _ ↦ by simp) fun j _ ↦ ?_
      simp [idx]
    rw [hsplit]
    have hcoeff_sum : ∑ k : Fin b, ev (shiftCoeff c a b k.1) * t₁ ^ k.1 = 0 := by
      have hev0 : ev (shiftCoeff c a b 0) = c ^ b + (-1 : ℝ) ^ b * u₀ ^ a - v₀ ^ a := by
        have hsc : shiftCoeff c a b 0 =
            Polynomial.C (Polynomial.C (c ^ b) + (-1 : ℝ[X]) ^ b * Polynomial.X ^ a) -
              Polynomial.X ^ a := by
          dsimp only [shiftCoeff]
          split_ifs with h0
          · rfl
          · exact absurd rfl h0
        have h1 : ev (Polynomial.C (Polynomial.C (c ^ b) + (-1 : ℝ[X]) ^ b * Polynomial.X ^ a)) =
            c ^ b + (-1 : ℝ) ^ b * u₀ ^ a := by
          dsimp only [ev]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_add, Polynomial.eval₂_C, RingHom.id_apply, Polynomial.eval₂_mul,
            Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one,
            Polynomial.eval₂_pow, Polynomial.eval₂_X]
        have h2 : ev (Polynomial.X ^ a) = v₀ ^ a := by
          dsimp only [ev]
          rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rw [hsc, map_sub, h1, h2]
      have hevk : ∀ k : ℕ, k ≠ 0 →
          ev (shiftCoeff c a b k) = (-1 : ℝ) ^ k * (b.choose k : ℝ) * c ^ (b - k) := by
        intro k hk
        have hsc : shiftCoeff c a b k =
            Polynomial.C (Polynomial.C ((-1 : ℝ) ^ k * (b.choose k : ℝ) * c ^ (b - k))) := by
          dsimp only [shiftCoeff]
          split_ifs with h0
          · exact absurd h0 hk
          · rfl
        rw [hsc]
        dsimp only [ev]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, RingHom.id_apply]
      have hsub : ∑ k : Fin b, ev (shiftCoeff c a b k.1) * t₁ ^ k.1 =
          (∑ k ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ k * (b.choose k : ℝ) * c ^ (b - k) * t₁ ^ k) - v₀ ^ a := by
        have hbpos : 0 < b := hb
        let k0 : Fin b := ⟨0, hbpos⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
        have hk0_term : ev (shiftCoeff c a b k0.1) * t₁ ^ k0.1 =
            c ^ b + (-1 : ℝ) ^ b * t₁ ^ b - v₀ ^ a := by
          simp [k0, hev0, ht₁]
        have hrest : ∑ k ∈ Finset.univ.erase k0, ev (shiftCoeff c a b k.1) * t₁ ^ k.1 =
            ∑ k ∈ Finset.Ico 1 b, (-1 : ℝ) ^ k * (b.choose k : ℝ) * c ^ (b - k) * t₁ ^ k := by
          refine Finset.sum_bij'
            (s := Finset.univ.erase k0) (t := Finset.Ico 1 b)
            (i := fun k _ ↦ k.1)
            (j := fun m hm ↦ ⟨m, (Finset.mem_Ico.mp hm).2⟩)
            ?_ ?_ ?_ ?_ ?_
          · intro k hk
            have hk_ne : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
            exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk_ne, k.2⟩
          · intro m hm
            refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
            have hm1 := (Finset.mem_Ico.mp hm).1
            have : m = 0 := congrArg Fin.val h
            omega
          · intro k _; exact Fin.ext rfl
          · intro m _; rfl
          · intro k hk
            have hk_ne : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
            rw [hevk k.1 hk_ne]
        rw [hk0_term, hrest]
        have hr0 : Finset.range (b + 1) = insert 0 (insert b (Finset.Ico 1 b)) := by
          ext m
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        have h0not : (0 : ℕ) ∉ insert b (Finset.Ico 1 b) := by
          simp only [Finset.mem_insert, Finset.mem_Ico]
          omega
        have hbnot : b ∉ Finset.Ico 1 b := by simp
        rw [hr0, Finset.sum_insert h0not, Finset.sum_insert hbnot]
        simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
          mul_one, Nat.choose_self, Nat.sub_self, one_mul]
        ring
      rw [hsub]
      have hbin : ∑ k ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ k * (b.choose k : ℝ) * c ^ (b - k) * t₁ ^ k = (c - t₁) ^ b := by
        rw [sub_eq_add_neg, add_comm c (-t₁), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [neg_pow]
        ring
      rw [hbin, show c - t₁ = t₂ by linarith, ht₂, sub_self]
    rw [hcoeff_sum, mul_zero]
  have hadj : (A.det) • w = A.adjugate *ᵥ (A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h0 := congrFun hadj ⟨0, hb⟩
  rw [haw, Matrix.mulVec_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  simpa [w] using h0

/-- If `f : R →+* ℝ` and `t₁, t₂ : ℝ` satisfy `t₁^b = (f σ₀ * (p₀ - f y₀))^a`,
`t₂^b = (f σ₁ * (p₁ - f y₁))^a`, and `t₁ + t₂ = f c`, then `shiftedPairPoly` evaluates to `0` at
`(p₀, p₁)`. -/
theorem shiftedPairPoly_eval_eq_zero {R : Type*} [CommRing R] (f : R →+* ℝ)
    {c y₀ y₁ σ₀ σ₁ : R} {p₀ p₁ t₁ t₂ : ℝ} {a b : ℕ} (hb : 1 ≤ b)
    (ht₁ : t₁ ^ b = (f σ₀ * (p₀ - f y₀)) ^ a) (ht₂ : t₂ ^ b = (f σ₁ * (p₁ - f y₁)) ^ a)
    (hc : t₁ + t₂ = f c) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom f p₀) p₁ (shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b) = 0 := by
  let evLeft : (R[X])[X] →+* ℝ :=
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f p₀) p₁).comp (pairSubstHom y₀ y₁ σ₀ σ₁)
  let evRight : (R[X])[X] →+* ℝ :=
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (RingHom.id ℝ) (f σ₀ * (p₀ - f y₀)))
      (f σ₁ * (p₁ - f y₁))).comp (Polynomial.mapRingHom (Polynomial.mapRingHom f))
  have hev_eq : evLeft = evRight := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · refine Polynomial.ringHom_ext ?_ ?_
      · intro r
        simp [evLeft, evRight, pairSubstHom, substInnerHom, Polynomial.coe_mapRingHom,
          Polynomial.coe_eval₂RingHom]
      · simp [evLeft, evRight, pairSubstHom, substInnerHom, Polynomial.coe_mapRingHom,
          Polynomial.coe_eval₂RingHom]
    · simp [evLeft, evRight, pairSubstHom, Polynomial.coe_mapRingHom, Polynomial.coe_eval₂RingHom]
  have hval := congrArg (fun h ↦ h (shiftPoly c a b)) hev_eq
  change evLeft (shiftPoly c a b) = 0
  rw [hval]
  dsimp only [evRight, RingHom.comp_apply]
  rw [map_shiftPoly]
  exact eval_real_shiftPoly_eq_zero hb ht₁ ht₂ hc

end ShiftPolyDefs

section MonicAndNextCoeff

private lemma card_fixedPoints_le_of_ne_one {b : ℕ} {π : Equiv.Perm (Fin b)} (hπ : π ≠ 1) :
    2 ≤ b ∧ (Finset.univ.filter (fun i : Fin b ↦ π i = i)).card ≤ b - 2 := by
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b ≤ 1 := by omega
    have hsub : Subsingleton (Fin b) := Fin.subsingleton_iff_le_one.mpr hb1
    exact hπ (Equiv.ext fun i ↦ Subsingleton.elim _ _)
  refine ⟨hb2, ?_⟩
  let S : Finset (Fin b) := Finset.univ.filter (fun i : Fin b ↦ π i = i)
  have hS_le : S.card ≤ b := (Finset.card_filter_le _ _).trans (by simp)
  by_contra hgt
  change ¬ S.card ≤ b - 2 at hgt
  have hge : b - 1 ≤ S.card := by omega
  have hsdiff_le : (Finset.univ \ S).card ≤ 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    omega
  by_cases hempty : (Finset.univ \ S) = ∅
  · refine hπ (Equiv.ext fun i ↦ ?_)
    have hi : i ∈ S := by
      by_contra hni
      have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    exact (Finset.mem_filter.mp hi).2
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hj_not : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hpi_not : π j ∉ S := by
      intro hmem
      have hfix : π (π j) = π j := (Finset.mem_filter.mp hmem).2
      have : π j = j := π.injective hfix
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, this⟩)
    have hpi_mem : π j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpi_not⟩
    have hcard1 : (Finset.univ \ S).card = 1 := by
      have : 1 ≤ (Finset.univ \ S).card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
    have hj_eq : j = k := by rw [hk, Finset.mem_singleton] at hj; exact hj
    have hpi_eq : π j = k := by rw [hk, Finset.mem_singleton] at hpi_mem; exact hpi_mem
    exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpi_eq.trans hj_eq.symm⟩)

private lemma shiftPoly_decomp {R : Type*} [CommRing R]
    (c : R) (a b : ℕ) :
    ∃ R_tot : (R[X])[X],
      shiftPoly c a b = Polynomial.C ((-1 : R[X]) ^ b) * Polynomial.X ^ (a * b) + R_tot ∧
      R_tot.natDegree ≤ a * b - a := by
  let K₀ : R[X] := Polynomial.C (c ^ b) + (-1 : R[X]) ^ b * Polynomial.X ^ a
  let R₁ : (R[X])[X] := ∑ k ∈ Finset.range b,
    (b.choose k : (R[X])[X]) * (-Polynomial.X ^ a) ^ k * (Polynomial.C K₀) ^ (b - k)
  have hdiag : (shiftCoeff c a b 0) ^ b =
      Polynomial.C ((-1 : R[X]) ^ b) * Polynomial.X ^ (a * b) + R₁ := by
    have heq0 : shiftCoeff c a b 0 = (-Polynomial.X ^ a) + Polynomial.C K₀ := by
      simp [shiftCoeff, K₀]
      ring
    rw [heq0, add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
    have hpow : (-Polynomial.X ^ a : (R[X])[X]) ^ b =
        Polynomial.C ((-1 : R[X]) ^ b) * Polynomial.X ^ (a * b) := by
      conv_lhs => rw [← neg_one_mul (Polynomial.X ^ a : (R[X])[X]), mul_pow, ← pow_mul]
      rw [show (-1 : (R[X])[X]) ^ b = Polynomial.C ((-1 : R[X]) ^ b) by simp]
    rw [hpow, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hR₁_deg : R₁.natDegree ≤ a * b - a := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k hk ↦ ?_
    have hk_lt : k < b := Finset.mem_range.mp hk
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hdeg_c : (Polynomial.C K₀ ^ (b - k)).natDegree = 0 := by
      rw [← map_pow]
      exact Polynomial.natDegree_C _
    rw [hdeg_c, add_zero]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hdeg_ch : ((b.choose k : (R[X])[X])).natDegree = 0 := by simp
    rw [hdeg_ch, zero_add]
    have hdeg_p : ((-Polynomial.X ^ a : (R[X])[X]) ^ k).natDegree ≤ k * a := by
      refine Polynomial.natDegree_pow_le.trans ?_
      rw [Polynomial.natDegree_neg]
      exact Nat.mul_le_mul_left k (Polynomial.natDegree_X_pow_le a)
    refine hdeg_p.trans ?_
    calc k * a ≤ (b - 1) * a := Nat.mul_le_mul_right a (Nat.le_sub_one_of_lt hk_lt)
      _ = a * b - a := by rw [Nat.sub_mul, one_mul, mul_comm b a]
  let S_off : Finset (Equiv.Perm (Fin b)) := Finset.univ.erase 1
  let R_off : (R[X])[X] :=
    ∑ π ∈ S_off, ((Equiv.Perm.sign π : ℤ) : (R[X])[X]) * ∏ i : Fin b, shiftMat c a b (π i) i
  have hdet_eq : shiftPoly c a b =
      Polynomial.C ((-1 : R[X]) ^ b) * Polynomial.X ^ (a * b) + (R₁ + R_off) := by
    dsimp only [shiftPoly]
    rw [Matrix.det_apply',
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin b)))]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq]
    have hprod1 : ∏ i : Fin b, shiftMat c a b i i = (shiftCoeff c a b 0) ^ b := by
      calc ∏ i : Fin b, shiftMat c a b i i
          = ∏ _i : Fin b, shiftCoeff c a b 0 :=
            Finset.prod_congr rfl fun i _ ↦ by simp [shiftMat]
        _ = (shiftCoeff c a b 0) ^ b := by simp
    rw [hprod1, hdiag]
    dsimp only [R_off, S_off]
    ring
  have hR_off_deg : R_off.natDegree ≤ a * b - a := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun π hπ ↦ ?_
    have hπ_ne : π ≠ 1 := (Finset.mem_erase.mp hπ).1
    obtain ⟨_, hfix_card⟩ := card_fixedPoints_le_of_ne_one hπ_ne
    have hsmul : (((Equiv.Perm.sign π : ℤ) : (R[X])[X]) *
        ∏ i : Fin b, shiftMat c a b (π i) i).natDegree ≤
        (∏ i : Fin b, shiftMat c a b (π i) i).natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hdeg_z : (((Equiv.Perm.sign π : ℤ) : (R[X])[X])).natDegree = 0 := by simp
      rw [hdeg_z, zero_add]
    refine hsmul.trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm : ∀ i : Fin b, (shiftMat c a b (π i) i).natDegree ≤
        if π i = i then a else 0 := by
      intro i
      by_cases hi : π i = i
      · simp only [hi, ↓reduceIte, shiftMat, Matrix.of_apply, le_refl, tsub_self, shiftCoeff]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.natDegree_C]
          exact Nat.zero_le a
        · exact Polynomial.natDegree_X_pow_le a
      · simp only [hi, ↓reduceIte, shiftMat, Matrix.of_apply]
        split_ifs with hle
        · have hne0 : i.1 - (π i).1 ≠ 0 := by
            intro heq
            exact hi (Fin.ext (by omega))
          have hsc : shiftCoeff c a b (i.1 - (π i).1) =
              Polynomial.C (Polynomial.C ((-1 : R) ^ (i.1 - (π i).1) *
                (b.choose (i.1 - (π i).1) : R) * c ^ (b - (i.1 - (π i).1)))) := by
            dsimp only [shiftCoeff]
            split_ifs with h0
            · exact absurd h0 hne0
            · rfl
          rw [hsc, Polynomial.natDegree_C]
        · have hne0 : b + i.1 - (π i).1 ≠ 0 := by omega
          have hsc : shiftCoeff c a b (b + i.1 - (π i).1) =
              Polynomial.C (Polynomial.C ((-1 : R) ^ (b + i.1 - (π i).1) *
                (b.choose (b + i.1 - (π i).1) : R) * c ^ (b - (b + i.1 - (π i).1)))) := by
            dsimp only [shiftCoeff]
            split_ifs with h0
            · exact absurd h0 hne0
            · rfl
          rw [hsc, ← Polynomial.C_mul, Polynomial.natDegree_C]
    calc ∑ i : Fin b, (shiftMat c a b (π i) i).natDegree
        ≤ ∑ i : Fin b, (if π i = i then a else 0) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Finset.univ.filter (fun i : Fin b ↦ π i = i)).card * a := by
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
      _ ≤ (b - 2) * a := Nat.mul_le_mul_right a hfix_card
      _ ≤ (b - 1) * a := Nat.mul_le_mul_right a (by omega)
      _ = a * b - a := by rw [Nat.sub_mul, one_mul, mul_comm b a]
  exact ⟨R₁ + R_off, hdet_eq,
    (Polynomial.natDegree_add_le R₁ R_off).trans (max_le hR₁_deg hR_off_deg)⟩

private lemma X_sub_C_pow_monic_deg_nextCoeff {S : Type*} [CommRing S] [IsDomain S]
    (d : S) {m : ℕ} (hm : 1 ≤ m) :
    ((Polynomial.X - Polynomial.C d) ^ m).Monic ∧
      ((Polynomial.X - Polynomial.C d) ^ m).natDegree = m ∧
      ((Polynomial.X - Polynomial.C d) ^ m).coeff (m - 1) = -(m : S) * d := by
  have hmon : ((Polynomial.X - Polynomial.C d) ^ m).Monic := (Polynomial.monic_X_sub_C d).pow m
  have hdeg : ((Polynomial.X - Polynomial.C d) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow' (by simp), Polynomial.natDegree_X_sub_C, mul_one]
  refine ⟨hmon, hdeg, ?_⟩
  clear hmon hdeg
  induction m with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk_sub : (k + 1) - 1 = k := rfl
        rw [hk_sub, pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
        have ih_k := ih hk
        have hlead : ((Polynomial.X - Polynomial.C d) ^ k).coeff k = 1 := by
          have hm' : ((Polynomial.X - Polynomial.C d) ^ k).Monic :=
            (Polynomial.monic_X_sub_C d).pow k
          have hd' : ((Polynomial.X - Polynomial.C d) ^ k).natDegree = k := by
            rw [Polynomial.natDegree_pow' (by simp), Polynomial.natDegree_X_sub_C, mul_one]
          have hl := hm'.leadingCoeff
          rwa [Polynomial.leadingCoeff, hd'] at hl
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have hcoeff_succ : ((Polynomial.X - Polynomial.C d) ^ k * Polynomial.X).coeff k =
            ((Polynomial.X - Polynomial.C d) ^ k).coeff (k - 1) := by
          have hc := Polynomial.coeff_mul_X ((Polynomial.X - Polynomial.C d) ^ k) (k - 1)
          rwa [hk1] at hc
        rw [hcoeff_succ, ih_k, hlead]
        push_cast
        ring

/-- After scaling by the unit `u₀ = (-1)^b * σ₁^(a * b)` (which satisfies `u₀^2 = 1`),
`shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b` is monic in `Z` of degree `a * b` with `Z^(a*b-1)` coefficient
`-(a * b) * y₁`. -/
theorem shiftedPairPoly_monic_natDegree_nextCoeff {R : Type*} [CommRing R] [IsDomain R]
    (c y₀ y₁ σ₀ σ₁ : R) {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    let u₀ : R := (-1) ^ b * σ₁ ^ (a * b)
    let P : (R[X])[X] := Polynomial.C (Polynomial.C u₀) * shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b
    u₀ ^ 2 = 1 ∧ P.Monic ∧ P.natDegree = a * b ∧
      P.coeff (a * b - 1) = -Polynomial.C ((a * b : R) * y₁) := by
  intro u₀ P
  have hσ₁_sq : σ₁ ^ 2 = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hu₀_sq : u₀ ^ 2 = 1 := by
    dsimp only [u₀]
    rw [mul_pow, ← pow_mul, mul_comm b 2, pow_mul, neg_one_sq, one_pow, one_mul,
      ← pow_mul, mul_comm (a * b) 2, pow_mul, hσ₁_sq, one_pow]
  obtain ⟨R_tot, hdecomp, hR_deg⟩ := shiftPoly_decomp c a b
  have hsubst_decomp : shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b =
      Polynomial.C ((-1 : R[X]) ^ b) *
        (Polynomial.C (Polynomial.C σ₁) *
          (Polynomial.X - Polynomial.C (Polynomial.C y₁))) ^ (a * b) +
        pairSubstHom y₀ y₁ σ₀ σ₁ R_tot := by
    dsimp only [shiftedPairPoly]
    have hc_neg : pairSubstHom y₀ y₁ σ₀ σ₁ (Polynomial.C ((-1 : R[X]) ^ b)) =
        Polynomial.C ((-1 : R[X]) ^ b) := by
      have h1 : Polynomial.C ((-1 : R[X]) ^ b) = (-1 : (R[X])[X]) ^ b := by simp
      rw [h1, map_pow, map_neg, map_one]
    have hx_sub : pairSubstHom y₀ y₁ σ₀ σ₁ (Polynomial.X ^ (a * b)) =
        (Polynomial.C (Polynomial.C σ₁) * (Polynomial.X - Polynomial.C (Polynomial.C y₁))) ^
          (a * b) := by
      rw [map_pow]
      simp [pairSubstHom, Polynomial.coe_eval₂RingHom]
    rw [hdecomp, map_add, map_mul, hc_neg, hx_sub]
  let Q : (R[X])[X] := Polynomial.C (Polynomial.C u₀) * pairSubstHom y₀ y₁ σ₀ σ₁ R_tot
  have hP_eq : P = (Polynomial.X - Polynomial.C (Polynomial.C y₁)) ^ (a * b) + Q := by
    dsimp only [P, Q]
    rw [hsubst_decomp, mul_add]
    congr 1
    rw [mul_pow, ← Polynomial.C_pow]
    have hcoeff : Polynomial.C (Polynomial.C u₀) *
        (Polynomial.C ((-1 : R[X]) ^ b) *
          Polynomial.C ((Polynomial.C σ₁ : R[X]) ^ (a * b))) = 1 := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul]
      have hsc : Polynomial.C u₀ * ((-1 : R[X]) ^ b * (Polynomial.C σ₁) ^ (a * b)) = 1 := by
        rw [show (-1 : R[X]) ^ b = Polynomial.C ((-1 : R) ^ b) by simp, ← Polynomial.C_pow,
          ← Polynomial.C_mul, ← Polynomial.C_mul]
        have hu_mul : u₀ * ((-1 : R) ^ b * σ₁ ^ (a * b)) = 1 := by
          change u₀ * u₀ = 1
          rw [← sq, hu₀_sq]
        rw [hu_mul, Polynomial.C_1]
      rw [hsc, Polynomial.C_1]
    calc Polynomial.C (Polynomial.C u₀) * (Polynomial.C ((-1 : R[X]) ^ b) *
            (Polynomial.C ((Polynomial.C σ₁ : R[X]) ^ (a * b)) *
              (Polynomial.X - Polynomial.C (Polynomial.C y₁)) ^ (a * b)))
        = (Polynomial.C (Polynomial.C u₀) * (Polynomial.C ((-1 : R[X]) ^ b) *
            Polynomial.C ((Polynomial.C σ₁ : R[X]) ^ (a * b)))) *
            (Polynomial.X - Polynomial.C (Polynomial.C y₁)) ^ (a * b) := by ring
      _ = (Polynomial.X - Polynomial.C (Polynomial.C y₁)) ^ (a * b) := by rw [hcoeff, one_mul]
  have hQ_deg : Q.natDegree ≤ a * b - a := by
    dsimp only [Q]
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    have hpair_eq : pairSubstHom y₀ y₁ σ₀ σ₁ R_tot =
        (R_tot.map (substInnerHom y₀ σ₀)).comp
          (Polynomial.C (Polynomial.C σ₁) * (Polynomial.X - Polynomial.C (Polynomial.C y₁))) := by
      dsimp only [pairSubstHom]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.comp, Polynomial.eval₂_map]
    rw [hpair_eq]
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin_deg : (Polynomial.C (Polynomial.C σ₁ : R[X]) *
        (Polynomial.X - Polynomial.C (Polynomial.C y₁))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
    calc (R_tot.map (substInnerHom y₀ σ₀)).natDegree *
          (Polynomial.C (Polynomial.C σ₁ : R[X]) *
            (Polynomial.X - Polynomial.C (Polynomial.C y₁))).natDegree
        ≤ R_tot.natDegree * 1 := Nat.mul_le_mul Polynomial.natDegree_map_le hlin_deg
      _ ≤ a * b - a := by simpa using hR_deg
  have hab_ge : 2 ≤ a * b := by
    have : 2 * 1 ≤ a * b := Nat.mul_le_mul ha hb
    linarith
  have hlt_sub : a * b - a < a * b - 1 := by omega
  have hlt_main : a * b - a < a * b := by omega
  have hQ_lt : Q.natDegree < a * b := lt_of_le_of_lt hQ_deg hlt_main
  have hQ_lt_pred : Q.natDegree < a * b - 1 := lt_of_le_of_lt hQ_deg hlt_sub
  obtain ⟨hmon, hdeg, hnext⟩ :=
    X_sub_C_pow_monic_deg_nextCoeff (Polynomial.C y₁ : R[X]) (by omega : 1 ≤ a * b)
  have hQ_deg_lt :
      Q.degree < ((Polynomial.X - Polynomial.C (Polynomial.C y₁)) ^ (a * b)).degree := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast hQ_lt
  refine ⟨hu₀_sq, ?_, ?_, ?_⟩
  · rw [hP_eq]
    exact hmon.add_of_left hQ_deg_lt
  · rw [hP_eq,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (lt_of_lt_of_eq hQ_lt hdeg.symm), hdeg]
  · rw [hP_eq, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hQ_lt_pred, add_zero,
      hnext]
    rw [Nat.cast_mul, neg_mul, neg_inj,
      ← map_natCast (Polynomial.C : R →+* R[X]) a,
      ← map_natCast (Polynomial.C : R →+* R[X]) b,
      ← Polynomial.C_mul, ← Polynomial.C_mul, mul_assoc]

end MonicAndNextCoeff

section VandermondeAndEisenstein

private lemma complex_prod_sub_mul_eq {b : ℕ} (hb : 1 ≤ b)
    {S : Type*} [CommRing S] [Algebra ℂ S] (T Y : S) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
    T ^ b - Y ^ b = ∏ s : Fin b, (T - algebraMap ℂ S (ω ^ s.1) * Y) := by
  intro ω
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b (by omega)
  have hsplit : (Polynomial.X ^ b - 1 : ℂ[X]) =
      ∏ s : Fin b, (Polynomial.X - Polynomial.C (ω ^ s.1)) := by
    rw [X_pow_sub_one_eq_prod hb hω]
    symm
    refine Finset.prod_bij (fun s _ ↦ ω ^ s.1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro s _
      rw [Polynomial.mem_nthRootsFinset hb, ← pow_mul, mul_comm s.1 b, pow_mul,
        hω.pow_eq_one, one_pow]
    · intro s₁ _ s₂ _ h
      exact Fin.ext (hω.pow_inj s₁.2 s₂.2 h)
    · intro ζ hζ
      rw [Polynomial.mem_nthRootsFinset hb] at hζ
      have : NeZero b := ⟨by omega⟩
      obtain ⟨i, hi, rfl⟩ := hω.eq_pow_of_pow_eq_one hζ
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  have hhom : (Polynomial.X ^ b - Polynomial.C (Polynomial.X ^ b) : (ℂ[X])[X]) =
      ∏ s : Fin b, (Polynomial.X - Polynomial.C (Polynomial.C (ω ^ s.1) * Polynomial.X)) := by
    let φ := Polynomial.mapRingHom (algebraMap (ℂ[X]) (RatFunc ℂ))
    have hinj : Function.Injective φ :=
      Polynomial.map_injective _ (RatFunc.algebraMap_injective ℂ)
    apply hinj
    let y : RatFunc ℂ := algebraMap (ℂ[X]) (RatFunc ℂ) Polynomial.X
    have hy0 : y ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
    let ψ : ℂ[X] →ₐ[ℂ] (RatFunc ℂ)[X] := Polynomial.aeval (Polynomial.C y⁻¹ * Polynomial.X)
    have hψ := congrArg ψ hsplit
    simp only [ψ, map_sub, map_pow, map_one, map_prod, Polynomial.aeval_X, Polynomial.aeval_C,
      IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) ((RatFunc ℂ)[X]),
      Polynomial.algebraMap_eq] at hψ
    have hmul := congrArg (fun p : (RatFunc ℂ)[X] ↦ Polynomial.C (y ^ b) * p) hψ
    have hlhs : Polynomial.C (y ^ b) * ((Polynomial.C y⁻¹ * Polynomial.X) ^ b - 1) =
        Polynomial.X ^ b - Polynomial.C (y ^ b) := by
      rw [mul_pow, ← Polynomial.C_pow, mul_sub, ← mul_assoc, ← Polynomial.C_mul,
        ← mul_pow, mul_inv_cancel₀ hy0, one_pow, Polynomial.C_1, one_mul, mul_one]
    have hrhs : Polynomial.C (y ^ b) *
        ∏ s : Fin b, (Polynomial.C y⁻¹ * Polynomial.X -
          Polynomial.C (algebraMap ℂ (RatFunc ℂ) (ω ^ s.1))) =
        ∏ s : Fin b, (Polynomial.X -
          Polynomial.C (algebraMap ℂ (RatFunc ℂ) (ω ^ s.1) * y)) := by
      have hc_prod : Polynomial.C (y ^ b) = ∏ _s : Fin b, Polynomial.C y := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Polynomial.C_pow]
      rw [hc_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hy0, Polynomial.C_1, one_mul,
        ← Polynomial.C_mul, mul_comm y _]
    simp_rw [← Polynomial.C_pow, ← map_pow] at hmul
    rw [hlhs, hrhs] at hmul
    simpa [φ, Polynomial.coe_mapRingHom, y,
      IsScalarTower.algebraMap_apply ℂ (ℂ[X]) (RatFunc ℂ)] using hmul
  let ev : (ℂ[X])[X] →+* S :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℂ S) Y) T
  have hev := congrArg ev hhom
  rw [map_sub, map_pow, map_prod] at hev
  simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at hev
  exact hev

/-- Ring homomorphism `ℂ[U][V] →+* ℂ[α][β]` substituting `U = α^b` and `V = β^b`. -/
noncomputable def iotaUV (b : ℕ) : (ℂ[X])[X] →+* (ℂ[X])[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ b)))
    (Polynomial.X ^ b)

private noncomputable def factorL (c : ℂ) (a b : ℕ) (r s : Fin b) : (ℂ[X])[X] :=
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
  Polynomial.C (Polynomial.C c - Polynomial.C (ω ^ r.1) * Polynomial.X ^ a) -
    Polynomial.C (Polynomial.C (ω ^ s.1)) * Polynomial.X ^ a

private lemma iotaUV_shiftPoly_eq_prod (c : ℂ) {a b : ℕ} (hb : 1 ≤ b) :
    iotaUV b (shiftPoly c a b) = ∏ r : Fin b, ∏ s : Fin b, factorL c a b r s := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b (by omega)
  let ζ : Fin b → ℂ[X] := fun r ↦ Polynomial.C (ω ^ r.1) * Polynomial.X ^ a
  let W : Matrix (Fin b) (Fin b) (ℂ[X])[X] := Matrix.vandermonde (fun r ↦ Polynomial.C (ζ r))
  have hζ_inj : Function.Injective (fun r : Fin b ↦ Polynomial.C (ζ r)) := by
    intro r₁ r₂ h
    have hz : ζ r₁ = ζ r₂ := Polynomial.C_injective h
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff a) hz
    simp only [ζ, Polynomial.coeff_C_mul_X_pow, ite_true] at hc
    exact Fin.ext (hω.pow_inj r₁.2 r₂.2 hc)
  have hdetW_ne : W.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hζ_inj
  have hdetWT_ne : Wᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let A : Matrix (Fin b) (Fin b) (ℂ[X])[X] := (iotaUV b).mapMatrix (shiftMat c a b)
  have hdet_eq : iotaUV b (shiftPoly c a b) = A.det := by
    dsimp only [shiftPoly, A]
    exact RingHom.map_det (iotaUV b) (shiftMat c a b)
  let lam : Fin b → (ℂ[X])[X] := fun r ↦
    (Polynomial.C (Polynomial.C c - ζ r)) ^ b - (Polynomial.X ^ a) ^ b
  have hmul_mat : A * Wᵀ = Wᵀ * Matrix.diagonal lam := by
    refine Matrix.ext fun i r ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W,
      Matrix.vandermonde_apply, A, RingHom.mapMatrix_apply, Matrix.map_apply, shiftMat,
      Matrix.of_apply]
    have hζ_pow : (Polynomial.C (ζ r)) ^ b = iotaUV b (Polynomial.C (Polynomial.X ^ a)) := by
      rw [← map_pow]
      have h1 : ζ r ^ b = Polynomial.X ^ (a * b) := by
        dsimp only [ζ]
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm r.1 b, pow_mul, hω.pow_eq_one, one_pow,
          Polynomial.C_1, one_mul, ← pow_mul]
      have h2 :
          iotaUV b (Polynomial.C (Polynomial.X ^ a)) = Polynomial.C (Polynomial.X ^ (a * b)) := by
        rw [iotaUV, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← pow_mul,
          mul_comm b a, map_pow]
      rw [h1, h2]
    have hsplit : ∑ j : Fin b,
        iotaUV b (if i.1 ≤ j.1 then shiftCoeff c a b (j.1 - i.1)
          else Polynomial.C (Polynomial.X ^ a) * shiftCoeff c a b (b + j.1 - i.1)) *
          Polynomial.C (ζ r) ^ j.1 =
        Polynomial.C (ζ r) ^ i.1 *
          ∑ k : Fin b, iotaUV b (shiftCoeff c a b k.1) * Polynomial.C (ζ r) ^ k.1 := by
      have heq_term : ∀ j : Fin b,
          iotaUV b (if i.1 ≤ j.1 then shiftCoeff c a b (j.1 - i.1)
            else Polynomial.C (Polynomial.X ^ a) * shiftCoeff c a b (b + j.1 - i.1)) *
            Polynomial.C (ζ r) ^ j.1 =
          Polynomial.C (ζ r) ^ i.1 *
            (iotaUV b (shiftCoeff c a b (if i.1 ≤ j.1 then j.1 - i.1 else b + j.1 - i.1)) *
              Polynomial.C (ζ r) ^ (if i.1 ≤ j.1 then j.1 - i.1 else b + j.1 - i.1)) := by
        intro j
        split_ifs with h
        · have hpj : Polynomial.C (ζ r) ^ j.1 =
              Polynomial.C (ζ r) ^ i.1 * Polynomial.C (ζ r) ^ (j.1 - i.1) := by
            rw [← pow_add, Nat.add_sub_of_le h]
          rw [hpj]
          ring
        · have hlt : j.1 < i.1 := Nat.lt_of_not_ge h
          rw [map_mul, ← hζ_pow]
          have hj : i.1 + (b + j.1 - i.1) = b + j.1 := by omega
          calc Polynomial.C (ζ r) ^ b * iotaUV b (shiftCoeff c a b (b + j.1 - i.1)) *
                Polynomial.C (ζ r) ^ j.1
              = iotaUV b (shiftCoeff c a b (b + j.1 - i.1)) * Polynomial.C (ζ r) ^ (b + j.1) := by
                rw [pow_add]; ring
            _ = iotaUV b (shiftCoeff c a b (b + j.1 - i.1)) *
                Polynomial.C (ζ r) ^ (i.1 + (b + j.1 - i.1)) := by rw [hj]
            _ = Polynomial.C (ζ r) ^ i.1 *
                (iotaUV b (shiftCoeff c a b (b + j.1 - i.1)) *
                  Polynomial.C (ζ r) ^ (b + j.1 - i.1)) := by rw [pow_add]; ring
      simp_rw [heq_term, ← Finset.mul_sum]
      refine congrArg (Polynomial.C (ζ r) ^ i.1 * ·) ?_
      let idx : Fin b → Fin b := fun j ↦
        ⟨if i.1 ≤ j.1 then j.1 - i.1 else b + j.1 - i.1, by split_ifs <;> omega⟩
      have hidx_inj : Function.Injective idx := by
        intro j₁ j₂ h
        have hv := congrArg Fin.val h
        dsimp only [idx] at hv
        split_ifs at hv <;> exact Fin.ext (by omega)
      have hidx_bij : Function.Bijective idx :=
        (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, rfl⟩
      refine Finset.sum_bijective idx hidx_bij (fun _ ↦ by simp) fun j _ ↦ ?_
      simp [idx]
    rw [hsplit]
    refine congrArg (Polynomial.C (ζ r) ^ i.1 * ·) ?_
    have hcoeff_sum : ∑ k : Fin b, iotaUV b (shiftCoeff c a b k.1) * Polynomial.C (ζ r) ^ k.1 =
        lam r := by
      have hi0 : iotaUV b (shiftCoeff c a b 0) =
          Polynomial.C (Polynomial.C (c ^ b) + (-1 : ℂ[X]) ^ b * Polynomial.X ^ (a * b)) -
            Polynomial.X ^ (a * b) := by
        have hsc : shiftCoeff c a b 0 =
            Polynomial.C (Polynomial.C (c ^ b) + (-1 : ℂ[X]) ^ b * Polynomial.X ^ a) -
              Polynomial.X ^ a := by
          dsimp only [shiftCoeff]
          split_ifs with h0
          · rfl
          · exact absurd rfl h0
        have h1 : iotaUV b
            (Polynomial.C (Polynomial.C (c ^ b) + (-1 : ℂ[X]) ^ b * Polynomial.X ^ a)) =
            Polynomial.C (Polynomial.C (c ^ b) + (-1 : ℂ[X]) ^ b * Polynomial.X ^ (a * b)) := by
          dsimp only [iotaUV]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_C,
            Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, ← pow_mul, mul_comm b a]
        have h2 : iotaUV b (Polynomial.X ^ a) = Polynomial.X ^ (a * b) := by
          dsimp only [iotaUV]
          rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ← pow_mul, mul_comm b a]
        rw [hsc, map_sub, h1, h2]
      have hik : ∀ k : ℕ, k ≠ 0 →
          iotaUV b (shiftCoeff c a b k) =
            Polynomial.C (Polynomial.C ((-1 : ℂ) ^ k * (b.choose k : ℂ) * c ^ (b - k))) := by
        intro k hk
        have hsc : shiftCoeff c a b k =
            Polynomial.C (Polynomial.C ((-1 : ℂ) ^ k * (b.choose k : ℂ) * c ^ (b - k))) := by
          dsimp only [shiftCoeff]
          split_ifs with h0
          · exact absurd h0 hk
          · rfl
        rw [hsc]
        dsimp only [iotaUV]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      let k0 : Fin b := ⟨0, hb⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
      have hk0_term : iotaUV b (shiftCoeff c a b k0.1) * Polynomial.C (ζ r) ^ k0.1 =
          Polynomial.C (Polynomial.C (c ^ b)) +
            (-1 : (ℂ[X])[X]) ^ b * Polynomial.C (ζ r) ^ b - (Polynomial.X ^ a) ^ b := by
        have h1 : iotaUV b (Polynomial.C (Polynomial.X ^ a)) =
            Polynomial.C (Polynomial.X ^ (a * b)) := by
          rw [iotaUV, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← pow_mul,
            mul_comm b a, map_pow]
        rw [show k0.1 = 0 from rfl, hi0, pow_zero, mul_one, ← pow_mul, hζ_pow, h1]
        simp only [map_add, map_mul, map_pow, map_neg, map_one]
      have hrest : ∑ k ∈ Finset.univ.erase k0,
          iotaUV b (shiftCoeff c a b k.1) * Polynomial.C (ζ r) ^ k.1 =
          ∑ k ∈ Finset.Ico 1 b,
            Polynomial.C (Polynomial.C ((-1 : ℂ) ^ k * (b.choose k : ℂ) * c ^ (b - k))) *
              Polynomial.C (ζ r) ^ k := by
        refine Finset.sum_bij'
          (s := Finset.univ.erase k0) (t := Finset.Ico 1 b)
          (i := fun k _ ↦ k.1) (j := fun m hm ↦ ⟨m, (Finset.mem_Ico.mp hm).2⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro k hk
          have hk_ne : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hk_ne, k.2⟩
        · intro m hm
          refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
          have hm1 := (Finset.mem_Ico.mp hm).1
          have : m = 0 := congrArg Fin.val h
          omega
        · intro k _; exact Fin.ext rfl
        · intro m _; rfl
        · intro k hk
          have hk_ne : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
          rw [hik k.1 hk_ne]
      rw [hk0_term, hrest]
      have hbin : lam r = (-Polynomial.C (ζ r) + Polynomial.C (Polynomial.C c)) ^ b -
          (Polynomial.X ^ a) ^ b := by
        dsimp only [lam]
        rw [map_sub, sub_eq_add_neg (Polynomial.C (Polynomial.C c)),
          add_comm (Polynomial.C (Polynomial.C c))]
      rw [hbin, add_pow, Finset.sum_range_succ]
      have hr0 : Finset.range b = insert 0 (Finset.Ico 1 b) := by
        ext m
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hr0, Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul,
        Nat.choose_self, Nat.sub_self, mul_one, map_pow]
      have hterm : ∀ k ∈ Finset.Ico 1 b,
          (-Polynomial.C (ζ r)) ^ k * (Polynomial.C (Polynomial.C c)) ^ (b - k) *
              (b.choose k : (ℂ[X])[X]) =
            Polynomial.C (Polynomial.C ((-1 : ℂ) ^ k * (b.choose k : ℂ) * c ^ (b - k))) *
              Polynomial.C (ζ r) ^ k := by
        intro k _
        conv_lhs => rw [← neg_one_mul (Polynomial.C (ζ r)), mul_pow]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
        ring
      rw [Finset.sum_congr rfl hterm]
      have hlast : (-Polynomial.C (ζ r)) ^ b = (-1 : (ℂ[X])[X]) ^ b * Polynomial.C (ζ r) ^ b := by
        conv_lhs => rw [← neg_one_mul (Polynomial.C (ζ r)), mul_pow]
      rw [hlast]
      ring
    exact hcoeff_sum
  have hdet_mul := congrArg Matrix.det hmul_mat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_mul
  have hA_det : A.det = ∏ r : Fin b, lam r :=
    mul_right_cancel₀ hdetWT_ne (by linear_combination hdet_mul)
  rw [hdet_eq, hA_det]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hfac := complex_prod_sub_mul_eq hb (Polynomial.C (Polynomial.C c - ζ r) : (ℂ[X])[X])
    (Polynomial.X ^ a)
  exact hfac.trans (Finset.prod_congr rfl fun s _ ↦ rfl)

private lemma eisenstein_linear_factor_irreducible {c u v : ℂ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    Irreducible (Polynomial.C (Polynomial.C c - Polynomial.C u * Polynomial.X ^ a) -
      Polynomial.C (Polynomial.C v) * Polynomial.X ^ a : (ℂ[X])[X]) := by
  let α₀ : ℂ := Complex.exp (Complex.log (c / u) / (a : ℂ))
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα₀_pow : α₀ ^ a = c / u := by
    dsimp only [α₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ haC, Complex.exp_log (div_ne_zero hc hu)]
  have huα₀ : u * α₀ ^ a = c := by
    rw [hα₀_pow, mul_div_cancel₀ _ hu]
  have hα₀_ne : α₀ ≠ 0 := Complex.exp_ne_zero _
  let sh : ℂ[X] ≃+* ℂ[X] :=
    { toFun := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C α₀)
      invFun := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C α₀)
      left_inv := fun p ↦ by
        change (p.comp (Polynomial.X + Polynomial.C α₀)).comp (Polynomial.X - Polynomial.C α₀) = p
        rw [Polynomial.comp_assoc]
        simp
      right_inv := fun p ↦ by
        change (p.comp (Polynomial.X - Polynomial.C α₀)).comp (Polynomial.X + Polynomial.C α₀) = p
        rw [Polynomial.comp_assoc]
        simp
      map_add' := map_add _
      map_mul' := map_mul _ }
  let Φ : (ℂ[X])[X] ≃+* (ℂ[X])[X] := Polynomial.mapEquiv sh
  rw [← (MulEquiv.irreducible_iff (f := Φ.toMulEquiv))]
  let f : (ℂ[X])[X] :=
    Φ (Polynomial.C (Polynomial.C c - Polynomial.C u * Polynomial.X ^ a) -
      Polynomial.C (Polynomial.C v) * Polynomial.X ^ a)
  change Irreducible f
  have hf_eq : f =
      Polynomial.C (Polynomial.C c - Polynomial.C u * (Polynomial.X + Polynomial.C α₀) ^ a) -
        Polynomial.C (Polynomial.C v) * Polynomial.X ^ a := by
    simp [f, Φ, sh, Polynomial.coe_eval₂RingHom]
  let P : Ideal (ℂ[X]) := Ideal.span {Polynomial.X}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr
    Polynomial.prime_X
  have hf_deg : f.natDegree = a := by
    rw [hf_eq, sub_eq_add_neg, add_comm]
    have h1 : (-(Polynomial.C (Polynomial.C v) * Polynomial.X ^ a)).natDegree = a := by
      rw [Polynomial.natDegree_neg,
        Polynomial.natDegree_C_mul_X_pow a _ (Polynomial.C_ne_zero.mpr hv)]
    have h0 : (Polynomial.C (Polynomial.C c -
        Polynomial.C u * (Polynomial.X + Polynomial.C α₀) ^ a)).natDegree = 0 :=
      Polynomial.natDegree_C _
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hf_lead : f.leadingCoeff = -Polynomial.C v := by
    rw [Polynomial.leadingCoeff, hf_deg, hf_eq, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (by omega), zero_sub, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp
    · exact absurd rfl h
  have hf_prim : f.IsPrimitive := by
    intro r hr
    have hr_dvd : r ∣ f.leadingCoeff := by
      rcases hr with ⟨q, hq⟩
      exact ⟨q.coeff f.natDegree, by rw [Polynomial.leadingCoeff, hq, Polynomial.coeff_C_mul]⟩
    rw [hf_lead] at hr_dvd
    exact isUnit_of_dvd_unit hr_dvd (Polynomial.isUnit_C.mpr (Ne.isUnit hv)).neg
  have hf_coeff0 :
      f.coeff 0 = Polynomial.C c - Polynomial.C u * (Polynomial.X + Polynomial.C α₀) ^ a := by
    rw [hf_eq, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h (by omega)
    · rw [sub_zero]
  have hc0_X : Polynomial.X ∣ f.coeff 0 := by
    rw [Polynomial.X_dvd_iff, hf_coeff0, Polynomial.coeff_zero_eq_eval_zero]
    simp [huα₀]
  have hc0_X2 : ¬ (Polynomial.X ^ 2 ∣ f.coeff 0) := by
    intro hdiv
    have hcoeff1 : (f.coeff 0).coeff 1 = 0 := by
      rcases hdiv with ⟨q, hq⟩
      rw [hq, Polynomial.X_pow_mul, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
    have hexp : (f.coeff 0).coeff 1 = -u * (a : ℂ) * α₀ ^ (a - 1) := by
      rw [hf_coeff0, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (by norm_num),
        zero_sub, Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
      have hcoeff_k : ∀ k : ℕ,
          ((Polynomial.X : ℂ[X]) ^ k * Polynomial.C α₀ ^ (a - k) * ↑(a.choose k)).coeff 1 =
            if 1 = k then α₀ ^ (a - 1) * (a : ℂ) else 0 := by
        intro k
        have hc : Polynomial.C α₀ ^ (a - k) * (↑(a.choose k) : ℂ[X]) =
            Polynomial.C (α₀ ^ (a - k) * (a.choose k : ℂ)) := by
          rw [← map_pow, ← map_natCast (Polynomial.C : ℂ →+* ℂ[X]), ← map_mul]
        rw [mul_assoc, hc, mul_comm, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1k
        · rw [← h1k, Nat.choose_one_right]
        · rfl
      have hsingle : ∑ k ∈ Finset.range (a + 1),
          ((Polynomial.X : ℂ[X]) ^ k * Polynomial.C α₀ ^ (a - k) * ↑(a.choose k)).coeff 1 =
          α₀ ^ (a - 1) * (a : ℂ) := by
        rw [Finset.sum_congr rfl fun k _ ↦ hcoeff_k k, Finset.sum_eq_single 1]
        · simp
        · intro k _ hkne
          simp [hkne.symm]
        · intro ha_mem
          rw [Finset.mem_range] at ha_mem
          omega
      rw [hsingle]
      ring
    rw [hexp] at hcoeff1
    have hne : -u * (a : ℂ) * α₀ ^ (a - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu) haC) (pow_ne_zero _ hα₀_ne)
    exact hne hcoeff1
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hf_prim
  · rw [hf_lead, Ideal.mem_span_singleton]
    intro hdiv
    have hunit : IsUnit (-Polynomial.C v) := (Polynomial.isUnit_C.mpr (Ne.isUnit hv)).neg
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_unit hdiv hunit)
  · intro k hk
    have hk_lt : k < a := by
      have hf_ne0 : f ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
      have hdeg_eq : f.degree = (a : WithBot ℕ) :=
        (Polynomial.degree_eq_natDegree hf_ne0).trans (by rw [hf_deg])
      rw [hdeg_eq, Nat.cast_lt] at hk
      exact hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact Ideal.mem_span_singleton.mpr hc0_X
    · have hk0 : (f.coeff k) = 0 := by
        rw [hf_eq, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hk_pos.ne',
          zero_sub, Polynomial.coeff_C_mul_X_pow, ite_eq_right hk_lt.ne, neg_zero]
      rw [hk0]
      exact P.zero_mem
  · have hf_ne0 : f ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
    have hdeg_eq : f.degree = (a : WithBot ℕ) :=
      (Polynomial.degree_eq_natDegree hf_ne0).trans (by rw [hf_deg])
    rw [hdeg_eq]
    exact_mod_cast ha
  · intro hmem
    apply hc0_X2
    dsimp only [P] at hmem
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem

private lemma factorL_not_associated {c : ℂ} (hc : c ≠ 0) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {r₁ s₁ r₂ s₂ : Fin b} (hne : (r₁, s₁) ≠ (r₂, s₂)) :
    ¬ Associated (factorL c a b r₁ s₁) (factorL c a b r₂ s₂) := by
  intro hass
  obtain ⟨u, hu⟩ := hass
  have hu_isUnit : IsUnit (u : (ℂ[X])[X]) := u.isUnit
  obtain ⟨w, hw_unit, hwu⟩ := Polynomial.isUnit_iff.mp hu_isUnit
  obtain ⟨z, hz_unit, hzw⟩ := Polynomial.isUnit_iff.mp hw_unit
  have hcoeff0 :
      ((factorL c a b r₁ s₁).coeff 0).coeff 0 * z = ((factorL c a b r₂ s₂).coeff 0).coeff 0 := by
    have h0 := congrArg (fun p : (ℂ[X])[X] ↦ (p.coeff 0).coeff 0) hu
    rw [← hwu, ← hzw, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C] at h0
    exact h0
  have ha0 : (0 : ℕ) ≠ a := by omega
  have ha0' : a ≠ 0 := by omega
  have heval00 : ∀ r s : Fin b, ((factorL c a b r s).coeff 0).coeff 0 = c := by
    intro r s
    simp only [factorL, Polynomial.coeff_sub, Polynomial.coeff_C, ↓reduceIte,
      Polynomial.coeff_C_mul_X_pow, ha0, sub_zero]
  rw [heval00, heval00] at hcoeff0
  have hz1 : z = 1 := mul_left_cancel₀ hc (hcoeff0.trans (mul_one c).symm)
  have hu1 : (u : (ℂ[X])[X]) = 1 := by rw [← hwu, ← hzw, hz1, Polynomial.C_1, Polynomial.C_1]
  rw [hu1, mul_one] at hu
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b (by omega)
  have hca : (factorL c a b r₁ s₁).coeff a = (factorL c a b r₂ s₂).coeff a :=
    congrArg (fun p : (ℂ[X])[X] ↦ p.coeff a) hu
  have hca_eq : ∀ r s : Fin b, (factorL c a b r s).coeff a = -Polynomial.C (ω ^ s.1) := by
    intro r s
    simp only [factorL, Polynomial.coeff_sub, Polynomial.coeff_C, ha0', ↓reduceIte,
      zero_sub, Polynomial.coeff_C_mul_X_pow]
    rw [show Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) = ω from rfl]
  rw [hca_eq, hca_eq] at hca
  have hs_eq : s₁ = s₂ := by
    have hs_pow : ω ^ s₁.1 = ω ^ s₂.1 := Polynomial.C_injective (neg_inj.mp hca)
    exact Fin.ext (hω.pow_inj s₁.2 s₂.2 hs_pow)
  have hca0 : ((factorL c a b r₁ s₁).coeff 0).coeff a =
      ((factorL c a b r₂ s₂).coeff 0).coeff a :=
    congrArg (fun p : (ℂ[X])[X] ↦ (p.coeff 0).coeff a) hu
  have hca0_eq : ∀ r s : Fin b, ((factorL c a b r s).coeff 0).coeff a = -(ω ^ r.1) := by
    intro r s
    simp only [factorL, Polynomial.coeff_sub, Polynomial.coeff_C, ↓reduceIte,
      Polynomial.coeff_C_mul_X_pow, ha0, sub_zero, ha0', zero_sub]
    rw [show Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) = ω from rfl]
  rw [hca0_eq, hca0_eq] at hca0
  have hr_eq : r₁ = r₂ := Fin.ext (hω.pow_inj r₁.2 r₂.2 (neg_inj.mp hca0))
  exact hne (Prod.ext hr_eq hs_eq)

private lemma prod_dvd_of_prime_not_associated {α ι : Type*} [CommRing α] [IsDomain α]
    (s : Finset ι) (f : ι → α) (X : α)
    (hprime : ∀ p ∈ s, Prime (f p))
    (hnot_ass : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ Associated (f p) (f q))
    (hdvd : ∀ p ∈ s, f p ∣ X) :
    ∏ p ∈ s, f p ∣ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hps : ∏ p ∈ s, f p ∣ X := ih
        (fun p hp ↦ hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp q hq hpq ↦ hnot_ass p (Finset.mem_insert_of_mem hp) q
          (Finset.mem_insert_of_mem hq) hpq)
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))
      rcases hps with ⟨Y, rfl⟩
      have ha_dvd : f a ∣ (∏ p ∈ s, f p) * Y := hdvd a (Finset.mem_insert_self a s)
      have ha_prime : Prime (f a) := hprime a (Finset.mem_insert_self a s)
      rcases ha_prime.dvd_or_dvd ha_dvd with hd_prod | hd_Y
      · exfalso
        have hprime_dvd : ∀ t : Finset ι, f a ∣ ∏ p ∈ t, f p → ∃ q ∈ t, f a ∣ f q := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
              intro hu
              rw [Finset.prod_empty] at hu
              exact absurd (isUnit_of_dvd_one hu) ha_prime.not_isUnit
          | @insert x t hx ih_t =>
              rw [Finset.prod_insert hx]
              intro hd_ins
              rcases ha_prime.dvd_or_dvd hd_ins with hx_dvd | ht_dvd
              · exact ⟨x, Finset.mem_insert_self x t, hx_dvd⟩
              · obtain ⟨q, hqt, hqdvd⟩ := ih_t ht_dvd
                exact ⟨q, Finset.mem_insert_of_mem hqt, hqdvd⟩
        obtain ⟨q, hq, hq_dvd⟩ := hprime_dvd s hd_prod
        have hq_irr : Irreducible (f q) :=
          (hprime q (Finset.mem_insert_of_mem hq)).irreducible
        have hass : Associated (f a) (f q) :=
          (hq_irr.dvd_iff.mp hq_dvd).resolve_left ha_prime.not_isUnit |>.symm
        exact hnot_ass a (Finset.mem_insert_self a s) q (Finset.mem_insert_of_mem hq)
          (fun heq ↦ ha (heq ▸ hq)) hass
      · rw [mul_comm (f a)]
        exact mul_dvd_mul_left (∏ p ∈ s, f p) hd_Y

/-- Irreducibility of `shiftPoly c a b` in `(ℂ[X])[X]` when `c ≠ 0`, `2 ≤ a`, `1 ≤ b`, and
`Nat.Coprime a b`. -/
theorem shiftPoly_irreducible {c : ℂ} (hc : c ≠ 0) {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    Irreducible (shiftPoly c a b) := by
  classical
  have ha1 : 1 ≤ a := by omega
  have hnot_unit : ¬ IsUnit (shiftPoly c a b) := by
    intro hu
    obtain ⟨R_tot, hdecomp, hR_deg⟩ := shiftPoly_decomp c a b
    have hdeg_pos : 0 < (shiftPoly c a b).natDegree := by
      have hdeg1 : (Polynomial.C ((-1 : ℂ[X]) ^ b) * Polynomial.X ^ (a * b)).natDegree = a * b :=
        Polynomial.natDegree_C_mul_X_pow (a * b) _ (pow_ne_zero b (by norm_num))
      have hab : a ≤ a * b := Nat.le_mul_of_pos_right a hb
      have hlt : R_tot.natDegree < a * b := lt_of_le_of_lt hR_deg (by omega)
      rw [hdecomp, Polynomial.natDegree_add_eq_left_of_natDegree_lt (lt_of_lt_of_eq hlt hdeg1.symm),
        hdeg1]
      exact Nat.mul_pos ha1 hb
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnot_unit, fun F G hFG ↦ ?_⟩
  have hprod_eq : ∏ p : Fin b × Fin b, factorL c a b p.1 p.2 = iotaUV b F * iotaUV b G := by
    have h1 := iotaUV_shiftPoly_eq_prod c (a := a) hb
    rw [hFG, map_mul] at h1
    have h2 := Fintype.prod_prod_type (fun p : Fin b × Fin b ↦ factorL c a b p.1 p.2)
    exact h2.trans h1.symm
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (b : ℂ))
  have hω : IsPrimitiveRoot ω b := Complex.isPrimitiveRoot_exp b (by omega)
  have hL_irr : ∀ p : Fin b × Fin b, Irreducible (factorL c a b p.1 p.2) := fun p ↦
    eisenstein_linear_factor_irreducible hc (pow_ne_zero _ (Complex.exp_ne_zero _))
      (pow_ne_zero _ (Complex.exp_ne_zero _)) ha1
  have hL_prime : ∀ p : Fin b × Fin b, Prime (factorL c a b p.1 p.2) := fun p ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hL_irr p)
  let I : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ factorL c a b p.1 p.2 ∣ iotaUV b F
  let J : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ ¬ factorL c a b p.1 p.2 ∣ iotaUV b F
  have hI_dvd : ∏ p ∈ I, factorL c a b p.1 p.2 ∣ iotaUV b F :=
    prod_dvd_of_prime_not_associated I _ _ (fun p _ ↦ hL_prime p)
      (fun p _ q _ hpq ↦ factorL_not_associated hc ha1 hb hpq)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hJ_dvd : ∏ p ∈ J, factorL c a b p.1 p.2 ∣ iotaUV b G :=
    prod_dvd_of_prime_not_associated J _ _ (fun p _ ↦ hL_prime p)
      (fun p _ q _ hpq ↦ factorL_not_associated hc ha1 hb hpq)
      fun p hp ↦ by
        have hnotF : ¬ factorL c a b p.1 p.2 ∣ iotaUV b F := (Finset.mem_filter.mp hp).2
        have hdvd_prod : factorL c a b p.1 p.2 ∣ iotaUV b F * iotaUV b G := by
          rw [← hprod_eq]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
        exact ((hL_prime p).dvd_or_dvd hdvd_prod).resolve_left hnotF
  rcases hI_dvd with ⟨QF, hQF⟩
  rcases hJ_dvd with ⟨QG, hQG⟩
  have hsplit_prod : (∏ p ∈ I, factorL c a b p.1 p.2) * (∏ p ∈ J, factorL c a b p.1 p.2) =
      ∏ p : Fin b × Fin b, factorL c a b p.1 p.2 :=
    Finset.prod_filter_mul_prod_filter_not Finset.univ _ _
  have hprod_ne : ∏ p : Fin b × Fin b, factorL c a b p.1 p.2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ (hL_irr p).ne_zero
  have hQF_QG : QF * QG = 1 := by
    have hmul : (∏ p : Fin b × Fin b, factorL c a b p.1 p.2) * (QF * QG) =
        (∏ p : Fin b × Fin b, factorL c a b p.1 p.2) * 1 := by
      calc (∏ p : Fin b × Fin b, factorL c a b p.1 p.2) * (QF * QG)
          = ((∏ p ∈ I, factorL c a b p.1 p.2) * QF) *
              ((∏ p ∈ J, factorL c a b p.1 p.2) * QG) := by rw [← hsplit_prod]; ring
        _ = iotaUV b F * iotaUV b G := by rw [← hQF, ← hQG]
        _ = (∏ p : Fin b × Fin b, factorL c a b p.1 p.2) * 1 := by rw [hprod_eq, mul_one]
    exact mul_left_cancel₀ hprod_ne hmul
  have hQF_unit : IsUnit QF := isUnit_iff_exists_inv.mpr ⟨QG, hQF_QG⟩
  have hQG_unit : IsUnit QG := isUnit_iff_exists_inv.mpr ⟨QF, mul_comm QF QG ▸ hQF_QG⟩
  have h_isUnit_of_iota : ∀ P : (ℂ[X])[X], IsUnit (iotaUV b P) → IsUnit P := by
    intro P hP
    obtain ⟨w, hw_unit, hwu⟩ := Polynomial.isUnit_iff.mp hP
    have hdeg_zero : P.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hwu
      rw [Polynomial.natDegree_C] at h1
      have h2 : (iotaUV b P).natDegree = P.natDegree * b := by
        let ι₀ : ℂ[X] →+* ℂ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ b)
        have hι₀_inj : Function.Injective ι₀ := by
          rw [injective_iff_map_eq_zero]
          intro p hp
          have hcomp : p.comp (Polynomial.X ^ b) = 0 := hp
          rw [Polynomial.comp_eq_zero_iff] at hcomp
          rcases hcomp with rfl | ⟨_, hxb⟩
          · rfl
          · have hd := congrArg Polynomial.natDegree hxb
            rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hd
            omega
        have heq : iotaUV b P = (P.map ι₀).comp (Polynomial.X ^ b) := by
          change Polynomial.eval₂ (Polynomial.C.comp ι₀) (Polynomial.X ^ b) P =
            (P.map ι₀).eval₂ Polynomial.C (Polynomial.X ^ b)
          rw [Polynomial.eval₂_map]
        rw [heq, Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective hι₀_inj,
          Polynomial.natDegree_X_pow]
      rw [← h1] at h2
      exact (Nat.mul_eq_zero.mp h2.symm).resolve_right (by omega)
    have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_zero
    have hι₀_w : Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ b) (P.coeff 0) = w := by
      have h0 : (iotaUV b P).coeff 0 = w := by rw [← hwu, Polynomial.coeff_C_zero]
      rw [hP_eq, iotaUV, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        Polynomial.coeff_C_zero] at h0
      exact h0
    have hP0_deg : (P.coeff 0).natDegree = 0 := by
      have hcomp : (P.coeff 0).comp (Polynomial.X ^ b) = w := hι₀_w
      have hdeg := congrArg Polynomial.natDegree hcomp
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow,
        Polynomial.natDegree_eq_zero_of_isUnit hw_unit] at hdeg
      exact (Nat.mul_eq_zero.mp hdeg).resolve_right (by omega)
    have hP0_eq : P.coeff 0 = Polynomial.C ((P.coeff 0).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hP0_deg
    have hne0 : (P.coeff 0).coeff 0 ≠ 0 := by
      intro h0
      rw [hP0_eq, h0, Polynomial.C_0] at hι₀_w
      rw [map_zero] at hι₀_w
      exact hw_unit.ne_zero hι₀_w.symm
    rw [hP_eq, hP0_eq]
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Ne.isUnit hne0))
  have hI_orb : ∀ (u v : ℕ) (p : Fin b × Fin b), p ∈ I →
      (⟨(p.1.1 + u * a) % b, Nat.mod_lt _ hb⟩,
       ⟨(p.2.1 + v * a) % b, Nat.mod_lt _ hb⟩) ∈ I := by
    intro u v p hp
    let τ₀ : ℂ[X] →+* ℂ[X] :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (ω ^ u) * Polynomial.X)
    let τ : (ℂ[X])[X] →+* (ℂ[X])[X] :=
      Polynomial.eval₂RingHom (Polynomial.C.comp τ₀)
        (Polynomial.C (Polynomial.C (ω ^ v)) * Polynomial.X)
    have hiota_C : ∀ q : ℂ[X], iotaUV b (Polynomial.C q) =
        Polynomial.C (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ b) q) := fun q ↦ by
      dsimp only [iotaUV]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
    have hiota_X : iotaUV b Polynomial.X = Polynomial.X ^ b := by
      dsimp only [iotaUV]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hX_inner : Polynomial.eval₂RingHom (Polynomial.C : ℂ →+* ℂ[X]) (Polynomial.X ^ b)
        Polynomial.X = Polynomial.X ^ b := by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hτ_iota : τ.comp (iotaUV b) = iotaUV b := by
      refine Polynomial.ringHom_ext' ?_ ?_
      · refine Polynomial.ringHom_ext ?_ ?_
        · intro z
          simp [τ, τ₀, iotaUV, Polynomial.coe_eval₂RingHom]
        · dsimp only [RingHom.comp_apply]
          rw [hiota_C, hX_inner]
          dsimp only [τ]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, map_pow]
          dsimp only [τ₀]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, mul_pow, ← map_pow, ← pow_mul,
            mul_comm u b, pow_mul, hω.pow_eq_one, one_pow, Polynomial.C_1, one_mul]
      · dsimp only [RingHom.comp_apply]
        rw [hiota_X, map_pow]
        dsimp only [τ]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, mul_pow, ← map_pow, ← map_pow,
          ← pow_mul, mul_comm v b, pow_mul, hω.pow_eq_one, one_pow, Polynomial.C_1, Polynomial.C_1,
          one_mul]
    have hτ₀_C : ∀ z : ℂ, τ₀ (Polynomial.C z) = Polynomial.C z := fun z ↦ by
      dsimp only [τ₀]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hτ₀_X : τ₀ Polynomial.X = Polynomial.C (ω ^ u) * Polynomial.X := by
      dsimp only [τ₀]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hτ_C : ∀ q : ℂ[X], τ (Polynomial.C q) = Polynomial.C (τ₀ q) := fun q ↦ by
      dsimp only [τ]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
    have hτ_X : τ Polynomial.X = Polynomial.C (Polynomial.C (ω ^ v)) * Polynomial.X := by
      dsimp only [τ]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hτ_L : τ (factorL c a b p.1 p.2) =
        factorL c a b ⟨(p.1.1 + u * a) % b, Nat.mod_lt _ hb⟩
          ⟨(p.2.1 + v * a) % b, Nat.mod_lt _ hb⟩ := by
      have hω_pow : ∀ k m : ℕ, ω ^ k * ω ^ m = ω ^ ((k + m) % b) := by
        intro k m
        conv_lhs =>
          rw [← pow_add, ← Nat.div_add_mod (k + m) b, pow_add, pow_mul, hω.pow_eq_one, one_pow,
            one_mul]
      dsimp only [factorL]
      rw [show Complex.exp (2 * Real.pi * Complex.I / (b : ℂ)) = ω from rfl]
      rw [map_sub τ, map_mul τ, hτ_C, hτ_C, map_pow τ, hτ_X, map_sub τ₀, map_mul τ₀,
        map_pow τ₀, hτ₀_C, hτ₀_C, hτ₀_C, hτ₀_X, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
        ← Polynomial.C_mul, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc,
        ← Polynomial.C_mul, ← Polynomial.C_mul]
      have hw1 : ω ^ p.1.1 * (ω ^ u) ^ a = ω ^ ((p.1.1 + u * a) % b) := by
        rw [← pow_mul, hω_pow]
      have hw2 : ω ^ p.2.1 * (ω ^ v) ^ a = ω ^ ((p.2.1 + v * a) % b) := by
        rw [← pow_mul, hω_pow]
      rw [hw1, hw2]
    have hdiv := map_dvd τ (Finset.mem_filter.mp hp).2
    have hτF : τ (iotaUV b F) = iotaUV b F := congrArg (fun h ↦ h F) hτ_iota
    rw [hτ_L, hτF] at hdiv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv⟩
  have hstep_surj : ∀ r₀ r₁ : Fin b, ∃ u : ℕ, (r₀.1 + u * a) % b = r₁.1 := by
    intro r₀ r₁
    let f : Fin b → Fin b := fun u ↦ ⟨(r₀.1 + u.1 * a) % b, Nat.mod_lt _ hb⟩
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [f] at hv
      wlog hle : u₁.1 ≤ u₂.1 generalizing u₁ u₂
      · exact (this heq.symm hv.symm (le_of_not_ge hle)).symm
      have hmod_eq : (r₀.1 + u₁.1 * a) % b = (r₀.1 + u₂.1 * a) % b := hv
      have hdvd : b ∣ (u₂.1 - u₁.1) * a := by
        have hmod2 : (u₂.1 * a + r₀.1) % b = (u₁.1 * a + r₀.1) % b := by
          simpa [add_comm] using hmod_eq.symm
        have hsub : b ∣ (u₂.1 * a + r₀.1) - (u₁.1 * a + r₀.1) := by
          refine Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero ?_)
          have hm : ((u₂.1 * a + r₀.1 : ℕ) : ℤ) % (b : ℤ) =
              ((u₁.1 * a + r₀.1 : ℕ) : ℤ) % (b : ℤ) := by
            exact_mod_cast hmod2
          rw [Int.ofNat_sub (by nlinarith), Int.sub_emod, hm, sub_self, Int.zero_emod]
        have hdiff : (u₂.1 * a + r₀.1) - (u₁.1 * a + r₀.1) = (u₂.1 - u₁.1) * a := by
          rw [Nat.sub_mul]
          omega
        rwa [hdiff] at hsub
      have hdvd_u : b ∣ u₂.1 - u₁.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
      have hdiff_lt : u₂.1 - u₁.1 < b := by omega
      have hdiff_zero : u₂.1 - u₁.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_u hdiff_lt
      exact Fin.ext (by omega)
    obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hf_inj) r₁
    exact ⟨u.1, congrArg Fin.val hu⟩
  by_cases hIne : I.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hIne
    have hI_univ : I = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun q ↦ ?_
      obtain ⟨u, hu⟩ := hstep_surj p₀.1 q.1
      obtain ⟨v, hv⟩ := hstep_surj p₀.2 q.2
      have hmem := hI_orb u v p₀ hp₀
      have hq : (⟨(p₀.1.1 + u * a) % b, Nat.mod_lt _ hb⟩,
          ⟨(p₀.2.1 + v * a) % b, Nat.mod_lt _ hb⟩) = q :=
        Prod.ext (Fin.ext hu) (Fin.ext hv)
      rwa [hq] at hmem
    have hJ_empty : J = ∅ := by
      ext q
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      have hqI : q ∈ I := hI_univ ▸ Finset.mem_univ q
      exact (Finset.mem_filter.mp hqI).2
    have hG_unit : IsUnit (iotaUV b G) := by
      rw [hQG, hJ_empty, Finset.prod_empty, one_mul]
      exact hQG_unit
    exact Or.inr (h_isUnit_of_iota G hG_unit)
  · rw [Finset.not_nonempty_iff_eq_empty] at hIne
    have hF_unit : IsUnit (iotaUV b F) := by
      rw [hQF, hIne, Finset.prod_empty, one_mul]
      exact hQF_unit
    exact Or.inl (h_isUnit_of_iota F hF_unit)

/-- `pairSubstHom y₀ y₁ σ₀ σ₁` is a ring equivalence on `(R[X])[X]` when `σ₀^2 = 1` and
`σ₁^2 = 1`. -/
private noncomputable def pairSubstEquiv {R : Type*} [CommRing R] (y₀ y₁ σ₀ σ₁ : R)
    (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    (R[X])[X] ≃+* (R[X])[X] :=
  let hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  let hσ₁_sq : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  let invInner : R[X] →+* R[X] :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C σ₀ * Polynomial.X + Polynomial.C y₀)
  let invOuter : (R[X])[X] →+* (R[X])[X] :=
    Polynomial.eval₂RingHom (Polynomial.C.comp invInner)
      (Polynomial.C (Polynomial.C σ₁) * Polynomial.X + Polynomial.C (Polynomial.C y₁))
  { toFun := pairSubstHom y₀ y₁ σ₀ σ₁
    invFun := invOuter
    left_inv := fun p ↦ by
      change (invOuter.comp (pairSubstHom y₀ y₁ σ₀ σ₁)) p = p
      have hid : invOuter.comp (pairSubstHom y₀ y₁ σ₀ σ₁) = RingHom.id _ := by
        refine Polynomial.ringHom_ext' ?_ ?_
        · refine Polynomial.ringHom_ext ?_ ?_
          · intro r
            simp [invOuter, invInner, pairSubstHom, substInnerHom, Polynomial.coe_eval₂RingHom]
          · simp only [RingHom.comp_apply, pairSubstHom, substInnerHom, invOuter, invInner,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
              Polynomial.eval₂_mul, Polynomial.eval₂_sub, RingHom.id_apply]
            rw [add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul, hσ₀_sq, Polynomial.C_1,
              one_mul]
        · simp only [RingHom.comp_apply, pairSubstHom, invOuter, invInner,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C,
            Polynomial.eval₂_mul, Polynomial.eval₂_sub, RingHom.id_apply]
          rw [add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, hσ₁_sq,
            Polynomial.C_1, Polynomial.C_1, one_mul]
      rw [hid, RingHom.id_apply]
    right_inv := fun p ↦ by
      change ((pairSubstHom y₀ y₁ σ₀ σ₁).comp invOuter) p = p
      have hid : (pairSubstHom y₀ y₁ σ₀ σ₁).comp invOuter = RingHom.id _ := by
        refine Polynomial.ringHom_ext' ?_ ?_
        · refine Polynomial.ringHom_ext ?_ ?_
          · intro r
            simp [invOuter, invInner, pairSubstHom, substInnerHom, Polynomial.coe_eval₂RingHom]
          · simp only [RingHom.comp_apply, invOuter, invInner, pairSubstHom, substInnerHom,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
              Polynomial.eval₂_add, Polynomial.eval₂_mul, RingHom.id_apply]
            rw [← mul_assoc, ← Polynomial.C_mul, hσ₀_sq, Polynomial.C_1, one_mul, sub_add_cancel]
        · simp only [RingHom.comp_apply, invOuter, pairSubstHom, substInnerHom,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C,
            Polynomial.eval₂_add, Polynomial.eval₂_mul, RingHom.id_apply]
          rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, hσ₁_sq, Polynomial.C_1,
            Polynomial.C_1, one_mul, sub_add_cancel]
      rw [hid, RingHom.id_apply]
    map_add' := map_add _
    map_mul' := map_mul _ }

/-- For any field `K` embedding into `ℂ`, `c ≠ 0`, `2 ≤ a`, `1 ≤ b`, `Nat.Coprime a b`, and signs
`σ₀, σ₁ ∈ {1, -1}`, the monic normalization of `shiftedPairPoly` is irreducible in `(RatFunc K)[X]`.
-/
theorem shiftedPairPoly_irreducible_ratFunc {K : Type*} [Field K] (f : K →+* ℂ)
    {c y₀ y₁ σ₀ σ₁ : K} (hc : c ≠ 0) {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    let u₀ : K := (-1) ^ b * σ₁ ^ (a * b)
    let P : (K[X])[X] := Polynomial.C (Polynomial.C u₀) * shiftedPairPoly c y₀ y₁ σ₀ σ₁ a b
    Irreducible (P.map (algebraMap (K[X]) (RatFunc K))) := by
  intro u₀ P
  have hf_inj : Function.Injective f := f.injective
  have hcC : f c ≠ 0 := by simpa [map_zero] using hf_inj.ne hc
  have hσ₀C : f σ₀ = 1 ∨ f σ₀ = -1 := by rcases hσ₀ with rfl | rfl <;> simp
  have hσ₁C : f σ₁ = 1 ∨ f σ₁ = -1 := by rcases hσ₁ with rfl | rfl <;> simp
  have hirr_shift : Irreducible (shiftPoly (f c) a b) :=
    shiftPoly_irreducible hcC ha hb hcop
  have hirr_pair : Irreducible (shiftedPairPoly (f c) (f y₀) (f y₁) (f σ₀) (f σ₁) a b) := by
    have heq : shiftedPairPoly (f c) (f y₀) (f y₁) (f σ₀) (f σ₁) a b =
        pairSubstEquiv (f y₀) (f y₁) (f σ₀) (f σ₁) hσ₀C hσ₁C (shiftPoly (f c) a b) := rfl
    rw [heq]
    exact (MulEquiv.irreducible_iff
      (f := (pairSubstEquiv (f y₀) (f y₁) (f σ₀) (f σ₁) hσ₀C hσ₁C).toMulEquiv)).mpr hirr_shift
  have hu₀_unit : IsUnit (Polynomial.C (Polynomial.C (f u₀)) : (ℂ[X])[X]) := by
    have hne : f u₀ ≠ 0 := by
      dsimp only [u₀]
      rw [map_mul, map_pow, map_pow, map_neg, map_one]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ ?_)
      rcases hσ₁C with h | h <;> rw [h] <;> norm_num
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Ne.isUnit hne))
  have hirr_PC : Irreducible (P.map (Polynomial.mapRingHom f)) := by
    have hmap : P.map (Polynomial.mapRingHom f) =
        Polynomial.C (Polynomial.C (f u₀)) *
          shiftedPairPoly (f c) (f y₀) (f y₁) (f σ₀) (f σ₁) a b := by
      change Polynomial.mapRingHom (Polynomial.mapRingHom f) P = _
      dsimp only [P]
      rw [map_mul, map_shiftedPairPoly]
      simp [Polynomial.coe_mapRingHom]
    rw [hmap]
    exact (associated_unit_mul_left _ _ hu₀_unit).irreducible_iff.mpr hirr_pair
  have hP_monic : P.Monic :=
    (shiftedPairPoly_monic_natDegree_nextCoeff c y₀ y₁ σ₀ σ₁ ha hb hσ₁).2.1
  have hirr_PK : Irreducible P :=
    hP_monic.isPrimitive.irreducible_of_irreducible_map_of_injective
      (Polynomial.map_injective f hf_inj) hirr_PC
  exact (hP_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hirr_PK

end VandermondeAndEisenstein

end Papers.arxiv_2607_19946
