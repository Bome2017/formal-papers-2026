module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grieve, "Seshadri slope
   $\K$-semistability for the blow-up of projective space along a linear subspace",
   arXiv:2609.12319, https://arxiv.org/abs/2609.12319. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing
public import PaperLib.AlgebraicGeometry.Divisor.Numerical
public import PaperLib.AlgebraicGeometry.Positivity.Seshadri
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chow Ring, Top Intersections, and Seshadri Nef Threshold for $\mathbb{P}(\mathcal{E})$

This module formalizes the rational and real Chow rings of the base projective space
$\mathbb{P}^s$ and of the split projective bundle
$\pi \colon \mathbb{P}(\mathcal{E}) \to \mathbb{P}^s$ where
$\mathcal{E} = \mathcal{O}_{\mathbb{P}^s}^{\oplus r} \oplus \mathcal{O}_{\mathbb{P}^s}(a)$,
built directly on the canonical Grothendieck ring carriers in
`PaperLib.AlgebraicGeometry.ProjectiveBundle.GrothendieckRing`, together with the top
intersection degree, binomial intersection formulas, big-and-nef positivity, numerical nef cone,
and Seshadri nef threshold $\epsilon(L_\epsilon; E) = 1 - \epsilon$ via
`PaperLib.AlgebraicGeometry.Divisor.Numerical` and
`PaperLib.AlgebraicGeometry.Positivity.Seshadri`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_12319

open AlgebraicGeometry.ProjectiveBundle Polynomial
open scoped TensorProduct

/-! ## Base Chow Ring $A^\bullet_R(\mathbb{P}^s) \simeq R[N]/\langle N^{s+1}\rangle$ -/

/-- The zero Chern class tuple `(0, ..., 0)` of length `s + 1`, representing the trivial rank
`s + 1` bundle over a point whose Grothendieck ring models `A^•_R(ℙ^s) ≃ R[N] / ⟨N^(s+1)⟩`. -/
def zeroChern (R : Type*) [CommRing R] (s : ℕ) : Fin (s + 1) → R :=
  fun _ ↦ 0

/-- Definitional unfolding of `zeroChern`. -/
theorem zeroChern_def (R : Type*) [CommRing R] (s : ℕ) :
    zeroChern R s = fun _ ↦ 0 := by rfl

/-- Evaluation of `zeroChern` at an index. -/
@[simp]
theorem zeroChern_apply (R : Type*) [CommRing R] (s : ℕ) (k : Fin (s + 1)) :
    zeroChern R s k = 0 := by rfl

/-- The Grothendieck Chern polynomial of `zeroChern R s` is `X ^ (s + 1)`. -/
@[simp]
theorem grothendieckChernPoly_zeroChern (R : Type*) [CommRing R] (s : ℕ) :
    grothendieckChernPoly (zeroChern R s) = X ^ (s + 1) := by
  rw [grothendieckChernPoly_def]
  simp

/-- The Chow ring `A^•_R(ℙ^s) ≃ R[N] / ⟨N^(s+1)⟩` realized as the Grothendieck ring of the trivial
rank `s + 1` bundle over a point. -/
abbrev baseChowRing (R : Type*) [CommRing R] (s : ℕ) : Type _ :=
  AdjoinRoot (grothendieckChernPoly (zeroChern R s))

/-- The hyperplane class `N ∈ A^1_R(ℙ^s)` on the base projective space `ℙ^s`. -/
noncomputable def baseHyperplane (R : Type*) [CommRing R] (s : ℕ) : baseChowRing R s :=
  tautologicalClass (zeroChern R s)

/-- Definitional unfolding of `baseHyperplane`. -/
theorem baseHyperplane_def (R : Type*) [CommRing R] (s : ℕ) :
    baseHyperplane R s = tautologicalClass (zeroChern R s) := by rfl

/-- The degree functional `∫_{ℙ^s} : A^•_R(ℙ^s) →ₗ[R] R`, realized as the relative pushforward
of the Grothendieck ring to the base coefficient ring `R`. -/
noncomputable def baseDegree (R : Type*) [CommRing R] (s : ℕ) : baseChowRing R s →ₗ[R] R :=
  relPushforward (zeroChern R s)

/-- Definitional unfolding of `baseDegree`. -/
theorem baseDegree_def (R : Type*) [CommRing R] (s : ℕ) :
    baseDegree R s = relPushforward (zeroChern R s) := by rfl

/-- In `A^•_R(ℙ^s)`, the `(s + 1)`-st power of the hyperplane class vanishes. -/
@[simp]
theorem baseHyperplane_pow_succ (R : Type*) [CommRing R] (s : ℕ) :
    baseHyperplane R s ^ (s + 1) = 0 := by
  have h := grothendieck_relation (zeroChern R s)
  rw [← baseHyperplane_def] at h
  simpa using h

/-- Every power `N^k` with `s < k` vanishes in `A^•_R(ℙ^s)`. -/
theorem baseHyperplane_pow_of_gt (R : Type*) [CommRing R] (s : ℕ) {k : ℕ} (hk : s < k) :
    baseHyperplane R s ^ k = 0 := by
  have hk' : k = (s + 1) + (k - (s + 1)) := by omega
  rw [hk', pow_add, baseHyperplane_pow_succ, zero_mul]

/-- The degree of `N^i` vanishes for all `i < s`. -/
theorem baseDegree_baseHyperplane_pow_of_lt (R : Type*) [CommRing R] (s : ℕ) {i : ℕ}
    (hi : i < s) : baseDegree R s (baseHyperplane R s ^ i) = 0 := by
  rw [baseDegree_def, baseHyperplane_def]
  exact relPushforward_tautologicalClass_pow_of_lt (zeroChern R s) (by omega)

/-- The top degree of `N^s` on `ℙ^s` equals `1`. -/
@[simp]
theorem baseDegree_baseHyperplane_pow_self (R : Type*) [CommRing R] (s : ℕ) :
    baseDegree R s (baseHyperplane R s ^ s) = 1 := by
  rw [baseDegree_def, baseHyperplane_def]
  exact relPushforward_tautologicalClass_pow_pred (zeroChern R s)

/-- The degree of `N^i` on `ℙ^s` is `1` if `i = s` and `0` otherwise. -/
theorem baseDegree_baseHyperplane_pow (R : Type*) [CommRing R] (s : ℕ) (i : ℕ) :
    baseDegree R s (baseHyperplane R s ^ i) = if i = s then 1 else 0 := by
  rcases lt_trichotomy i s with hi | rfl | hi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hi)]
    exact baseDegree_baseHyperplane_pow_of_lt R s hi
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hi),
      baseHyperplane_pow_of_gt R s hi, map_zero]

/-! ## Projective Bundle Chow Ring $A^\bullet_R(\mathbb{P}(\mathcal{E}))$ -/

/-- The Chern classes of the rank `r + 1` split bundle
`𝒪_{ℙ^s}^{⊕ r} ⊕ 𝒪_{ℙ^s}(a)` over `ℙ^s`: `c₁ = a N` and `c_k = 0` for `k ≥ 2`. -/
noncomputable def splitBundleChern (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    Fin (r + 1) → baseChowRing R s :=
  fun k ↦ if k.1 = 0 then (a : R) • baseHyperplane R s else 0

/-- Definitional unfolding of `splitBundleChern`. -/
theorem splitBundleChern_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitBundleChern R r s a =
      fun k ↦ if k.1 = 0 then (a : R) • baseHyperplane R s else 0 := by rfl

/-- Evaluation of `splitBundleChern` at an index `k`. -/
@[simp]
theorem splitBundleChern_apply (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (k : Fin (r + 1)) :
    splitBundleChern R r s a k =
      if k.1 = 0 then (a : R) • baseHyperplane R s else 0 := by rfl

/-- The first Chern class `c₁(𝒪^{⊕ r} ⊕ 𝒪(a)) = a N`. -/
theorem splitBundleChern_zero (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    splitBundleChern R r s a 0 = (a : R) • baseHyperplane R s := by
  simp [splitBundleChern_apply]

/-- Higher Chern classes `c_k(𝒪^{⊕ r} ⊕ 𝒪(a))` vanish for `k ≥ 2`. -/
theorem splitBundleChern_of_ne_zero (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ)
    {k : Fin (r + 1)} (hk : k.1 ≠ 0) :
    splitBundleChern R r s a k = 0 := by
  rw [splitBundleChern_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- The Grothendieck Chern polynomial of `𝒪_{ℙ^s}^{⊕ r} ⊕ 𝒪_{ℙ^s}(a)` is
`X^(r+1) - C (a • N) * X^r`. -/
theorem grothendieckChernPoly_splitBundleChern (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    grothendieckChernPoly (splitBundleChern R r s a) =
      X ^ (r + 1) - C ((a : R) • baseHyperplane R s) * X ^ r := by
  rw [grothendieckChernPoly_def (splitBundleChern R r s a)]
  have hsum :
      ∑ k : Fin (r + 1),
        C ((-1 : baseChowRing R s) ^ ((k : ℕ) + 1) * splitBundleChern R r s a k) *
          X ^ (r + 1 - 1 - (k : ℕ)) =
      -(C ((a : R) • baseHyperplane R s) * X ^ r) := by
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp
    · intro k _ hk
      have hk' : k.1 ≠ 0 := by
        intro h0
        exact hk (Fin.ext h0)
      rw [splitBundleChern_of_ne_zero R r s a hk']
      simp
    · intro h
      exact absurd (Finset.mem_univ 0) h
  rw [hsum, sub_eq_add_neg]

/-- The Chow ring
`A^•_R(ℙ(𝒪_{ℙ^s}^{⊕ r} ⊕ 𝒪_{ℙ^s}(a))) ≃ A^•_R(ℙ^s)[M] / ⟨M^(r+1) - a N M^r⟩`. -/
abbrev bundleChowRing (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) : Type _ :=
  AdjoinRoot (grothendieckChernPoly (splitBundleChern R r s a))

/-- The tautological divisor class `M = c₁(𝒪_{ℙ(ℰ)}(1))` in `A^•_R(ℙ(ℰ))`. -/
noncomputable def classM (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) : bundleChowRing R r s a :=
  tautologicalClass (splitBundleChern R r s a)

/-- Definitional unfolding of `classM`. -/
theorem classM_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classM R r s a = tautologicalClass (splitBundleChern R r s a) := by rfl

/-- The pulled-back hyperplane class `N = π^* c₁(𝒪_{ℙ^s}(1))` in `A^•_R(ℙ(ℰ))`. -/
noncomputable def classN (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) : bundleChowRing R r s a :=
  AdjoinRoot.of (grothendieckChernPoly (splitBundleChern R r s a)) (baseHyperplane R s)

/-- Definitional unfolding of `classN`. -/
theorem classN_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classN R r s a =
      AdjoinRoot.of (grothendieckChernPoly (splitBundleChern R r s a)) (baseHyperplane R s) := by
  rfl

/-- The canonical divisor class `K = -(r + 1) M - (s + 1 - a) N` in `A^•_R(ℙ(ℰ))`. -/
noncomputable def classK (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) : bundleChowRing R r s a :=
  -(((r + 1 : ℕ) : R) • classM R r s a) - ((((s + 1 : ℤ) - a : ℤ) : R) • classN R r s a)

/-- Definitional unfolding of `classK`. -/
theorem classK_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classK R r s a =
      -(((r + 1 : ℕ) : R) • classM R r s a) -
        ((((s + 1 : ℤ) - a : ℤ) : R) • classN R r s a) := by rfl

/-- The exceptional divisor class `E = M - N` in `A^•_R(ℙ(ℰ))`. -/
noncomputable def classE (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) : bundleChowRing R r s a :=
  classM R r s a - classN R r s a

/-- Definitional unfolding of `classE`. -/
theorem classE_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classE R r s a = classM R r s a - classN R r s a := by rfl

/-- The parameterized polarization class `L_ε = (1 - ε) M + ε N` in `A^•_R(ℙ(ℰ))`. -/
noncomputable def classL (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (ε : R) :
    bundleChowRing R r s a :=
  (1 - ε) • classM R r s a + ε • classN R r s a

/-- Definitional unfolding of `classL`. -/
theorem classL_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (ε : R) :
    classL R r s a ε = (1 - ε) • classM R r s a + ε • classN R r s a := by rfl

/-- `L_ε = M - ε E`. -/
theorem classL_eq_sub (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (ε : R) :
    classL R r s a ε = classM R r s a - ε • classE R r s a := by
  rw [classL_def, classE_def, sub_smul, one_smul, smul_sub]
  abel

/-- At `ε = 0`, `L_0 = M`. -/
@[simp]
theorem classL_zero (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classL R r s a 0 = classM R r s a := by
  rw [classL_def]
  simp

/-- `L_ε - t E = (1 - ε - t) M + (ε + t) N`. -/
theorem classL_sub_smul_classE (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (ε t : R) :
    classL R r s a ε - t • classE R r s a =
      (1 - ε - t) • classM R r s a + (ε + t) • classN R r s a := by
  rw [classL_def, classE_def]
  simp only [sub_smul, add_smul, one_smul, smul_sub]
  abel

/-- Additive form of the canonical class `K = -(r + 1) M + (a - (s + 1)) N`. -/
theorem classK_eq_add (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classK R r s a =
      -(((r + 1 : ℕ) : R) • classM R r s a) +
        (((a - (s + 1 : ℤ) : ℤ) : R) • classN R r s a) := by
  rw [classK_def]
  have hcast : (((a - (s + 1 : ℤ) : ℤ) : R)) = -((((s + 1 : ℤ) - a : ℤ) : R)) := by
    push_cast
    ring
  rw [hcast, neg_smul, sub_eq_add_neg]

/-- Canonical class on the Hirzebruch surface `𝔽_a = ℙ(𝒪_{ℙ^1} ⊕ 𝒪_{ℙ^1}(a))`:
`K = -2 M + (a - 2) N`. -/
theorem classK_one_one (R : Type*) [CommRing R] (a : ℤ) :
    classK R 1 1 a = -((2 : R) • classM R 1 1 a) + (((a : R) - 2) • classN R 1 1 a) := by
  rw [classK_eq_add]
  push_cast
  norm_num

/-- Canonical class on `Bl_{ℙ^1}(ℙ^3) ≃ ℙ(𝒪_{ℙ^1}^{⊕ 2} ⊕ 𝒪_{ℙ^1}(1))`: `K = -3 M - N`. -/
theorem classK_two_one_one (R : Type*) [CommRing R] :
    classK R 2 1 1 = -((3 : R) • classM R 2 1 1) - classN R 2 1 1 := by
  rw [classK_def]
  norm_num

/-! ### Chow Ring Relations -/

/-- The `(s + 1)`-st power of `N` vanishes in `A^•_R(ℙ(ℰ))`. -/
@[simp]
theorem classN_pow_succ (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classN R r s a ^ (s + 1) = 0 := by
  rw [classN_def, ← map_pow, baseHyperplane_pow_succ, map_zero]

/-- Every power `N^k` with `s < k` vanishes in `A^•_R(ℙ(ℰ))`. -/
theorem classN_pow_of_gt (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) {k : ℕ} (hk : s < k) :
    classN R r s a ^ k = 0 := by
  rw [classN_def, ← map_pow, baseHyperplane_pow_of_gt R s hk, map_zero]

/-- The fundamental Grothendieck relation `M^(r+1) = a N M^r` in `A^•_R(ℙ(ℰ))`. -/
theorem classM_pow_succ (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classM R r s a ^ (r + 1) = (a : R) • (classN R r s a * classM R r s a ^ r) := by
  have h := grothendieck_relation (splitBundleChern R r s a)
  rw [← classM_def] at h
  have hsum :
      ∑ k : Fin (r + 1),
        AdjoinRoot.of (grothendieckChernPoly (splitBundleChern R r s a))
          ((-1 : baseChowRing R s) ^ ((k : ℕ) + 1) * splitBundleChern R r s a k) *
          classM R r s a ^ (r + 1 - 1 - (k : ℕ)) =
      -((a : R) • (classN R r s a * classM R r s a ^ r)) := by
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, zero_add, pow_one, splitBundleChern_zero, Nat.add_sub_cancel,
        Nat.sub_zero, neg_mul, one_mul, map_neg, ← AdjoinRoot.smul_of, ← classN_def,
        smul_mul_assoc]
    · intro k _ hk
      have hk' : k.1 ≠ 0 := by
        intro h0
        exact hk (Fin.ext h0)
      rw [splitBundleChern_of_ne_zero R r s a hk']
      simp
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  rw [hsum] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)

/-- Inductive power reduction `M^(r+k) = a^k N^k M^r` in `A^•_R(ℙ(ℰ))`. -/
theorem classM_pow_add (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (k : ℕ) :
    classM R r s a ^ (r + k) = ((a : R) ^ k) • (classN R r s a ^ k * classM R r s a ^ r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, ih, smul_mul_assoc, mul_assoc, ← pow_succ, classM_pow_succ,
      mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

/-- In dimension `r + s`, the power `M^(r + s + 1)` vanishes in `A^•_R(ℙ(ℰ))`. -/
@[simp]
theorem classM_pow_gt_dim (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    classM R r s a ^ (r + s + 1) = 0 := by
  rw [Nat.add_assoc, classM_pow_add, classN_pow_succ, zero_mul, smul_zero]

/-- Every power `M^k` with `r + s < k` vanishes in `A^•_R(ℙ(ℰ))`. -/
theorem classM_pow_of_gt_dim (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) {k : ℕ}
    (hk : r + s < k) : classM R r s a ^ k = 0 := by
  have hk' : k = (r + s + 1) + (k - (r + s + 1)) := by omega
  rw [hk', pow_add, classM_pow_gt_dim, zero_mul]

/-! ## Top Intersection Degree $\int_{\mathbb{P}(\mathcal{E})}$ -/

/-- The top intersection degree functional `∫_{ℙ(ℰ)} : A^•_R(ℙ(ℰ)) →ₗ[R] R`, defined as the
composition of the relative pushforward `π_*` to `A^•_R(ℙ^s)` with the base degree `∫_{ℙ^s}`. -/
noncomputable def topDegree (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    bundleChowRing R r s a →ₗ[R] R :=
  (baseDegree R s).comp ((relPushforward (splitBundleChern R r s a)).restrictScalars R)

/-- Definitional unfolding of `topDegree`. -/
theorem topDegree_def (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) :
    topDegree R r s a =
      (baseDegree R s).comp ((relPushforward (splitBundleChern R r s a)).restrictScalars R) := by
  rfl

private lemma relPushforward_mul_classN_pow (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ)
    (z : bundleChowRing R r s a) (j : ℕ) :
    relPushforward (splitBundleChern R r s a) (z * classN R r s a ^ j) =
      baseHyperplane R s ^ j * relPushforward (splitBundleChern R r s a) z := by
  have hmul : z * classN R r s a ^ j = (baseHyperplane R s ^ j) • z := by
    rw [classN_def, ← map_pow, Algebra.smul_def, mul_comm]
    rfl
  rw [hmul, LinearMap.map_smul, smul_eq_mul]

/-- Any monomial `M^i N^j` with `i < r` has zero top intersection degree. -/
theorem topDegree_classM_pow_mul_classN_pow_of_lt (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ)
    {i j : ℕ} (hi : i < r) :
    topDegree R r s a (classM R r s a ^ i * classN R r s a ^ j) = 0 := by
  rw [topDegree_def, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    relPushforward_mul_classN_pow, classM_def,
    relPushforward_tautologicalClass_pow_of_lt (splitBundleChern R r s a) (by omega),
    mul_zero, map_zero]

/-- For `r ≤ i`, the top intersection degree of `M^i N^j` is `a^(i - r)` if `i + j = r + s` and
`0` otherwise. -/
theorem topDegree_classM_pow_mul_classN_pow (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ)
    {i j : ℕ} (hi : r ≤ i) :
    topDegree R r s a (classM R r s a ^ i * classN R r s a ^ j) =
      if i + j = r + s then (a : R) ^ (i - r) else 0 := by
  have hi' : i = r + (i - r) := by omega
  have hpred := relPushforward_tautologicalClass_pow_pred (splitBundleChern R r s a)
  rw [Nat.add_sub_cancel] at hpred
  rw [topDegree_def, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  conv_lhs => rw [hi', classM_pow_add]
  rw [smul_mul_assoc, mul_assoc, mul_comm (classM R r s a ^ r), ← mul_assoc,
    ← pow_add, mul_comm (classN R r s a ^ (i - r + j)),
    LinearMap.map_smul_of_tower, relPushforward_mul_classN_pow, classM_def, hpred, mul_one,
    LinearMap.map_smul, smul_eq_mul, baseDegree_baseHyperplane_pow]
  have hiff : i - r + j = s ↔ i + j = r + s := by omega
  simp only [hiff]
  split_ifs <;> simp

/-- Top degree of `M^i N^(r + s - i)` vanishes when `i < r`. -/
theorem topDegree_classM_pow_mul_classN_pow_dim_of_lt (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ)
    {i : ℕ} (hi : i < r) :
    topDegree R r s a (classM R r s a ^ i * classN R r s a ^ (r + s - i)) = 0 :=
  topDegree_classM_pow_mul_classN_pow_of_lt R r s a hi

/-- Top degree of `M^i N^(r + s - i)` equals `a^(i - r)` for `r ≤ i ≤ r + s`. -/
theorem topDegree_classM_pow_mul_classN_pow_dim (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ)
    {i : ℕ} (hr : r ≤ i) (hi : i ≤ r + s) :
    topDegree R r s a (classM R r s a ^ i * classN R r s a ^ (r + s - i)) = (a : R) ^ (i - r) := by
  rw [topDegree_classM_pow_mul_classN_pow R r s a hr,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]

/-- Binomial expansion of the top self-intersection `∫ (x M + y N)^(r + s)`. -/
theorem topDegree_linComb_pow (R : Type*) [CommRing R] (r s : ℕ) (a : ℤ) (x y : R) :
    topDegree R r s a ((x • classM R r s a + y • classN R r s a) ^ (r + s)) =
      ∑ i ∈ Finset.Icc r (r + s),
        ((r + s).choose i : R) * x ^ i * y ^ (r + s - i) * (a : R) ^ (i - r) := by
  rw [add_pow, map_sum]
  have hterm : ∀ i ∈ Finset.range (r + s + 1),
      topDegree R r s a
        ((x • classM R r s a) ^ i * (y • classN R r s a) ^ (r + s - i) *
          ((r + s).choose i : bundleChowRing R r s a)) =
      if r ≤ i then
        ((r + s).choose i : R) * x ^ i * y ^ (r + s - i) * (a : R) ^ (i - r)
      else 0 := by
    intro i hi
    have hle : i ≤ r + s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrew :
        (x • classM R r s a) ^ i * (y • classN R r s a) ^ (r + s - i) *
          ((r + s).choose i : bundleChowRing R r s a) =
        (((r + s).choose i : R) * x ^ i * y ^ (r + s - i)) •
          (classM R r s a ^ i * classN R r s a ^ (r + s - i)) := by
      rw [smul_pow, smul_pow, smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul R,
        smul_smul, mul_assoc]
    rw [hrew, map_smul, smul_eq_mul]
    split_ifs with hri
    · rw [topDegree_classM_pow_mul_classN_pow_dim R r s a hri hle]
    · rw [topDegree_classM_pow_mul_classN_pow_dim_of_lt R r s a (Nat.lt_of_not_ge hri), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Binomial expansion of `∫ M (x M + y N)^(r + s - 1)` for `1 ≤ r`. -/
theorem topDegree_classM_mul_linComb_pow (R : Type*) [CommRing R] {r s : ℕ} (hr : 1 ≤ r)
    (a : ℤ) (x y : R) :
    topDegree R r s a (classM R r s a * (x • classM R r s a + y • classN R r s a) ^ (r + s - 1)) =
      ∑ i ∈ Finset.Icc (r - 1) (r + s - 1),
        ((r + s - 1).choose i : R) * x ^ i * y ^ (r + s - 1 - i) * (a : R) ^ (i + 1 - r) := by
  rw [add_pow, Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (r + s - 1 + 1),
      topDegree R r s a
        (classM R r s a *
          ((x • classM R r s a) ^ i * (y • classN R r s a) ^ (r + s - 1 - i) *
            ((r + s - 1).choose i : bundleChowRing R r s a))) =
      if r - 1 ≤ i then
        ((r + s - 1).choose i : R) * x ^ i * y ^ (r + s - 1 - i) * (a : R) ^ (i + 1 - r)
      else 0 := by
    intro i hi
    have hle : i ≤ r + s - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrew :
        classM R r s a *
          ((x • classM R r s a) ^ i * (y • classN R r s a) ^ (r + s - 1 - i) *
            ((r + s - 1).choose i : bundleChowRing R r s a)) =
        (((r + s - 1).choose i : R) * x ^ i * y ^ (r + s - 1 - i)) •
          (classM R r s a ^ (i + 1) * classN R r s a ^ (r + s - 1 - i)) := by
      rw [smul_pow, smul_pow, smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul R,
        smul_smul, mul_smul_comm]
      congr 1 <;> ring
    rw [hrew, map_smul, smul_eq_mul]
    split_ifs with hri
    · rw [topDegree_classM_pow_mul_classN_pow R r s a (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    · rw [topDegree_classM_pow_mul_classN_pow_of_lt R r s a (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Binomial expansion of `∫ N (x M + y N)^(r + s - 1)` for `1 ≤ r + s`. -/
theorem topDegree_classN_mul_linComb_pow (R : Type*) [CommRing R] {r s : ℕ} (hrs : 1 ≤ r + s)
    (a : ℤ) (x y : R) :
    topDegree R r s a (classN R r s a * (x • classM R r s a + y • classN R r s a) ^ (r + s - 1)) =
      ∑ i ∈ Finset.Icc r (r + s - 1),
        ((r + s - 1).choose i : R) * x ^ i * y ^ (r + s - 1 - i) * (a : R) ^ (i - r) := by
  rw [add_pow, Finset.mul_sum, map_sum]
  have hterm : ∀ i ∈ Finset.range (r + s - 1 + 1),
      topDegree R r s a
        (classN R r s a *
          ((x • classM R r s a) ^ i * (y • classN R r s a) ^ (r + s - 1 - i) *
            ((r + s - 1).choose i : bundleChowRing R r s a))) =
      if r ≤ i then
        ((r + s - 1).choose i : R) * x ^ i * y ^ (r + s - 1 - i) * (a : R) ^ (i - r)
      else 0 := by
    intro i hi
    have hle : i ≤ r + s - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrew :
        classN R r s a *
          ((x • classM R r s a) ^ i * (y • classN R r s a) ^ (r + s - 1 - i) *
            ((r + s - 1).choose i : bundleChowRing R r s a)) =
        (((r + s - 1).choose i : R) * x ^ i * y ^ (r + s - 1 - i)) •
          (classM R r s a ^ i * classN R r s a ^ (r + s - 1 - i + 1)) := by
      rw [smul_pow, smul_pow, smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul R,
        smul_smul, mul_smul_comm]
      congr 1 <;> ring
    rw [hrew, map_smul, smul_eq_mul]
    split_ifs with hri
    · rw [topDegree_classM_pow_mul_classN_pow R r s a hri,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    · rw [topDegree_classM_pow_mul_classN_pow_of_lt R r s a (Nat.lt_of_not_ge hri), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- Positivity of the top self-intersection `(L_ε)^(r + s) > 0` for `a ≥ 1` and `ε ∈ [0, 1)`. -/
theorem topDegree_classL_pow_pos {r s : ℕ} {a : ℤ} {ε : ℝ} (ha : 1 ≤ a) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) : 0 < topDegree ℝ r s a (classL ℝ r s a ε ^ (r + s)) := by
  rw [classL_def, topDegree_linComb_pow]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hmem : r + s ∈ Finset.Icc r (r + s) := Finset.mem_Icc.mpr ⟨Nat.le_add_right r s, le_rfl⟩
  have hnonneg : ∀ i ∈ Finset.Icc r (r + s),
      0 ≤ ((r + s).choose i : ℝ) * (1 - ε) ^ i * ε ^ (r + s - i) * (a : ℝ) ^ (i - r) := by
    intro i _
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg h1ε_pos.le _)) (pow_nonneg hε0 _)) (pow_nonneg ha_pos.le _)
  have htop_pos :
      0 < ((r + s).choose (r + s) : ℝ) * (1 - ε) ^ (r + s) * ε ^ (r + s - (r + s)) *
        (a : ℝ) ^ (r + s - r) := by
    rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
    exact mul_pos (pow_pos h1ε_pos _) (pow_pos ha_pos _)
  exact lt_of_lt_of_le htop_pos (Finset.single_le_sum hnonneg hmem)

/-- Positivity of the top self-intersection `M^(r + s) > 0` for `a ≥ 1`. -/
theorem topDegree_classM_pow_pos {r s : ℕ} {a : ℤ} (ha : 1 ≤ a) :
    0 < topDegree ℝ r s a (classM ℝ r s a ^ (r + s)) := by
  rw [← classL_zero ℝ r s a]
  exact topDegree_classL_pow_pos ha le_rfl zero_lt_one

/-! ## Numerical Pairing, Nef Cone, and Seshadri Threshold -/

/-- The canonical 2-dimensional Néron–Severi intersection pairing on `ℤ × ℤ`, representing
`M · F = 1`, `M · C₀ = 0`, `N · F = 0`, `N · C₀ = 1`. -/
def nsPairing : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun v w : ℤ × ℤ ↦ v.1 * w.1 + v.2 * w.2)
    (fun v₁ v₂ w ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluation of `nsPairing` on coordinate pairs. -/
@[simp]
theorem nsPairing_apply (v w : ℤ × ℤ) : nsPairing v w = v.1 * w.1 + v.2 * w.2 := by rfl

/-- The effective curve generators `{F, C₀} = {(1, 0), (0, 1)}` generating the Mori cone of
`ℙ(𝒪_{ℙ^s}^{⊕ r} ⊕ 𝒪_{ℙ^s}(a))`. -/
def effectiveCurveGenerators : Set (ℤ × ℤ) :=
  {(1, 0), (0, 1)}

/-- Definitional unfolding of `effectiveCurveGenerators`. -/
theorem effectiveCurveGenerators_def :
    effectiveCurveGenerators = {(1, 0), (0, 1)} := by rfl

/-- Membership characterization for `effectiveCurveGenerators`. -/
@[simp]
theorem mem_effectiveCurveGenerators_iff (c : ℤ × ℤ) :
    c ∈ effectiveCurveGenerators ↔ c = (1, 0) ∨ c = (0, 1) := by
  simp [effectiveCurveGenerators_def]

/-- Numerical class of `M` in `N¹(ℙ(ℰ))_ℝ`. -/
noncomputable def nsClassM : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing :=
  (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk nsPairing (1, 0)

/-- Definitional unfolding of `nsClassM`. -/
theorem nsClassM_def :
    nsClassM = (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk nsPairing (1, 0) := by rfl

/-- Numerical class of `N` in `N¹(ℙ(ℰ))_ℝ`. -/
noncomputable def nsClassN : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing :=
  (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk nsPairing (0, 1)

/-- Definitional unfolding of `nsClassN`. -/
theorem nsClassN_def :
    nsClassN = (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk nsPairing (0, 1) := by rfl

/-- Numerical class of the exceptional divisor `E = M - N` in `N¹(ℙ(ℰ))_ℝ`. -/
noncomputable def nsClassE : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing :=
  nsClassM - nsClassN

/-- Definitional unfolding of `nsClassE`. -/
theorem nsClassE_def : nsClassE = nsClassM - nsClassN := by rfl

/-- Numerical class of the polarization `L_ε = (1 - ε) M + ε N` in `N¹(ℙ(ℰ))_ℝ`. -/
noncomputable def nsClassL (ε : ℝ) : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing :=
  (1 - ε) • nsClassM + ε • nsClassN

/-- Definitional unfolding of `nsClassL`. -/
theorem nsClassL_def (ε : ℝ) : nsClassL ε = (1 - ε) • nsClassM + ε • nsClassN := by rfl

/-- At `ε = 0`, `nsClassL 0 = nsClassM`. -/
@[simp]
theorem nsClassL_zero : nsClassL 0 = nsClassM := by
  rw [nsClassL_def]
  simp

/-- `L_ε = M - ε E` in `N¹(ℙ(ℰ))_ℝ`. -/
theorem nsClassL_eq_sub (ε : ℝ) : nsClassL ε = nsClassM - ε • nsClassE := by
  rw [nsClassL_def, nsClassE_def, sub_smul, one_smul, smul_sub]
  abel

/-- `L_ε - t E = (1 - ε - t) M + (ε + t) N` in `N¹(ℙ(ℰ))_ℝ`. -/
theorem nsClassL_sub_smul_nsClassE (ε t : ℝ) :
    nsClassL ε - t • nsClassE = (1 - ε - t) • nsClassM + (ε + t) • nsClassN := by
  rw [nsClassL_def, nsClassE_def]
  simp only [sub_smul, add_smul, one_smul, smul_sub]
  abel

/-- Pairing of `nsClassM` with a curve class `(p, q)` equals `p`. -/
@[simp]
theorem realLeftNumericalPairing_nsClassM (c : ℤ × ℤ) :
    TauCeti.realLeftNumericalPairing nsPairing nsClassM c = (c.1 : ℝ) := by
  rw [nsClassM_def, TauCeti.realLeftNumericalPairing_tmul_mk, nsPairing_apply]
  simp

/-- Pairing of `nsClassN` with a curve class `(p, q)` equals `q`. -/
@[simp]
theorem realLeftNumericalPairing_nsClassN (c : ℤ × ℤ) :
    TauCeti.realLeftNumericalPairing nsPairing nsClassN c = (c.2 : ℝ) := by
  rw [nsClassN_def, TauCeti.realLeftNumericalPairing_tmul_mk, nsPairing_apply]
  simp

/-- Pairing of `nsClassE` with a curve class `(p, q)` equals `p - q`. -/
@[simp]
theorem realLeftNumericalPairing_nsClassE (c : ℤ × ℤ) :
    TauCeti.realLeftNumericalPairing nsPairing nsClassE c = (c.1 : ℝ) - (c.2 : ℝ) := by
  rw [nsClassE_def, map_sub, LinearMap.sub_apply, realLeftNumericalPairing_nsClassM,
    realLeftNumericalPairing_nsClassN]

/-- Pairing of `x M + y N` with a curve class `(p, q)` equals `x p + y q`. -/
theorem realLeftNumericalPairing_linComb (x y : ℝ) (c : ℤ × ℤ) :
    TauCeti.realLeftNumericalPairing nsPairing (x • nsClassM + y • nsClassN) c =
      x * (c.1 : ℝ) + y * (c.2 : ℝ) := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    realLeftNumericalPairing_nsClassM, realLeftNumericalPairing_nsClassN, smul_eq_mul, smul_eq_mul]

/-- Pairing of `nsClassL ε` with a curve class `(p, q)` equals `(1 - ε) p + ε q`. -/
theorem realLeftNumericalPairing_nsClassL (ε : ℝ) (c : ℤ × ℤ) :
    TauCeti.realLeftNumericalPairing nsPairing (nsClassL ε) c =
      (1 - ε) * (c.1 : ℝ) + ε * (c.2 : ℝ) := by
  rw [nsClassL_def, realLeftNumericalPairing_linComb]

/-- The nef cone of `ℙ(𝒪_{ℙ^s}^{⊕ r} ⊕ 𝒪_{ℙ^s}(a))` as the dual cone of the effective curve
generators `{F, C₀}`. -/
noncomputable def bundleNefCone :
    PointedCone ℝ (ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing) :=
  TauCeti.nefCone nsPairing effectiveCurveGenerators

/-- Definitional unfolding of `bundleNefCone`. -/
theorem bundleNefCone_def :
    bundleNefCone = TauCeti.nefCone nsPairing effectiveCurveGenerators := by rfl

/-- A class `x M + y N` is nef if and only if `0 ≤ x` and `0 ≤ y`. -/
theorem mem_bundleNefCone_iff (x y : ℝ) :
    x • nsClassM + y • nsClassN ∈ bundleNefCone ↔ 0 ≤ x ∧ 0 ≤ y := by
  rw [bundleNefCone_def, TauCeti.mem_nefCone_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h (1, 0) (by simp)
      rw [realLeftNumericalPairing_linComb] at h1
      simpa using h1
    · have h2 := h (0, 1) (by simp)
      rw [realLeftNumericalPairing_linComb] at h2
      simpa using h2
  · rintro ⟨hx, hy⟩ c hc
    rw [realLeftNumericalPairing_linComb]
    rcases (mem_effectiveCurveGenerators_iff c).mp hc with rfl | rfl <;> simp [hx, hy]

/-- For `ε ∈ [0, 1]`, the polarization class `L_ε` lies in the nef cone. -/
theorem nsClassL_mem_bundleNefCone {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    nsClassL ε ∈ bundleNefCone := by
  rw [nsClassL_def, mem_bundleNefCone_iff]
  exact ⟨by linarith, h0⟩

/-- The tautological class `M` lies in the nef cone. -/
theorem nsClassM_mem_bundleNefCone : nsClassM ∈ bundleNefCone := by
  rw [← nsClassL_zero]
  exact nsClassL_mem_bundleNefCone le_rfl zero_le_one

/-- For `0 ≤ ε` and `0 ≤ t`, `L_ε - t E` is nef if and only if `t ≤ 1 - ε`. -/
theorem nsClassL_sub_smul_nsClassE_mem_bundleNefCone_iff {ε t : ℝ} (h0 : 0 ≤ ε) (ht : 0 ≤ t) :
    nsClassL ε - t • nsClassE ∈ bundleNefCone ↔ t ≤ 1 - ε := by
  rw [nsClassL_sub_smul_nsClassE, mem_bundleNefCone_iff]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    exact ⟨by linarith, by linarith⟩

/-- The nef (Seshadri) threshold `ε(L; E) = sup {t ≥ 0 | L - t E ∈ Nef(ℙ(ℰ))}` of a numerical
class `L` with respect to an effective divisor class `E`. -/
noncomputable def seshadriNefThreshold
    (L E : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ L - t • E ∈ bundleNefCone}

/-- Definitional unfolding of `seshadriNefThreshold`. -/
theorem seshadriNefThreshold_def (L E : ℝ ⊗[ℤ] TauCeti.LeftNumericalQuotient nsPairing) :
    seshadriNefThreshold L E = sSup {t : ℝ | 0 ≤ t ∧ L - t • E ∈ bundleNefCone} := by rfl

/-- For `ε ∈ [0, 1]`, the Seshadri nef threshold of `L_ε` along `E` is `1 - ε`. -/
theorem seshadriNefThreshold_nsClassL_nsClassE {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    seshadriNefThreshold (nsClassL ε) nsClassE = 1 - ε := by
  rw [seshadriNefThreshold_def]
  have hset : {t : ℝ | 0 ≤ t ∧ nsClassL ε - t • nsClassE ∈ bundleNefCone} = Set.Icc 0 (1 - ε) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨ht, hnef⟩
      exact ⟨ht, (nsClassL_sub_smul_nsClassE_mem_bundleNefCone_iff h0 ht).mp hnef⟩
    · rintro ⟨ht, hle⟩
      exact ⟨ht, (nsClassL_sub_smul_nsClassE_mem_bundleNefCone_iff h0 ht).mpr hle⟩
  rw [hset, csSup_Icc (by linarith)]

/-- The Seshadri nef threshold of `M = L_0` along `E` is `1`. -/
@[simp]
theorem seshadriNefThreshold_nsClassM_nsClassE :
    seshadriNefThreshold nsClassM nsClassE = 1 := by
  rw [← nsClassL_zero, seshadriNefThreshold_nsClassL_nsClassE le_rfl zero_le_one, sub_zero]

/-- Bridge to `TauCeti.seshadriConstant`: on the positive-intersection curve generator `{(1, 0)}`
with multiplicity `μ (p, q) = p`, the Seshadri constant of `L_ε` equals `1 - ε` for `ε ≤ 1`. -/
theorem seshadriConstant_nsClassL {ε : ℝ} (h1 : ε ≤ 1) :
    TauCeti.seshadriConstant nsPairing {(1, 0)} (fun c ↦ (c.1 : ℝ)) (nsClassL ε) = 1 - ε := by
  rw [TauCeti.seshadriConstant_def, TauCeti.seshadriThresholdSet_def]
  have hset :
      {t : ℝ | 0 ≤ t ∧ ∀ y ∈ ({(1, 0)} : Set (ℤ × ℤ)),
        t * (y.1 : ℝ) ≤ TauCeti.realLeftNumericalPairing nsPairing (nsClassL ε) y} =
      Set.Icc 0 (1 - ε) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, Set.mem_Icc,
      realLeftNumericalPairing_nsClassL]
    norm_num
  rw [hset, csSup_Icc (by linarith)]

/-- Bridge at `ε = 0`: `TauCeti.seshadriConstant` of `M` on `{(1, 0)}` equals `1`. -/
theorem seshadriConstant_nsClassM :
    TauCeti.seshadriConstant nsPairing {(1, 0)} (fun c ↦ (c.1 : ℝ)) nsClassM = 1 := by
  rw [← nsClassL_zero, seshadriConstant_nsClassL zero_le_one, sub_zero]

/-- Equality of `seshadriNefThreshold` and `TauCeti.seshadriConstant` for `L_ε` (`ε ∈ [0, 1]`). -/
theorem seshadriNefThreshold_eq_seshadriConstant_nsClassL {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    seshadriNefThreshold (nsClassL ε) nsClassE =
      TauCeti.seshadriConstant nsPairing {(1, 0)} (fun c ↦ (c.1 : ℝ)) (nsClassL ε) := by
  rw [seshadriNefThreshold_nsClassL_nsClassE h0 h1, seshadriConstant_nsClassL h1]

end Papers.arxiv_2609_12319
